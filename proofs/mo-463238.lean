import OMAStatements.S_mo_463238
import Mathlib

/- The lower Bruhat interval and its descent coefficients. -/
section
namespace OMA.Aux463238
open OMA.S_mo_463238

def w : Equiv.Perm (Fin 5) where
  toFun := ![1,2,4,3,0]
  invFun := ![4,0,1,3,2]
  left_inv := by decide
  right_inv := by decide

def dsc (v : Equiv.Perm (Fin 5)) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => ∃ j : Fin 5, j.val = i.val+1 ∧ v j < v i).card

lemma dsc_eq (v : Equiv.Perm (Fin 5)) : dsc v = descents v := by
  unfold dsc descents
  congr 1

def rows : Finset (Equiv.Perm (Fin 5)) :=
  (@Finset.univ _ fintypePerm).filter fun v => (v 0).val ≤ 1 ∧ (v 1).val ≤ 2

local instance : Fintype (Equiv.Perm (Fin 5)) := fintypePerm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
lemma small_iff : ∀ v : Equiv.Perm (Fin 5), bruhatLE v w ↔ (v 0).val ≤ 1 ∧ (v 1).val ≤ 2 := by
  unfold bruhatLE
  decide +kernel

def coeffCount (i : ℕ) : ℕ := (rows.filter fun v => dsc v = i).card

lemma counts : List.map coeffCount [0,1,2,3,4,5] = [1,13,9,1,0,0] := by decide +kernel

lemma coeff_eq (i : ℕ) :
    PowerSeries.coeff i (descentPolynomial w) = (coeffCount i : ℤ) := by
  classical
  simp only [descentPolynomial,map_sum,PowerSeries.coeff_X_pow,← dsc_eq]
  simp [coeffCount,eq_comm]
  congr 1
  ext v
  simp [rows,small_iff]

lemma coeff_high {i : ℕ} (hi : 3 < i) : PowerSeries.coeff i (descentPolynomial w) = 0 := by
  have b : ∀ v ∈ rows, dsc v ≤ 3 := by decide +kernel
  rw [coeff_eq]
  have e : (rows.filter fun v => dsc v = i) = ∅ := by
    ext v
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false,not_and]
    intro hv
    exact (lt_of_le_of_lt (b v hv) hi).ne
  simp [coeffCount,e]
lemma obstruction :
    PowerSeries.coeff 0 (descentPolynomial w) + PowerSeries.coeff 1 (descentPolynomial w) >
    PowerSeries.coeff 3 (descentPolynomial w) + PowerSeries.coeff 2 (descentPolynomial w) := by
  simp only [coeff_eq]
  have h := counts
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
  omega
lemma profile (i : ℕ) : PowerSeries.coeff i (descentPolynomial w) =
    if i = 0 then 1 else if i = 1 then 13 else if i = 2 then 9 else if i = 3 then 1 else 0 := by
  by_cases h : i ≤ 3
  · have h' := counts
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at h'
    rw [coeff_eq]
    interval_cases i <;> norm_num <;> omega
  · rw [coeff_high (by omega)]
    split_ifs <;> omega

lemma translation_obstruction {d D : ℕ} (lattice interiorNext : Set (Fin d → ℤ))
    (interiorFinite : interiorNext.Finite)
    (lengthOne : lattice.ncard = D+1+13)
    (lengthNext : interiorNext.ncard = D+1+9)
    (c : Fin d → ℤ) : ¬ Set.MapsTo (fun x => x+c) lattice interiorNext := by
  intro h
  have le := Set.ncard_le_ncard_of_injOn (fun x => x+c) h
    (add_left_injective c).injOn interiorFinite
  omega
end OMA.Aux463238

end

/- Positive dilation, convex combination in the relative interior, and translation. -/
section
open Set
open scoped Pointwise
namespace OMA.Aux463238

theorem intrinsic_smul {d : ℕ} (P : Set (Fin d → ℝ)) {a : ℝ} (ha : a ≠ 0) :
    intrinsicInterior ℝ (a • P) = a • intrinsicInterior ℝ P := by
  let e : (Fin d → ℝ) ≃ᴬ[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) a ha).toContinuousLinearEquiv.toContinuousAffineEquiv
  exact e.intrinsicInterior_image P

theorem mix_inside {d : ℕ} {P : Set (Fin d → ℝ)} (hc : Convex ℝ P) {x y : Fin d → ℝ}
    (hx : x ∈ intrinsicInterior ℝ P) (hy : y ∈ P) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    AffineMap.lineMap y x t ∈ intrinsicInterior ℝ P := by
  obtain ⟨x,hx,rfl⟩ := hx
  let A := affineSpan ℝ P
  have hyA : y ∈ A := subset_affineSpan ℝ P hy
  let f (z : A) : A :=
    ⟨AffineMap.lineMap y (z : Fin d → ℝ) t⁻¹, AffineMap.lineMap_mem _ hyA z.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  let z : A := ⟨AffineMap.lineMap y (x : Fin d → ℝ) t, AffineMap.lineMap_mem _ hyA x.property⟩
  have fz : f z = x := by
    apply Subtype.ext
    simp [f,z,AffineMap.lineMap_apply_module',smul_smul,ht.ne']
  refine ⟨z,?_,rfl⟩
  let U : Set A := f ⁻¹' interior ((↑) ⁻¹' P : Set A)
  have hopen : IsOpen U := isOpen_interior.preimage hf
  have hz : z ∈ U := by change f z ∈ interior ((↑) ⁻¹' P : Set A); rwa [fz]
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (hopen.mem_nhds hz) ?_
  intro v hv
  have hv' : (f v : Fin d → ℝ) ∈ P := @interior_subset A _ ((↑) ⁻¹' P : Set A) _ (show f v ∈ interior ((↑) ⁻¹' P : Set A) from hv)
  have hm := hc hy hv' (sub_nonneg.mpr ht') ht.le (show 1-t+t=1 by ring)
  rw [← AffineMap.lineMap_apply_module] at hm
  simpa [f,AffineMap.lineMap_apply_module',smul_smul,ht.ne'] using hm

theorem translate_inside {d : ℕ} {P : Set (Fin d → ℝ)} (hc : Convex ℝ P)
    {x y : Fin d → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : x ∈ intrinsicInterior ℝ (a • P)) (hy : y ∈ P) :
    y + x ∈ intrinsicInterior ℝ ((a + 1) • P) := by
  rw [intrinsic_smul P ha.ne'] at hx
  rw [intrinsic_smul P (by positivity : a+1 ≠ 0)]
  obtain ⟨z,hz,rfl⟩ := hx
  have hp : 0 < a+1 := by positivity
  have ht : a / (a+1) ≤ 1 := (div_le_one hp).2 (by linarith)
  refine ⟨_,mix_inside hc hz hy (div_pos ha hp) ht,?_⟩
  change (a+1) • (AffineMap.lineMap y z (a/(a+1))) = y + a • z
  rw [AffineMap.lineMap_apply_module,smul_add,smul_smul,smul_smul]
  rw [show (a+1)*(1-a/(a+1))=1 by field_simp; ring,
      show (a+1)*(a/(a+1))=a by field_simp,one_smul]

end OMA.Aux463238

end

/- The first two coefficients of the closed lattice-point series. -/
section
namespace OMA.Aux463238
open OMA.S_mo_463238 PowerSeries
open scoped Pointwise

lemma closed_first {d D : ℕ} (P : Set (Fin d → ℝ))
    (e : ehrhartSeries P * (1-X)^(D+1) = descentPolynomial w) :
    {v : Fin d → ℤ | realPoint v ∈ P}.ncard = D+1+13 := by
  have hc := congrArg (PowerSeries.constantCoeff (R := ℤ)) e
  have ht := congrArg (PowerSeries.coeff 1) e
  have h0 : constantCoeff (descentPolynomial w) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,profile]; decide
  simp only [map_mul,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,mul_one,h0] at hc
  rw [coeff_one_mul,coeff_one_pow,hc,profile] at ht
  simp [ehrhartSeries] at ht
  omega

end OMA.Aux463238

end

/- Removing one lattice generator multiplies the series by one minus X. Reflection exchanges the opposite boxes. -/
section
open Set
open scoped BigOperators
namespace OMA.Cone463238

def ray (openFace : Prop) (x : ℝ) : Prop := (0 ≤ x ∧ (openFace → 0 < x))

theorem ray_add_one {o : Prop} {a : ℝ} (h : ray o a) : ray o (a+1) :=
  ⟨by linarith [h.1],fun _ => by linarith [h.1]⟩

theorem ray_reflect (o : Prop) (a : ℝ) :
    (ray o a ∧ ¬ray o (a-1)) ↔ (ray (¬o) (1-a) ∧ ¬ray (¬o) ((1-a)-1)) := by
  unfold ray
  grind

structure Grid (r : ℕ) (A : Type*) [AddCommGroup A] where
  height : A →+ ℤ
  coord : Fin r → A →+ ℝ
  gen : Fin r → A
  height_gen : ∀ i, height (gen i) = 1
  coord_gen : ∀ i j, coord i (gen j) = if i = j then 1 else 0
  height_eq : ∀ x, (height x : ℝ) = ∑ i, coord i x

namespace Grid
variable {r : ℕ} {A : Type*} [AddCommGroup A] (G : Grid r A)

def slice (o : Fin r → Prop) (s : Finset (Fin r)) (k : ℤ) : Set A :=
  {x | G.height x = k ∧ (∀ i, ray (o i) (G.coord i x)) ∧
    ∀ i ∈ s, ¬ray (o i) (G.coord i x-1)}

theorem slice_subset (o : Fin r → Prop) (s : Finset (Fin r)) (k : ℤ) :
    G.slice o s k ⊆ G.slice o ∅ k := fun _ h => ⟨h.1,h.2.1,by simp⟩

theorem slice_empty_neg (o : Fin r → Prop) (s : Finset (Fin r)) {k : ℤ} (hk : k < 0) :
    G.slice o s k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h : (0 : ℝ) ≤ G.height x := by
    rw [G.height_eq]
    exact Finset.sum_nonneg (fun i _ => (hx.2.1 i).1)
  rw [hx.1] at h
  exact (by exact_mod_cast hk : (k:ℝ)<0).not_ge h

theorem peel_set (o : Fin r → Prop) (s : Finset (Fin r)) (j : Fin r) (hj : j ∉ s) (k : ℤ) :
    G.slice o s (k+1) \ G.slice o (insert j s) (k+1) =
    (fun x => x+G.gen j) '' G.slice o s k := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    have hr : ray (o j) (G.coord j x - 1) := by
      by_contra h
      apply hn
      exact ⟨hx.1,hx.2.1,fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ h) (hx.2.2 i)⟩
    refine ⟨x-G.gen j, ⟨by rw [map_sub,hx.1,G.height_gen]; omega,?_,?_⟩, sub_add_cancel ..⟩
    · intro i
      by_cases he : i=j
      · subst i
        simpa [G.coord_gen] using hr
      · simpa [G.coord_gen,he] using hx.2.1 i
    · intro i hi
      have he : i ≠ j := fun e => hj (e ▸ hi)
      simpa [G.coord_gen,he] using hx.2.2 i hi
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨by rw [map_add,G.height_gen,hz.1],?_,?_⟩,?_⟩
    · intro i
      by_cases he : i=j
      · subst i
        simpa [G.coord_gen] using ray_add_one (hz.2.1 j)
      · simpa [G.coord_gen,he] using hz.2.1 i
    · intro i hi
      have he : i ≠ j := fun e => hj (e ▸ hi)
      simpa [G.coord_gen,he] using hz.2.2 i hi
    · intro h
      have hn := h.2.2 j (Finset.mem_insert_self ..)
      exact hn (by simpa [G.coord_gen] using hz.2.1 j)

theorem peel_count (o : Fin r → Prop) (s : Finset (Fin r)) (j : Fin r) (hj : j ∉ s)
    (k : ℤ) (hf : (G.slice o ∅ (k+1)).Finite) :
    (G.slice o (insert j s) (k+1)).ncard + (G.slice o s k).ncard =
    (G.slice o s (k+1)).ncard := by
  have sub : G.slice o (insert j s) (k+1) ⊆ G.slice o s (k+1) :=
    fun _ h => ⟨h.1,h.2.1,fun i hi => h.2.2 i (Finset.mem_insert_of_mem hi)⟩
  have h := Set.ncard_sdiff_add_ncard_of_subset sub (hf.subset (G.slice_subset o s (k+1)))
  rw [G.peel_set o s j hj,Set.ncard_image_of_injective _ (add_left_injective _)] at h
  omega

noncomputable def series (o : Fin r → Prop) (s : Finset (Fin r)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((G.slice o s n).ncard : ℤ)

theorem peel_series (o : Fin r → Prop) (s : Finset (Fin r)) (j : Fin r) (hj : j ∉ s)
    (hf : ∀ k : ℕ, (G.slice o ∅ k).Finite) :
    G.series o s * (1-PowerSeries.X) = G.series o (insert j s) := by
  ext k
  rw [mul_sub,mul_one,map_sub]
  cases k with
  | zero =>
    have h := G.peel_count o s j hj (-1) (by simpa using hf 0)
    simp [G.slice_empty_neg o s (by decide : (-1:ℤ)<0)] at h
    simpa [series,PowerSeries.coeff_zero_eq_constantCoeff_apply] using congrArg Int.ofNat h.symm
  | succ k =>
    rw [← pow_one (PowerSeries.X : PowerSeries ℤ),PowerSeries.coeff_mul_X_pow]
    have h := G.peel_count o s j hj k (by simpa using hf (k+1))
    simp only [series,PowerSeries.coeff_mk,Nat.cast_succ]
    omega

theorem box_series (o : Fin r → Prop) (s : Finset (Fin r))
    (hf : ∀ k : ℕ, (G.slice o ∅ k).Finite) :
    G.series o ∅ * (1-PowerSeries.X)^s.card = G.series o s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj,pow_succ,← mul_assoc,ih,G.peel_series o s j hj hf]

theorem reflect_mem (o : Fin r → Prop) (k : ℤ) (x : A) :
    x ∈ G.slice o Finset.univ k ↔
    (∑ i, G.gen i)-x ∈ G.slice (fun i => ¬o i) Finset.univ ((r:ℤ)-k) := by
  have hg : G.height (∑ i, G.gen i) = r := by simp [map_sum,G.height_gen]
  have hc (j : Fin r) : G.coord j (∑ i, G.gen i) = 1 := by simp [map_sum,G.coord_gen]
  simp only [slice,mem_setOf_eq,map_sub,hg,hc,Finset.mem_univ,forall_const]
  constructor
  · rintro ⟨h,hl,hu⟩
    exact ⟨by omega,fun i => ((ray_reflect _ _).1 ⟨hl i,hu i⟩).1,
      fun i => ((ray_reflect _ _).1 ⟨hl i,hu i⟩).2⟩
  · rintro ⟨h,hl,hu⟩
    exact ⟨by omega,fun i => ((ray_reflect _ _).2 ⟨hl i,hu i⟩).1,
      fun i => ((ray_reflect _ _).2 ⟨hl i,hu i⟩).2⟩

theorem reflect_count (o : Fin r → Prop) (k : ℤ) :
    (G.slice o Finset.univ k).ncard =
    (G.slice (fun i => ¬o i) Finset.univ ((r:ℤ)-k)).ncard := by
  let f (x : A) := (∑ i, G.gen i)-x
  have hf : Function.Injective f := sub_right_injective
  rw [← Set.ncard_image_of_injective (G.slice o Finset.univ k) hf]
  apply congrArg Set.ncard
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (G.reflect_mem o k y).1 hy
  · intro hx
    have eq : f (f x) = x := sub_sub_cancel .. 
    exact ⟨f x,(G.reflect_mem o k (f x)).2 (by change f (f x) ∈ _; rwa [eq]),eq⟩

end Grid
end OMA.Cone463238

end

/- A generic linear objective gives a unique minimizing system of nonnegative barycentric coordinates. -/
section
open Set Filter Topology
open scoped BigOperators Matrix
namespace OMA.Cone463238

variable {ι : Type*} [Fintype ι]

def supportSpace (s : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {u | ∀ i ∉ s, u i = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i hi; simp [ha i hi,hb i hi]
  smul_mem' := by intro c a ha i hi; simp [ha i hi]

theorem generic_in_open {J : Type*} [Finite J] (S : J → Submodule ℝ (ι → ℝ))
    (hs : ∀ j, S j ≠ ⊤) (U : Set (ι → ℝ)) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, ∀ j, u ∉ S j := by
  have hd (j : J) : Dense ((S j : Set (ι → ℝ))ᶜ) := by
    apply interior_eq_empty_iff_dense_compl.mp
    exact Set.not_nonempty_iff_eq_empty.mp fun h => hs j ((S j).eq_top_of_nonempty_interior' h)
  have ho (j : J) : IsOpen ((S j : Set (ι → ℝ))ᶜ) := (S j).closed_of_finiteDimensional.isOpen_compl
  obtain ⟨u,ha,hb⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open hu hne
  exact ⟨u,hb,Set.mem_iInter.mp ha⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (A : (ι → ℝ) →ₗ[ℝ] V)

def IndependentOn (s : Finset ι) : Prop := ∀ z ∈ supportSpace s, A z = 0 → z = 0

def GenericCost (L : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ s, ¬IndependentOn A s →
    ∃ z ∈ supportSpace s, A z = 0 ∧ L z ≠ 0

theorem generic_cost_exists : ∃ L, GenericCost A L := by
  classical
  let J := {s : Finset ι // ¬IndependentOn A s}
  have bad (s : J) : ∃ z ∈ supportSpace s.val, A z = 0 ∧ z ≠ 0 := by
    have h := s.property
    unfold IndependentOn at h
    push Not at h
    exact h
  choose z hz ha hn using bad
  let F (j : J) : (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (z j)
  have proper (j : J) : LinearMap.ker (F j) ≠ ⊤ := by
    intro h
    have hk : z j ∈ LinearMap.ker (F j) := h ▸ Submodule.mem_top
    change z j ⬝ᵥ z j = 0 at hk
    exact hn j (dotProduct_self_eq_zero.mp hk)
  obtain ⟨u,_,hu⟩ := generic_in_open (fun j => LinearMap.ker (F j)) proper Set.univ isOpen_univ
    Set.univ_nonempty
  refine ⟨dotProductBilin ℝ ℝ u,fun s hs => ?_⟩
  let j : J := ⟨s,hs⟩
  refine ⟨z j,hz j,ha j,?_⟩
  change u ⬝ᵥ z j ≠ 0
  rw [dotProduct_comm]
  exact hu j

def fiber (x : V) : Set (ι → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ A u = x}

noncomputable def supp (u : ι → ℝ) : Finset ι := Finset.univ.filter fun i => u i ≠ 0

theorem mem_supp (u : ι → ℝ) (i : ι) : i ∈ supp u ↔ u i ≠ 0 := by simp [supp]

theorem in_support (u : ι → ℝ) : u ∈ supportSpace (supp u) := by
  intro i hi
  simpa [mem_supp] using hi

theorem perturbed_nonneg (u z : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ i, u i = 0 → 0 ≤ z i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ (u+t • z) i := by
  apply eventually_all.mpr
  intro i
  by_cases he : u i = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 ≤ u i + t*z i
    rw [he,zero_add]
    exact mul_nonneg (le_of_lt ht) (hz i he)
  · have hp := lt_of_le_of_ne (hu i) (Ne.symm he)
    have hf : Continuous (fun t : ℝ => u i + t*z i) := by fun_prop
    have h := (isOpen_lt continuous_const hf).mem_nhds (x := (0:ℝ)) (by simpa using hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h] with t ht
    exact le_of_lt ht

def Good (L : (ι → ℝ) →ₗ[ℝ] ℝ) (s : Finset ι) : Prop :=
  ∀ z, A z = 0 → (∀ i ∉ s, 0 ≤ z i) → 0 ≤ L z

theorem good_of_min {L : (ι → ℝ) →ₗ[ℝ] ℝ} {x : V} {u : ι → ℝ}
    (hu : u ∈ fiber A x) (hmin : IsMinOn L (fiber A x) u) : Good A L (supp u) := by
  intro z hz hpos
  have h := perturbed_nonneg u z hu.1 (fun i hi => hpos i (by simp [mem_supp,hi]))
  obtain ⟨t,ht,h₀⟩ := (h.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0)).exists
  have hmem : u+t • z ∈ fiber A x := ⟨ht,by rw [map_add,map_smul,hz,smul_zero,add_zero,hu.2]⟩
  have hm : L u ≤ L (u+t • z) := hmin hmem
  simp only [map_add,map_smul,smul_eq_mul,le_add_iff_nonneg_right] at hm
  exact nonneg_of_mul_nonneg_right hm h₀

theorem min_of_good {L : (ι → ℝ) →ₗ[ℝ] ℝ} {x : V} {u : ι → ℝ} {s : Finset ι}
    (hu : u ∈ fiber A x) (hs : u ∈ supportSpace s) (hg : Good A L s) :
    IsMinOn L (fiber A x) u := by
  intro v hv
  have h := hg (v-u) (by rw [map_sub,hv.2,hu.2,sub_self]) (fun i hi => by
    simpa [hs i hi] using hv.1 i)
  simpa using h

theorem independent_of_good {L : (ι → ℝ) →ₗ[ℝ] ℝ} {s : Finset ι}
    (hL : GenericCost A L) (hg : Good A L s) : IndependentOn A s := by
  by_contra h
  obtain ⟨z,hz,ha,hn⟩ := hL s h
  have hp := hg z ha (fun i hi => (hz i hi).ge)
  have hm := hg (-z) (by simp [ha]) (fun i hi => by simp [hz i hi])
  simp only [map_neg,Left.nonneg_neg_iff] at hm
  exact hn (le_antisymm hm hp)

theorem exists_min {x : V} (hfp : (fiber A x).Nonempty)
    (H : V →ₗ[ℝ] ℝ) (hH : ∀ u, H (A u) = ∑ i, u i) (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ u ∈ fiber A x, IsMinOn L (fiber A x) u := by
  have hclosed : IsClosed (fiber A x) := by
    have eq : fiber A x = (⋂ i : ι, {u : ι → ℝ | 0 ≤ u i}) ∩ {u | A u = x} := by
      ext u
      simp [fiber]
    rw [eq]
    exact (isClosed_iInter fun i : ι => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  have hbox : fiber A x ⊆ Icc 0 (fun _ => H x) := by
    intro u hu
    refine ⟨hu.1,fun i => ?_⟩
    rw [← hu.2,hH]
    exact Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
  exact (isCompact_Icc.of_isClosed_subset hclosed hbox).exists_isMinOn hfp
    L.continuous_of_finiteDimensional.continuousOn

theorem unique_min {L : (ι → ℝ) →ₗ[ℝ] ℝ} (hL : GenericCost A L) {x : V} {u v : ι → ℝ}
    (hu : u ∈ fiber A x) (hv : v ∈ fiber A x)
    (hm : IsMinOn L (fiber A x) u) (hn : IsMinOn L (fiber A x) v) : u = v := by
  let w : ι → ℝ := (2:ℝ)⁻¹ • (u+v)
  have hw : w ∈ fiber A x := by
    refine ⟨fun i => mul_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹) (add_nonneg (hu.1 i) (hv.1 i)),?_⟩
    simp only [w,map_smul,map_add,hu.2,hv.2]
    module
  have eq : L u = L v := le_antisymm (hm hv) (hn hu)
  have heq : L w = L u := by simp [w,← eq]; ring
  have hmw : IsMinOn L (fiber A x) w := fun y hy => by change L w ≤ L y; rw [heq]; exact hm hy
  have hi := independent_of_good A hL (good_of_min A hw hmw)
  have hzero : u-v = 0 := hi _ (by
    intro i hni
    have hz : w i = 0 := by simpa [mem_supp] using hni
    change (2:ℝ)⁻¹ * (u i+v i) = 0 at hz
    change u i-v i=0
    linarith [hu.1 i,hv.1 i]) (by rw [map_sub,hu.2,hv.2,sub_self])
  exact sub_eq_zero.mp hzero

end OMA.Cone463238

end

/- The supporting bases of generic minimizers enumerate full-dimensional simplicial cones. -/
section
open Set Filter Topology
open scoped BigOperators
namespace OMA.Cone463238

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {A : (ι → ℝ) →ₗ[ℝ] V} {L : (ι → ℝ) →ₗ[ℝ] ℝ}

def faceSpan (A : (ι → ℝ) →ₗ[ℝ] V) (s : Finset ι) : Submodule ℝ V := (supportSpace s).map A

def Cell (A : (ι → ℝ) →ₗ[ℝ] V) (L : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  {s : Finset ι // Good A L s ∧ IndependentOn A s ∧ faceSpan A s = ⊤}

instance : Finite (Cell A L) := Subtype.finite

noncomputable def Cell.equiv (b : Cell A L) : supportSpace b.val ≃ₗ[ℝ] V := by
  refine LinearEquiv.ofBijective (A.comp (supportSpace b.val).subtype) ⟨?_,?_⟩
  · intro u v h
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact b.property.2.1 _ ((supportSpace b.val).sub_mem u.property v.property) (by
      change A (u:ι → ℝ) = A (v:ι → ℝ) at h
      rw [map_sub,h,sub_self])
  · intro x
    have h : x ∈ faceSpan A b.val := by rw [b.property.2.2]; exact Submodule.mem_top
    obtain ⟨u,hu,he⟩ := h
    exact ⟨⟨u,hu⟩,he⟩

noncomputable def Cell.sec (b : Cell A L) : V →ₗ[ℝ] (ι → ℝ) :=
  (supportSpace b.val).subtype.comp b.equiv.symm.toLinearMap

theorem Cell.sec_mem (b : Cell A L) (x : V) : b.sec x ∈ supportSpace b.val := (b.equiv.symm x).property

theorem Cell.right_inv (b : Cell A L) (x : V) : A (b.sec x) = x := b.equiv.apply_symm_apply x

theorem Cell.left_inv (b : Cell A L) {u : ι → ℝ} (hu : u ∈ supportSpace b.val) :
    b.sec (A u) = u := congrArg Subtype.val (b.equiv.symm_apply_apply ⟨u,hu⟩)

noncomputable def restrictCoord (s : Finset ι) : supportSpace s ≃ₗ[ℝ] (s → ℝ) := by
  classical
  exact {
    toFun := fun u i => u.val i
    invFun := fun f => ⟨fun i => if h : i∈s then f ⟨i,h⟩ else 0, fun i hi => dif_neg hi⟩
    left_inv := fun u => by ext i; by_cases h : i∈s <;> simp [h,u.property i]
    right_inv := fun f => by ext i; simp [i.property]
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem Cell.card (b : Cell A L) : Fintype.card b.val = Module.finrank ℝ V := by
  rw [← b.equiv.finrank_eq, (restrictCoord b.val).finrank_eq,Module.finrank_pi]

def Regular (A : (ι → ℝ) →ₗ[ℝ] V) (g : V) : Prop := ∀ s, g ∈ faceSpan A s → faceSpan A s = ⊤

theorem regular_direction (hA : Function.Surjective A) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ Regular A (A u) := by
  classical
  let J := {s : Finset ι // faceSpan A s ≠ ⊤}
  let T (j : J) := (faceSpan A j.val).comap A
  have hp (j : J) : T j ≠ ⊤ := by
    intro he
    apply j.property
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨u,rfl⟩ := hA y
    exact (show u∈T j from he ▸ Submodule.mem_top)
  let U := ⋂ i : ι, {u : ι → ℝ | 0 < u i}
  have hopen : IsOpen U := isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have hone : (fun _ : ι => (1:ℝ)) ∈ U := Set.mem_iInter.mpr fun _ => (show (0:ℝ)<1 from zero_lt_one)
  obtain ⟨u,hu,hreg⟩ := generic_in_open T hp U hopen ⟨_,hone⟩
  refine ⟨u,Set.mem_iInter.mp hu,fun s hs => ?_⟩
  by_contra hn
  exact hreg ⟨s,hn⟩ hs

theorem regular_neg {g : V} (hg : Regular A g) : Regular A (-g) := by
  intro s hs
  exact hg s (by simpa using (faceSpan A s).neg_mem hs)

theorem Cell.coord_ne (b : Cell A L) {g : V} (hg : Regular A g) {i : ι} (hi : i∈b.val) :
    b.sec g i ≠ 0 := by
  classical
  intro hz
  have hm : b.sec g ∈ supportSpace (b.val.erase i) := by
    intro j hj
    by_cases he : j=i
    · simpa [he] using hz
    · exact b.sec_mem g j (fun h => hj (Finset.mem_erase.mpr ⟨he,h⟩))
  have hf := hg (b.val.erase i) ⟨b.sec g,hm,b.right_inv g⟩
  let e : ι → ℝ := Pi.single i 1
  have he : e ∈ supportSpace b.val := by
    intro j hj
    have hji : j≠i := fun h => hj (h ▸ hi)
    simp [e,Pi.single_eq_of_ne hji]
  have hm' : A e ∈ faceSpan A (b.val.erase i) := by rw [hf]; exact Submodule.mem_top
  obtain ⟨v,hv,eq⟩ := hm'
  have hv' : v∈supportSpace b.val := fun j hj => hv j (fun h => hj (Finset.mem_of_mem_erase h))
  have hve : v = e := (b.left_inv hv').symm.trans ((congrArg b.sec eq).trans (b.left_inv he))
  have h0 := hv i (by simp)
  simpa [hve,e] using h0

def Cell.Strict (b : Cell A L) (x : V) : Prop := ∀ i ∈ b.val, 0 < b.sec x i

theorem Cell.minimal {b : Cell A L} {x : V} (hx : b.Strict x) :
    b.sec x ∈ fiber A x ∧ IsMinOn L (fiber A x) (b.sec x) := by
  have hf : b.sec x ∈ fiber A x := ⟨fun i => by
    by_cases h : i∈b.val
    · exact (hx i h).le
    · exact (b.sec_mem x i h).ge, b.right_inv x⟩
  exact ⟨hf,min_of_good A hf (b.sec_mem x) b.property.1⟩

theorem Cell.eq_of_strict {b e : Cell A L} {x : V} (hL : GenericCost A L)
    (hb : b.Strict x) (he : e.Strict x) : b=e := by
  obtain ⟨fb,mb⟩ := Cell.minimal hb
  obtain ⟨fe,me⟩ := Cell.minimal he
  have same := unique_min A hL fb fe mb me
  apply Subtype.ext
  ext i
  constructor
  · intro hi
    by_contra hn
    have h := hb i hi
    rw [same,e.sec_mem x i hn] at h
    exact (lt_irrefl _ h)
  · intro hi
    by_contra hn
    have h := he i hi
    rw [← same,b.sec_mem x i hn] at h
    exact (lt_irrefl _ h)

theorem exists_strict (hL : GenericCost A L)
    (H : V →ₗ[ℝ] ℝ) (hH : ∀ u, H (A u) = ∑ i, u i)
    {x : V} (hr : Regular A x) (hx : (fiber A x).Nonempty) :
    ∃ b : Cell A L, b.Strict x := by
  obtain ⟨u,hu,hm⟩ := exists_min A hx H hH L
  have hg := good_of_min A hu hm
  have hf := hr (supp u) ⟨u,in_support u,hu.2⟩
  let b : Cell A L := ⟨supp u,hg,independent_of_good A hL hg,hf⟩
  have he := b.left_inv (in_support u)
  rw [hu.2] at he
  refine ⟨b,fun i hi => ?_⟩
  rw [he]
  exact lt_of_le_of_ne (hu.1 i) (Ne.symm ((mem_supp u i).mp hi))

end OMA.Cone463238

end

/- Opposite infinitesimal shifts assign shared faces to complementary half-open simplicial cones. -/
section
open Set Filter Topology
open scoped BigOperators
namespace OMA.Cone463238
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {A : (ι → ℝ) →ₗ[ℝ] V} {L : (ι → ℝ) →ₗ[ℝ] ℝ}

theorem regular_eventually {g : V} (hg : Regular A g) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Regular A (x+t • g) := by
  apply eventually_all.mpr
  intro s
  by_cases h : faceSpan A s = ⊤
  · exact Eventually.of_forall (fun _ _ => h)
  by_cases hx : x ∈ faceSpan A s
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hxt
    have ht' : t • g ∈ faceSpan A s := (faceSpan A s).add_mem_iff_right hx |>.mp hxt
    exact hg _ (((faceSpan A s).smul_mem_iff ht.ne').mp ht')
  · have hf : Continuous (fun t : ℝ => x+t • g) := by fun_prop
    have ho := (faceSpan A s).closed_of_finiteDimensional.isOpen_compl.preimage hf
    have hn : (0:ℝ) ∈ (fun t : ℝ => x+t • g) ⁻¹' (faceSpan A s : Set V)ᶜ := by simpa using hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hn)] with t ht hbad
    exact (ht hbad).elim

theorem sign_eventually (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (0<a+t*b ↔ ray (b<0) a) := by
  have hf : Continuous fun t : ℝ => a+t*b := by fun_prop
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hn := (isOpen_lt hf continuous_const).mem_nhds (x := (0:ℝ)) (by simpa using ha)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with t ht
    change a+t*b<0 at ht
    simp [ray,ha.not_ge,ht.not_gt]
  · subst a
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    simp [ray,ht,hb,ht.ne',Ne.symm hb,lt_iff_le_and_ne]
  · have hn := (isOpen_lt continuous_const hf).mem_nhds (x := (0:ℝ)) (by simpa using ha)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with t ht
    exact iff_of_true ht ⟨ha.le,fun _ => ha⟩

def Cell.Half (b : Cell A L) (g x : V) := ∀ i ∈ b.val, ray (b.sec g i < 0) (b.sec x i)

theorem direction_eventually {g : V} (hg : Regular A g) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b : Cell A L, b.Strict (x+t • g) ↔ b.Half g x := by
  apply eventually_all.mpr
  intro b
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : b.val,
      (0 < b.sec x i + t*b.sec g i ↔ ray (b.sec g i < 0) (b.sec x i)) :=
    eventually_all.mpr (fun i => sign_eventually _ _ (b.coord_ne hg i.property))
  filter_upwards [hev] with t ht
  simp only [Cell.Strict,Cell.Half,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨fun h i hi => (ht ⟨i,hi⟩).1 (h i hi),fun h i hi => (ht ⟨i,hi⟩).2 (h i hi)⟩

def Reached (A : (ι → ℝ) →ₗ[ℝ] V) (g x : V) : Prop := ∀ᶠ t : ℝ in 𝓝[>] 0, (fiber A (x+t • g)).Nonempty

theorem half_partition {g : V} (hg : Regular A g) (hL : GenericCost A L)
    (H : V →ₗ[ℝ] ℝ) (hH : ∀ u, H (A u) = ∑ i, u i) (x : V) :
    Reached A g x ↔ ∃! b : Cell A L, b.Half g x := by
  have ev := direction_eventually (L := L) hg x
  constructor
  · intro hx
    obtain ⟨t,⟨ht,hr⟩,hdir⟩ := ((hx.and (regular_eventually hg x)).and ev).exists
    obtain ⟨b,hb⟩ := exists_strict hL H hH hr ht
    exact ⟨b,(hdir b).mp hb,fun b' hb' => Cell.eq_of_strict hL ((hdir b').mpr hb') hb⟩
  · rintro ⟨b,hb,_⟩
    filter_upwards [ev] with t ht
    exact ⟨_,(Cell.minimal ((ht b).mpr hb)).1⟩

theorem half_disjoint {g : V} (hg : Regular A g) (hL : GenericCost A L)
    {b e : Cell A L} {x : V} (hb : b.Half g x) (he : e.Half g x) : b=e := by
  obtain ⟨t,ht⟩ := (direction_eventually (L := L) hg x).exists
  exact Cell.eq_of_strict hL ((ht _).mpr hb) ((ht _).mpr he)

theorem reached_closed {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hg : Regular A (A p))
    (hL : GenericCost A L) (H : V →ₗ[ℝ] ℝ) (hH : ∀ u, H (A u) = ∑ i, u i) (x : V) :
    Reached A (A p) x ↔ (fiber A x).Nonempty := by
  constructor
  · intro hx
    obtain ⟨b,hb,_⟩ := (half_partition hg hL H hH x).1 hx
    refine ⟨b.sec x,⟨fun i => ?_,b.right_inv x⟩⟩
    by_cases hi : i ∈ b.val
    · exact (hb i hi).1
    · exact (b.sec_mem x i hi).ge
  · rintro ⟨u,hu⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    refine ⟨u+t • p,⟨fun i => add_nonneg (hu.1 i) (mul_nonneg ht.le (hp i)),?_⟩⟩
    rw [map_add,map_smul,hu.2]

theorem reached_add {g x y : V} (hx : Reached A g x) (hy : (fiber A y).Nonempty) :
    Reached A g (y+x) := by
  obtain ⟨v,hv⟩ := hy
  filter_upwards [hx] with t ht
  obtain ⟨u,hu⟩ := ht
  refine ⟨v+u,⟨fun i => add_nonneg (hv.1 i) (hu.1 i),?_⟩⟩
  rw [map_add,hv.2,hu.2,add_assoc]

end OMA.Cone463238

end

/- Lift each lattice vertex to height one, translating one vertex to the origin in the horizontal coordinates. -/
section
open Set
open scoped BigOperators Pointwise
namespace OMA.Cone463238
open OMA.S_mo_463238
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

def sumWeight : (ι → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ fun _ => (1:ℝ)

theorem sumWeight_apply (u : ι → ℝ) : sumWeight u = ∑ i, u i := by
  simp [sumWeight,Fintype.linearCombination_apply]

def realAdd (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun := realPoint
  map_zero' := by ext i; simp [realPoint]
  map_add' _ _ := by ext i; simp [realPoint]

variable (v : ι → Fin d → ℤ) (a : ι)

def off (i : ι) := realAdd d (v i - v a)

noncomputable def offsetMap := Fintype.linearCombination ℝ (off v a)

noncomputable abbrev Flat := LinearMap.range (offsetMap v a)
abbrev Space := ℝ × Flat v a

noncomputable def weights : (ι → ℝ) →ₗ[ℝ] Space v a :=
  sumWeight.prod (offsetMap v a).rangeRestrict

theorem weights_fst (u : ι → ℝ) : (weights v a u).1 = ∑ i, u i := sumWeight_apply u

theorem offset_single (i : ι) : offsetMap v a (Pi.single i 1) = off v a i := by
  simp [offsetMap,Fintype.linearCombination_apply_single]

theorem weights_surj : Function.Surjective (weights v a) := by
  rintro ⟨t,z⟩
  obtain ⟨u,hu⟩ := z.property
  let q := t - ∑ i, u i
  refine ⟨u+q • Pi.single a 1,Prod.ext ?_ (Subtype.ext ?_)⟩
  · change sumWeight (u+q • Pi.single a 1) = t
    rw [map_add,map_smul,sumWeight_apply,sumWeight_apply]
    simp [q]
  · change offsetMap v a (u+q • Pi.single a 1) = z.val
    rw [map_add,map_smul,offset_single]
    simp [off,hu]

theorem flat_dimension : Module.finrank ℝ (Flat v a) =
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (range (fun i => realPoint (v i))))).direction := by
  rw [affineSpan_convexHull,direction_affineSpan,vectorSpan_range_eq_span_range_vsub_right ℝ _ a]
  unfold Flat offsetMap
  rw [Fintype.range_linearCombination]
  have h : off v a = fun i => realPoint (v i) -ᵥ realPoint (v a) :=
    funext (fun i => (realAdd d).map_sub _ _)
  rw [h]

noncomputable def latitude : AddSubgroup (Fin d → ℤ) := (Flat v a).toAddSubgroup.comap (realAdd d)
abbrev Lattice := ℤ × latitude v a

def liftPoint : Lattice v a →+ Space v a where
  toFun := fun z => (z.1,⟨realAdd d z.2.val,z.2.property⟩)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

noncomputable def level : Lattice v a →+ ℤ := AddMonoidHom.fst _ _

def vertex (i : ι) : Lattice v a := (1,⟨v i-v a,⟨_,offset_single v a i⟩⟩)

theorem lift_vertex (i : ι) : liftPoint v a (vertex v a i) = weights v a (Pi.single i 1) := by
  apply Prod.ext
  · simp [liftPoint,vertex,weights_fst]
  · exact Subtype.ext (offset_single v a i).symm

theorem convex_weights (y : Fin d → ℝ) :
    y ∈ convexHull ℝ (range (fun i => realPoint (v i))) ↔
      ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ (∑ i, u i • realPoint (v i))=y := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hw,hs,hy⟩
    refine ⟨fun i => if i∈s then w i else 0,fun i => by dsimp only; split_ifs with h; exacts [hw i h,le_rfl],?_,?_⟩
    · simpa using hs
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hy
      simpa [ite_smul] using hy
  · rintro ⟨u,hu,hs,he⟩
    exact mem_convexHull_of_exists_fintype _ _ hu hs (fun i => mem_range_self i) he

theorem offset_sum (u : ι → ℝ) : offsetMap v a u =
    (∑ i, u i • realPoint (v i)) - (∑ i, u i) • realPoint (v a) := by
  simp [offsetMap,Fintype.linearCombination_apply,off,map_sub,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul,realAdd]

end OMA.Cone463238

end

/- Recover the integer points in each original dilation from the homogeneous cone. -/
section
open Set
open scoped BigOperators Pointwise
namespace OMA.Cone463238
open OMA.S_mo_463238
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (v : ι → Fin d → ℤ) (a : ι)

def spatial (z : Lattice v a) : Fin d → ℤ := z.2.val + z.1 • v a

theorem spatial_real (z : Lattice v a) : realPoint (spatial v a z) =
    realPoint z.2.val + (z.1 : ℝ) • realPoint (v a) := by
  ext i
  simp [spatial,realPoint,zsmul_eq_mul]

theorem weights_eq_lift (u : ι → ℝ) (z : Lattice v a) :
    weights v a u = liftPoint v a z ↔
      (∑ i, u i) = (z.1:ℝ) ∧ (∑ i, u i • realPoint (v i)) = realPoint (spatial v a z) := by
  rw [spatial_real]
  constructor
  · intro he
    have h0 := congrArg Prod.fst he
    change (weights v a u).1 = (z.1:ℝ) at h0
    rw [weights_fst] at h0
    have h1 := congrArg (fun w : Space v a => w.2.val) he
    change offsetMap v a u = realAdd d z.2.val at h1
    rw [offset_sum,h0] at h1
    exact ⟨h0,sub_eq_iff_eq_add.mp h1⟩
  · rintro ⟨hh,hs⟩
    apply Prod.ext
    · exact (weights_fst v a u).trans hh
    · apply Subtype.ext
      change offsetMap v a u = realPoint z.2.val
      rw [offset_sum,hh,hs,add_sub_cancel_right]

theorem dilate_weights (a : ι) (n : ℕ) (y : Fin d → ℝ) :
    y ∈ (n:ℝ) • convexHull ℝ (range fun i => realPoint (v i)) ↔
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = (n:ℝ) ∧ ∑ i, u i • realPoint (v i) = y := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,hb,hs,he⟩ := (convex_weights v p).1 hp
    refine ⟨fun i => (n:ℝ)*b i,fun i => mul_nonneg (Nat.cast_nonneg n) (hb i),?_,?_⟩
    · rw [← Finset.mul_sum,hs,mul_one]
    · simp only [mul_smul,← Finset.smul_sum,he]
  · rintro ⟨u,hu,hs,he⟩
    by_cases h : n=0
    · subst n
      have hz (i : ι) : u i = 0 := le_antisymm ((Finset.single_le_sum (fun j _ => hu j)
        (Finset.mem_univ i)).trans (by simpa using hs.le)) (hu i)
      have hy : y=0 := by simpa [hz] using he.symm
      exact ⟨realPoint (v a),subset_convexHull ℝ _ (mem_range_self a),by simp [hy]⟩
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h
    let b := fun i => (n:ℝ)⁻¹ * u i
    refine ⟨(n:ℝ)⁻¹ • y,(convex_weights v _).2 ⟨b,fun i => mul_nonneg (by positivity) (hu i),?_,?_⟩,?_⟩
    · simp only [b,← Finset.mul_sum,hs,inv_mul_cancel₀ hn]
    · simp only [b,mul_smul,← Finset.smul_sum,he]
    · change (n:ℝ) • ((n:ℝ)⁻¹ • y) = y
      simp [smul_smul,hn]

def closedLayer (k : ℕ) : Set (Lattice v a) :=
  {z | level v a z = (k:ℤ) ∧ (fiber (weights v a) (liftPoint v a z)).Nonempty}

theorem spatial_inj (k : ℕ) : InjOn (spatial v a) {z | level v a z = (k:ℤ)} := by
  rintro ⟨j,x⟩ hj ⟨l,y⟩ hl h
  change j=(k:ℤ) at hj
  change l=(k:ℤ) at hl
  subst j; subst l
  exact Prod.ext rfl (Subtype.ext (add_right_cancel h))

theorem spatial_image (k : ℕ) : spatial v a '' closedLayer v a k =
    {z : Fin d → ℤ | realPoint z ∈ (k:ℝ) • convexHull ℝ (range fun i => realPoint (v i))} := by
  ext y
  constructor
  · rintro ⟨z,⟨hh,u,hu⟩,rfl⟩
    change z.1 = (k:ℤ) at hh
    obtain ⟨hs,he⟩ := (weights_eq_lift v a u z).1 hu.2
    exact (dilate_weights v a k _).2 ⟨u,hu.1,by simpa [hh] using hs,he⟩
  · intro hy
    obtain ⟨u,hu,hs,he⟩ := (dilate_weights v a k _).1 hy
    let w : Fin d → ℤ := y - (k:ℤ) • v a
    have hw : w ∈ latitude v a := by
      refine ⟨u,?_⟩
      rw [offset_sum,hs,he]
      ext i
      simp [w,realPoint,realAdd,zsmul_eq_mul]
    let z : Lattice v a := ((k:ℤ),⟨w,hw⟩)
    have eq : spatial v a z = y := sub_add_cancel .. 
    refine ⟨z,⟨rfl,u,hu,(weights_eq_lift v a u z).2 ⟨?_,by rw [eq,he]⟩⟩,eq⟩
    simpa [z] using hs

theorem finite_closedLayer (k : ℕ) : (closedLayer v a k).Finite := by
  have emb : Topology.IsClosedEmbedding (@realPoint d) :=
    Topology.IsClosedEmbedding.piMap (fun _ : Fin d => Real.isClosedEmbedding_intCast)
  have hp := ((Set.finite_range (fun i => realPoint (v i))).isCompact_convexHull ℝ).image
    (continuous_const_smul (k:ℝ))
  have hi : (spatial v a '' closedLayer v a k).Finite := by
    rw [spatial_image]
    exact (emb.isProperMap.isCompact_preimage hp).finite_of_discrete
  exact hi.of_finite_image ((spatial_inj v a k).mono (fun _ h => h.1))

theorem closed_count (k : ℕ) : (closedLayer v a k).ncard =
    {z : Fin d → ℤ | realPoint z ∈ (k:ℝ) • convexHull ℝ (range fun i => realPoint (v i))}.ncard := by
  rw [← spatial_image]
  exact (Set.ncard_image_of_injOn ((spatial_inj v a k).mono (fun _ h => h.1))).symm

end OMA.Cone463238

end

/- Strictly positive barycentric weights describe the interior relative to the affine span. -/
section
open Set Filter Topology
open scoped BigOperators Pointwise
namespace OMA.Cone463238
open OMA.S_mo_463238

theorem extend_inside {d : ℕ} {P : Set (Fin d → ℝ)} {p b : Fin d → ℝ}
    (hp : p ∈ intrinsicInterior ℝ P) (hb : b ∈ P) :
    ∃ t : ℝ, 0 < t ∧ AffineMap.lineMap b p (1+t) ∈ P := by
  obtain ⟨p,hp,rfl⟩ := hp
  let f (t : ℝ) : affineSpan ℝ P := ⟨AffineMap.lineMap b (p:Fin d → ℝ) (1+t),
    AffineMap.lineMap_mem _ (subset_affineSpan ℝ P hb) p.property⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have h0 : f 0 = p := by apply Subtype.ext; simp [f]
  have ho : IsOpen (f ⁻¹' interior ((↑) ⁻¹' P : Set (affineSpan ℝ P))) := isOpen_interior.preimage hc
  have he : (0:ℝ) ∈ f ⁻¹' interior ((↑) ⁻¹' P : Set (affineSpan ℝ P)) := by
    change f 0 ∈ interior ((↑) ⁻¹' P : Set (affineSpan ℝ P))
    rwa [h0]
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ interior ((↑) ⁻¹' P : Set (affineSpan ℝ P)) :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds he)
  obtain ⟨t,hm,ht⟩ := (hnear.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Ioi 0)).exists
  have hmem : f t ∈ (Subtype.val : affineSpan ℝ P → (Fin d → ℝ)) ⁻¹' P := interior_subset hm
  exact ⟨t,ht,hmem⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (v : ι → Fin d → ℤ)

noncomputable def baryMap := Fintype.linearCombination ℝ (fun i => realPoint (v i))

theorem closed_bary (x : Fin d → ℝ) :
    x ∈ convexHull ℝ (range fun i => realPoint (v i)) ↔
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ sumWeight u = 1 ∧ baryMap v u = x := by
  simpa [sumWeight_apply,baryMap,Fintype.linearCombination_apply] using convex_weights v x

theorem strict_bary (a : ι) (x : Fin d → ℝ) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (range fun i => realPoint (v i))) ↔
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ sumWeight u = 1 ∧ baryMap v u = x := by
  let P := convexHull ℝ (range fun i => realPoint (v i))
  have hc : Convex ℝ P := convex_convexHull ℝ _
  constructor
  · intro hx
    haveI : Nonempty ι := ⟨a⟩
    have hn : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
    let w : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
    have hw (i : ι) : 0<w i := inv_pos.mpr hn
    have hws : sumWeight w=1 := by simp [sumWeight_apply,w,hn.ne']
    have hbase : baryMap v w ∈ P := (closed_bary v _).2 ⟨w,fun i => (hw i).le,hws,rfl⟩
    obtain ⟨t,ht,hq⟩ := extend_inside hx hbase
    obtain ⟨u,hu,hs,he⟩ := (closed_bary v _).1 hq
    have hp : 0 < 1+t := by linarith
    refine ⟨(1+t)⁻¹ • (u+t • w),fun i => mul_pos (inv_pos.mpr hp)
      (add_pos_of_nonneg_of_pos (hu i) (mul_pos ht (hw i))),?_,?_⟩
    · rw [map_smul,map_add,map_smul,hs,hws]
      simp [smul_eq_mul,hp.ne']
    · rw [map_smul,map_add,map_smul,he,AffineMap.lineMap_apply_module]
      have h' : (1-(1+t)) • baryMap v w + (1+t) • x + t • baryMap v w = (1+t) • x := by module
      rw [h',smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  · rintro ⟨u,hu,hs,rfl⟩
    have hn : P.Nonempty := ⟨_,subset_convexHull ℝ _ (mem_range_self a)⟩
    obtain ⟨p,hp⟩ := Set.Nonempty.intrinsicInterior hc hn
    obtain ⟨w,hw,hsw,hew⟩ := (closed_bary v p).1 (intrinsicInterior_subset hp)
    have hv := perturbed_nonneg u (-w) (fun i => (hu i).le)
      (fun i h => ((hu i).ne' h).elim)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨t,⟨ht',ht⟩,hv'⟩ := ((hsmall.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).and hv).exists
    have hpos : 0 < 1-t := sub_pos.mpr ht'
    let q : ι → ℝ := (1-t)⁻¹ • (u+t • (-w))
    have hq : baryMap v q ∈ P := (closed_bary v _).2 ⟨q,fun i => mul_nonneg (inv_pos.mpr hpos).le (hv' i),by
      dsimp [q]
      rw [map_smul,map_add,map_smul,map_neg,hs,hsw]
      simp [smul_eq_mul,sub_eq_add_neg,hpos.ne',show 1 + -t ≠ 0 by linarith],rfl⟩
    have hm := OMA.Aux463238.mix_inside hc hp hq ht ht'.le
    have he : AffineMap.lineMap (baryMap v q) p t = baryMap v u := by
      rw [AffineMap.lineMap_apply_module]
      dsimp only [q]
      rw [map_smul,map_add,map_smul,map_neg,hew,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul,smul_neg]
      abel
    rwa [he] at hm

end OMA.Cone463238

end

/- Extract the two interior coefficients from the reversed numerator. -/
section
open scoped Pointwise
namespace OMA.Aux463238
open OMA.S_mo_463238 PowerSeries

noncomputable def innerSeries {d : ℕ} (P : Set (Fin d → ℝ)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n=0 then 0 else
    ({u : Fin d → ℤ | realPoint u ∈ intrinsicInterior ℝ ((n:ℝ) • P)}.ncard : ℤ)

noncomputable def coeffZ (f : PowerSeries ℤ) (j : ℤ) : ℤ :=
  if 0 ≤ j then PowerSeries.coeff j.toNat f else 0

theorem coeffZ_nat (f : PowerSeries ℤ) (n : ℕ) : coeffZ f n = coeff n f := by simp [coeffZ]

theorem coeffZ_nonpos {f : PowerSeries ℤ} (h : constantCoeff f = 0) {j : ℤ} (hj : j ≤ 0) :
    coeffZ f j = 0 := by
  by_cases he : j=0
  · subst j
    simpa [coeffZ,coeff_zero_eq_constantCoeff] using h
  · simp [coeffZ,show ¬ 0 ≤ j by omega]

theorem low_counts {F J : PowerSeries ℤ} {c D : ℕ}
    (he : J = F*(1-X)^(D+1)) (hz : ∀ n < c, coeff n J = 0)
    (hc : coeff c J = 1) (hs : coeff (c+1) J = 9) :
    coeff c F = 1 ∧ coeff (c+1) F = (D:ℤ)+10 := by
  obtain ⟨K,hK⟩ := PowerSeries.X_pow_dvd_iff.mpr hz
  have k0 : constantCoeff K = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have h := coeff_X_pow_mul K c 0
    rw [Nat.zero_add,← hK,hc] at h
    exact h.symm
  have k1 : coeff 1 K = 9 := by
    simpa using (show coeff (1+c) ((X:PowerSeries ℤ)^c*K) = 9 by simpa [← hK,Nat.add_comm] using hs)
  let B := (PowerSeries.invOneSubPow ℤ (D+1)).val
  have hb : (1-(X:PowerSeries ℤ))^(D+1)*B = 1 := (PowerSeries.invOneSubPow ℤ (D+1)).inv_val
  have hf : F = X^c*(K*B) := by
    calc
      F = F*((1-X)^(D+1)*B) := by rw [hb,mul_one]
      _ = J*B := by rw [he,mul_assoc]
      _ = _ := by rw [hK,mul_assoc]
  have b0 : constantCoeff B = 1 := by simp [B,invOneSubPow_val_succ_eq_mk_add_choose]
  have b1 : coeff 1 B = (D:ℤ)+1 := by
    simp [B,invOneSubPow_val_succ_eq_mk_add_choose,Nat.choose_succ_self]
  constructor
  · have h := coeff_X_pow_mul (K*B) c 0
    rw [Nat.zero_add,← hf,coeff_zero_eq_constantCoeff_apply,map_mul,k0,b0,one_mul] at h
    exact h
  · rw [hf,Nat.add_comm c 1,coeff_X_pow_mul,coeff_one_mul,k1,k0,b0,b1]
    ring

theorem facts_of_reversal {d D : ℕ} (P : Set (Fin d → ℝ))
    (hp : ∀ i : ℕ, coeff i (ehrhartSeries P*(1-X)^(D+1)) =
      if i=0 then 1 else if i=1 then 13 else if i=2 then 9 else if i=3 then 1 else 0)
    (rev : ∀ j : ℤ, coeffZ (ehrhartSeries P*(1-X)^(D+1)) j =
      coeffZ (innerSeries P*(1-X)^(D+1)) ((D:ℤ)+1-j)) :
    3 ≤ D ∧
    (∃ z : Fin d → ℤ, realPoint z ∈ intrinsicInterior ℝ (((D-2 : ℕ) : ℝ) • P)) ∧
    {z : Fin d → ℤ | realPoint z ∈ intrinsicInterior ℝ (((D-1 : ℕ) : ℝ) • P)}.ncard = D+10 := by
  let J := innerSeries P*(1-X)^(D+1)
  have h0 : constantCoeff J = 0 := by simp [J,innerSeries]
  have hr (n : ℕ) : (if n=0 then (1:ℤ) else if n=1 then 13 else if n=2 then 9 else if n=3 then 1 else 0) =
      coeffZ J ((D:ℤ)+1-n) := by rw [← hp,← coeffZ_nat,rev]
  have hd : 3 ≤ D := by
    by_contra hn
    have h := hr 3
    rw [coeffZ_nonpos h0 (by omega)] at h
    norm_num at h
  let c := D-2
  have hc : c+2=D := by dsimp [c]; omega
  have hit (n : ℕ) (hn : n ≤ D+1) :
      coeff (D+1-n) J = (if n=0 then 1 else if n=1 then 13 else if n=2 then 9 else if n=3 then 1 else 0) := by
    have hh := hr n
    rw [show (D:ℤ)+1-n=((D+1-n:ℕ):ℤ) by omega, coeffZ_nat] at hh
    exact hh.symm
  have low (m : ℕ) (hm : m < c) : coeff m J = 0 := by
    have hh := hit (D+1-m) (by omega)
    rw [show D+1-(D+1-m)=m by omega] at hh
    split_ifs at hh <;> omega
  have atc : coeff c J=1 := by simpa [show D+1-3=c by omega] using hit 3 (by omega)
  have atnext : coeff (c+1) J=9 := by simpa [show D+1-2=c+1 by omega] using hit 2 (by omega)
  obtain ⟨a,b⟩ := low_counts (F := innerSeries P) (D := D) (c := c) rfl low atc atnext
  have hpos : c ≠ 0 := by omega
  simp only [innerSeries,coeff_mk,if_neg hpos,if_neg (Nat.succ_ne_zero c)] at a b
  refine ⟨hd,Set.nonempty_of_ncard_ne_zero (by exact_mod_cast (show _ ≠ (0:ℤ) from a.trans_ne (by decide))),?_⟩
  rw [show D-1=c+1 by omega]
  exact_mod_cast b

end OMA.Aux463238

end

/- Sum the reflected boxes over the disjoint cells of the homogeneous cone. -/
section
open Set
open scoped BigOperators
namespace OMA.Cone463238
open OMA.Aux463238 (coeffZ coeffZ_nat)

variable {ι V Λ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup Λ]
variable {A : (ι → ℝ) →ₗ[ℝ] V} {L : (ι → ℝ) →ₗ[ℝ] ℝ}

structure FanData (A : (ι → ℝ) →ₗ[ℝ] V) (Λ : Type*) [AddCommGroup Λ] where
  H : V →ₗ[ℝ] ℝ
  H_sum : ∀ u, H (A u) = ∑ i, u i
  up : Λ →+ V
  height : Λ →+ ℤ
  H_up : ∀ z, H (up z) = (height z : ℝ)
  vertex : ι → Λ
  vertex_up : ∀ i, up (vertex i) = A (Pi.single i 1)
  vertex_height : ∀ i, height (vertex i) = 1
  finite_level : ∀ k : ℕ, {z : Λ | height z = k ∧ (fiber A (up z)).Nonempty}.Finite

namespace FanData
variable (F : FanData A Λ)

noncomputable def index (b : Cell A L) : Fin (Module.finrank ℝ V) ≃ b.val :=
  (Fintype.equivFinOfCardEq b.card).symm

theorem sum_on_basis (b : Cell A L) (x : V) :
    (∑ i, b.sec x i) = ∑ j : Fin (Module.finrank ℝ V), b.sec x (index b j) := by
  classical
  calc
    _ = ∑ i ∈ b.val, b.sec x i := (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => b.sec_mem x i hi)).symm
    _ = ∑ i : b.val, b.sec x i := (Finset.sum_attach b.val _).symm
    _ = _ := ((index b).sum_comp fun i : b.val => b.sec x i).symm

noncomputable def grid (b : Cell A L) : Grid (Module.finrank ℝ V) Λ where
  height := F.height
  gen j := F.vertex (index b j)
  coord j := ((LinearMap.proj (index b j).val : (ι → ℝ) →ₗ[ℝ] ℝ).comp b.sec).toAddMonoidHom.comp F.up
  height_gen j := F.vertex_height _
  coord_gen i j := by
    change b.sec (F.up (F.vertex (index b j))) (index b i) = _
    rw [F.vertex_up,b.left_inv (u := Pi.single (index b j).val 1) (by
      intro k hk
      have hne : k ≠ (index b j).val := fun e => hk (e ▸ (index b j).property)
      exact Pi.single_eq_of_ne hne _)]
    by_cases h : i=j
    · subst j
      simp
    · have hn : (index b i).val ≠ (index b j).val := fun e => h ((index b).injective (Subtype.ext e))
      simp [h,Pi.single_eq_of_ne hn]
  height_eq z := by
    change (F.height z : ℝ) = ∑ j, b.sec (F.up z) (index b j)
    rw [← sum_on_basis,← F.H_sum,b.right_inv,F.H_up]

def flag (b : Cell A L) (g : V) (j : Fin (Module.finrank ℝ V)) : Prop := b.sec g (index b j) < 0

theorem cell_slice (b : Cell A L) (g : V) (z : Λ) (k : ℤ) :
    z ∈ (F.grid b).slice (flag b g) ∅ k ↔ F.height z = k ∧ b.Half g (F.up z) := by
  constructor
  · rintro ⟨h,hl,_⟩
    refine ⟨h,fun i hi => ?_⟩
    obtain ⟨j,hj⟩ := (index b).surjective ⟨i,hi⟩
    have he := congrArg Subtype.val hj
    have hd := hl j
    change ray (b.sec g (index b j)<0) (b.sec (F.up z) (index b j)) at hd
    rwa [he] at hd
  · rintro ⟨h,hh⟩
    exact ⟨h,fun j => hh _ (index b j).property, by simp⟩

theorem finite_cell (b : Cell A L) (g : V) (k : ℕ) :
    ((F.grid b).slice (flag b g) ∅ k).Finite := by
  apply (F.finite_level k).subset
  intro z hz
  obtain ⟨he,hh⟩ := (F.cell_slice b g z _).1 hz
  refine ⟨he, b.sec (F.up z), ⟨fun i => ?_, b.right_inv _⟩⟩
  by_cases hi : i ∈ b.val
  · exact (hh i hi).1
  · exact (b.sec_mem _ i hi).ge

def layer (g : V) (k : ℤ) : Set Λ := {z | F.height z = k ∧ Reached A g (F.up z)}

noncomputable def series (g : V) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((F.layer g n).ncard : ℤ)

theorem split_series (hL : GenericCost A L) {g : V} (hg : Regular A g)
    [Fintype (Cell A L)] :
    F.series g = ∑ b : Cell A L, (F.grid b).series (flag b g) ∅ := by
  classical
  ext k
  simp only [series,Grid.series,PowerSeries.coeff_mk,map_sum]
  have e : F.layer g k = ⋃ b : Cell A L, (F.grid b).slice (flag b g) ∅ k := by
    ext z
    simp only [Set.mem_iUnion,F.cell_slice]
    constructor
    · rintro ⟨hk,hx⟩
      obtain ⟨b,hb,_⟩ := (half_partition hg hL F.H F.H_sum _).1 hx
      exact ⟨b,hk,hb⟩
    · rintro ⟨b,hk,hb⟩
      exact ⟨hk,(half_partition hg hL F.H F.H_sum _).2
        ⟨b,hb,fun j hj => half_disjoint hg hL hj hb⟩⟩
  rw [e,Set.ncard_iUnion_of_finite (fun b => F.finite_cell b g k) (by
    intro b e hne
    apply Set.disjoint_left.mpr
    intro z hz he
    exact hne (half_disjoint hg hL ((F.cell_slice b g z _).1 hz).2 ((F.cell_slice e g z _).1 he).2))]
  simp [finsum_eq_sum_of_fintype]

theorem boxed (hL : GenericCost A L) {g : V} (hg : Regular A g) [Fintype (Cell A L)] :
    F.series g * (1-PowerSeries.X)^(Module.finrank ℝ V) =
    ∑ b : Cell A L, (F.grid b).series (flag b g) Finset.univ := by
  rw [F.split_series hL hg,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simpa using (F.grid b).box_series (flag b g) Finset.univ (F.finite_cell b g)

theorem coeff_boxed (hL : GenericCost A L) {g : V} (hg : Regular A g) [Fintype (Cell A L)] (k : ℤ) :
    coeffZ (F.series g * (1-PowerSeries.X)^(Module.finrank ℝ V)) k =
      ∑ b : Cell A L, (((F.grid b).slice (flag b g) Finset.univ k).ncard : ℤ) := by
  rw [F.boxed hL hg]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp [coeffZ_nat,Grid.series]
  · simp [coeffZ,hk,Grid.slice_empty_neg _ _ _ (lt_of_not_ge hk)]

theorem reverse (hL : GenericCost A L) {g : V} (hg : Regular A g) (k : ℤ) :
    coeffZ (F.series g * (1-PowerSeries.X)^(Module.finrank ℝ V)) k =
    coeffZ (F.series (-g) * (1-PowerSeries.X)^(Module.finrank ℝ V)) ((Module.finrank ℝ V:ℤ)-k) := by
  classical
  letI := Fintype.ofFinite (Cell A L)
  rw [F.coeff_boxed hL hg,F.coeff_boxed hL (regular_neg hg)]
  apply Finset.sum_congr rfl
  intro b _
  have eq : flag b (-g) = fun i => ¬flag b g i := by
    funext i
    apply propext
    have hh := b.coord_ne hg (index b i).property
    simp only [flag,map_neg,Pi.neg_apply,neg_lt_zero,not_lt]
    exact lt_iff_le_and_ne.trans (by simp [Ne.symm hh])
  rw [eq,(F.grid b).reflect_count]

end FanData
end OMA.Cone463238

end

/- Identify the two series with the closed and relative-interior Ehrhart series. -/
section
open Set Filter Topology
open scoped BigOperators Pointwise
namespace OMA.Cone463238
open OMA.S_mo_463238 OMA.Aux463238

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (v : ι → Fin d → ℤ) (a : ι)

noncomputable def dataFan : FanData (weights v a) (Lattice v a) where
  H := LinearMap.fst ℝ ℝ (Flat v a)
  H_sum := weights_fst v a
  up := liftPoint v a
  height := level v a
  H_up _ := rfl
  vertex := vertex v a
  vertex_up := lift_vertex v a
  vertex_height _ := rfl
  finite_level := finite_closedLayer v a

theorem neg_reached {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : (ι → ℝ) →ₗ[ℝ] V) (p : ι → ℝ) (hp : ∀ i, 0<p i) (x : V) :
    Reached A (-(A p)) x ↔ ∃ u : ι → ℝ, (∀ i, 0<u i) ∧ A u=x := by
  constructor
  · intro hx
    obtain ⟨t,⟨w,hw⟩,ht⟩ := (hx.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Ioi 0)).exists
    refine ⟨w+t • p,fun i => add_pos_of_nonneg_of_pos (hw.1 i) (mul_pos ht (hp i)),?_⟩
    rw [map_add,map_smul,hw.2,smul_neg]
    abel
  · rintro ⟨u,hu,rfl⟩
    have ev := perturbed_nonneg u (-p) (fun i => (hu i).le) (fun i he => ((hu i).ne' he).elim)
    filter_upwards [ev] with t ht
    exact ⟨u+t • (-p), ht, by simp⟩

theorem strict_dilate (a : ι) (n : ℕ) (hn : 0<n) (y : Fin d → ℝ) :
    y ∈ intrinsicInterior ℝ ((n:ℝ) • convexHull ℝ (range fun i => realPoint (v i))) ↔
    ∃ u : ι → ℝ, (∀ i, 0<u i) ∧ sumWeight u = (n:ℝ) ∧ baryMap v u=y := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  rw [intrinsic_smul _ h.ne']
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨u,hu,hs,he⟩ := (strict_bary v a q).1 hq
    exact ⟨(n:ℝ) • u,fun i => mul_pos h (hu i),by simp [hs],by simp [he]⟩
  · rintro ⟨u,hu,hs,rfl⟩
    refine ⟨baryMap v ((n:ℝ)⁻¹ • u),(strict_bary v a _).2 ⟨(n:ℝ)⁻¹ • u,fun i => mul_pos (inv_pos.mpr h) (hu i),
      by simp [hs,h.ne'],rfl⟩,?_⟩
    change (n:ℝ) • baryMap v ((n:ℝ)⁻¹ • u) = _
    rw [map_smul,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem neg_layer_mem (p : ι → ℝ) (hp : ∀ i, 0 < p i) (n : ℕ) (hn : 0<n) (z : Lattice v a)
    (hz : level v a z = (n:ℤ)) :
    z ∈ (dataFan v a).layer (-(weights v a p)) n ↔
    realPoint (spatial v a z) ∈ intrinsicInterior ℝ ((n:ℝ) • convexHull ℝ (range fun i => realPoint (v i))) := by
  change (_ ∧ Reached (weights v a) (-(weights v a p)) (liftPoint v a z)) ↔ _
  change z.1=(n:ℤ) at hz
  rw [neg_reached _ _ hp,strict_dilate v a n hn]
  constructor
  · rintro ⟨_,u,hu,he⟩
    obtain ⟨hs,he'⟩ := (weights_eq_lift v a u z).1 he
    exact ⟨u,hu,by simpa [sumWeight_apply,hz] using hs,he'⟩
  · rintro ⟨u,hu,hs,he⟩
    exact ⟨hz,u,hu,(weights_eq_lift v a u z).2 ⟨by simpa [sumWeight_apply,hz] using hs,he⟩⟩

theorem neg_layer_zero (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    (dataFan v a).layer (-(weights v a p)) 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨u,hu,he⟩ := (neg_reached _ _ hp _).1 hz.2
  have hs := ((weights_eq_lift v a u z).1 he).1
  have hh : z.1=0 := hz.1
  rw [hh,Int.cast_zero] at hs
  have hpos := Finset.single_le_sum (fun i _ => (hu i).le) (Finset.mem_univ a)
  linarith [hu a]

theorem neg_series (p : ι → ℝ) (hp : ∀ i, 0<p i) :
    (dataFan v a).series (-(weights v a p)) =
    innerSeries (convexHull ℝ (range fun i => realPoint (v i))) := by
  ext n
  simp only [FanData.series,innerSeries,PowerSeries.coeff_mk]
  by_cases he : n=0
  · subst n
    simp [neg_layer_zero v a p hp]
  rw [if_neg he]
  have hn := Nat.pos_of_ne_zero he
  let S := (dataFan v a).layer (-(weights v a p)) (n:ℤ)
  have eq : spatial v a '' S =
      {u : Fin d → ℤ | realPoint u ∈ intrinsicInterior ℝ ((n:ℝ) • convexHull ℝ (range fun i => realPoint (v i)))} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (neg_layer_mem v a p hp n hn z hz.1).1 hz
    · intro hy
      have hc := intrinsicInterior_subset hy
      have hm : y ∈ spatial v a '' closedLayer v a n := by rw [spatial_image]; exact hc
      obtain ⟨z,hz,rfl⟩ := hm
      exact ⟨z,(neg_layer_mem v a p hp n hn z hz.1).2 hy,rfl⟩
  rw [← eq]
  exact_mod_cast (((spatial_inj v a n).mono (show S ⊆ _ from fun _ h => h.1)).ncard_image).symm

theorem pos_series (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (hg : Regular (weights v a) (weights v a p))
    {L : (ι → ℝ) →ₗ[ℝ] ℝ} (hL : GenericCost (weights v a) L) :
    (dataFan v a).series (weights v a p) =
    ehrhartSeries (convexHull ℝ (range fun i => realPoint (v i))) := by
  ext n
  have eq : (dataFan v a).layer (weights v a p) (n:ℤ) = closedLayer v a n := by
    ext z
    exact and_congr_right' (reached_closed (fun i => (hp i).le) hg hL (LinearMap.fst ℝ ℝ (Flat v a)) (weights_fst v a) _)
  simp only [FanData.series,ehrhartSeries,PowerSeries.coeff_mk,eq,closed_count]

theorem reciprocal_hull (a : ι) (j : ℤ) :
    let P := convexHull ℝ (range fun i => realPoint (v i))
    let D := Module.finrank ℝ (affineSpan ℝ P).direction
    coeffZ (ehrhartSeries P*(1-PowerSeries.X)^(D+1)) j =
    coeffZ (innerSeries P*(1-PowerSeries.X)^(D+1)) ((D:ℤ)+1-j) := by
  dsimp only
  obtain ⟨L,hL⟩ := generic_cost_exists (weights v a)
  obtain ⟨p,hp,hg⟩ := regular_direction (weights_surj v a)
  have rev := (dataFan v a).reverse hL hg j
  have dim : Module.finrank ℝ (Space v a) =
      Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (range fun i => realPoint (v i)))).direction + 1 := by
    change Module.finrank ℝ (ℝ × Flat v a) = _
    rw [Module.finrank_prod,Module.finrank_self,
      flat_dimension,Nat.add_comm]
  rw [pos_series v a p hp hg hL,neg_series v a p hp,dim] at rev
  exact_mod_cast rev

end OMA.Cone463238

end

/- Apply reciprocity to the four coefficients and translate the lattice points from height one. -/
section
open scoped Pointwise

open OMA.S_mo_463238 OMA.Aux463238 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463238.main) := by
  intro yes
  obtain ⟨d,V,hV,e⟩ := yes 5 w
  let P := convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ)))
  let D := Module.finrank ℝ (affineSpan ℝ P).direction
  change ehrhartSeries P * (1-PowerSeries.X)^(D+1) = descentPolynomial w at e
  obtain ⟨a,ha⟩ := hV
  let v : V → Fin d → ℤ := Subtype.val
  have eq : Set.range (fun i : V => realPoint (v i)) = realPoint '' (V : Set (Fin d → ℤ)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  let R (S : Set (Fin d → ℝ)) : Prop :=
    let r := Module.finrank ℝ (affineSpan ℝ S).direction
    ∀ j : ℤ, coeffZ (ehrhartSeries S*(1-PowerSeries.X)^(r+1)) j =
      coeffZ (innerSeries S*(1-PowerSeries.X)^(r+1)) ((r:ℤ)+1-j)
  have hR : R (convexHull ℝ (Set.range fun i : V => realPoint (v i))) :=
    fun j => OMA.Cone463238.reciprocal_hull v (⟨a,ha⟩ : V) j
  have same : convexHull ℝ (Set.range fun i : V => realPoint (v i)) = P := congrArg (convexHull ℝ) eq
  have hP : R P := (congrArg R same).mp hR
  have h := facts_of_reversal (D := D) P (fun i => by rw [e,profile]) hP
  change 3 ≤ D ∧ (∃ z : Fin d → ℤ, realPoint z ∈ intrinsicInterior ℝ (((D-2 : ℕ) : ℝ) • P)) ∧
    {z : Fin d → ℤ | realPoint z ∈ intrinsicInterior ℝ (((D-1 : ℕ) : ℝ) • P)}.ncard = D+10 at h
  obtain ⟨hd,⟨z,hz⟩,hnext⟩ := h
  have hs : (((D-2 : ℕ) : ℝ) + 1) = ((D-1 : ℕ) : ℝ) := by
    exact_mod_cast (show (D-2)+1=D-1 by omega)
  apply translation_obstruction _ _ (Set.finite_of_ncard_ne_zero (by rw [hnext]; omega))
    (closed_first P e) (by simpa [Nat.add_assoc] using hnext) z
  intro u hu
  have hxy := translate_inside (convex_convexHull ℝ _) (x := realPoint z) (y := realPoint u)
    (by exact_mod_cast (show 0 < D-2 by omega)) hz hu
  rw [hs] at hxy
  change realPoint (u+z) ∈ intrinsicInterior ℝ (((D-1 : ℕ) : ℝ) • P)
  rw [show realPoint (u+z) = realPoint u + realPoint z by ext i; simp [realPoint]]
  exact hxy

end

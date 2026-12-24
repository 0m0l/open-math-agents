import OMAStatements.S_mo_264885
import Mathlib

open AlgebraicGeometry OMA.S_mo_264885
namespace OMA_Helpers
noncomputable section

open TopologicalSpace

lemma ample_gen {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G] (U : (Proj G).Opens) (x : Proj G) (hx : x ∈ U) :
    ∃ (m : ℕ) (s : A), 0 < m ∧ s ∈ G m ∧ x ∈ Proj.basicOpen G s ∧
      Proj.basicOpen G s ≤ U ∧ IsAffineOpen (Proj.basicOpen G s) := by
  obtain ⟨_, ⟨f, rfl⟩, hxf, hf⟩ := Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen G) hx
  obtain ⟨r, hr, hxr⟩ := SetLike.not_le_iff_exists.mp x.not_irrelevant_le
  have h : x ∈ Proj.basicOpen G (f * r) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hxf, hxr⟩
  rw [Proj.basicOpen_eq_iSup_proj] at h
  obtain ⟨m, hm⟩ := Opens.mem_iSup.mp h
  have hp : 0 < m := by
    refine Nat.pos_of_ne_zero fun he => ?_
    subst m
    rw [(HomogeneousIdeal.mem_irrelevant_iff G _).mp
      (Ideal.mul_mem_left (HomogeneousIdeal.irrelevant G).toIdeal f hr),
      Proj.basicOpen_zero] at hm
    exact hm
  have hs : GradedRing.proj G m (f * r) ∈ G m := (DirectSum.decompose G (f * r) m).property
  refine ⟨m, _, hp, hs, hm, ?_, Proj.isAffineOpen_basicOpen G _ hs hp⟩
  exact (le_iSup (fun i => Proj.basicOpen G (GradedRing.proj G i (f * r))) m).trans
    ((Proj.basicOpen_eq_iSup_proj G (f * r)).ge.trans ((Proj.basicOpen_mul G f r).le.trans
      (inf_le_left.trans hf)))

lemma ample_all (A : Type*) [CommRing A] (n d : ℕ) : Ample A n d := by
  let := MvPolynomial.gradedAlgebra (σ := Band n d) (R := A)
  exact ample_gen (MvPolynomial.homogeneousSubmodule (Band n d) A)

variable {n N : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def series (a : ℤ) (f : {k : ℤ // a ≤ k} → R) : LaurentSeries R :=
  ⟨fun k => if h : a ≤ k then f ⟨k, h⟩ else 0, by
    apply Set.IsWF.isPWO
    apply BddBelow.isWF
    refine ⟨a, fun k hk => ?_⟩
    by_contra h
    exact hk (dif_neg h)⟩

lemma bound (g : Loop n R) : ∃ N, bounded N g := by
  let f := fun p : Bool × Fin n × Fin n => (part g p.1 p.2.1 p.2.2).order
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddBelow
  refine ⟨(-b).toNat, fun s i j k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  exact lt_of_lt_of_le (by omega : k < b) (hb (Set.mem_range_self (f := f) (s,i,j)))

lemma tang (g : Loop n R) (v : Mat n R) : tangent g v := by
  unfold tangent
  exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr g.isUnit

lemma bands (g : Loop n R) : Bands g := by
  refine ⟨tang g, fun v => by simp, fun a d => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x
    let w : Mat n R := fun i j => series a fun k =>
      if h : (k.val - a).toNat < d then x (i, j, ⟨_, h⟩) else 0
    refine ⟨↑g * w, tang g _, ?_, ?_⟩
    · simp only [Units.inv_mul_cancel_left]
      intro i j k hk
      simp [w, series, not_le.mpr hk]
    · funext ⟨i,j,l⟩
      simp only [trunc, Units.inv_mul_cancel_left]
      simp [w, series, l.isLt]
  · intro v hv
    constructor
    · intro h i j k hk
      by_cases ha : k < a
      · exact hv i j k ha
      let l : Fin d := ⟨(k-a).toNat, by omega⟩
      have hl : a + (l.val : ℤ) = k := by dsimp [l]; omega
      have he := congrFun h (i,j,l)
      simpa only [trunc, hl, Pi.zero_apply] using he
    · intro h
      funext ⟨i,j,l⟩
      exact h i j (a + l.val) (by omega)
  · intro v w
    funext i
    simp [trunc, mul_add]
  · intro r v
    funext i
    let _ : SMulCommClass R (LaurentSeries R) (LaurentSeries R) :=
      ⟨fun b x y => by
        change b • (x * y) = x * (b • y)
        simp only [← HahnSeries.single_zero_mul_eq_smul]
        ac_rfl⟩
    unfold trunc
    rw [Matrix.mul_smul, Matrix.smul_apply, HahnSeries.coeff_smul]
    rfl

def mapL (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _x _y := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _x _y := HahnSeries.map_add f.toAddMonoidHom

def build (a : Vars n N → R) (s : Bool) : Mat n R :=
  fun i j => series (-(N : ℤ)) fun k => a (s,i,j,k)

lemma recover (g : Loop n R) (hg : bounded N g) (s : Bool) :
    build (coords N g) s = part g s := by
  ext i j k
  by_cases h : -(N : ℤ) ≤ k
  · simp [build, series, h, coords]
  · simp [build, series, h, hg s i j k (lt_of_not_ge h)]

lemma image_iff (a : Vars n N → R) :
    (∃ g : Loop n R, bounded N g ∧ coords N g = a) ↔
      ∀ s : Bool, build a s * build a (!s) = 1 := by
  constructor
  · rintro ⟨g, hg, rfl⟩ s
    rw [recover g hg, recover g hg]
    cases s
    · exact g.inv_val
    · exact g.val_inv
  · intro h
    let g : Loop n R := ⟨build a true, build a false, h true, h false⟩
    have hg (s : Bool) : part g s = build a s := by cases s <;> rfl
    refine ⟨g, ?_, ?_⟩
    · intro s i j k hk
      simp [hg, build, series, not_le.mpr hk]
    · funext ⟨s,i,j,k⟩
      simp [coords, hg, build, series, k.property]

open MvPolynomial

lemma presentation (K : Type*) [Field K] (n N : ℕ) :
    ∃ E, Presents K n N E := by
  let M := build (X : Vars n N → MvPolynomial (Vars n N) K)
  let P := fun s : Bool => M s * M (!s) - 1
  refine ⟨{F | ∃ s i j k, F = (P s i j).coeff k}, ?_⟩
  intro B _ _
  constructor
  · intro g hg g' hg' h
    apply Units.ext
    have e := congrArg (fun a => build a true) h
    exact (recover g hg true).symm.trans (e.trans (recover g' hg' true))
  intro a
  let f := (aeval a : MvPolynomial (Vars n N) K →ₐ[K] B)
  let L : Mat n (MvPolynomial (Vars n N) K) →+* Mat n B := (mapL f.toRingHom).mapMatrix
  have he (s : Bool) : L (M s) = build a s := by
    ext i j k
    change aeval a ((M s i j).coeff k) = _
    by_cases h : -(N : ℤ) ≤ k <;> simp [M, build, series, h]
  have hp (s : Bool) : L (P s) = build a s * build a (!s) - 1 := by
    simp only [P, map_sub, map_mul, map_one, he]
  rw [image_iff]
  constructor
  · rintro h _ ⟨s,i,j,k,rfl⟩
    change (L (P s) i j).coeff k = 0
    rw [hp, h, sub_self]
    rfl
  · intro h s
    apply sub_eq_zero.mp
    rw [← hp]
    ext i j k
    exact h _ ⟨s,i,j,k,rfl⟩

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_264885.main := by
  refine ⟨fun R _ n g => ⟨bound g, bands g⟩, ?_⟩
  intro K _ n N
  obtain ⟨E, h⟩ := presentation K n N
  exact ⟨E, h, fun d _ => ample_all _ n d⟩

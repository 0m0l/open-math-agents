import OMAStatements.S_mo_423142
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite

open OMA.S_mo_423142

namespace OMA.P_mo_423142

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

lemma ann_eq (I : Ideal R) (hr : 1 ≤ r)
    (e : M ≃ₗ[R] (Fin r → R ⧸ I)) : I = annIdeal R M := by
  ext a
  change a ∈ I ↔ ∀ m : M, a • m = 0
  constructor
  · intro ha m
    apply e.injective
    rw [map_smul, map_zero]
    funext i
    change a • e m i = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      zero_mul]
  · intro ha
    have h := congrArg (fun m => e m ⟨0, hr⟩) (ha (e.symm (fun _ => 1)))
    rw [map_smul, e.apply_symm_apply, map_zero] at h
    change a • (1 : R ⧸ I) = 0 at h
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h

def quotientCoords (I : Ideal R) : (Fin r → R) →ₗ[R] (Fin r → R ⧸ I) :=
  LinearMap.pi fun i => I.mkQ.comp (LinearMap.proj i)

lemma quotientCoords_surj (I : Ideal R) : Function.Surjective (quotientCoords (r := r) I) := by
  intro x
  choose y hy using fun i => Ideal.Quotient.mk_surjective (I := I) (x i)
  exact ⟨y, funext hy⟩

lemma coords_mem_ker (π : (Fin r → R) →ₗ[R] M) {v : Fin r → R}
    (hv : ∀ i, v i ∈ annIdeal R M) : v ∈ LinearMap.ker π := by
  classical
  have hsum : v = ∑ i : Fin r, Pi.single i (v i) := (LinearMap.sum_single_apply (fun _ : Fin r => R) v).symm
  rw [LinearMap.mem_ker, hsum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have he : Pi.single i (v i) = v i • Pi.single i (1 : R) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [he, map_smul]
  exact hv i (π (Pi.single i 1))

lemma ann_le_entries (hr : 1 ≤ r) (π : (Fin r → R) →ₗ[R] M) :
    annIdeal R M ≤ entryIdeal (LinearMap.ker π) := by
  intro a ha
  let v : Fin r → R := fun _ => a
  exact Ideal.subset_span ⟨v, coords_mem_ker π (fun _ => ha), ⟨0, hr⟩, rfl⟩

lemma entries_le {I : Ideal R} {π : (Fin r → R) →ₗ[R] M}
    (h : ∀ v ∈ LinearMap.ker π, ∀ i, v i ∈ I) : entryIdeal (LinearMap.ker π) ≤ I := by
  apply Ideal.span_le.mpr
  rintro a ⟨v, hv, i, rfl⟩
  exact h v hv i

lemma presentation (hr : 1 ≤ r) :
    IsFreeOverSubscheme R M r ↔ ∃ π : (Fin r → R) →ₗ[R] M,
      Function.Surjective π ∧ entryIdeal (LinearMap.ker π) = annIdeal R M := by
  constructor
  · rintro ⟨I, ⟨e⟩⟩
    let π := e.symm.toLinearMap.comp (quotientCoords (r := r) I)
    refine ⟨π, e.symm.surjective.comp (quotientCoords_surj I), le_antisymm ?_ (ann_le_entries hr π)⟩
    rw [← ann_eq I hr e]
    apply entries_le
    intro v hv i
    have hq : quotientCoords (r := r) I v = 0 :=
      e.symm.injective ((LinearMap.mem_ker.mp hv).trans e.symm.map_zero.symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hq i)
  · rintro ⟨π, hπ, hentry⟩
    let I := annIdeal R M
    have hker : LinearMap.ker π = LinearMap.ker (quotientCoords (r := r) I) := by
      ext v
      constructor
      · intro hv
        apply LinearMap.mem_ker.mpr
        funext i
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        change v i ∈ annIdeal R M
        rw [← hentry]
        exact Ideal.subset_span ⟨v, hv, i, rfl⟩
      · intro hv
        exact coords_mem_ker π fun i =>
          Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hv) i)
    exact ⟨I, ⟨(π.quotKerEquivOfSurjective hπ).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans
        ((quotientCoords I).quotKerEquivOfSurjective (quotientCoords_surj I)))⟩⟩

lemma fiber {π : (Fin r → R) →ₗ[R] M} (hπ : Function.Surjective π) :
    HasConstFiberRank π ↔ entryIdeal (LinearMap.ker π) ≤ (annIdeal R M).radical := by
  constructor
  · intro h
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P hP => entries_le (h.2 P hP.2 hP.1)
  · intro h
    refine ⟨hπ, fun P hP hAP v hv i => hP.radical_le_iff.mpr hAP (h ?_)⟩
    exact Ideal.subset_span ⟨v, hv, i, rfl⟩

lemma reduced (hr : 1 ≤ r) :
    IsFreeOverReducedSubvariety R M r ↔
      (annIdeal R M).radical = annIdeal R M ∧
        ∃ π : (Fin r → R) →ₗ[R] M, HasConstFiberRank π := by
  constructor
  · rintro ⟨I, hI, ⟨e⟩⟩
    rw [ann_eq I hr e] at hI
    obtain ⟨π, hπ, hentry⟩ := (presentation hr).mp ⟨I, ⟨e⟩⟩
    exact ⟨hI, π, (fiber hπ).mpr (by rw [hentry, hI])⟩
  · rintro ⟨hI, π, hπ⟩
    have hle := (fiber hπ.1).mp hπ
    rw [hI] at hle
    obtain ⟨I, ⟨e⟩⟩ := (presentation hr).mpr
      ⟨π, hπ.1, le_antisymm hle (ann_le_entries hr π)⟩
    exact ⟨I, by rwa [ann_eq I hr e], ⟨e⟩⟩

lemma example_ann : annIdeal ℤ (ZMod 4 × ZMod 2) = Ideal.span {(4 : ℤ)} := by
  ext a
  rw [Ideal.mem_span_singleton]
  change (∀ m : ZMod 4 × ZMod 2, a • m = 0) ↔ (4 : ℤ) ∣ a
  constructor
  · intro h
    have h4 := congrArg Prod.fst (h (1, 0))
    change a • (1 : ZMod 4) = 0 at h4
    rw [zsmul_eq_mul, mul_one] at h4
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp h4
  · intro h m
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mpr h
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr
      (dvd_trans (by norm_num : (2 : ℤ) ∣ 4) h)
    exact Prod.ext (by simp [zsmul_eq_mul, h4]) (by simp [zsmul_eq_mul, h2])

lemma example_fiber :
    ∃ π : (Fin 2 → ℤ) →ₗ[ℤ] (ZMod 4 × ZMod 2), HasConstFiberRank π := by
  let π : (Fin 2 → ℤ) →ₗ[ℤ] (ZMod 4 × ZMod 2) :=
    ((Int.castAddHom (ZMod 4)).toIntLinearMap.comp (LinearMap.proj 0)).prod
      ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj 1))
  refine ⟨π, ?_, ?_⟩
  · intro m
    refine ⟨fun i => if i = 0 then ZMod.cast m.1 else ZMod.cast m.2, ?_⟩
    exact Prod.ext (ZMod.intCast_zmod_cast m.1) (ZMod.intCast_zmod_cast m.2)
  · intro P hP hAP v hv i
    have he : ((v 0 : ZMod 4), (v 1 : ZMod 2)) = 0 := LinearMap.mem_ker.mp hv
    have h4 : (4 : ℤ) ∣ v 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (congrArg Prod.fst he)
    have h2 : (2 : ℤ) ∣ v 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrArg Prod.snd he)
    have hfour : (4 : ℤ) ∈ P := hAP (by rw [example_ann]; exact Ideal.subset_span rfl)
    have htwo : (2 : ℤ) ∈ P := by
      have hmul : (2 : ℤ) * 2 ∈ P := by simpa using hfour
      exact (hP.mem_or_mem hmul).elim id id
    fin_cases i
    · exact (P.span_singleton_le_iff_mem.mpr hfour) (Ideal.mem_span_singleton.mpr h4)
    · exact (P.span_singleton_le_iff_mem.mpr htwo) (Ideal.mem_span_singleton.mpr h2)

lemma example_not_free (r : ℕ) : ¬ IsFreeOverSubscheme ℤ (ZMod 4 × ZMod 2) r := by
  rintro ⟨I, ⟨e⟩⟩
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_fun, Nat.card_fin] at hc
  have hr : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    rw [this, pow_zero] at hc
    contradiction
  rw [ann_eq I hr e, example_ann,
    Nat.card_congr (Int.quotientSpanEquivZMod 4).toEquiv, Nat.card_zmod] at hc
  have hbig : 2 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    norm_num [this] at hc
  have hh := Nat.pow_le_pow_right (by decide : 0 < 4) hbig
  have hc' : 8 = 4 ^ r := hc
  rw [← hc'] at hh
  norm_num at hh

end OMA.P_mo_423142

open OMA.P_mo_423142

theorem OMA.solution : type_of% @OMA.S_mo_423142.main := by
  refine ⟨?_, ?_, ⟨fun π hπ => fiber hπ, fun _ hr => reduced hr⟩,
    example_ann, example_fiber, example_not_free⟩
  · intro R M _ _ _ I r hr h
    exact ann_eq I hr h.some
  · intro R M _ _ _ r hr
    refine ⟨⟨?_, fun h => ⟨_, h⟩⟩, presentation hr⟩
    rintro ⟨I, ⟨e⟩⟩
    exact ⟨ann_eq I hr e ▸ e⟩

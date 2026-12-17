import OMAStatements.S_mo_471676

namespace OMA.S_mo_471676

open Filter
open scoped BigOperators Topology

variable {K : Type} {R : Filtration K}

noncomputable local instance quotientCoordinatesModule (R : Filtration K) :
    Module ℝ (QuotientCoordinates R) :=
  Pi.module ℕ (fun n => KnotSpace K ⧸ R n) ℝ

private theorem mem_type {f : K → ℝ} {n : ℕ} :
    f ∈ ofType R n ↔ ∀ a ∈ R n, linearize f a = 0 :=
  (R n).mem_dualAnnihilator (linearize f)

private theorem type_mono (hR : Antitone R) : Monotone (ofType R) := by
  intro m n hmn f hf
  exact mem_type.mpr fun a ha => mem_type.mp hf a (hR hmn ha)

private noncomputable def finiteTypes (R : Filtration K) (hR : Antitone R)
    (hone : (1 : K → ℝ) ∈ ofType R 0)
    (hmul : ∀ {m n : ℕ} {f g : K → ℝ},
      f ∈ ofType R m → g ∈ ofType R n → f * g ∈ ofType R (m + n)) :
    Subalgebra ℝ (K → ℝ) where
  carrier := {f | ∃ n, f ∈ ofType R n}
  zero_mem' := ⟨0, (ofType R 0).zero_mem⟩
  one_mem' := ⟨0, hone⟩
  add_mem' := by
    rintro f g ⟨m, hf⟩ ⟨n, hg⟩
    exact ⟨max m n, (ofType R (max m n)).add_mem
      (type_mono hR (le_max_left m n) hf) (type_mono hR (le_max_right m n) hg)⟩
  mul_mem' := by
    rintro f g ⟨m, hf⟩ ⟨n, hg⟩
    exact ⟨m + n, hmul hf hg⟩
  algebraMap_mem' := by
    intro r
    exact ⟨0, by simpa [Algebra.algebraMap_eq_smul_one] using (ofType R 0).smul_mem r hone⟩

private theorem interpolate (A : Subalgebra ℝ (K → ℝ))
    (hsep : ∀ x y : K, x ≠ y → ∃ g ∈ A, g x ≠ g y)
    (s : Finset K) (f : K → ℝ) : ∃ g ∈ A, ∀ x ∈ s, g x = f x := by
  classical
  let p (x y : K) : K → ℝ := if h : x ≠ y then (hsep x y h).choose else 0
  have hp (x y : K) : p x y ∈ A := by
    by_cases h : x ≠ y
    · simpa [p, h] using (hsep x y h).choose_spec.1
    · simpa only [p, dif_neg h] using A.zero_mem
  have hne (x y : K) (h : x ≠ y) : p x y x ≠ p x y y := by
    simpa [p, h] using (hsep x y h).choose_spec.2
  let q (x y : K) : K → ℝ := (p x y x - p x y y)⁻¹ • (p x y - p x y y • 1)
  have hq (x y : K) : q x y ∈ A :=
    A.toSubmodule.smul_mem _ (A.sub_mem (hp x y) (A.toSubmodule.smul_mem _ A.one_mem))
  have hqx (x y : K) (h : x ≠ y) : q x y x = 1 := by
    simpa [q, smul_eq_mul] using inv_mul_cancel₀ (sub_ne_zero.mpr (hne x y h))
  have hqy (x y : K) : q x y y = 0 := by simp [q, smul_eq_mul]
  let b (x : K) : K → ℝ := ∏ y ∈ s.erase x, q x y
  have hb (x : K) : b x ∈ A := A.prod_mem fun y _ => hq x y
  refine ⟨∑ x ∈ s, f x • b x, A.sum_mem (fun x _ => A.toSubmodule.smul_mem _ (hb x)), ?_⟩
  intro x hx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem x hx]
  · have hbx : b x x = 1 := by
      simp only [b, Finset.prod_apply]
      exact Finset.prod_eq_one fun y hy => hqx x y ((Finset.mem_erase.mp hy).1.symm)
    rw [hbx, mul_one]
  · intro y hy hyx
    have hby : b y x = 0 := by
      simp only [b, Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hyx.symm, hx⟩) (hqy y x)
    rw [hby, mul_zero]

private theorem injective_of_zero {E F : Type}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (hzero : ∀ a, L a = 0 → a = 0) : Function.Injective L := by
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

private theorem separation_implies_injective
    (A : Subalgebra ℝ (K → ℝ)) (hA : ∀ f ∈ A, ∃ n, f ∈ ofType R n)
    (hsep : ∀ x y : K, x ≠ y → ∃ g ∈ A, g x ≠ g y) :
    Function.Injective (completionMap R) := by
  classical
  apply injective_of_zero (E := KnotSpace K) (F := QuotientCoordinates R) (completionMap R)
  intro a ha
  have hRall (n : ℕ) : a ∈ R n := by
    rw [← (R n).ker_mkQ]
    apply LinearMap.mem_ker.mpr
    exact congrFun ha n
  ext x
  let target : K → ℝ := Pi.single x 1
  obtain ⟨g, hg, heq⟩ := interpolate A hsep a.support target
  obtain ⟨n, hn⟩ := hA g hg
  have heval : linearize g a = linearize target a := by
    simp only [linearize, Finsupp.bilinearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum]
    exact Finset.sum_congr rfl fun y hy => by rw [heq y hy]
  simpa [target, linearize] using heval.symm.trans (mem_type.mp hn _ (hRall n))

private theorem injective_implies_separation (hi : Function.Injective (completionMap R)) :
    SeparatesKnots R := by
  classical
  intro x y hxy
  let a : KnotSpace K := Finsupp.single x 1 - Finsupp.single y 1
  have ha : a ≠ 0 := by
    intro h
    have := congrArg (fun v : KnotSpace K => v x) h
    simp [a, Finsupp.single_eq_of_ne hxy] at this
  have hn : ∃ n, a ∉ R n := by
    by_contra! hall
    apply ha
    apply hi
    funext i
    change (R i).mkQ a = 0
    apply LinearMap.mem_ker.mp
    rw [(R i).ker_mkQ]
    exact hall i
  obtain ⟨n, hn⟩ := hn
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let f : K → ℝ := fun z => φ (Finsupp.single z 1)
  have hlin : linearize f = φ := by
    ext z
    simp [linearize, f]
  refine ⟨n, f, mem_type.mpr (fun v hv => ?_), ?_⟩
  · rw [hlin]
    exact hker hv
  · exact sub_ne_zero.mp (by simpa [a, f, map_sub] using hφ)

private theorem factor_of_injective {E F : Type}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (hi : Function.Injective L) (f : E →ₗ[ℝ] ℝ) :
    ∃ g : F →ₗ[ℝ] ℝ, g.comp L = f := by
  have hker : L.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    rw [Submodule.mem_bot]
    apply hi
    rw [map_zero]
    exact LinearMap.mem_ker.mp ha
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (K := ℝ) (V := E) (V' := F) L hker
  exact ⟨f.comp g, by rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]⟩

private theorem factorization_iff :
    Function.Injective (completionMap R) ↔ Factorization R := by
  classical
  constructor
  · intro hi f
    exact factor_of_injective (E := KnotSpace K) (F := QuotientCoordinates R)
      (completionMap R) hi (linearize f)
  · intro h
    apply injective_of_zero (E := KnotSpace K) (F := QuotientCoordinates R) (completionMap R)
    intro a ha
    ext x
    obtain ⟨g, hg⟩ := h (Pi.single x 1)
    have hz := DFunLike.congr_fun hg a
    simpa [linearize, ha] using hz.symm

private theorem graded_exact (A : Subalgebra ℝ (K → ℝ))
    (hA : ∀ f ∈ A, ∃ n, f ∈ ofType R n) (hR : Antitone R)
    (hsep : ∀ x y : K, x ≠ y → ∃ g ∈ A, g x ≠ g y)
    (e : ℕ → K) (he : Function.Surjective e) (f : K → ℝ) :
    ∃ u : ℕ → K → ℝ, (∀ n, u n ∈ ofType R n) ∧
      ∀ x, ∀ᶠ n in atTop, u n x = f x := by
  classical
  let s (n : ℕ) := (Finset.range n).image e
  have hf (n : ℕ) : ∃ u : K → ℝ, ∃ d : ℕ, u ∈ ofType R d ∧
      ∀ x ∈ s n, u x = f x := by
    obtain ⟨u, hu, heq⟩ := interpolate A hsep (s n) f
    obtain ⟨d, hd⟩ := hA u hu
    exact ⟨u, d, hd, heq⟩
  choose u d hd hu using hf
  -- Use the largest prefix whose interpolant fits the current degree.
  let available (n : ℕ) := (Finset.range (n + 1)).filter (fun j => d j ≤ n)
  let v (n : ℕ) : K → ℝ :=
    if h : (available n).Nonempty then u ((available n).max' h) else 0
  refine ⟨v, ?_, ?_⟩
  · intro n
    by_cases h : (available n).Nonempty
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem (available n) h)).2
      simpa [v, h] using type_mono hR hm (hd ((available n).max' h))
    · simp [v, h]
  · intro x
    obtain ⟨i, rfl⟩ := he x
    refine eventually_atTop.mpr ⟨max (i + 1) (d (i + 1)), fun n hn => ?_⟩
    have hm : i + 1 ∈ available n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_trans (le_max_left _ _) hn)),
        le_trans (le_max_right _ _) hn⟩
    have h : (available n).Nonempty := ⟨i + 1, hm⟩
    have hmax := Finset.le_max' (available n) (i + 1) hm
    simp only [v, dif_pos h]
    exact hu _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self i) hmax), rfl⟩)

private theorem series_iff_graded (hR : Antitone R) : SeriesExpansion R ↔ GradedLimit R := by
  constructor
  · intro h f
    obtain ⟨u, hu, ht⟩ := h f
    exact ⟨fun n => ∑ i ∈ Finset.range (n + 1), u i,
      fun n => (ofType R n).sum_mem (fun i hi =>
        type_mono hR (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hu i)),
      fun x => by simpa only [Finset.sum_apply] using ht x⟩
  · intro h f
    obtain ⟨u, hu, ht⟩ := h f
    let v : ℕ → K → ℝ
      | 0 => u 0
      | n + 1 => u (n + 1) - u n
    have hv (n : ℕ) : v n ∈ ofType R n := by
      cases n with
      | zero => exact hu 0
      | succ n =>
        exact (ofType R (n + 1)).sub_mem (hu (n + 1))
          (type_mono hR (Nat.le_succ n) (hu n))
    have hsum (n : ℕ) (x : K) : ∑ i ∈ Finset.range (n + 1), v i x = u n x := by
      induction n with
      | zero => simp [v]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        change u n x + (u (n + 1) x - u n x) = u (n + 1) x
        abel
    exact ⟨v, hv, fun x => by simpa only [hsum] using ht x⟩

private theorem any_limit_separates (h : FiniteTypeLimit R) : SeparatesKnots R := by
  classical
  intro x y hxy
  by_contra! hsep
  obtain ⟨u, hu, ht⟩ := h (Pi.single x 1)
  have hseq : (fun n => u n x) = fun n => u n y := by
    funext n
    obtain ⟨d, hd⟩ := hu n
    exact hsep d (u n) hd
  have heq := tendsto_nhds_unique (ht x) (hseq.symm ▸ ht y)
  simp [Pi.single_eq_of_ne hxy.symm] at heq

private theorem prove_all (K : Type) (e : ℕ → K) (he : Function.Surjective e)
    (R : Filtration K) (hR : Antitone R)
    (hone : (1 : K → ℝ) ∈ ofType R 0)
    (hmul : ∀ {m n : ℕ} {f g : K → ℝ},
      f ∈ ofType R m → g ∈ ofType R n → f * g ∈ ofType R (m + n)) :
    (Function.Injective (completionMap R) ↔ SeparatesKnots R) ∧
    (Function.Injective (completionMap R) ↔ Factorization R) ∧
    (Function.Injective (completionMap R) ↔ SeriesExpansion R) ∧
    (Function.Injective (completionMap R) ↔ GradedLimit R) ∧
    (Function.Injective (completionMap R) ↔ FiniteTypeLimit R) := by
  let A := finiteTypes R hR hone hmul
  have hA (f : K → ℝ) (hf : f ∈ A) : ∃ n, f ∈ ofType R n := hf
  have liftSep (h : SeparatesKnots R) (x y : K) (hxy : x ≠ y) :
      ∃ g ∈ A, g x ≠ g y := by
    obtain ⟨n, g, hg, hne⟩ := h x y hxy
    exact ⟨g, ⟨n, hg⟩, hne⟩
  have hSep : Function.Injective (completionMap R) ↔ SeparatesKnots R :=
    ⟨injective_implies_separation, fun h => separation_implies_injective A hA (liftSep h)⟩
  have h23 : SeriesExpansion R ↔ GradedLimit R := series_iff_graded hR
  have h34 : GradedLimit R → FiniteTypeLimit R := by
    intro h f
    obtain ⟨u, hu, ht⟩ := h f
    exact ⟨u, fun n => ⟨n, hu n⟩, ht⟩
  have h3 : Function.Injective (completionMap R) ↔ GradedLimit R := by
    refine ⟨fun hi f => ?_, fun h => hSep.mpr (any_limit_separates (h34 h))⟩
    obtain ⟨u, hu, ht⟩ := graded_exact A hA hR (liftSep (hSep.mp hi)) e he f
    refine ⟨u, hu, fun x => tendsto_const_nhds.congr' ?_⟩
    filter_upwards [ht x] with n hn using hn.symm
  exact ⟨hSep, factorization_iff, h3.trans h23.symm, h3,
    ⟨fun hi => h34 (h3.mp hi), fun h => hSep.mpr (any_limit_separates h)⟩⟩

end OMA.S_mo_471676

theorem OMA.solution : type_of% @OMA.S_mo_471676.main :=
  OMA.S_mo_471676.prove_all

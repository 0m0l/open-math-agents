import OMAStatements.S_mo_498219
import Mathlib

namespace ArtinianHilbert

open OMA.S_mo_498219

lemma finrank_gradedPiece_zero {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) :
    Module.finrank K (gradedPiece I 0) = 1 := by
  let : Nontrivial (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let f := (Algebra.ofId K (MvPolynomial (Fin n) K ⧸ I)).toLinearMap
  have hf : Function.Injective f := (Algebra.ofId K (MvPolynomial (Fin n) K ⧸ I)).injective
  have hrange : gradedPiece I 0 = LinearMap.range f := by
    rw [gradedPiece, MvPolynomial.homogeneousSubmodule_zero]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hp
      exact ⟨c, (Ideal.Quotient.mkₐ K I).commutes c |>.symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap K (MvPolynomial (Fin n) K) c, Submodule.mem_one.mpr ⟨c, rfl⟩,
        (Ideal.Quotient.mkₐ K I).commutes c⟩
  rw [hrange, LinearMap.finrank_range_of_inj hf, Module.finrank_self]

noncomputable def gradedQuotientMap {K : Type*} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J) (q : ℕ) :
    gradedPiece I q →ₗ[K] gradedPiece J q :=
  ((Ideal.Quotient.factorₐ K hIJ).toLinearMap.comp (gradedPiece I q).subtype).codRestrict
    (gradedPiece J q) (by
      intro x
      obtain ⟨p, hp, hpx⟩ := x.property
      refine ⟨p, hp, ?_⟩
      change (Ideal.Quotient.mkₐ K J) p = (Ideal.Quotient.factorₐ K hIJ) x.val
      rw [← hpx]
      rfl)

lemma gradedQuotientMap_surjective {K : Type*} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J) (q : ℕ) :
    Function.Surjective (gradedQuotientMap hIJ q) := by
  intro x
  obtain ⟨p, hp, hpx⟩ := x.property
  refine ⟨⟨(Ideal.Quotient.mkₐ K I) p, ⟨p, hp, rfl⟩⟩, Subtype.ext ?_⟩
  exact hpx

open MvPolynomial Finset in
lemma component_mul_homogeneous {K σ : Type*} [Field K]
    {f a : MvPolynomial σ K} {e q : ℕ} (hf : f.IsHomogeneous e) :
    homogeneousComponent q (f * a) = if e ≤ q then f * homogeneousComponent (q - e) a else 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent a]
  rw [mul_sum, map_sum]
  have component (i : ℕ) : homogeneousComponent q (f * homogeneousComponent i a) =
      if q = e + i then f * homogeneousComponent i a else 0 :=
    homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous i a))
  simp_rw [component]
  by_cases he : e ≤ q
  · have eq (i : ℕ) : q = e + i ↔ i = q - e := by omega
    simp_rw [eq]
    rw [Finset.sum_ite_eq', if_pos he]
    split_ifs with h
    · rfl
    · have hlt : a.totalDegree < q - e := by simp only [Finset.mem_range] at h; omega
      rw [homogeneousComponent_eq_zero (q - e) a hlt, mul_zero]
  · rw [if_neg he]
    have hne (i : ℕ) : q ≠ e + i := by omega
    simp [hne]

open MvPolynomial in
lemma homogeneous_mem_adjoin {K σ : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)}
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f p : MvPolynomial σ K} {e q : ℕ} (hf : f.IsHomogeneous e) (hp : p.IsHomogeneous q)
    (hmem : p ∈ I ⊔ Ideal.span {f}) :
    if e ≤ q then ∃ a : MvPolynomial σ K, a.IsHomogeneous (q - e) ∧ p - f * a ∈ I
    else p ∈ I := by
  obtain ⟨i, hi, b, hb, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hproj := congrArg (homogeneousComponent q) hsum
  rw [map_add, homogeneousComponent_eq_self hp, component_mul_homogeneous hf] at hproj
  by_cases he : e ≤ q
  · rw [if_pos he] at hproj ⊢
    refine ⟨homogeneousComponent (q - e) a, homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [← hproj, add_sub_cancel_right]
    exact hI i hi q
  · rw [if_neg he, add_zero] at hproj
    rw [if_neg he, ← hproj]
    exact hI i hi q

open MvPolynomial in
noncomputable def gradedMul {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) {f : MvPolynomial (Fin n) K} {e q : ℕ}
    (hf : f.IsHomogeneous e) (he : e ≤ q) : gradedPiece I (q - e) →ₗ[K] gradedPiece I q :=
  ((LinearMap.mulLeft K ((Ideal.Quotient.mkₐ K I) f)).comp (gradedPiece I (q - e)).subtype).codRestrict
    (gradedPiece I q) (by
      intro x
      obtain ⟨p, hp, hpx⟩ := x.property
      refine ⟨f * p, ?_, ?_⟩
      · change (f * p).IsHomogeneous q
        simpa only [Nat.add_sub_of_le he] using (hf.mul hp)
      · change (Ideal.Quotient.mkₐ K I) (f * p) = (Ideal.Quotient.mkₐ K I) f * x.val
        exact (map_mul _ _ _).trans (congrArg (_ * ·) hpx))

open MvPolynomial in
lemma gradedMul_injective {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) {f : MvPolynomial (Fin n) K} {e q : ℕ}
    (hf : f.IsHomogeneous e) (he : e ≤ q) (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    Function.Injective (gradedMul I hf he) := by
  apply (LinearMap.ker_eq_bot).mp
  apply bot_unique
  intro x hx
  obtain ⟨p, _, hpx⟩ := x.property
  have hz : (Ideal.Quotient.mk I) (f * p) = 0 := by
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    change (Ideal.Quotient.mk I) f * x.val = 0 at h
    change (Ideal.Quotient.mk I) p = x.val at hpx
    rw [map_mul, hpx]
    exact h
  have hm := hreg p (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact (Submodule.mem_bot _).mpr (Subtype.ext (hpx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm)))

open MvPolynomial in
lemma finrank_adjoin {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f : MvPolynomial (Fin n) K} {e q : ℕ} (hf : f.IsHomogeneous e)
    (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    Module.finrank K (gradedPiece (I ⊔ Ideal.span {f}) q) +
      (if e ≤ q then Module.finrank K (gradedPiece I (q - e)) else 0) =
        Module.finrank K (gradedPiece I q) := by
  classical
  let J := I ⊔ Ideal.span {f}
  let π := gradedQuotientMap (show I ≤ J from le_sup_left) q
  have hπ : Function.Surjective π := gradedQuotientMap_surjective le_sup_left q
  let : Module.Finite K (gradedPiece I q) :=
    Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg (Fin n) K q).map (Ideal.Quotient.mkₐ K I).toLinearMap)
  have dim := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at dim
  have kernel_rep {x : gradedPiece I q} (hx : x ∈ LinearMap.ker π) :
      ∃ p : MvPolynomial (Fin n) K, p.IsHomogeneous q ∧
        (Ideal.Quotient.mkₐ K I) p = x.val ∧ p ∈ J := by
    obtain ⟨p, hp, hpx⟩ := x.property
    refine ⟨p, hp, hpx, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    change (Ideal.Quotient.factorₐ K (show I ≤ J from le_sup_left)) x.val = 0 at h
    rw [← hpx] at h
    exact h
  by_cases he : e ≤ q
  · let m := gradedMul I hf he
    have hrange : LinearMap.range m = LinearMap.ker π := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨p, _, hpy⟩ := y.property
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        change (Ideal.Quotient.factorₐ K (show I ≤ J from le_sup_left))
          ((Ideal.Quotient.mkₐ K I) f * y.val) = 0
        change (Ideal.Quotient.mkₐ K I) p = y.val at hpy
        rw [← hpy, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          ((show Ideal.span {f} ≤ J from le_sup_right) (Ideal.mem_span_singleton.mpr ⟨p, rfl⟩))
      · intro hx
        obtain ⟨p, hp, hpx, hmem⟩ := kernel_rep hx
        obtain ⟨a, ha, hdiff⟩ := by
          simpa only [if_pos he] using homogeneous_mem_adjoin hI hf hp hmem
        refine ⟨⟨(Ideal.Quotient.mkₐ K I) a, ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
        change (Ideal.Quotient.mkₐ K I) f * (Ideal.Quotient.mkₐ K I) a = x.val
        rw [← map_mul, ← hpx]
        exact (Ideal.Quotient.eq.2 hdiff).symm
    rw [← hrange, LinearMap.finrank_range_of_inj (gradedMul_injective I hf he hreg)] at dim
    simpa only [if_pos he] using dim
  · have hker : LinearMap.ker π = ⊥ := by
      apply bot_unique
      intro x hx
      obtain ⟨p, hp, hpx, hmem⟩ := kernel_rep hx
      have hpI : p ∈ I := by simpa only [if_neg he] using homogeneous_mem_adjoin hI hf hp hmem
      exact (Submodule.mem_bot _).mpr (Subtype.ext (hpx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hpI)))
    rw [hker, finrank_bot] at dim
    simpa only [if_neg he] using dim

open MvPolynomial in
lemma homogeneous_adjoin {K σ : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f : MvPolynomial σ K} {e : ℕ} (hf : f.IsHomogeneous e) :
    ∀ a ∈ I ⊔ Ideal.span {f}, ∀ q : ℕ, homogeneousComponent q a ∈ I ⊔ Ideal.span {f} := by
  intro a ha q
  obtain ⟨i, hi, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [map_add, component_mul_homogeneous hf]
  apply Ideal.add_mem _
  · exact (show I ≤ I ⊔ Ideal.span {f} from le_sup_left) (hI i hi q)
  · split_ifs
    · exact (show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right)
        (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
    · exact Ideal.zero_mem _

open scoped PowerSeries in
noncomputable def hilbertSeries {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : ℤ⟦X⟧ :=
  PowerSeries.mk fun q => (Module.finrank K (gradedPiece I q) : ℤ)

open MvPolynomial PowerSeries
open scoped PowerSeries

lemma hilbertSeries_adjoin {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f : MvPolynomial (Fin n) K} {e : ℕ} (hf : f.IsHomogeneous e)
    (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    hilbertSeries (I ⊔ Ideal.span {f}) = (1 - PowerSeries.X ^ e) * hilbertSeries I := by
  ext q
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [hilbertSeries, coeff_mk]
  have dim := finrank_adjoin I hI (q := q) hf hreg
  split_ifs at dim ⊢ <;> omega

@[simp] lemma prefixIdeal_zero {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K) :
    prefixIdeal I f 0 = I := by simp [prefixIdeal]

lemma prefixIdeal_succ {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K)
    (j : ℕ) (hj : j < d) :
    prefixIdeal I f (j + 1) = prefixIdeal I f j ⊔ Ideal.span {f ⟨j, hj⟩} := by
  have split : {a | ∃ i : Fin d, i.val < j + 1 ∧ a = f i} =
      {a | ∃ i : Fin d, i.val < j ∧ a = f i} ∪ {f ⟨j, hj⟩} := by
    ext a
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (congrArg f (Fin.ext h))
    · rintro (⟨i, hi, rfl⟩ | ha)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, ha⟩
  rw [prefixIdeal, prefixIdeal, split, Ideal.span_union, sup_assoc]

open scoped BigOperators in
lemma hilbertSeries_prefix {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K)
    (degree : ℕ → ℕ)
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    (hf : ∀ i : Fin d, (f i).IsHomogeneous (degree i.val))
    (hreg : ∀ i (a : MvPolynomial (Fin n) K),
      f i * a ∈ prefixIdeal I f i.val → a ∈ prefixIdeal I f i.val)
    (j : ℕ) (hj : j ≤ d) :
    (∀ a ∈ prefixIdeal I f j, ∀ q : ℕ, homogeneousComponent q a ∈ prefixIdeal I f j) ∧
      hilbertSeries (prefixIdeal I f j) =
        (∏ i ∈ Finset.range j, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ degree i)) * hilbertSeries I := by
  induction j with
  | zero => simpa using hI
  | succ j ih =>
    have hjd : j < d := Nat.lt_of_succ_le hj
    obtain ⟨hprev, hseries⟩ := ih (Nat.le_of_lt hjd)
    let i : Fin d := ⟨j, hjd⟩
    rw [prefixIdeal_succ I f j hjd]
    refine ⟨homogeneous_adjoin hprev (hf i), ?_⟩
    rw [hilbertSeries_adjoin _ hprev (hf i) (hreg i), hseries, Finset.prod_range_succ]
    change (1 - (PowerSeries.X : ℤ⟦X⟧) ^ degree j) * _ = _
    ring

open scoped BigOperators in
lemma coeff_one_sub_X_pow (d j : ℕ) :
    PowerSeries.coeff j ((1 - (PowerSeries.X : ℤ⟦X⟧)) ^ d) =
      (-1 : ℤ) ^ j * (d.choose j : ℤ) := by
  classical
  have expansion : (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ d =
      ∑ k ∈ Finset.range (d + 1), PowerSeries.C ((-1 : ℤ) ^ k * (d.choose k : ℤ)) *
        (PowerSeries.X : ℤ⟦X⟧) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [← neg_one_mul (PowerSeries.X : ℤ⟦X⟧), mul_pow]
    simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    ac_rfl
  rw [expansion, map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · have hlt : d < j := by simp only [Finset.mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

open scoped BigOperators in
lemma coe_numerator_eq {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (h : Polynomial ℤ)
    (hcoeff : ∀ q : ℕ, h.coeff q =
      ∑ j ∈ Finset.Icc 0 (min d q),
        (-1 : ℤ) ^ j * (d.choose j : ℤ) * (Module.finrank K (gradedPiece I (q - j)) : ℤ)) :
    (h : ℤ⟦X⟧) = (1 - PowerSeries.X) ^ d * hilbertSeries I := by
  ext q
  rw [Polynomial.coeff_coe, hcoeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_sub_X_pow, hilbertSeries, PowerSeries.coeff_mk]
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)))
  · intro j hj hn
    have hq : j ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hd : d < j := by
      have hn' : ¬ j ≤ min d q := fun hle => hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩)
      omega
    simp [Nat.choose_eq_zero_of_lt hd]

open scoped BigOperators in
noncomputable def regularFactor (degree : ℕ → ℕ) (d : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range d, ∑ k ∈ Finset.range (degree i), (Polynomial.X : Polynomial ℤ) ^ k

open scoped BigOperators in
lemma regularFactor_monic (degree : ℕ → ℕ) (d : ℕ) (hd : ∀ i < d, 0 < degree i) :
    (regularFactor degree d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i hi =>
    Polynomial.monic_geom_sum_X (Nat.ne_of_gt (hd i (Finset.mem_range.mp hi)))

open scoped BigOperators in
lemma regularFactor_mul (degree : ℕ → ℕ) (d : ℕ) :
    (regularFactor degree d : ℤ⟦X⟧) * (1 - PowerSeries.X) ^ d =
      ∏ i ∈ Finset.range d, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ degree i) := by
  have coeFactor : (regularFactor degree d : ℤ⟦X⟧) =
      ∏ i ∈ Finset.range d, ∑ k ∈ Finset.range (degree i), (PowerSeries.X : ℤ⟦X⟧) ^ k := by
    change Polynomial.coeToPowerSeries.ringHom (regularFactor degree d) = _
    simp [regularFactor, map_prod, map_sum]
  have hprod : (∏ _i ∈ Finset.range d, (1 - (PowerSeries.X : ℤ⟦X⟧))) =
      (1 - PowerSeries.X) ^ d := by simp
  rw [coeFactor, ← hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => geom_sum_mul_neg _ (degree i)

open scoped BigOperators in
lemma hilbertSeries_reduction_eq {K : Type*} [Field K] {n d : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} {h : Polynomial ℤ} {degree : ℕ → ℕ}
    (hnumerator : (h : ℤ⟦X⟧) = (1 - PowerSeries.X) ^ d * hilbertSeries I)
    (hreduction : hilbertSeries J =
      (∏ i ∈ Finset.range d, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ degree i)) * hilbertSeries I) :
    hilbertSeries J = (regularFactor degree d * h : Polynomial ℤ) := by
  rw [hreduction, ← regularFactor_mul, mul_assoc, ← hnumerator, Polynomial.coe_mul]

lemma finrank_top_gradedPiece {K : Type*} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) (s : ℕ) (p : Polynomial ℤ) (hp : p.Monic)
    (hs : gradedPiece J s ≠ ⊥) (habove : ∀ j, s < j → gradedPiece J j = ⊥)
    (hseries : hilbertSeries J = (p : ℤ⟦X⟧)) : Module.finrank K (gradedPiece J s) = 1 := by
  have coeff_eq (q : ℕ) : p.coeff q = (Module.finrank K (gradedPiece J q) : ℤ) := by
    rw [← Polynomial.coeff_coe, ← hseries, hilbertSeries, PowerSeries.coeff_mk]
  have hdeg : p.natDegree ≤ s := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [coeff_eq, habove j hj, finrank_bot, Nat.cast_zero]
  let : Module.Finite K (gradedPiece J s) :=
    Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg (Fin n) K s).map (Ideal.Quotient.mkₐ K J).toLinearMap)
  have hsd : s ≤ p.natDegree := by
    by_contra! hlt
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [coeff_eq] at hz
    exact hs (Submodule.finrank_eq_zero.mp (by exact_mod_cast hz))
  rw [← Nat.le_antisymm hdeg hsd]
  have htop := coeff_eq p.natDegree
  rw [hp.coeff_natDegree] at htop
  exact_mod_cast htop.symm

end ArtinianHilbert

open ArtinianHilbert OMA.S_mo_498219 in
theorem OMA.solution : type_of% @OMA.S_mo_498219.main := by
  classical
  intro K _ n d I h f hproper hhom hregular hcoeff hsym hlevel
  obtain ⟨hdegrees, hreg, _⟩ := hregular
  choose deg hpos hdeg using hdegrees
  let degree (j : ℕ) := if hj : j < d then deg ⟨j, hj⟩ else 1
  have hdf (i : Fin d) : (f i).IsHomogeneous (degree i.val) := by
    simpa [degree, i.isLt] using hdeg i
  have hdp (i : ℕ) (hi : i < d) : 0 < degree i := by
    simpa [degree, hi] using hpos ⟨i, hi⟩
  have hn := coe_numerator_eq (d := d) I h hcoeff
  have hr := (hilbertSeries_prefix I f degree hhom hdf hreg d le_rfl).2
  have hseries := hilbertSeries_reduction_eq hn hr
  have hzero : h.coeff 0 = 1 := by
    calc
      h.coeff 0 = (Module.finrank K (gradedPiece I 0) : ℤ) := by simpa using hcoeff 0
      _ = 1 := by exact_mod_cast finrank_gradedPiece_zero I hproper
  have hmonic : h.Monic := by
    change h.leadingCoeff = 1
    rw [← Polynomial.coeff_natDegree, hsym h.natDegree le_rfl, Nat.sub_self, hzero]
  obtain ⟨s, hs, habove, hsocle⟩ := hlevel
  rw [hsocle]
  exact finrank_top_gradedPiece _ s _ ((regularFactor_monic degree d hdp).mul hmonic)
    hs habove hseries

import OMAStatements.S_mo_131040

open scoped BigOperators
open OMA.S_mo_131040

namespace OMA_mo_131040_Proof

variable {n : ℕ}

/-! ### Section 1: Basic properties of `toReal`, `IsPrimitive`, `coneSet`, and `IsSimplicialCone` -/

lemma toReal_zero : toReal (0 : Fin n → ℤ) = 0 := by
  ext i; simp [toReal]

lemma toReal_add (x y : Fin n → ℤ) : toReal (x + y) = toReal x + toReal y := by
  ext i; simp [toReal]

lemma toReal_sub (x y : Fin n → ℤ) : toReal (x - y) = toReal x - toReal y := by
  ext i; simp [toReal]

lemma toReal_neg (x : Fin n → ℤ) : toReal (-x) = -toReal x := by
  ext i; simp [toReal]

lemma toReal_smul_int (a : ℤ) (x : Fin n → ℤ) : toReal (a • x) = (a : ℝ) • toReal x := by
  ext i; simp [toReal, Pi.smul_apply]

lemma toReal_smul_nat (m : ℕ) (x : Fin n → ℤ) : toReal (m • x) = (m : ℝ) • toReal x := by
  ext i; simp [toReal, Pi.smul_apply]

lemma toReal_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℤ)) :
    toReal (∑ i ∈ s, f i) = ∑ i ∈ s, toReal (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [toReal_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, toReal_add, ih]

lemma toReal_injective : Function.Injective (@toReal n) := by
  intro x y h
  ext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast hi

lemma toReal_eq_zero_iff (x : Fin n → ℤ) : toReal x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact toReal_injective (h.trans toReal_zero.symm)
  · rintro rfl; exact toReal_zero

/-- L1 norm of a lattice vector, used for well-founded extraction of primitive generators. -/
def l1Norm (w : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (w i).natAbs

lemma l1Norm_pos_of_ne_zero {w : Fin n → ℤ} (hw : w ≠ 0) : 0 < l1Norm w := by
  have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hpos : 0 < (w i).natAbs := Int.natAbs_pos.mpr hi
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => (w j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

lemma l1Norm_smul (m : ℕ) (w : Fin n → ℤ) : l1Norm ((m : ℤ) • w) = m * l1Norm w := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Finset.mul_sum]

lemma exists_primitive_generator :
    ∀ (w : Fin n → ℤ), w ≠ 0 →
      ∃ (m : ℕ) (v : Fin n → ℤ), 1 ≤ m ∧ IsPrimitive v ∧ w = (m : ℤ) • v := by
  intro w
  induction hN : l1Norm w using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    intro hw
    by_cases hprim : IsPrimitive w
    · exact ⟨1, w, le_rfl, hprim, by simp⟩
    · simp only [IsPrimitive, hw, ne_eq, not_false_eq_true, true_and, not_forall] at hprim
      rcases hprim with ⟨m, w', hmw, hm1⟩
      have hm0 : m ≠ 0 := by
        intro h0
        subst h0
        simp at hmw
        exact hw hmw
      have hm2 : 2 ≤ m := by omega
      have hw' : w' ≠ 0 := by
        intro h0
        subst h0
        simp at hmw
        exact hw hmw
      have hpos' : 0 < l1Norm w' := l1Norm_pos_of_ne_zero hw'
      have hlt : l1Norm w' < k := by
        rw [← hN, hmw, l1Norm_smul]
        nlinarith
      rcases ih (l1Norm w') hlt w' rfl hw' with ⟨m', v, hm'1, hvprim, hw'eq⟩
      refine ⟨m * m', v, ?_, hvprim, ?_⟩
      · nlinarith
      · rw [hmw, hw'eq, Nat.cast_mul, mul_smul]

lemma coneSet_mono {τ σ : Finset (Fin n → ℤ)} (h : τ ⊆ σ) : coneSet τ ⊆ coneSet σ := by
  rintro x ⟨c, hc, rfl⟩
  classical
  refine ⟨fun u => if u ∈ τ then c u else 0, ?_, ?_⟩
  · intro u _
    dsimp only
    split_ifs with hu
    · exact hc u hu
    · exact le_rfl
  · rw [← Finset.sum_subset h]
    · exact Finset.sum_congr rfl fun u hu => by simp [hu]
    · intro u _ hu; simp [hu]

lemma zero_mem_coneSet (σ : Finset (Fin n → ℤ)) : (0 : Fin n → ℝ) ∈ coneSet σ :=
  ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩

lemma mem_coneSet_self {σ : Finset (Fin n → ℤ)} {u : Fin n → ℤ} (hu : u ∈ σ) :
    toReal u ∈ coneSet σ := by
  classical
  refine ⟨fun w => if w = u then 1 else 0, ?_, ?_⟩
  · intro w _; dsimp only; split_ifs <;> norm_num
  · simp [hu]

lemma coneSet_empty : coneSet (∅ : Finset (Fin n → ℤ)) = {0} := by
  ext x
  simp [coneSet]

lemma coneSet_add {σ : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
    (hx : x ∈ coneSet σ) (hy : y ∈ coneSet σ) : x + y ∈ coneSet σ := by
  rcases hx with ⟨cx, hcx, rfl⟩
  rcases hy with ⟨cy, hcy, rfl⟩
  refine ⟨fun u => cx u + cy u, fun u hu => add_nonneg (hcx u hu) (hcy u hu), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => (add_smul _ _ _).symm

lemma coneSet_smul {σ : Finset (Fin n → ℤ)} {x : Fin n → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hx : x ∈ coneSet σ) : a • x ∈ coneSet σ := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun u => a * c u, fun u hu => mul_nonneg ha (hc u hu), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [mul_smul]

lemma isSimplicialCone_mono {τ σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) (h : τ ⊆ σ) :
    IsSimplicialCone τ := by
  refine ⟨fun u hu => hσ.1 u (h hu), ?_⟩
  let f : ↥τ → ↥σ := fun u => ⟨u.1, h u.2⟩
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun z : ↥σ => z.1) hab)
  exact hσ.2.comp f hinj

lemma linear_comb_eq_iff {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {c₁ c₂ : (Fin n → ℤ) → ℝ}
    (heq : ∑ u ∈ σ, c₁ u • toReal u = ∑ u ∈ σ, c₂ u • toReal u) :
    ∀ u ∈ σ, c₁ u = c₂ u := by
  have hzero : ∑ u : σ, (c₁ u.1 - c₂ u.1) • toReal u.1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    have h1 : ∑ u : σ, c₁ u.1 • toReal u.1 = ∑ u ∈ σ, c₁ u • toReal u :=
      Finset.sum_coe_sort σ (fun u => c₁ u • toReal u)
    have h2 : ∑ u : σ, c₂ u.1 • toReal u.1 = ∑ u ∈ σ, c₂ u • toReal u :=
      Finset.sum_coe_sort σ (fun u => c₂ u • toReal u)
    rw [h1, h2, heq, sub_self]
  have hcoeff := (Fintype.linearIndependent_iff.mp hσ.2) (fun u : σ => c₁ u.1 - c₂ u.1) hzero
  intro u hu
  have := hcoeff ⟨u, hu⟩
  linarith

lemma linear_comb_eq_zero {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {c : (Fin n → ℤ) → ℝ} (heq : ∑ u ∈ σ, c u • toReal u = 0) :
    ∀ u ∈ σ, c u = 0 := by
  have h2 : ∑ u ∈ σ, c u • toReal u = ∑ u ∈ σ, (0 : ℝ) • toReal u := by simp [heq]
  exact linear_comb_eq_iff hσ h2

/-! ### Section 2: Lattice groups `N_σ`, `L(σ)`, `ConeGroup σ`, multiplicity, and smoothness -/

/-- The `ℝ`-linear span of a cone `σ`. -/
def coneSpan (σ : Finset (Fin n → ℤ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (toReal '' (σ : Set (Fin n → ℤ)))

lemma mem_coneSpan_iff (σ : Finset (Fin n → ℤ)) (x : Fin n → ℝ) :
    x ∈ coneSpan σ ↔ ∃ c : (Fin n → ℤ) → ℝ, x = ∑ u ∈ σ, c u • toReal u := by
  classical
  constructor
  · intro hx
    have himg : (toReal '' (σ : Set (Fin n → ℤ))) = ((σ.image toReal : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      simp
    rw [coneSpan, himg, Submodule.mem_span_finset] at hx
    rcases hx with ⟨f, _, hf⟩
    refine ⟨fun u => f (toReal u), ?_⟩
    rw [← hf, Finset.sum_image (fun a _ b _ hab => toReal_injective hab)]
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨u, hu, rfl⟩

/-- The lattice `N_σ = ℤ^n ∩ span_ℝ(σ)`. -/
def coneLatN (σ : Finset (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | toReal v ∈ coneSpan σ}
  add_mem' {a b} ha hb := by
    show toReal (a + b) ∈ coneSpan σ
    rw [toReal_add]
    exact (coneSpan σ).add_mem ha hb
  zero_mem' := by
    show toReal 0 ∈ coneSpan σ
    rw [toReal_zero]
    exact (coneSpan σ).zero_mem
  neg_mem' {a} ha := by
    show toReal (-a) ∈ coneSpan σ
    rw [toReal_neg]
    exact (coneSpan σ).neg_mem ha

lemma mem_coneLatN_iff (σ : Finset (Fin n → ℤ)) (v : Fin n → ℤ) :
    v ∈ coneLatN σ ↔ toReal v ∈ coneSpan σ := Iff.rfl

/-- The sublattice `L(σ) = ℤ σ ⊆ ℤ^n` generated by the ray generators of `σ`. -/
def coneLatL (σ : Finset (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {v | ∃ a : (Fin n → ℤ) → ℤ, v = ∑ u ∈ σ, a u • u}
  add_mem' {x y} hx hy := by
    rcases hx with ⟨ax, rfl⟩
    rcases hy with ⟨ay, rfl⟩
    refine ⟨fun u => ax u + ay u, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (add_zsmul _ _ _).symm
  zero_mem' := ⟨fun _ => 0, by simp⟩
  neg_mem' {x} hx := by
    rcases hx with ⟨a, rfl⟩
    refine ⟨fun u => -a u, ?_⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp

lemma coneLatL_le_coneLatN (σ : Finset (Fin n → ℤ)) : coneLatL σ ≤ coneLatN σ := by
  rintro x ⟨a, rfl⟩
  rw [mem_coneLatN_iff, mem_coneSpan_iff]
  refine ⟨fun u => (a u : ℝ), ?_⟩
  rw [toReal_sum]
  exact Finset.sum_congr rfl fun u _ => toReal_smul_int _ _

lemma mem_coneLatL_self {σ : Finset (Fin n → ℤ)} {u : Fin n → ℤ} (hu : u ∈ σ) :
    u ∈ coneLatL σ := by
  classical
  refine ⟨fun w => if w = u then 1 else 0, ?_⟩
  simp [hu]

lemma mem_coneLatN_self {σ : Finset (Fin n → ℤ)} {u : Fin n → ℤ} (hu : u ∈ σ) :
    u ∈ coneLatN σ :=
  coneLatL_le_coneLatN σ (mem_coneLatL_self hu)

/-- `L(σ)` viewed as an additive subgroup of `N_σ`. -/
def coneSubL (σ : Finset (Fin n → ℤ)) : AddSubgroup (coneLatN σ) :=
  (coneLatL σ).addSubgroupOf (coneLatN σ)

/-- The finite abelian orbifold group `G(σ) = N_σ / L(σ)`. -/
abbrev ConeGroup (σ : Finset (Fin n → ℤ)) :=
  (coneLatN σ) ⧸ (coneSubL σ)

/-- Non-dependent coordinates of `x` with respect to `σ` (zero if `x ∉ coneSpan σ` or `u ∉ σ`). -/
noncomputable def coneCoord (σ : Finset (Fin n → ℤ)) (x : Fin n → ℝ) : (Fin n → ℤ) → ℝ := by
  classical
  exact if hx : x ∈ coneSpan σ then
    fun u => if u ∈ σ then Classical.choose ((mem_coneSpan_iff σ x).mp hx) u else 0
  else
    fun _ => 0

lemma coneCoord_sum {σ : Finset (Fin n → ℤ)} {x : Fin n → ℝ} (hx : x ∈ coneSpan σ) :
    ∑ u ∈ σ, coneCoord σ x u • toReal u = x := by
  classical
  have hc := Classical.choose_spec ((mem_coneSpan_iff σ x).mp hx)
  calc ∑ u ∈ σ, coneCoord σ x u • toReal u
      = ∑ u ∈ σ, Classical.choose ((mem_coneSpan_iff σ x).mp hx) u • toReal u :=
        Finset.sum_congr rfl fun u hu => by simp [coneCoord, hx, hu]
    _ = x := hc.symm

lemma coneCoord_unique {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {x : Fin n → ℝ} (c : (Fin n → ℤ) → ℝ)
    (hc : x = ∑ u ∈ σ, c u • toReal u) :
    ∀ u ∈ σ, coneCoord σ x u = c u := by
  have hx : x ∈ coneSpan σ := (mem_coneSpan_iff σ x).mpr ⟨c, hc⟩
  exact linear_comb_eq_iff hσ ((coneCoord_sum hx).trans hc)

lemma coneCoord_add {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {x y : Fin n → ℝ} (hx : x ∈ coneSpan σ) (hy : y ∈ coneSpan σ)
    {u : Fin n → ℤ} (hu : u ∈ σ) :
    coneCoord σ (x + y) u = coneCoord σ x u + coneCoord σ y u := by
  refine coneCoord_unique hσ (fun w => coneCoord σ x w + coneCoord σ y w) ?_ u hu
  conv_lhs => rw [← coneCoord_sum hx, ← coneCoord_sum hy]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => (add_smul _ _ _).symm

lemma coneCoord_sub {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {x y : Fin n → ℝ} (hx : x ∈ coneSpan σ) (hy : y ∈ coneSpan σ)
    {u : Fin n → ℤ} (hu : u ∈ σ) :
    coneCoord σ (x - y) u = coneCoord σ x u - coneCoord σ y u := by
  refine coneCoord_unique hσ (fun w => coneCoord σ x w - coneCoord σ y w) ?_ u hu
  conv_lhs => rw [← coneCoord_sum hx, ← coneCoord_sum hy]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => (sub_smul _ _ _).symm

lemma coneCoord_smul {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    (a : ℝ) {x : Fin n → ℝ} (hx : x ∈ coneSpan σ)
    {u : Fin n → ℤ} (hu : u ∈ σ) :
    coneCoord σ (a • x) u = a * coneCoord σ x u := by
  refine coneCoord_unique hσ (fun w => a * coneCoord σ x w) ?_ u hu
  conv_lhs => rw [← coneCoord_sum hx]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [mul_smul]

lemma mem_coneLatL_iff_int_coords {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    (x : coneLatN σ) :
    x ∈ coneSubL σ ↔ ∀ u ∈ σ, ∃ a : ℤ, coneCoord σ (toReal x.1) u = (a : ℝ) := by
  constructor
  · rintro ⟨a, ha⟩ u hu
    have ha' : x.1 = ∑ w ∈ σ, a w • w := ha
    refine ⟨a u, ?_⟩
    refine coneCoord_unique hσ (fun w => (a w : ℝ)) ?_ u hu
    rw [ha', toReal_sum]
    exact Finset.sum_congr rfl fun w _ => toReal_smul_int _ _
  · intro h
    classical
    refine ⟨fun u => if hu : u ∈ σ then Classical.choose (h u hu) else 0, ?_⟩
    apply toReal_injective
    rw [toReal_sum]
    have hsum : toReal x.1 = ∑ u ∈ σ, coneCoord σ (toReal x.1) u • toReal u :=
      (coneCoord_sum x.2).symm
    change toReal x.1 = _
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [toReal_smul_int]
    simp only [hu, ↓reduceDIte]
    rw [← Classical.choose_spec (h u hu)]

/-- Reduction of `x ∈ N_σ` modulo `L(σ)` into the fundamental half-open parallelotope `P_σ ∩ ℤ^n`. -/
noncomputable def reduceToParallelotope (σ : Finset (Fin n → ℤ)) (x : coneLatN σ) :
    Fin n → ℤ :=
  x.1 - ∑ u ∈ σ, ⌊coneCoord σ (toReal x.1) u⌋ • u

lemma reduceToParallelotope_mem {σ : Finset (Fin n → ℤ)} (x : coneLatN σ) :
    reduceToParallelotope σ x ∈ parallelotopeLatticePoints σ := by
  refine ⟨fun u => Int.fract (coneCoord σ (toReal x.1) u),
    fun u _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  simp only [reduceToParallelotope, toReal_sub, toReal_sum, toReal_smul_int]
  have hsum : toReal x.1 = ∑ u ∈ σ, coneCoord σ (toReal x.1) u • toReal u :=
    (coneCoord_sum x.2).symm
  conv_lhs => lhs; rw [hsum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← sub_smul, Int.fract]

lemma reduceToParallelotope_sub_mem_L {σ : Finset (Fin n → ℤ)} (x : coneLatN σ) :
    x.1 - reduceToParallelotope σ x ∈ coneLatL σ := by
  refine ⟨fun u => ⌊coneCoord σ (toReal x.1) u⌋, ?_⟩
  simp [reduceToParallelotope]

lemma reduceToParallelotope_eq_iff {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    (x y : coneLatN σ) :
    reduceToParallelotope σ x = reduceToParallelotope σ y ↔
      (x : coneLatN σ) - y ∈ coneSubL σ := by
  constructor
  · intro heq
    have hx := reduceToParallelotope_sub_mem_L x
    have hy := reduceToParallelotope_sub_mem_L y
    have hsub : x.1 - y.1 = (x.1 - reduceToParallelotope σ x) - (y.1 - reduceToParallelotope σ y) := by
      rw [heq]; abel
    change x.1 - y.1 ∈ coneLatL σ
    rw [hsub]
    exact (coneLatL σ).sub_mem hx hy
  · intro hxy
    have hcoords := (mem_coneLatL_iff_int_coords hσ (x - y)).mp hxy
    apply toReal_injective
    have hx_eq : toReal (reduceToParallelotope σ x) =
        ∑ u ∈ σ, Int.fract (coneCoord σ (toReal x.1) u) • toReal u := by
      simp only [reduceToParallelotope, toReal_sub, toReal_sum, toReal_smul_int]
      have hsum : toReal x.1 = ∑ u ∈ σ, coneCoord σ (toReal x.1) u • toReal u :=
        (coneCoord_sum x.2).symm
      conv_lhs => lhs; rw [hsum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [← sub_smul, Int.fract]
    have hy_eq : toReal (reduceToParallelotope σ y) =
        ∑ u ∈ σ, Int.fract (coneCoord σ (toReal y.1) u) • toReal u := by
      simp only [reduceToParallelotope, toReal_sub, toReal_sum, toReal_smul_int]
      have hsum : toReal y.1 = ∑ u ∈ σ, coneCoord σ (toReal y.1) u • toReal u :=
        (coneCoord_sum y.2).symm
      conv_lhs => lhs; rw [hsum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [← sub_smul, Int.fract]
    rw [hx_eq, hy_eq]
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases hcoords u hu with ⟨a, ha⟩
    have hsub : coneCoord σ (toReal x.1) u - coneCoord σ (toReal y.1) u = (a : ℝ) := by
      have h1 := coneCoord_sub hσ x.2 y.2 hu
      have h2 : toReal (x - y).1 = toReal x.1 - toReal y.1 := toReal_sub x.1 y.1
      rw [h2] at ha
      linarith
    have hxeq : coneCoord σ (toReal x.1) u = coneCoord σ (toReal y.1) u + (a : ℝ) := by
      linarith
    rw [hxeq, Int.fract_add_intCast]

/-- Bijection between the orbifold group `ConeGroup σ` and `P_σ ∩ ℤ^n`. -/
noncomputable def coneGroupEquivParallelotope {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    ConeGroup σ ≃ parallelotopeLatticePoints σ := by
  let g : ConeGroup σ → parallelotopeLatticePoints σ :=
    Quotient.lift (fun x : coneLatN σ => ⟨reduceToParallelotope σ x, reduceToParallelotope_mem x⟩)
      (by
        intro x y hrel
        apply Subtype.ext
        have hxy : -x + y ∈ coneSubL σ := (QuotientAddGroup.leftRel_apply).mp hrel
        have hxy' : x - y ∈ coneSubL σ := by
          have := (coneSubL σ).neg_mem hxy
          convert this using 1; abel
        exact (reduceToParallelotope_eq_iff hσ x y).mpr hxy')
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
    have heq : reduceToParallelotope σ x = reduceToParallelotope σ y := congrArg Subtype.val hxy
    have hsub := (reduceToParallelotope_eq_iff hσ x y).mp heq
    rw [QuotientAddGroup.eq]
    have := (coneSubL σ).neg_mem hsub
    convert this using 1; abel
  · rintro ⟨v, c, hc, hv⟩
    have hvN : v ∈ coneLatN σ := (mem_coneSpan_iff σ (toReal v)).mpr ⟨c, hv⟩
    refine ⟨QuotientAddGroup.mk ⟨v, hvN⟩, Subtype.ext ?_⟩
    show reduceToParallelotope σ ⟨v, hvN⟩ = v
    simp only [reduceToParallelotope]
    have hfl : ∑ u ∈ σ, ⌊coneCoord σ (toReal v) u⌋ • u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hcu : coneCoord σ (toReal v) u = c u := coneCoord_unique hσ c hv u hu
      rw [hcu, Int.floor_eq_zero_iff.mpr (hc u hu), zero_zsmul]
    rw [hfl, sub_zero]

lemma parallelotopeLatticePoints_finite (σ : Finset (Fin n → ℤ)) :
    (parallelotopeLatticePoints σ).Finite := by
  let B : ℤ := ∑ u ∈ σ, ∑ j : Fin n, |(u j : ℤ)|
  have hsub : parallelotopeLatticePoints σ ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-B) B) := by
    rintro v ⟨c, hc, hv⟩ i _
    have hi : (v i : ℝ) = ∑ u ∈ σ, c u * (u i : ℝ) := by
      have := congrFun hv i
      simp only [toReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    have habs : |(v i : ℝ)| ≤ (B : ℝ) := by
      rw [hi]
      calc |∑ u ∈ σ, c u * (u i : ℝ)|
          ≤ ∑ u ∈ σ, |c u * (u i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ σ, c u * |(u i : ℝ)| := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [abs_mul, abs_of_nonneg (hc u hu).1]
        _ ≤ ∑ u ∈ σ, 1 * |(u i : ℝ)| := by
            refine Finset.sum_le_sum fun u hu => ?_
            exact mul_le_mul_of_nonneg_right (hc u hu).2.le (abs_nonneg _)
        _ ≤ ∑ u ∈ σ, ∑ j : Fin n, |(u j : ℝ)| := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [one_mul]
            exact Finset.single_le_sum (f := fun j => |(u j : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        _ = (B : ℝ) := by
            simp [B, Int.cast_sum, Int.cast_abs]
    have habsZ : |v i| ≤ B := by
      have : ((|v i| : ℤ) : ℝ) ≤ (B : ℝ) := by simpa [Int.cast_abs] using habs
      exact_mod_cast this
    exact abs_le.mp habsZ
  exact (Set.Finite.pi fun _ => Set.finite_Icc (-B) B).subset hsub

lemma coneGroup_finite {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    Finite (ConeGroup σ) := by
  have : Finite (parallelotopeLatticePoints σ) := (parallelotopeLatticePoints_finite σ).to_subtype
  exact Finite.of_equiv _ (coneGroupEquivParallelotope hσ).symm

lemma coneMult_eq_natCard {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    coneMult σ = Nat.card (ConeGroup σ) := by
  rw [coneMult, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (coneGroupEquivParallelotope hσ)).symm

lemma coneMult_pos {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    0 < coneMult σ := by
  rw [coneMult_eq_natCard hσ]
  have := coneGroup_finite hσ
  exact Nat.card_pos

lemma coneMult_empty : coneMult (∅ : Finset (Fin n → ℤ)) = 1 := by
  have h : parallelotopeLatticePoints (∅ : Finset (Fin n → ℤ)) = {0} := by
    ext v
    simp [parallelotopeLatticePoints, parallelotope, toReal_eq_zero_iff]
  rw [coneMult, h, Set.ncard_singleton]

lemma coneMult_singleton {u : Fin n → ℤ} (hu : IsPrimitive u) :
    coneMult ({u} : Finset (Fin n → ℤ)) = 1 := by
  have h : parallelotopeLatticePoints ({u} : Finset (Fin n → ℤ)) = {0} := by
    ext v
    simp only [parallelotopeLatticePoints, parallelotope, Set.mem_ofPred_eq, Finset.mem_singleton,
      forall_eq, Finset.sum_singleton, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, ⟨hc0, hc1⟩, hv⟩
      by_contra hv0
      have hcpos : 0 < c u := by
        by_contra hle
        have hcz : c u = 0 := le_antisymm (not_lt.mp hle) hc0
        rw [hcz, zero_smul] at hv
        exact hv0 ((toReal_eq_zero_iff v).mp hv)
      have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu.1 (funext hall)
      have hvi : (v i : ℝ) = c u * (u i : ℝ) := by
        have := congrFun hv i; simpa [toReal] using this
      have hvi_ne : v i ≠ 0 := by
        intro h0
        have : c u * (u i : ℝ) = 0 := by rw [← hvi, h0]; simp
        rcases mul_eq_zero.mp this with h1 | h2
        · linarith
        · exact hi (by exact_mod_cast h2)
      have hratio : ∀ j : Fin n, v j * u i = v i * u j := by
        intro j
        have hvj : (v j : ℝ) = c u * (u j : ℝ) := by
          have := congrFun hv j; simpa [toReal] using this
        have hR : ((v j * u i : ℤ) : ℝ) = ((v i * u j : ℤ) : ℝ) := by
          push_cast; rw [hvj, hvi]; ring
        exact_mod_cast hR
      have hlt_abs : (v i).natAbs < (u i).natAbs := by
        have hR : |(v i : ℝ)| < |(u i : ℝ)| := by
          rw [hvi, abs_mul, abs_of_pos hcpos]
          have hui_pos : 0 < |(u i : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hi)
          nlinarith
        have hR' : ((v i).natAbs : ℝ) < ((u i).natAbs : ℝ) := by
          rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
               ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        exact_mod_cast hR'
      let g := Nat.gcd (v i).natAbs (u i).natAbs
      let p := (v i).natAbs / g
      let q := (u i).natAbs / g
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hi)
      have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
      have hp_mul : p * g = (v i).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hq_mul : q * g = (u i).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hp_pos : 0 < p := by
        have hv_pos : 0 < (v i).natAbs := Int.natAbs_pos.mpr hvi_ne
        nlinarith
      have hp_lt_q : p < q := by nlinarith
      have hq_gt_one : 1 < q := by omega
      have hq_dvd_u : ∀ j : Fin n, (q : ℤ) ∣ u j := by
        intro j
        have h1 : (v j).natAbs * (u i).natAbs = (v i).natAbs * (u j).natAbs := by
          have := congrArg Int.natAbs (hratio j)
          simpa [Int.natAbs_mul] using this
        have h2 : (v j).natAbs * q = p * (u j).natAbs := by
          have h3 : (v j).natAbs * q * g = p * (u j).natAbs * g := by
            calc (v j).natAbs * q * g = (v j).natAbs * (q * g) := by ring
              _ = (v j).natAbs * (u i).natAbs := by rw [hq_mul]
              _ = (v i).natAbs * (u j).natAbs := h1
              _ = (p * g) * (u j).natAbs := by rw [hp_mul]
              _ = p * (u j).natAbs * g := by ring
          exact Nat.eq_of_mul_eq_mul_right hg_pos h3
        have hq_dvd_nat : q ∣ (u j).natAbs := by
          have hq_dvd_prod : q ∣ p * (u j).natAbs := ⟨(v j).natAbs, by linarith⟩
          exact hcop.symm.dvd_of_dvd_mul_left hq_dvd_prod
        exact Int.natCast_dvd.mpr hq_dvd_nat
      have hu_eq : u = (q : ℤ) • (fun j => u j / (q : ℤ)) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (hq_dvd_u j)).symm
      have hq1 := hu.2 q (fun j => u j / (q : ℤ)) hu_eq
      omega
    · rintro rfl
      exact ⟨fun _ => 0, ⟨le_rfl, zero_lt_one⟩, by simp [toReal_zero]⟩
  rw [coneMult, h, Set.ncard_singleton]

/-- A simplicial cone with `coneMult σ = 1` is smooth (extends to a `ℤ`-basis of `ℤ^n`). -/
lemma isSmoothCone_of_coneMult_eq_one {σ : Finset (Fin n → ℤ)}
    (hσ : IsSimplicialCone σ) (hmult : coneMult σ = 1) : IsSmoothCone σ := by
  refine ⟨hσ, ?_⟩
  have := coneGroup_finite hσ
  have hcard1 : Nat.card (ConeGroup σ) = 1 := by rw [← coneMult_eq_natCard hσ, hmult]
  have hsub : Subsingleton (ConeGroup σ) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  have hN_eq_L : ∀ x : Fin n → ℤ, x ∈ coneLatN σ → x ∈ coneLatL σ := by
    intro x hx
    have hq : (QuotientAddGroup.mk ⟨x, hx⟩ : ConeGroup σ) = 0 := Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : coneLatN σ)).mp hq
  -- View `L(σ)` as a `ℤ`-submodule of `ℤ^n`.
  let L : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (σ : Set (Fin n → ℤ))
  have hmemL : ∀ x : Fin n → ℤ, x ∈ L ↔ x ∈ coneLatL σ := by
    intro x
    constructor
    · intro hx
      rw [Submodule.mem_span_finset] at hx
      rcases hx with ⟨a, _, ha⟩
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span hu)
  -- The quotient `Q = (Fin n → ℤ) ⧸ L` is torsion-free over `ℤ`, hence free!
  let Q := (Fin n → ℤ) ⧸ L
  have htf : Module.IsTorsionFree ℤ Q := Module.IsTorsionFree.of_smul_eq_zero fun {a q} haq => by
    rcases Submodule.Quotient.mk_surjective L q with ⟨x, rfl⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at haq
      have hxN : x ∈ coneLatN σ := by
        have haxN : a • x ∈ coneLatN σ := coneLatL_le_coneLatN σ ((hmemL _).mp haq)
        have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
        have h1 : (a : ℝ) • toReal x ∈ coneSpan σ := by
          rw [← toReal_smul_int]; exact haxN
        have h2 := (coneSpan σ).smul_mem (a : ℝ)⁻¹ h1
        rwa [inv_smul_smul₀ haR] at h2
      rw [Submodule.Quotient.mk_eq_zero, hmemL]
      exact hN_eq_L x hxN
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  -- Build a `ℤ`-basis of `Q` and a linear section `s : Q →ₗ[ℤ] (Fin n → ℤ)` of `L.mkQ`.
  let bQ := Module.Free.chooseBasis ℤ Q
  let ιQ := Module.Free.ChooseBasisIndex ℤ Q
  let : Fintype ιQ := Module.Free.ChooseBasisIndex.fintype ℤ Q
  let liftVal : ιQ → (Fin n → ℤ) := fun i =>
    Classical.choose (Submodule.Quotient.mk_surjective L (bQ i))
  have hlift : ∀ i : ιQ, L.mkQ (liftVal i) = bQ i := fun i =>
    Classical.choose_spec (Submodule.Quotient.mk_surjective L (bQ i))
  let s : Q →ₗ[ℤ] (Fin n → ℤ) := bQ.constr ℤ liftVal
  have hs_sec : ∀ q : Q, L.mkQ (s q) = q := by
    intro q
    have hcomp : L.mkQ.comp s = LinearMap.id := by
      apply bQ.ext
      intro i
      simp [s, hlift]
    exact LinearMap.congr_fun hcomp q
  -- Splitting equivalence `L × Q ≃ₗ[ℤ] (Fin n → ℤ)`.
  let projL : (Fin n → ℤ) →ₗ[ℤ] ↥L :=
    { toFun := fun x => ⟨x - s (L.mkQ x), by
        rw [← Submodule.Quotient.mk_eq_zero]
        change L.mkQ (x - s (L.mkQ x)) = 0
        rw [map_sub, hs_sec, sub_self]⟩
      map_add' := fun x y => by ext i; simp [map_add]; ring
      map_smul' := fun a x => by
        apply Subtype.ext
        change a • x - s (L.mkQ (a • x)) = a • (x - s (L.mkQ x))
        rw [map_smul, map_smul, smul_sub] }
  let splitEquiv : (↥L × Q) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap
      (L.subtype.coprod s)
      (projL.prod L.mkQ)
      (LinearMap.ext fun x => by
        change (x - s (L.mkQ x)) + s (L.mkQ x) = x
        abel)
      (LinearMap.ext fun ⟨⟨x, hx⟩, q⟩ => by
        have hmkx : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
        apply Prod.ext
        · apply Subtype.ext
          change (x + s q) - s (L.mkQ (x + s q)) = x
          rw [map_add, hmkx, zero_add, hs_sec]
          abel
        · change L.mkQ (x + s q) = q
          rw [map_add, hmkx, zero_add, hs_sec])
  -- `σ` is a `ℤ`-basis of `L`.
  have hlinZ : LinearIndependent ℤ (fun u : σ => u.1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha u
    have h1 := congrArg toReal ha
    rw [toReal_zero, toReal_sum] at h1
    have h2 : ∑ w : σ, (a w : ℝ) • toReal w.1 = 0 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun w _ => (toReal_smul_int _ _).symm
    have h3 := (Fintype.linearIndependent_iff.mp hσ.2) (fun w : σ => (a w : ℝ)) h2 u
    exact_mod_cast h3
  let bL : Module.Basis (↥σ) ℤ ↥L :=
    (Module.Basis.span hlinZ).map (LinearEquiv.ofEq _ _ (by
      show Submodule.span ℤ (Set.range (fun u : σ => u.1)) = L
      simp [L]))
  -- Combine `bL` and `bQ` into a basis of `Fin n → ℤ`.
  let bTotal : Module.Basis (↥σ ⊕ ιQ) ℤ (Fin n → ℤ) :=
    (bL.prod bQ).map splitEquiv
  have hcard_eq : Fintype.card (↥σ ⊕ ιQ) = n := by
    have h1 := Module.finrank_eq_card_basis bTotal
    have h2 : Module.finrank ℤ (Fin n → ℤ) = n := by simp
    linarith
  let e : Fin n ≃ (↥σ ⊕ ιQ) := (Fintype.equivFinOfCardEq hcard_eq).symm
  refine ⟨bTotal.reindex e.symm, fun u hu => ?_⟩
  refine ⟨e.symm (Sum.inl ⟨u, hu⟩), ?_⟩
  simp [bTotal, bL, splitEquiv, Module.Basis.reindex_apply]

/-! ### Section 3: Face multiplicity and exponent lemmas -/

/-- The exponent of the finite abelian orbifold group `G(σ) = N_σ / L(σ)`. -/
noncomputable def coneExp (σ : Finset (Fin n → ℤ)) : ℕ :=
  AddMonoid.exponent (ConeGroup σ)

/-- The canonical injective group homomorphism `G(τ) →+ G(σ)` for a face `τ ⊆ σ`. -/
def faceGroupHom {τ σ : Finset (Fin n → ℤ)} (h : τ ⊆ σ) :
    ConeGroup τ →+ ConeGroup σ :=
  QuotientAddGroup.map (coneSubL τ) (coneSubL σ)
    { toFun := fun x => ⟨x.1, Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)) x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      rintro ⟨x, hx⟩ ⟨a, rfl⟩
      classical
      refine ⟨fun u => if u ∈ τ then a u else 0, ?_⟩
      change ∑ u ∈ τ, a u • u = ∑ u ∈ σ, (if u ∈ τ then a u else 0) • u
      rw [← Finset.sum_subset h]
      · exact Finset.sum_congr rfl fun u hu => by simp [hu]
      · intro u _ hu; simp [hu])

lemma faceGroupHom_injective {τ σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) (h : τ ⊆ σ) :
    Function.Injective (faceGroupHom h) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  refine Quotient.inductionOn' q (fun x hx => ?_) hq
  change (QuotientAddGroup.mk x : ConeGroup τ) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  have hx' : (QuotientAddGroup.mk (⟨x.1,
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)) x.2⟩ : coneLatN σ) :
      ConeGroup σ) = 0 := hx
  have hxL : x.1 ∈ coneLatL σ :=
    (QuotientAddGroup.eq_zero_iff (⟨x.1,
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)) x.2⟩ : coneLatN σ)).mp hx'
  rcases hxL with ⟨a, ha⟩
  have hspan := (mem_coneSpan_iff τ (toReal x.1)).mp x.2
  rcases hspan with ⟨c, hc⟩
  classical
  have hsum : ∑ u ∈ σ, (a u : ℝ) • toReal u =
      ∑ u ∈ σ, (if u ∈ τ then c u else 0) • toReal u := by
    have h1 : toReal x.1 = ∑ u ∈ σ, (a u : ℝ) • toReal u := by
      rw [ha, toReal_sum]; exact Finset.sum_congr rfl fun u _ => toReal_smul_int _ _
    have h2 : toReal x.1 = ∑ u ∈ σ, (if u ∈ τ then c u else 0) • toReal u := by
      rw [hc, ← Finset.sum_subset h]
      · exact Finset.sum_congr rfl fun u hu => by simp [hu]
      · intro u _ hu; simp [hu]
    rw [← h1, h2]
  have hcoeff := linear_comb_eq_iff hσ hsum
  refine ⟨a, ?_⟩
  change x.1 = ∑ u ∈ τ, a u • u
  rw [ha, ← Finset.sum_subset h]
  intro u huσ huτ
  have h0 : (a u : ℝ) = 0 := by simpa [huτ] using hcoeff u huσ
  have ha0 : a u = 0 := by exact_mod_cast h0
  simp [ha0]

lemma coneMult_dvd_of_subset {τ σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) (h : τ ⊆ σ) :
    coneMult τ ∣ coneMult σ := by
  have hτ : IsSimplicialCone τ := isSimplicialCone_mono hσ h
  rw [coneMult_eq_natCard hτ, coneMult_eq_natCard hσ]
  have := coneGroup_finite hτ
  have := coneGroup_finite hσ
  have heq : Nat.card (ConeGroup τ) = Nat.card (faceGroupHom h).range :=
    Nat.card_congr (Equiv.ofBijective (faceGroupHom h).rangeRestrict
      ⟨fun a b hab => faceGroupHom_injective hσ h (congrArg Subtype.val hab),
       (faceGroupHom h).rangeRestrict_surjective⟩)
  rw [heq]
  exact AddSubgroup.card_addSubgroup_dvd_card (faceGroupHom h).range

lemma coneMult_le_of_subset {τ σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) (h : τ ⊆ σ) :
    coneMult τ ≤ coneMult σ :=
  Nat.le_of_dvd (coneMult_pos hσ) (coneMult_dvd_of_subset hσ h)

lemma coneExp_eq_of_subset_of_mult_eq {τ σ : Finset (Fin n → ℤ)}
    (hσ : IsSimplicialCone σ) (h : τ ⊆ σ) (hmult : coneMult τ = coneMult σ) :
    coneExp τ = coneExp σ := by
  have hτ : IsSimplicialCone τ := isSimplicialCone_mono hσ h
  have := coneGroup_finite hτ
  have := coneGroup_finite hσ
  let : Fintype (ConeGroup τ) := Fintype.ofFinite (ConeGroup τ)
  let : Fintype (ConeGroup σ) := Fintype.ofFinite (ConeGroup σ)
  have hcard : Fintype.card (ConeGroup τ) = Fintype.card (ConeGroup σ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← coneMult_eq_natCard hτ, ← coneMult_eq_natCard hσ, hmult]
  have hbij : Function.Bijective (faceGroupHom h) :=
    (Fintype.bijective_iff_injective_and_card (faceGroupHom h)).mpr
      ⟨faceGroupHom_injective hσ h, hcard⟩
  let e : ConeGroup τ ≃+ ConeGroup σ := AddEquiv.ofBijective (faceGroupHom h) hbij
  exact AddMonoid.exponent_eq_of_addEquiv e

lemma coneExp_pos {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    0 < coneExp σ := by
  have := coneGroup_finite hσ
  exact Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite

lemma coneExp_dvd_coneMult {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    coneExp σ ∣ coneMult σ := by
  rw [coneMult_eq_natCard hσ]
  exact AddGroup.exponent_dvd_nat_card

lemma coneExp_le_coneMult {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ) :
    coneExp σ ≤ coneMult σ :=
  Nat.le_of_dvd (coneMult_pos hσ) (coneExp_dvd_coneMult hσ)

lemma coneMult_nsmul_mem_coneLatL {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {x : Fin n → ℤ} (hx : x ∈ coneLatN σ) :
    coneMult σ • x ∈ coneLatL σ := by
  have := coneGroup_finite hσ
  let : Fintype (ConeGroup σ) := Fintype.ofFinite _
  have hq : coneMult σ • (QuotientAddGroup.mk ⟨x, hx⟩ : ConeGroup σ) = 0 := by
    rw [coneMult_eq_natCard hσ, Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  have h0 : (QuotientAddGroup.mk (⟨coneMult σ • x, (coneLatN σ).nsmul_mem hx _⟩ : coneLatN σ) :
      ConeGroup σ) = 0 := by
    have hsm : (coneMult σ • (⟨x, hx⟩ : coneLatN σ)) =
        ⟨coneMult σ • x, (coneLatN σ).nsmul_mem hx _⟩ := rfl
    rw [← hsm, QuotientAddGroup.mk_nsmul]
    exact hq
  exact (QuotientAddGroup.eq_zero_iff (⟨coneMult σ • x, (coneLatN σ).nsmul_mem hx _⟩ :
    coneLatN σ)).mp h0

lemma coneExp_nsmul_mem_coneLatL {σ : Finset (Fin n → ℤ)} (_hσ : IsSimplicialCone σ)
    {x : Fin n → ℤ} (hx : x ∈ coneLatN σ) :
    coneExp σ • x ∈ coneLatL σ := by
  have hq : coneExp σ • (QuotientAddGroup.mk ⟨x, hx⟩ : ConeGroup σ) = 0 :=
    AddMonoid.exponent_nsmul_eq_zero _
  have h0 : (QuotientAddGroup.mk (⟨coneExp σ • x, (coneLatN σ).nsmul_mem hx _⟩ : coneLatN σ) :
      ConeGroup σ) = 0 := by
    have hsm : (coneExp σ • (⟨x, hx⟩ : coneLatN σ)) =
        ⟨coneExp σ • x, (coneLatN σ).nsmul_mem hx _⟩ := rfl
    rw [← hsm, QuotientAddGroup.mk_nsmul]
    exact hq
  exact (QuotientAddGroup.eq_zero_iff (⟨coneExp σ • x, (coneLatN σ).nsmul_mem hx _⟩ :
    coneLatN σ)).mp h0

/-! ### Section 4: Multiplicity formula for replacing one ray generator -/

lemma isSimplicialCone_replace {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {u₀ v : Fin n → ℤ} (hu₀ : u₀ ∈ σ) (hvprim : IsPrimitive v)
    (hvN : v ∈ coneLatN σ) (hpos : coneCoord σ (toReal v) u₀ ≠ 0) :
    IsSimplicialCone (insert v (σ.erase u₀)) := by
  classical
  set σ' := insert v (σ.erase u₀)
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hvprim
    · exact hσ.1 u (Finset.mem_of_mem_erase hu')
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    have hv_not_mem : v ∉ σ.erase u₀ := by
      intro hv_in
      have hv_eq : toReal v = ∑ u ∈ σ, (if u = v then (1 : ℝ) else 0) • toReal u := by
        simp [Finset.mem_of_mem_erase hv_in]
      have hcoord := coneCoord_unique hσ (fun u => if u = v then (1 : ℝ) else 0) hv_eq u₀ hu₀
      have hne : u₀ ≠ v := (Finset.mem_erase.mp hv_in).1.symm
      simp [hne] at hcoord
      exact hpos hcoord
    have hsum1 : a ⟨v, Finset.mem_insert_self _ _⟩ • toReal v +
        ∑ u ∈ (σ.erase u₀).attach, a ⟨u.1, Finset.mem_insert_of_mem u.2⟩ • toReal u.1 = 0 := by
      have hEq : ∑ u : ↥σ', a u • toReal u.1 =
          ∑ u ∈ σ', (if hu : u ∈ σ' then a ⟨u, hu⟩ else 0) • toReal u := by
        rw [← Finset.sum_coe_sort σ']
        exact Finset.sum_congr rfl fun u _ => by simp [u.2]
      rw [hEq, Finset.sum_insert hv_not_mem] at ha
      have hv_in_σ' : v ∈ σ' := Finset.mem_insert_self _ _
      simp only [hv_in_σ', ↓reduceDIte] at ha
      have h2 : ∑ u ∈ σ.erase u₀,
            (if hu : u ∈ σ' then a ⟨u, hu⟩ else 0) • toReal u =
          ∑ u ∈ (σ.erase u₀).attach, a ⟨u.1, Finset.mem_insert_of_mem u.2⟩ • toReal u.1 := by
        rw [← Finset.sum_coe_sort (σ.erase u₀)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu' : u.1 ∈ σ' := Finset.mem_insert_of_mem u.2
        simp [hu']
      rw [h2] at ha
      exact ha
    let c : (Fin n → ℤ) → ℝ := fun u =>
      a ⟨v, Finset.mem_insert_self _ _⟩ * coneCoord σ (toReal v) u +
      (if hu : u ∈ σ.erase u₀ then a ⟨u, Finset.mem_insert_of_mem hu⟩ else 0)
    have hcomb : ∑ u ∈ σ, c u • toReal u = 0 := by
      have h1 : ∑ u ∈ σ, (a ⟨v, Finset.mem_insert_self _ _⟩ *
          coneCoord σ (toReal v) u) • toReal u =
          a ⟨v, Finset.mem_insert_self _ _⟩ • toReal v := by
        simp_rw [mul_smul, ← Finset.smul_sum, coneCoord_sum hvN]
      have h2 : ∑ u ∈ σ, (if hu : u ∈ σ.erase u₀ then a ⟨u, Finset.mem_insert_of_mem hu⟩ else 0) •
          toReal u =
          ∑ u ∈ (σ.erase u₀).attach, a ⟨u.1, Finset.mem_insert_of_mem u.2⟩ • toReal u.1 := by
        rw [← Finset.sum_subset (Finset.erase_subset u₀ σ)]
        · rw [← Finset.sum_coe_sort (σ.erase u₀)]
          exact Finset.sum_congr rfl fun u _ => by simp [u.2]
        · intro u _ hu; simp only [hu, ↓reduceDIte, zero_smul]
      simp_rw [c, add_smul, Finset.sum_add_distrib, h1, h2]
      exact hsum1
    have hc0 := linear_comb_eq_zero hσ hcomb
    have hav : a ⟨v, Finset.mem_insert_self _ _⟩ = 0 := by
      have h0 := hc0 u₀ hu₀
      simp only [c, Finset.notMem_erase, ↓reduceDIte, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hpos
    intro u
    by_cases huv : u.1 = v
    · have : u = ⟨v, Finset.mem_insert_self _ _⟩ := Subtype.ext huv
      rw [this]; exact hav
    · have hu_er : u.1 ∈ σ.erase u₀ := by
        rcases Finset.mem_insert.mp u.2 with h1 | h2
        · exact absurd h1 huv
        · exact h2
      have h0 := hc0 u.1 (Finset.mem_of_mem_erase hu_er)
      simp only [c, hav, zero_mul, zero_add, hu_er, ↓reduceDIte] at h0
      exact h0

lemma coneSpan_replace {σ : Finset (Fin n → ℤ)}
    {u₀ v : Fin n → ℤ} (hu₀ : u₀ ∈ σ)
    (hvN : v ∈ coneLatN σ) (hpos : coneCoord σ (toReal v) u₀ ≠ 0) :
    coneSpan (insert v (σ.erase u₀)) = coneSpan σ := by
  classical
  apply le_antisymm
  · rw [coneSpan, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hvN
    · exact Submodule.subset_span ⟨u, Finset.mem_of_mem_erase hu', rfl⟩
  · rw [coneSpan, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    by_cases hu0 : u = u₀
    · rw [hu0]
      have hsum : toReal v = coneCoord σ (toReal v) u₀ • toReal u₀ +
          ∑ w ∈ σ.erase u₀, coneCoord σ (toReal v) w • toReal w := by
        conv_lhs => rw [← coneCoord_sum hvN]
        rw [← Finset.add_sum_erase _ _ hu₀]
      have hu₀_eq : toReal u₀ = (coneCoord σ (toReal v) u₀)⁻¹ •
          (toReal v - ∑ w ∈ σ.erase u₀, coneCoord σ (toReal v) w • toReal w) := by
        conv_rhs => arg 2; arg 1; rw [hsum]
        rw [add_sub_cancel_right, inv_smul_smul₀ hpos]
      rw [hu₀_eq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨v, Finset.mem_insert_self _ _, rfl⟩
      · refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨w, Finset.mem_insert_of_mem hw, rfl⟩
    · exact Submodule.subset_span
        ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu0, hu⟩), rfl⟩

/-- Pure group-index multiplicity formula for replacing one ray generator `u₀ ∈ σ` by `v ∈ N_σ`. -/
lemma coneMult_replace {σ : Finset (Fin n → ℤ)} (hσ : IsSimplicialCone σ)
    {u₀ v : Fin n → ℤ} (hu₀ : u₀ ∈ σ) (hvprim : IsPrimitive v)
    (hvN : v ∈ coneLatN σ) (hpos : 0 < coneCoord σ (toReal v) u₀) :
    (coneMult (insert v (σ.erase u₀)) : ℝ) =
      coneCoord σ (toReal v) u₀ * (coneMult σ : ℝ) := by
  classical
  set σ' := insert v (σ.erase u₀)
  have hσ' : IsSimplicialCone σ' :=
    isSimplicialCone_replace hσ hu₀ hvprim hvN hpos.ne'
  have hspan_eq : coneSpan σ' = coneSpan σ := coneSpan_replace hu₀ hvN hpos.ne'
  have hN_eq : coneLatN σ' = coneLatN σ := by
    ext x; simp [coneLatN, hspan_eq]
  set M := coneMult σ
  have hM_pos : 0 < M := coneMult_pos hσ
  -- Since `M • v ∈ L(σ)`, write `M • v = ∑ u ∈ σ, b u • u`.
  have hMvL : M • v ∈ coneLatL σ := coneMult_nsmul_mem_coneLatL hσ hvN
  rcases hMvL with ⟨b, hb⟩
  have hb_coord : ∀ u ∈ σ, (b u : ℝ) = (M : ℝ) * coneCoord σ (toReal v) u := by
    intro u hu
    have hv_smul : (M : ℝ) • toReal v = ∑ w ∈ σ, (b w : ℝ) • toReal w := by
      rw [← toReal_smul_nat, hb, toReal_sum]
      exact Finset.sum_congr rfl fun w _ => toReal_smul_int _ _
    have h1 := coneCoord_unique hσ (fun w => (b w : ℝ)) hv_smul u hu
    have h2 := coneCoord_smul hσ (M : ℝ) hvN hu
    linarith
  have hb0_pos : 0 < b u₀ := by
    have hR : (0 : ℝ) < (b u₀ : ℝ) := by
      rw [hb_coord u₀ hu₀]; exact mul_pos (Nat.cast_pos.mpr hM_pos) hpos
    exact_mod_cast hR
  set k : ℕ := (b u₀).toNat
  have hk_cast : (k : ℤ) = b u₀ := Int.toNat_of_nonneg hb0_pos.le
  have hk_pos : 0 < k := by omega
  suffices hMult_eq : coneMult σ' = k by
    rw [hMult_eq]
    have h1 : ((k : ℤ) : ℝ) = (M : ℝ) * coneCoord σ (toReal v) u₀ := by
      rw [hk_cast, hb_coord u₀ hu₀]
    have h2 : (k : ℝ) = ((k : ℤ) : ℝ) := by norm_cast
    linarith
  let L : AddSubgroup (coneLatN σ) := coneSubL σ
  let L' : AddSubgroup (coneLatN σ) := (coneLatL σ').addSubgroupOf (coneLatN σ)
  let H : AddSubgroup (coneLatN σ) := L'.map (nsmulAddMonoidHom M)
  have hH_le_L' : H ≤ L' := by
    rintro x ⟨y, hy, rfl⟩
    exact L'.nsmul_mem hy M
  have hH_le_L : H ≤ L := by
    rintro x ⟨⟨y, hyN⟩, hyL', rfl⟩
    rcases hyL' with ⟨a, rfl⟩
    change M • (∑ u ∈ σ', a u • u) ∈ coneLatL σ
    rw [Finset.smul_sum]
    refine (coneLatL σ).sum_mem fun u hu => ?_
    have hcomm : M • (a u • u) = a u • (M • u) := smul_comm M (a u) u
    rw [hcomm]
    refine (coneLatL σ).zsmul_mem ?_ (a u)
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨b, hb⟩
    · exact (coneLatL σ).nsmul_mem (mem_coneLatL_self (Finset.mem_of_mem_erase hu')) M
  have htower : H.relIndex L' * L'.index = H.relIndex L * L.index := by
    rw [AddSubgroup.relIndex_mul_index hH_le_L', AddSubgroup.relIndex_mul_index hH_le_L]
  have hL_idx : L.index = M := (coneMult_eq_natCard hσ).symm
  have hL'_idx : L'.index = coneMult σ' := by
    rw [coneMult_eq_natCard hσ', AddSubgroup.index]
    let fN : coneLatN σ' →+ coneLatN σ :=
      { toFun := fun x => ⟨x.1, hN_eq ▸ x.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let fQ : ConeGroup σ' →+ (coneLatN σ ⧸ L') :=
      QuotientAddGroup.map (coneSubL σ') L' fN (fun ⟨x, hx⟩ hL => hL)
    have hbij : Function.Bijective fQ := by
      constructor
      · intro q₁ q₂ hq
        refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
        change (QuotientAddGroup.mk (fN x) : coneLatN σ ⧸ L') = QuotientAddGroup.mk (fN y) at hxy
        change (QuotientAddGroup.mk x : ConeGroup σ') = QuotientAddGroup.mk y
        rw [QuotientAddGroup.eq] at hxy ⊢
        exact hxy
      · intro q
        refine Quotient.inductionOn' q (fun x => ?_)
        exact ⟨QuotientAddGroup.mk ⟨x.1, hN_eq.symm ▸ x.2⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective fQ hbij)).symm
  have h_not_mem_er : v ∉ σ.erase u₀ := by
    intro hv_in
    have hv_eq : toReal v = ∑ u ∈ σ, (if u = v then (1 : ℝ) else 0) • toReal u := by
      simp [Finset.mem_of_mem_erase hv_in]
    have hcoord := coneCoord_unique hσ (fun u => if u = v then (1 : ℝ) else 0) hv_eq u₀ hu₀
    have hne : u₀ ≠ v := (Finset.mem_erase.mp hv_in).1.symm
    simp [hne] at hcoord
    linarith
  have hcard_eq : σ'.card = σ.card := by
    rw [Finset.card_insert_of_notMem h_not_mem_er, Finset.card_erase_add_one hu₀]
  have hL'_coords : ∀ x : L', ∃! a : σ' → ℤ, x.1.1 = ∑ u : σ', a u • u.1 := by
    intro x
    rcases x.2 with ⟨a, ha⟩
    have ha' : x.1.1 = ∑ u ∈ σ', a u • u := ha
    refine ⟨fun u => a u.1, ?_, ?_⟩
    · dsimp only
      rw [ha', Finset.sum_coe_sort σ' (fun u => a u • u)]
    · intro a' ha''
      ext u
      have h1 : toReal (∑ w : σ', a' w • w.1) = toReal (∑ w : σ', a w.1 • w.1) := by
        rw [← ha'', ha', Finset.sum_coe_sort σ' (fun w => a w • w)]
      simp only [toReal_sum, toReal_smul_int] at h1
      have hdiff : ∑ w : σ', ((a' w : ℝ) - (a w.1 : ℝ)) • toReal w.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
      have h0 := (Fintype.linearIndependent_iff.mp hσ'.2) _ hdiff u
      have h0' : (a' u : ℝ) = (a u.1 : ℝ) := by linarith
      exact_mod_cast h0'
  -- Step A: `H.relIndex L' = M ^ σ.card`.
  have hrel_L' : H.relIndex L' = M ^ σ.card := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, ← hcard_eq]
    let coordL' : L' → (σ' → ℤ) := fun x => Classical.choose (hL'_coords x)
    have hcoordL'_spec : ∀ x : L', x.1.1 = ∑ u : σ', coordL' x u • u.1 :=
      fun x => (Classical.choose_spec (hL'_coords x)).1
    have hcoordL'_uniq : ∀ (x : L') (a : σ' → ℤ),
        x.1.1 = ∑ u : σ', a u • u.1 → coordL' x = a :=
      fun x a ha => ((Classical.choose_spec (hL'_coords x)).2 a ha).symm
    have hmemH' : ∀ x : L', x ∈ H.addSubgroupOf L' ↔ ∀ u : σ', (M : ℤ) ∣ coordL' x u := by
      intro x
      constructor
      · rintro ⟨y, hyL', hxy⟩
        have hxy' : x.1 = M • y := hxy.symm
        let ay := coordL' ⟨y, hyL'⟩
        have hay : y.1 = ∑ u : σ', ay u • u.1 := hcoordL'_spec ⟨y, hyL'⟩
        have hx_eq : x.1.1 = ∑ u : σ', ((M : ℤ) * ay u) • u.1 := by
          have : x.1.1 = M • y.1 := congrArg Subtype.val hxy'
          rw [this, hay, Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_smul, natCast_zsmul]
        rw [hcoordL'_uniq x _ hx_eq]
        intro u; exact dvd_mul_right _ _
      · intro hdvd
        let ay : σ' → ℤ := fun u => coordL' x u / (M : ℤ)
        let yv : Fin n → ℤ := ∑ u : σ', ay u • u.1
        have hyL' : yv ∈ coneLatL σ' := by
          refine ⟨fun u => if hu : u ∈ σ' then ay ⟨u, hu⟩ else 0, ?_⟩
          rw [← Finset.sum_coe_sort σ']
          exact Finset.sum_congr rfl fun u _ => by simp [u.2]
        have hyN : yv ∈ coneLatN σ := by
          rw [← hN_eq]; exact coneLatL_le_coneLatN σ' hyL'
        refine ⟨⟨yv, hyN⟩, hyL', ?_⟩
        apply Subtype.ext
        change M • yv = x.1.1
        rw [hcoordL'_spec x, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmul : (M : ℤ) * ay u = coordL' x u := Int.mul_ediv_cancel' (hdvd u)
        rw [← natCast_zsmul, ← mul_smul, hmul]
    have hcoord_sub : ∀ x y : L', coordL' (x - y) = fun u => coordL' x u - coordL' y u := by
      intro x y
      refine hcoordL'_uniq (x - y) _ ?_
      change x.1.1 - y.1.1 = _
      rw [hcoordL'_spec x, hcoordL'_spec y, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => (sub_zsmul _ _ _).symm
    let φ : (L' ⧸ H.addSubgroupOf L') → (σ' → Fin M) :=
      Quotient.lift (fun x : L' => fun u : σ' =>
        ⟨(coordL' x u % (M : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (coordL' x u) (Int.natCast_ne_zero.mpr hM_pos.ne')
          have h2 := Int.emod_lt_of_pos (coordL' x u) (Int.natCast_pos.mpr hM_pos)
          omega⟩)
        (by
          intro x y hrel
          have hsub : -x + y ∈ H.addSubgroupOf L' := (QuotientAddGroup.leftRel_apply).mp hrel
          have hsub' : x - y ∈ H.addSubgroupOf L' := by
            have := (H.addSubgroupOf L').neg_mem hsub
            convert this using 1; abel
          have hdvd := (hmemH' (x - y)).mp hsub'
          ext u
          have hcu : (M : ℤ) ∣ coordL' x u - coordL' y u := by
            simpa [hcoord_sub] using hdvd u
          have hmod : coordL' x u % (M : ℤ) = coordL' y u % (M : ℤ) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hcu)
          simp [hmod])
    have hbij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ hq
        refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
        rw [QuotientAddGroup.eq]
        have hsub : x - y ∈ H.addSubgroupOf L' := by
          rw [hmemH']
          intro u
          rw [hcoord_sub]
          have h1 : (coordL' x u % (M : ℤ)).toNat = (coordL' y u % (M : ℤ)).toNat :=
            congrArg Fin.val (congrFun hxy u)
          have hnn1 := Int.emod_nonneg (coordL' x u) (Int.natCast_ne_zero.mpr hM_pos.ne')
          have hnn2 := Int.emod_nonneg (coordL' y u) (Int.natCast_ne_zero.mpr hM_pos.ne')
          have hmod : coordL' x u % (M : ℤ) = coordL' y u % (M : ℤ) := by omega
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
        have := (H.addSubgroupOf L').neg_mem hsub
        convert this using 1; abel
      · intro r
        let xv : Fin n → ℤ := ∑ u : σ', (r u : ℤ) • u.1
        have hxL' : xv ∈ coneLatL σ' := by
          refine ⟨fun u => if hu : u ∈ σ' then (r ⟨u, hu⟩ : ℤ) else 0, ?_⟩
          rw [← Finset.sum_coe_sort σ']
          exact Finset.sum_congr rfl fun u _ => by simp [u.2]
        have hxN : xv ∈ coneLatN σ := by
          rw [← hN_eq]; exact coneLatL_le_coneLatN σ' hxL'
        refine ⟨QuotientAddGroup.mk ⟨⟨xv, hxN⟩, hxL'⟩, ?_⟩
        ext u
        have hc : coordL' ⟨⟨xv, hxN⟩, hxL'⟩ = fun w => (r w : ℤ) :=
          hcoordL'_uniq ⟨⟨xv, hxN⟩, hxL'⟩ _ rfl
        show (coordL' ⟨⟨xv, hxN⟩, hxL'⟩ u % (M : ℤ)).toNat = (r u).val
        rw [hc]
        have hlt : (r u).val < M := (r u).isLt
        have hmod : ((r u).val : ℤ) % (M : ℤ) = ((r u).val : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)
        rw [hmod]
        exact Int.toNat_natCast _
    calc Nat.card (L' ⧸ H.addSubgroupOf L')
        = Nat.card (σ' → Fin M) := Nat.card_congr (Equiv.ofBijective φ hbij)
      _ = M ^ σ'.card := by simp [Nat.card_eq_fintype_card]
  -- Step B: `H.relIndex L = k * M ^ (σ.erase u₀).card`.
  have hL_coords : ∀ x : L, ∃! a : σ → ℤ, x.1.1 = ∑ u : σ, a u • u.1 := by
    intro x
    rcases x.2 with ⟨a, ha⟩
    have ha' : x.1.1 = ∑ u ∈ σ, a u • u := ha
    refine ⟨fun u => a u.1, ?_, ?_⟩
    · dsimp only
      rw [ha', Finset.sum_coe_sort σ (fun u => a u • u)]
    · intro a' ha''
      ext u
      have h1 : toReal (∑ w : σ, a' w • w.1) = toReal (∑ w : σ, a w.1 • w.1) := by
        rw [← ha'', ha', Finset.sum_coe_sort σ (fun w => a w • w)]
      simp only [toReal_sum, toReal_smul_int] at h1
      have hdiff : ∑ w : σ, ((a' w : ℝ) - (a w.1 : ℝ)) • toReal w.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
      have h0 := (Fintype.linearIndependent_iff.mp hσ.2) _ hdiff u
      have h0' : (a' u : ℝ) = (a u.1 : ℝ) := by linarith
      exact_mod_cast h0'
  have hrel_L : H.relIndex L = k * M ^ (σ.erase u₀).card := by
    rw [AddSubgroup.relIndex, AddSubgroup.index]
    let coordL : L → (σ → ℤ) := fun x => Classical.choose (hL_coords x)
    have hcoordL_spec : ∀ x : L, x.1.1 = ∑ u : σ, coordL x u • u.1 :=
      fun x => (Classical.choose_spec (hL_coords x)).1
    have hcoordL_uniq : ∀ (x : L) (a : σ → ℤ),
        x.1.1 = ∑ u : σ, a u • u.1 → coordL x = a :=
      fun x a ha => ((Classical.choose_spec (hL_coords x)).2 a ha).symm
    have hcoordL_sub : ∀ x y : L, coordL (x - y) = fun u => coordL x u - coordL y u := by
      intro x y
      refine hcoordL_uniq (x - y) _ ?_
      change x.1.1 - y.1.1 = _
      rw [hcoordL_spec x, hcoordL_spec y, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => (sub_zsmul _ _ _).symm
    have hmemH_L : ∀ x : L, x ∈ H.addSubgroupOf L ↔
        (k : ℤ) ∣ coordL x ⟨u₀, hu₀⟩ ∧
        ∀ u : σ.erase u₀,
          (M : ℤ) ∣ coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
            (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1 := by
      intro x
      constructor
      · rintro ⟨y, hyL', hxy⟩
        have hxy' : x.1.1 = M • y.1 := congrArg Subtype.val hxy.symm
        rcases hyL' with ⟨a, hy_eq⟩
        have hx_exp : x.1.1 = ∑ u : σ,
            (if u.1 = u₀ then a v * (k : ℤ)
             else a v * b u.1 + a u.1 * (M : ℤ)) • u.1 := by
          have hy_eq' : y.1 = ∑ u ∈ σ', a u • u := hy_eq
          rw [hxy', hy_eq', Finset.sum_insert h_not_mem_er, smul_add]
          have h1 : M • (a v • v) = a v • (M • v) := smul_comm M (a v) v
          rw [h1, hb, Finset.smul_sum, Finset.smul_sum]
          have h2 : ∑ u ∈ σ, a v • (b u • u) =
              a v • (b u₀ • u₀) + ∑ u ∈ σ.erase u₀, a v • (b u • u) :=
            (Finset.add_sum_erase _ _ hu₀).symm
          rw [h2, add_assoc, ← Finset.sum_add_distrib]
          rw [Finset.sum_coe_sort σ
            (fun u => (if u = u₀ then a v * (k : ℤ) else a v * b u + a u * (M : ℤ)) • u)]
          rw [← Finset.add_sum_erase _ _ hu₀]
          congr 1
          · simp [hk_cast, mul_smul]
          · refine Finset.sum_congr rfl fun u hu => ?_
            have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
            simp only [hne, ↓reduceIte, add_zsmul]
            congr 1
            · rw [mul_smul]
            · rw [smul_comm M (a u) u, mul_smul, natCast_zsmul]
        have hcx := hcoordL_uniq x _ hx_exp
        have hcu0 : coordL x ⟨u₀, hu₀⟩ = a v * (k : ℤ) := by
          have := congrFun hcx ⟨u₀, hu₀⟩; simpa using this
        refine ⟨⟨a v, by linarith⟩, fun u => ?_⟩
        have hne : u.1 ≠ u₀ := (Finset.mem_erase.mp u.2).1
        have hcu : coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ =
            a v * b u.1 + a u.1 * (M : ℤ) := by
          have := congrFun hcx ⟨u.1, Finset.mem_of_mem_erase u.2⟩
          simpa [hne] using this
        have hdiv : coordL x ⟨u₀, hu₀⟩ / (k : ℤ) = a v := by
          rw [hcu0, Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr hk_pos.ne')]
        rw [hcu, hdiv]
        exact ⟨a u.1, by ring⟩
      · rintro ⟨hd0, hd_rest⟩
        let c₀ : ℤ := coordL x ⟨u₀, hu₀⟩ / (k : ℤ)
        let c_er : (Fin n → ℤ) → ℤ := fun u =>
          if hu : u ∈ σ.erase u₀ then
            (coordL x ⟨u, Finset.mem_of_mem_erase hu⟩ - c₀ * b u) / (M : ℤ)
          else 0
        let yv : Fin n → ℤ := c₀ • v + ∑ u ∈ σ.erase u₀, c_er u • u
        have hyL' : yv ∈ coneLatL σ' := by
          refine ⟨fun u => if u = v then c₀ else c_er u, ?_⟩
          show yv = ∑ u ∈ insert v (σ.erase u₀), (if u = v then c₀ else c_er u) • u
          rw [Finset.sum_insert h_not_mem_er]
          simp only [↓reduceIte, yv]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u ≠ v := fun h => h_not_mem_er (h ▸ hu)
          simp [hne]
        have hyN : yv ∈ coneLatN σ := by
          rw [← hN_eq]; exact coneLatL_le_coneLatN σ' hyL'
        refine ⟨⟨yv, hyN⟩, hyL', ?_⟩
        apply Subtype.ext
        change M • yv = x.1.1
        rw [hcoordL_spec x]
        have hspec_eq : ∑ u : σ, coordL x u • u.1 =
            ∑ u ∈ σ, (if hu : u ∈ σ then coordL x ⟨u, hu⟩ else 0) • u := by
          rw [← Finset.sum_coe_sort σ]
          exact Finset.sum_congr rfl fun u _ => by simp [u.2]
        rw [hspec_eq, ← Finset.add_sum_erase _ _ hu₀]
        simp only [hu₀, ↓reduceDIte, yv, smul_add, Finset.smul_sum]
        have h1 : M • (c₀ • v) = c₀ • (M • v) := smul_comm M c₀ v
        rw [h1, hb, Finset.smul_sum, ← Finset.add_sum_erase _ _ hu₀, add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        · rw [← hk_cast, ← mul_smul]
          have hmul : (k : ℤ) * c₀ = coordL x ⟨u₀, hu₀⟩ := Int.mul_ediv_cancel' hd0
          rw [mul_comm, hmul]
        · refine Finset.sum_congr rfl fun u hu => ?_
          have huσ : u ∈ σ := Finset.mem_of_mem_erase hu
          simp only [huσ, ↓reduceDIte]
          have hmul : (M : ℤ) * c_er u = coordL x ⟨u, huσ⟩ - c₀ * b u := by
            simp only [c_er, hu, ↓reduceDIte]
            exact Int.mul_ediv_cancel' (hd_rest ⟨u, hu⟩)
          have hsmul : M • (c_er u • u) = ((M : ℤ) * c_er u) • u := by
            rw [← natCast_zsmul, ← mul_smul]
          rw [hsmul, hmul, ← mul_smul, ← add_zsmul]
          have hcancel : c₀ * b u + (coordL x ⟨u, huσ⟩ - c₀ * b u) = coordL x ⟨u, huσ⟩ := by ring
          rw [hcancel]
    let ψ_raw : L → Fin k × (σ.erase u₀ → Fin M) := fun x =>
      (⟨(coordL x ⟨u₀, hu₀⟩ % (k : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (coordL x ⟨u₀, hu₀⟩) (Int.natCast_ne_zero.mpr hk_pos.ne')
          have h2 := Int.emod_lt_of_pos (coordL x ⟨u₀, hu₀⟩) (Int.natCast_pos.mpr hk_pos)
          omega⟩,
       fun u =>
         ⟨((coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
             (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) % (M : ℤ)).toNat, by
           have h1 := Int.emod_nonneg (coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
             (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) (Int.natCast_ne_zero.mpr hM_pos.ne')
           have h2 := Int.emod_lt_of_pos (coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
             (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) (Int.natCast_pos.mpr hM_pos)
           omega⟩)
    have hψ_eq_iff : ∀ x y : L, ψ_raw x = ψ_raw y ↔ x - y ∈ H.addSubgroupOf L := by
      intro x y
      rw [hmemH_L (x - y)]
      simp only [hcoordL_sub]
      constructor
      · intro hxy
        have h1 : (coordL x ⟨u₀, hu₀⟩ % (k : ℤ)).toNat = (coordL y ⟨u₀, hu₀⟩ % (k : ℤ)).toNat :=
          congrArg (fun p => p.1.val) hxy
        have hnnx := Int.emod_nonneg (coordL x ⟨u₀, hu₀⟩) (Int.natCast_ne_zero.mpr hk_pos.ne')
        have hnny := Int.emod_nonneg (coordL y ⟨u₀, hu₀⟩) (Int.natCast_ne_zero.mpr hk_pos.ne')
        have hmod0 : coordL x ⟨u₀, hu₀⟩ % (k : ℤ) = coordL y ⟨u₀, hu₀⟩ % (k : ℤ) := by omega
        have hd0 : (k : ℤ) ∣ coordL x ⟨u₀, hu₀⟩ - coordL y ⟨u₀, hu₀⟩ :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod0)
        refine ⟨hd0, fun u => ?_⟩
        have hdiv_sub : (coordL x ⟨u₀, hu₀⟩ - coordL y ⟨u₀, hu₀⟩) / (k : ℤ) =
            coordL x ⟨u₀, hu₀⟩ / (k : ℤ) - coordL y ⟨u₀, hu₀⟩ / (k : ℤ) := by
          have hx_dm := Int.mul_ediv_add_emod (coordL x ⟨u₀, hu₀⟩) (k : ℤ)
          have hy_dm := Int.mul_ediv_add_emod (coordL y ⟨u₀, hu₀⟩) (k : ℤ)
          have hsub_eq : coordL x ⟨u₀, hu₀⟩ - coordL y ⟨u₀, hu₀⟩ =
              (k : ℤ) * (coordL x ⟨u₀, hu₀⟩ / (k : ℤ) - coordL y ⟨u₀, hu₀⟩ / (k : ℤ)) := by
            linarith
          rw [hsub_eq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hk_pos.ne')]
        have h2 : ((coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
              (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) % (M : ℤ)).toNat =
            ((coordL y ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
              (coordL y ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) % (M : ℤ)).toNat :=
          congrArg (fun p => (p.2 u).val) hxy
        have hnn1 := Int.emod_nonneg (coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
            (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) (Int.natCast_ne_zero.mpr hM_pos.ne')
        have hnn2 := Int.emod_nonneg (coordL y ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
            (coordL y ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) (Int.natCast_ne_zero.mpr hM_pos.ne')
        have hmodu : (coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
              (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) % (M : ℤ) =
            (coordL y ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
              (coordL y ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) % (M : ℤ) := by omega
        have hdu := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodu)
        rw [hdiv_sub]
        convert hdu using 1; ring
      · rintro ⟨hd0, hd_rest⟩
        have hmod0 : coordL x ⟨u₀, hu₀⟩ % (k : ℤ) = coordL y ⟨u₀, hu₀⟩ % (k : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd0)
        have hdiv_sub : (coordL x ⟨u₀, hu₀⟩ - coordL y ⟨u₀, hu₀⟩) / (k : ℤ) =
            coordL x ⟨u₀, hu₀⟩ / (k : ℤ) - coordL y ⟨u₀, hu₀⟩ / (k : ℤ) := by
          have hx_dm := Int.mul_ediv_add_emod (coordL x ⟨u₀, hu₀⟩) (k : ℤ)
          have hy_dm := Int.mul_ediv_add_emod (coordL y ⟨u₀, hu₀⟩) (k : ℤ)
          have hsub_eq : coordL x ⟨u₀, hu₀⟩ - coordL y ⟨u₀, hu₀⟩ =
              (k : ℤ) * (coordL x ⟨u₀, hu₀⟩ / (k : ℤ) - coordL y ⟨u₀, hu₀⟩ / (k : ℤ)) := by
            linarith
          rw [hsub_eq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hk_pos.ne')]
        refine Prod.ext (Fin.ext ?_) (funext fun u => Fin.ext ?_)
        · simp [ψ_raw, hmod0]
        · have hdu := hd_rest u
          rw [hdiv_sub] at hdu
          have hdu' : (M : ℤ) ∣
              (coordL x ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
                (coordL x ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) -
              (coordL y ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
                (coordL y ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) := by
            convert hdu using 1; ring
          have hmodu := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdu')
          simp [ψ_raw, hmodu]
    let ψ : (L ⧸ H.addSubgroupOf L) → Fin k × (σ.erase u₀ → Fin M) :=
      Quotient.lift ψ_raw (by
        intro x y hrel
        have hsub : -x + y ∈ H.addSubgroupOf L := (QuotientAddGroup.leftRel_apply).mp hrel
        have hsub' : x - y ∈ H.addSubgroupOf L := by
          have := (H.addSubgroupOf L).neg_mem hsub
          convert this using 1; abel
        exact (hψ_eq_iff x y).mpr hsub')
    have hbij : Function.Bijective ψ := by
      constructor
      · intro q₁ q₂ hq
        refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
        rw [QuotientAddGroup.eq]
        have hsub := (hψ_eq_iff x y).mp hxy
        have := (H.addSubgroupOf L).neg_mem hsub
        convert this using 1; abel
      · rintro ⟨r₀, r⟩
        let a : σ → ℤ := fun u =>
          if hu : u.1 ∈ σ.erase u₀ then (r ⟨u.1, hu⟩ : ℤ) else (r₀ : ℤ)
        let xv : Fin n → ℤ := ∑ u : σ, a u • u.1
        have hxL : xv ∈ coneLatL σ := by
          refine ⟨fun u => if hu : u ∈ σ then a ⟨u, hu⟩ else 0, ?_⟩
          rw [← Finset.sum_coe_sort σ]
          exact Finset.sum_congr rfl fun u _ => by simp [u.2]
        have hxN : xv ∈ coneLatN σ := coneLatL_le_coneLatN σ hxL
        let xL : L := ⟨⟨xv, hxN⟩, hxL⟩
        have hc : coordL xL = a := hcoordL_uniq xL a rfl
        refine ⟨QuotientAddGroup.mk xL, Prod.ext (Fin.ext ?_) (funext fun u => Fin.ext ?_)⟩
        · have hc0 : coordL xL ⟨u₀, hu₀⟩ = (r₀ : ℤ) := by
            rw [hc]; simp [a]
          show (coordL xL ⟨u₀, hu₀⟩ % (k : ℤ)).toNat = r₀.val
          rw [hc0, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r₀.isLt)]
          exact Int.toNat_natCast _
        · have hc0 : coordL xL ⟨u₀, hu₀⟩ = (r₀ : ℤ) := by
            rw [hc]; simp [a]
          have hdiv0 : coordL xL ⟨u₀, hu₀⟩ / (k : ℤ) = 0 := by
            rw [hc0, Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r₀.isLt)]
          have hcu : coordL xL ⟨u.1, Finset.mem_of_mem_erase u.2⟩ = (r u : ℤ) := by
            rw [hc]; simp only [a, u.2, ↓reduceDIte]
          show ((coordL xL ⟨u.1, Finset.mem_of_mem_erase u.2⟩ -
              (coordL xL ⟨u₀, hu₀⟩ / (k : ℤ)) * b u.1) % (M : ℤ)).toNat = (r u).val
          rw [hcu, hdiv0, zero_mul, sub_zero,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (r u).isLt)]
          exact Int.toNat_natCast _
    calc Nat.card (L ⧸ H.addSubgroupOf L)
        = Nat.card (Fin k × (σ.erase u₀ → Fin M)) := Nat.card_congr (Equiv.ofBijective ψ hbij)
      _ = k * M ^ (σ.erase u₀).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe]
  rw [hrel_L', hL'_idx, hrel_L, hL_idx] at htower
  have hpow : M ^ (σ.erase u₀).card * M = M ^ σ.card := by
    rw [← pow_succ, Finset.card_erase_add_one hu₀]
  have hfinal : M ^ σ.card * coneMult σ' = M ^ σ.card * k := by
    calc M ^ σ.card * coneMult σ' = k * M ^ (σ.erase u₀).card * M := htower
      _ = k * (M ^ (σ.erase u₀).card * M) := by ring
      _ = k * M ^ σ.card := by rw [hpow]
      _ = M ^ σ.card * k := by ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hM_pos _) hfinal

/-! ### Section 5: The Core Exponent-Increase Theorem -/

/-- Given a simplicial cone `τ` with `coneMult τ > 1` whose proper faces all have strictly
smaller multiplicity, there exists a primitive vector `v` in the relative interior of `τ`
such that for every simplicial cone `σ ⊇ τ` with `coneMult σ = coneMult τ` and every `u₀ ∈ τ`,
the replaced cone `insert v (σ.erase u₀)` either has strictly smaller multiplicity or has the
same multiplicity and strictly larger group exponent. -/
lemma exists_relint_subdivision_point {τ : Finset (Fin n → ℤ)}
    (hτ : IsSimplicialCone τ) (hM_gt : 1 < coneMult τ)
    (hmin : ∀ ρ : Finset (Fin n → ℤ), ρ ⊂ τ → coneMult ρ < coneMult τ) :
    ∃ v : Fin n → ℤ,
      IsPrimitive v ∧
      v ∈ coneLatN τ ∧
      (∀ u ∈ τ, 0 < coneCoord τ (toReal v) u ∧ coneCoord τ (toReal v) u ≤ 1) ∧
      ∀ (σ : Finset (Fin n → ℤ)), IsSimplicialCone σ → τ ⊆ σ → coneMult σ = coneMult τ →
        ∀ u₀ ∈ τ,
          let σ' := insert v (σ.erase u₀)
          coneMult σ' < coneMult τ ∨
          (coneMult σ' = coneMult τ ∧ coneExp τ < coneExp σ') := by
  classical
  set M := coneMult τ
  set E := coneExp τ
  have := coneGroup_finite hτ
  have hE_pos : 0 < E := coneExp_pos hτ
  have hExpEx : AddMonoid.ExponentExists (ConeGroup τ) :=
    AddMonoid.exponent_ne_zero.mp hE_pos.ne'
  obtain ⟨g, hg_ord⟩ := AddMonoid.exists_addOrderOf_eq_exponent hExpEx
  change addOrderOf g = E at hg_ord
  let vg_sub := coneGroupEquivParallelotope hτ g
  set vg : Fin n → ℤ := vg_sub.1
  have hvg_par : vg ∈ parallelotopeLatticePoints τ := vg_sub.2
  rcases hvg_par with ⟨lam, hlam, hvg_sum⟩
  have hvgN : vg ∈ coneLatN τ := (mem_coneSpan_iff τ (toReal vg)).mpr ⟨lam, hvg_sum⟩
  have hvg_coord : ∀ u ∈ τ, coneCoord τ (toReal vg) u = lam u :=
    fun u hu => coneCoord_unique hτ lam hvg_sum u hu
  have hvg_mk : (QuotientAddGroup.mk ⟨vg, hvgN⟩ : ConeGroup τ) = g := by
    apply (coneGroupEquivParallelotope hτ).injective
    apply Subtype.ext
    show reduceToParallelotope τ ⟨vg, hvgN⟩ = vg
    simp only [reduceToParallelotope]
    have hfl : ∑ u ∈ τ, ⌊coneCoord τ (toReal vg) u⌋ • u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [hvg_coord u hu, Int.floor_eq_zero_iff.mpr (hlam u hu), zero_zsmul]
    rw [hfl, sub_zero]
  let c : (Fin n → ℤ) → ℝ := fun u => if lam u = 0 then 1 else lam u
  let w : Fin n → ℤ := vg + ∑ u ∈ τ.filter (fun u => lam u = 0), u
  have hw_sum : toReal w = ∑ u ∈ τ, c u • toReal u := by
    simp only [w, toReal_add, toReal_sum, hvg_sum]
    have hfilt : ∑ u ∈ τ.filter (fun u => lam u = 0), toReal u =
        ∑ u ∈ τ, (if lam u = 0 then (1 : ℝ) else 0) • toReal u := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hfilt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← add_smul]
    simp only [c]
    split_ifs with h0
    · simp [h0]
    · simp
  have hwN : w ∈ coneLatN τ := (mem_coneSpan_iff τ (toReal w)).mpr ⟨c, hw_sum⟩
  have hc_bounds : ∀ u ∈ τ, 0 < c u ∧ c u ≤ 1 := by
    intro u hu
    simp only [c]
    split_ifs with h0
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨lt_of_le_of_ne (hlam u hu).1 (Ne.symm h0), (hlam u hu).2.le⟩
  have hτ_ne : τ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : M = 1 := by simp [M, hemp, coneMult_empty]
    omega
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 : ∑ u ∈ τ, c u • toReal u = 0 := by
      rw [← hw_sum, hw0, toReal_zero]
    obtain ⟨u, hu⟩ := hτ_ne
    have hcu0 := linear_comb_eq_zero hτ h0 u hu
    linarith [(hc_bounds u hu).1]
  obtain ⟨m, v, hm1, hvprim, hwm⟩ := exists_primitive_generator w hw_ne
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hv_sum : toReal v = ∑ u ∈ τ, (c u / (m : ℝ)) • toReal u := by
    have h1 : toReal w = (m : ℝ) • toReal v := by
      rw [hwm, toReal_smul_int]; norm_cast
    rw [hw_sum] at h1
    have h2 := congrArg (fun x => ((m : ℝ)⁻¹) • x) h1
    simp only [inv_smul_smul₀ hm_pos.ne', Finset.smul_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [div_eq_inv_mul, mul_smul]
  have hvN : v ∈ coneLatN τ :=
    (mem_coneSpan_iff τ (toReal v)).mpr ⟨fun u => c u / (m : ℝ), hv_sum⟩
  have hv_coord : ∀ u ∈ τ, coneCoord τ (toReal v) u = c u / (m : ℝ) :=
    fun u hu => coneCoord_unique hτ (fun w => c w / (m : ℝ)) hv_sum u hu
  refine ⟨v, hvprim, hvN, ?_, ?_⟩
  · intro u hu
    rw [hv_coord u hu]
    have hcb := hc_bounds u hu
    refine ⟨div_pos hcb.1 hm_pos, ?_⟩
    rw [div_le_one hm_pos]
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  · intro σ hσ hτσ hMσ u₀ hu₀
    set σ' := insert v (σ.erase u₀)
    have hvNσ : v ∈ coneLatN σ :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hτσ)) hvN
    have hv_coord_σ : ∀ u ∈ σ, coneCoord σ (toReal v) u =
        if u ∈ τ then c u / (m : ℝ) else 0 := by
      intro u hu
      refine coneCoord_unique hσ (fun w => if w ∈ τ then c w / (m : ℝ) else 0) ?_ u hu
      rw [hv_sum, ← Finset.sum_subset hτσ]
      · exact Finset.sum_congr rfl fun w hw => by simp [hw]
      · intro w _ hw; simp [hw]
    have hα_eq : coneCoord σ (toReal v) u₀ = c u₀ / (m : ℝ) := by
      rw [hv_coord_σ u₀ (hτσ hu₀), if_pos hu₀]
    have hα_pos : 0 < coneCoord σ (toReal v) u₀ := by
      rw [hα_eq]; exact div_pos (hc_bounds u₀ hu₀).1 hm_pos
    have hmult_formula := coneMult_replace hσ (hτσ hu₀) hvprim hvNσ hα_pos
    rw [hα_eq, hMσ] at hmult_formula
    have hα_le : c u₀ / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith [(hc_bounds u₀ hu₀).2]
    rcases lt_or_eq_of_le hα_le with hlt | heq1
    · left
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (coneMult_pos hτ)
      have hltR : (coneMult σ' : ℝ) < (M : ℝ) := by
        rw [hmult_formula]; nlinarith
      exact_mod_cast hltR
    · right
      have hmult_eq : coneMult σ' = M := by
        rw [heq1, one_mul] at hmult_formula
        exact_mod_cast hmult_formula
      refine ⟨hmult_eq, ?_⟩
      have hm_eq1 : m = 1 := by
        have h1 : (m : ℝ) = c u₀ := by
          have := (div_eq_one_iff_eq hm_pos.ne').mp heq1; linarith
        have h2 : (m : ℝ) ≤ 1 := by linarith [(hc_bounds u₀ hu₀).2]
        have h3 : m ≤ 1 := by exact_mod_cast h2
        omega
      have hv_eq_w : v = w := by
        rw [hwm, hm_eq1]; simp
      have hcu0_eq1 : c u₀ = 1 := by
        rw [hm_eq1] at heq1; simpa using heq1
      have hlam0 : lam u₀ = 0 := by
        by_contra hne
        have : c u₀ = lam u₀ := by simp [c, hne]
        linarith [(hlam u₀ hu₀).2]
      set τ' := insert v (τ.erase u₀)
      have hτ'σ' : τ' ⊆ σ' :=
        Finset.insert_subset_insert v (Finset.erase_subset_erase u₀ hτσ)
      have hσ' : IsSimplicialCone σ' :=
        isSimplicialCone_replace hσ (hτσ hu₀) hvprim hvNσ hα_pos.ne'
      have hτ'_mult : coneMult τ' = M := by
        have h1 := coneMult_replace hτ hu₀ hvprim hvN
          (by rw [hv_coord u₀ hu₀]; exact div_pos (hc_bounds u₀ hu₀).1 hm_pos)
        rw [hv_coord u₀ hu₀, heq1, one_mul] at h1
        exact_mod_cast h1
      have hexp_eq : coneExp τ' = coneExp σ' :=
        coneExp_eq_of_subset_of_mult_eq hσ' hτ'σ' (hτ'_mult.trans hmult_eq.symm)
      rw [← hexp_eq]
      set E' := coneExp τ'
      have hτ' : IsSimplicialCone τ' := isSimplicialCone_mono hσ' hτ'σ'
      have hspan_τ' : coneSpan τ' = coneSpan τ :=
        coneSpan_replace hu₀ hvN (by rw [hv_coord u₀ hu₀, heq1]; norm_num)
      have hN_τ' : coneLatN τ' = coneLatN τ := by ext x; simp [coneLatN, hspan_τ']
      have hv_not_er_τ : v ∉ τ.erase u₀ := by
        intro hv_in
        have hv_eq : toReal v = ∑ u ∈ τ, (if u = v then (1 : ℝ) else 0) • toReal u := by
          simp [Finset.mem_of_mem_erase hv_in]
        have hcoord := coneCoord_unique hτ (fun u => if u = v then (1 : ℝ) else 0) hv_eq u₀ hu₀
        have hne : u₀ ≠ v := (Finset.mem_erase.mp hv_in).1.symm
        simp [hne] at hcoord
        rw [hv_coord u₀ hu₀, heq1] at hcoord
        norm_num at hcoord
      have hu₀_N' : u₀ ∈ coneLatN τ' := by rw [hN_τ']; exact mem_coneLatN_self hu₀
      have hE'u0 : E' • u₀ ∈ coneLatL τ' := coneExp_nsmul_mem_coneLatL hτ' hu₀_N'
      rcases hE'u0 with ⟨a, ha⟩
      have hE'c : ∀ u ∈ τ.erase u₀, (E' : ℝ) * c u = -(a u : ℝ) := by
        have hR : toReal (E' • u₀) = toReal (∑ u ∈ τ', a u • u) := congrArg toReal ha
        rw [toReal_smul_nat, toReal_sum, Finset.sum_insert hv_not_er_τ, toReal_smul_int, hv_eq_w,
          hw_sum, Finset.smul_sum] at hR
        have hLHS : (E' : ℝ) • toReal u₀ =
            ∑ u ∈ τ, (if u = u₀ then (E' : ℝ) else 0) • toReal u := by simp [hu₀]
        have hRHS : ∑ u ∈ τ, (a w : ℝ) • (c u • toReal u) +
            ∑ u ∈ τ.erase u₀, toReal (a u • u) =
            ∑ u ∈ τ, ((a w : ℝ) * c u + (if u ∈ τ.erase u₀ then (a u : ℝ) else 0)) • toReal u := by
          have h1 : ∑ u ∈ τ.erase u₀, toReal (a u • u) =
              ∑ u ∈ τ, (if u ∈ τ.erase u₀ then (a u : ℝ) else 0) • toReal u := by
            rw [← Finset.sum_subset (Finset.erase_subset u₀ τ)]
            · exact Finset.sum_congr rfl fun u hu => by rw [toReal_smul_int]; simp [hu]
            · intro u _ hu; simp [hu]
          rw [h1, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [add_smul, mul_smul]
        rw [hLHS, hRHS] at hR
        have hcoeff := linear_comb_eq_iff hτ hR
        have hav_eq : (a w : ℝ) = (E' : ℝ) := by
          have h0 := hcoeff u₀ hu₀
          simp only [↓reduceIte, hcu0_eq1, mul_one, Finset.notMem_erase, add_zero] at h0
          linarith
        intro u hu
        have h0 := hcoeff u (Finset.mem_of_mem_erase hu)
        have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
        simp only [hne, ↓reduceIte, hu, hav_eq] at h0
        linarith
      have hE_dvd_E' : E ∣ E' := by
        have hvg_E' : E' • vg ∈ coneLatL τ := by
          have hN_smul : E' • vg ∈ coneLatN τ := (coneLatN τ).nsmul_mem hvgN E'
          change (⟨E' • vg, hN_smul⟩ : coneLatN τ) ∈ coneSubL τ
          rw [mem_coneLatL_iff_int_coords hτ]
          intro u hu
          have hc_smul : coneCoord τ (toReal (E' • vg)) u = (E' : ℝ) * lam u := by
            refine coneCoord_unique hτ (fun w => (E' : ℝ) * lam w) ?_ u hu
            rw [toReal_smul_nat, hvg_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun w _ => by rw [mul_smul]
          rw [hc_smul]
          by_cases hl0 : lam u = 0
          · exact ⟨0, by simp [hl0]⟩
          · have hu_ne : u ≠ u₀ := fun h => hl0 (h ▸ hlam0)
            have hu_er : u ∈ τ.erase u₀ := Finset.mem_erase.mpr ⟨hu_ne, hu⟩
            have hcu_eq : c u = lam u := by simp [c, hl0]
            exact ⟨-a u, by rw [← hcu_eq, hE'c u hu_er]; push_cast; rfl⟩
        have hq0 : E' • g = 0 := by
          rw [← hvg_mk]
          have hsm : (E' • (⟨vg, hvgN⟩ : coneLatN τ)) =
              ⟨E' • vg, (coneLatN τ).nsmul_mem hvgN E'⟩ := rfl
          rw [← QuotientAddGroup.mk_nsmul, hsm]
          exact (QuotientAddGroup.eq_zero_iff (⟨E' • vg, (coneLatN τ).nsmul_mem hvgN E'⟩ :
            coneLatN τ)).mpr hvg_E'
        rw [← hg_ord]
        exact addOrderOf_dvd_of_nsmul_eq_zero hq0
      have hE'_ne_E : E' ≠ E := by
        intro hEq
        have hface_lt : coneMult (τ.erase u₀) < M :=
          hmin (τ.erase u₀) (Finset.erase_ssubset hu₀)
        have ⟨x, hxN, hx_not_int⟩ : ∃ x : Fin n → ℤ, x ∈ coneLatN τ ∧
            ¬ ∃ z : ℤ, coneCoord τ (toReal x) u₀ = (z : ℝ) := by
          by_contra hall
          push Not at hall
          have hsurj : Function.Surjective (faceGroupHom (Finset.erase_subset u₀ τ)) := by
            intro q
            refine Quotient.inductionOn' q (fun x => ?_)
            obtain ⟨z, hz⟩ := hall x.1 x.2
            let x' : Fin n → ℤ := x.1 - z • u₀
            have hx'N : x' ∈ coneLatN (τ.erase u₀) := by
              rw [mem_coneLatN_iff, mem_coneSpan_iff]
              refine ⟨fun u => coneCoord τ (toReal x.1) u, ?_⟩
              rw [toReal_sub, toReal_smul_int]
              have hsum : toReal x.1 = ∑ u ∈ τ, coneCoord τ (toReal x.1) u • toReal u :=
                (coneCoord_sum x.2).symm
              conv_lhs => rw [hsum, ← Finset.add_sum_erase _ _ hu₀, hz]
              abel
            refine ⟨QuotientAddGroup.mk ⟨x', hx'N⟩, ?_⟩
            change (QuotientAddGroup.mk (⟨x',
                Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset u₀ τ))) hx'N⟩ :
                coneLatN τ) : ConeGroup τ) = QuotientAddGroup.mk x
            rw [QuotientAddGroup.eq]
            change -(x.1 - z • u₀) + x.1 ∈ coneLatL τ
            have : -(x.1 - z • u₀) + x.1 = z • u₀ := by abel
            rw [this]
            exact (coneLatL τ).zsmul_mem (mem_coneLatL_self hu₀) z
          have hbij : Function.Bijective (faceGroupHom (Finset.erase_subset u₀ τ)) :=
            ⟨faceGroupHom_injective hτ (Finset.erase_subset u₀ τ), hsurj⟩
          have hcard_eq' : coneMult (τ.erase u₀) = M := by
            rw [show M = coneMult τ from rfl,
              coneMult_eq_natCard (isSimplicialCone_mono hτ (Finset.erase_subset u₀ τ)),
              coneMult_eq_natCard hτ]
            exact Nat.card_congr (Equiv.ofBijective _ hbij)
          omega
        have hExL : E • x ∈ coneLatL τ := coneExp_nsmul_mem_coneLatL hτ hxN
        rcases hExL with ⟨kvec, hkvec⟩
        have hxN' : x ∈ coneLatN τ' := by rw [hN_τ']; exact hxN
        have hExL' : E • x ∈ coneLatL τ' := by
          rw [← hEq]; exact coneExp_nsmul_mem_coneLatL hτ' hxN'
        rcases hExL' with ⟨dvec, hdvec⟩
        have hk_coord : ∀ u ∈ τ, (kvec u : ℝ) = (E : ℝ) * coneCoord τ (toReal x) u := by
          intro u hu
          have h1 : (E : ℝ) • toReal x = ∑ w ∈ τ, (kvec w : ℝ) • toReal w := by
            rw [← toReal_smul_nat, hkvec, toReal_sum]
            exact Finset.sum_congr rfl fun w _ => toReal_smul_int _ _
          have h2 := coneCoord_unique hτ (fun w => (kvec w : ℝ)) h1 u hu
          have h3 := coneCoord_smul hτ (E : ℝ) hxN hu
          linarith
        have hkd : ∀ u ∈ τ.erase u₀, (kvec u₀ : ℝ) * c u = ((kvec u - dvec u : ℤ) : ℝ) := by
          have hR : toReal (∑ u ∈ τ, kvec u • u) = toReal (∑ u ∈ τ', dvec u • u) := by
            rw [← hkvec, ← hdvec]
          rw [toReal_sum, toReal_sum, Finset.sum_insert hv_not_er_τ, toReal_smul_int, hv_eq_w,
            hw_sum, Finset.smul_sum] at hR
          have hLHS : ∑ u ∈ τ, toReal (kvec u • u) = ∑ u ∈ τ, (kvec u : ℝ) • toReal u :=
            Finset.sum_congr rfl fun u _ => toReal_smul_int _ _
          have hRHS : ∑ u ∈ τ, (dvec w : ℝ) • (c u • toReal u) +
              ∑ u ∈ τ.erase u₀, toReal (dvec u • u) =
              ∑ u ∈ τ, ((dvec w : ℝ) * c u + (if u ∈ τ.erase u₀ then (dvec u : ℝ) else 0)) •
                toReal u := by
            have h1 : ∑ u ∈ τ.erase u₀, toReal (dvec u • u) =
                ∑ u ∈ τ, (if u ∈ τ.erase u₀ then (dvec u : ℝ) else 0) • toReal u := by
              rw [← Finset.sum_subset (Finset.erase_subset u₀ τ)]
              · exact Finset.sum_congr rfl fun u hu => by rw [toReal_smul_int]; simp [hu]
              · intro u _ hu; simp [hu]
            rw [h1, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by rw [add_smul, mul_smul]
          rw [hLHS, hRHS] at hR
          have hcoeff := linear_comb_eq_iff hτ hR
          have hdv_eq : (dvec w : ℝ) = (kvec u₀ : ℝ) := by
            have h0 := hcoeff u₀ hu₀
            simp only [hcu0_eq1, mul_one, Finset.notMem_erase, ↓reduceIte, add_zero] at h0
            linarith
          intro u hu
          have h0 := hcoeff u (Finset.mem_of_mem_erase hu)
          simp only [hu, ↓reduceIte, hdv_eq] at h0
          push_cast; linarith
        have hnot_dvd : ¬ (E : ℤ) ∣ kvec u₀ := by
          rintro ⟨z, hz⟩
          apply hx_not_int
          refine ⟨z, ?_⟩
          have h1 := hk_coord u₀ hu₀
          have h2 : (kvec u₀ : ℝ) = (E : ℝ) * (z : ℝ) := by exact_mod_cast hz
          have hER : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE_pos.ne'
          exact mul_left_cancel₀ hER (h1.symm.trans h2)
        set k0 := kvec u₀
        let g0 := Nat.gcd k0.natAbs E
        let b := E / g0
        have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_right _ hE_pos
        have hb_mul : b * g0 = E := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hb_ne1 : b ≠ 1 := by
          intro hb1
          have hEg : g0 = E := by rw [← hb_mul, hb1, one_mul]
          have hEdvd : E ∣ k0.natAbs := hEg ▸ Nat.gcd_dvd_left _ _
          exact hnot_dvd (Int.natCast_dvd.mpr hEdvd)
        obtain ⟨q, hq_prime, hq_dvd_b⟩ := Nat.exists_prime_and_dvd hb_ne1
        have hq_dvd_E : q ∣ E := dvd_trans hq_dvd_b ⟨g0, hb_mul.symm⟩
        have hcop : Nat.Coprime (k0.natAbs / g0) b := Nat.coprime_div_gcd_div_gcd hg0_pos
        have hq_dvd_a : ∀ u ∈ τ.erase u₀, (q : ℤ) ∣ (-a u) := by
          intro u hu
          have h1 : (E : ℝ) * c u = -(a u : ℝ) := by rw [← hEq]; exact hE'c u hu
          have h2 : (k0 : ℝ) * c u = ((kvec u - dvec u : ℤ) : ℝ) := hkd u hu
          have h3R : ((k0 * (-a u) : ℤ) : ℝ) = ((E * (kvec u - dvec u) : ℤ) : ℝ) := by
            push_cast
            calc (k0 : ℝ) * -(a u : ℝ) = (k0 : ℝ) * ((E : ℝ) * c u) := by rw [h1]
              _ = (E : ℝ) * ((k0 : ℝ) * c u) := by ring
              _ = (E : ℝ) * ((kvec u - dvec u : ℤ) : ℝ) := by rw [h2]
              _ = (E : ℝ) * ((kvec u : ℝ) - (dvec u : ℝ)) := by push_cast; rfl
          have h3 : k0 * (-a u) = (E : ℤ) * (kvec u - dvec u) := by exact_mod_cast h3R
          have h4 : k0.natAbs * (-a u).natAbs = E * (kvec u - dvec u).natAbs := by
            have := congrArg Int.natAbs h3
            simpa [Int.natAbs_mul] using this
          have h5 : (k0.natAbs / g0) * (-a u).natAbs = b * (kvec u - dvec u).natAbs := by
            have hk0_mul : (k0.natAbs / g0) * g0 = k0.natAbs :=
              Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
            have h6 : (k0.natAbs / g0) * (-a u).natAbs * g0 =
                b * (kvec u - dvec u).natAbs * g0 := by
              calc (k0.natAbs / g0) * (-a u).natAbs * g0
                  = ((k0.natAbs / g0) * g0) * (-a u).natAbs := by ring
                _ = k0.natAbs * (-a u).natAbs := by rw [hk0_mul]
                _ = E * (kvec u - dvec u).natAbs := h4
                _ = (b * g0) * (kvec u - dvec u).natAbs := by rw [hb_mul]
                _ = b * (kvec u - dvec u).natAbs * g0 := by ring
            exact Nat.eq_of_mul_eq_mul_right hg0_pos h6
          have hb_dvd : b ∣ (-a u).natAbs :=
            hcop.symm.dvd_of_dvd_mul_left ⟨(kvec u - dvec u).natAbs, h5⟩
          exact Int.natCast_dvd.mpr (dvd_trans hq_dvd_b hb_dvd)
        have hEq_vg : (E / q) • vg ∈ coneLatL τ := by
          have hN_smul : (E / q) • vg ∈ coneLatN τ := (coneLatN τ).nsmul_mem hvgN (E / q)
          change (⟨(E / q) • vg, hN_smul⟩ : coneLatN τ) ∈ coneSubL τ
          rw [mem_coneLatL_iff_int_coords hτ]
          intro u hu
          have hc_smul : coneCoord τ (toReal ((E / q) • vg)) u =
              ((E / q : ℕ) : ℝ) * lam u := by
            refine coneCoord_unique hτ (fun w => ((E / q : ℕ) : ℝ) * lam w) ?_ u hu
            rw [toReal_smul_nat, hvg_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun w _ => by rw [mul_smul]
          rw [hc_smul]
          by_cases hl0 : lam u = 0
          · exact ⟨0, by simp [hl0]⟩
          · have hu_ne : u ≠ u₀ := fun h => hl0 (h ▸ hlam0)
            have hu_er : u ∈ τ.erase u₀ := Finset.mem_erase.mpr ⟨hu_ne, hu⟩
            have hcu_eq : c u = lam u := by simp [c, hl0]
            obtain ⟨z, hz⟩ := hq_dvd_a u hu_er
            refine ⟨z, ?_⟩
            have hE_eq : ((E / q : ℕ) : ℝ) * (q : ℝ) = (E : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel hq_dvd_E
            have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
            have h1 : (E : ℝ) * lam u = (q : ℝ) * (z : ℝ) := by
              rw [← hcu_eq, ← hEq, hE'c u hu_er]
              have hz' : ((-a u : ℤ) : ℝ) = (q : ℝ) * (z : ℝ) := by exact_mod_cast hz
              simpa using hz'
            have h2 : ((E / q : ℕ) : ℝ) * lam u * (q : ℝ) = (z : ℝ) * (q : ℝ) := by
              calc ((E / q : ℕ) : ℝ) * lam u * (q : ℝ)
                  = (((E / q : ℕ) : ℝ) * (q : ℝ)) * lam u := by ring
                _ = (E : ℝ) * lam u := by rw [hE_eq]
                _ = (q : ℝ) * (z : ℝ) := h1
                _ = (z : ℝ) * (q : ℝ) := by ring
            exact mul_right_cancel₀ hqR h2
        have hq0 : (E / q) • g = 0 := by
          rw [← hvg_mk]
          have hsm : ((E / q) • (⟨vg, hvgN⟩ : coneLatN τ)) =
              ⟨(E / q) • vg, (coneLatN τ).nsmul_mem hvgN (E / q)⟩ := rfl
          rw [← QuotientAddGroup.mk_nsmul, hsm]
          exact (QuotientAddGroup.eq_zero_iff (⟨(E / q) • vg, (coneLatN τ).nsmul_mem hvgN (E / q)⟩ :
            coneLatN τ)).mpr hEq_vg
        have hdvd_contr : E ∣ (E / q) := by
          have h := addOrderOf_dvd_of_nsmul_eq_zero hq0
          rwa [hg_ord] at h
        have hEq_pos : 0 < E / q := Nat.div_pos (Nat.le_of_dvd hE_pos hq_dvd_E) hq_prime.pos
        have hEq_lt : E / q < E := Nat.div_lt_self hE_pos hq_prime.one_lt
        have hle := Nat.le_of_dvd hEq_pos hdvd_contr
        omega
      exact lt_of_le_of_ne (Nat.le_of_dvd (coneExp_pos hτ') hE_dvd_E') (Ne.symm hE'_ne_E)

/-! ### Section 6: Star Subdivision constructs a valid `SimplicialFan n` refining `F` -/

/-- The cones of the star subdivision of `F` through `v`. -/
noncomputable def starSubdivisionCones (F : SimplicialFan n) (v : Fin n → ℤ) :
    Finset (Finset (Fin n → ℤ)) := by
  classical
  exact (F.cones.filter (fun σ => toReal v ∉ coneSet σ)) ∪
    ((F.cones.filter (fun σ => toReal v ∈ coneSet σ)).biUnion fun σ =>
      (σ.powerset.filter (fun τ => toReal v ∉ coneSet τ)).image (insert v))

lemma mem_starSubdivisionCones {F : SimplicialFan n} {v : Fin n → ℤ} {ρ : Finset (Fin n → ℤ)} :
    ρ ∈ starSubdivisionCones F v ↔
      (ρ ∈ F.cones ∧ toReal v ∉ coneSet ρ) ∨
      (∃ σ ∈ F.cones, toReal v ∈ coneSet σ ∧
        ∃ τ : Finset (Fin n → ℤ), τ ⊆ σ ∧ toReal v ∉ coneSet τ ∧ ρ = insert v τ) := by
  classical
  simp only [starSubdivisionCones, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro (h | ⟨σ, ⟨hσ, hvσ⟩, τ, ⟨hτσ, hvτ⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨σ, hσ, hvσ, τ, hτσ, hvτ, rfl⟩
  · rintro (h | ⟨σ, hσ, hvσ, τ, hτσ, hvτ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨σ, ⟨hσ, hvσ⟩, τ, ⟨hτσ, hvτ⟩, rfl⟩

/-- Characterization of cones containing a relative-interior point `v` of `τ ∈ F.cones`. -/
lemma mem_coneSet_iff_subset {F : SimplicialFan n} {τ : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hτ_mem : τ ∈ F.cones) (hvN : v ∈ coneLatN τ)
    (hv_pos : ∀ u ∈ τ, 0 < coneCoord τ (toReal v) u) :
    ∀ σ ∈ F.cones, toReal v ∈ coneSet σ ↔ τ ⊆ σ := by
  have hv_in_τ : toReal v ∈ coneSet τ :=
    ⟨coneCoord τ (toReal v), fun u hu => (hv_pos u hu).le, (coneCoord_sum hvN).symm⟩
  intro σ hσ
  constructor
  · intro hvσ
    have hv_inter : toReal v ∈ coneSet (σ ∩ τ) := by
      rw [← F.inter_face σ hσ τ hτ_mem]
      exact ⟨hvσ, hv_in_τ⟩
    rcases hv_inter with ⟨c, _, hc⟩
    intro u hu
    classical
    have hsum : toReal v = ∑ w ∈ τ, (if w ∈ σ ∩ τ then c w else 0) • toReal w := by
      rw [hc]
      symm
      rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := σ) (s₂ := τ))]
      · exact Finset.sum_congr rfl fun w hw => by simp [hw]
      · intro w _ hw; simp [hw]
    have hcu := coneCoord_unique (F.simplicial τ hτ_mem)
      (fun w => if w ∈ σ ∩ τ then c w else 0) hsum u hu
    have hu_in : u ∈ σ ∩ τ := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hcu
      linarith [hv_pos u hu]
    exact (Finset.mem_inter.mp hu_in).1
  · intro hτσ
    exact coneSet_mono hτσ hv_in_τ

/-- Star subdivision of a simplicial fan `F` through a primitive point `v` in the relative
interior of a cone `τ ∈ F.cones` with `2 ≤ τ.card` (so `v` is not already a ray of `F`). -/
noncomputable def starSubdivide (F : SimplicialFan n) {τ : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hτ_mem : τ ∈ F.cones) (hτ_card : 2 ≤ τ.card)
    (hvprim : IsPrimitive v) (hvN : v ∈ coneLatN τ)
    (hv_pos : ∀ u ∈ τ, 0 < coneCoord τ (toReal v) u) :
    SimplicialFan n := by
  classical
  have hiff := mem_coneSet_iff_subset hτ_mem hvN hv_pos
  have hv_in_τ : toReal v ∈ coneSet τ := (hiff τ hτ_mem).mpr (Finset.Subset.refl τ)
  have hv_not_mem_cone : ∀ σ ∈ F.cones, v ∉ σ := by
    intro σ hσ hvσ
    have hsing : ({v} : Finset (Fin n → ℤ)) ∈ F.cones :=
      F.face_closed σ hσ {v} (Finset.singleton_subset_iff.mpr hvσ)
    have hv_in_sing : toReal v ∈ coneSet {v} := mem_coneSet_self (Finset.mem_singleton_self v)
    have hsub : τ ⊆ {v} := (hiff {v} hsing).mp hv_in_sing
    have hle : τ.card ≤ 1 := by
      calc τ.card ≤ ({v} : Finset (Fin n → ℤ)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton v
    omega
  have hv_coord_in : ∀ {σ : Finset (Fin n → ℤ)} (_ : σ ∈ F.cones) (_ : τ ⊆ σ),
      toReal v = ∑ u ∈ σ, (if u ∈ τ then coneCoord τ (toReal v) u else 0) • toReal u := by
    intro σ _ hτσ
    conv_lhs => rw [← coneCoord_sum hvN]
    rw [← Finset.sum_subset hτσ]
    · exact Finset.sum_congr rfl fun u hu => by simp [hu]
    · intro u _ hu; simp [hu]
  have hnew_sub : ∀ {σ ρ : Finset (Fin n → ℤ)}, σ ∈ F.cones → τ ⊆ σ → ρ ⊆ σ →
      coneSet (insert v ρ) ⊆ coneSet σ := by
    intro σ ρ hσ hτσ hρσ x ⟨c, hc, hx⟩
    have hv_not_ρ : v ∉ ρ := fun h => hv_not_mem_cone σ hσ (hρσ h)
    rw [Finset.sum_insert hv_not_ρ] at hx
    rw [hx]
    refine coneSet_add ?_ ?_
    · exact coneSet_smul (hc v (Finset.mem_insert_self _ _)) ((hiff σ hσ).mpr hτσ)
    · exact coneSet_mono hρσ ⟨c, fun u hu => hc u (Finset.mem_insert_of_mem hu), rfl⟩
  have hnew_simp : ∀ {σ ρ : Finset (Fin n → ℤ)}, σ ∈ F.cones → τ ⊆ σ → ρ ⊆ σ → ¬ τ ⊆ ρ →
      IsSimplicialCone (insert v ρ) := by
    intro σ ρ hσ hτσ hρσ hnot
    obtain ⟨u₀, hu₀τ, hu₀ρ⟩ : ∃ u₀ ∈ τ, u₀ ∉ ρ := Finset.not_subset.mp hnot
    have hσ_simp := F.simplicial σ hσ
    have hσ' : IsSimplicialCone (insert v (σ.erase u₀)) := by
      have hvNσ : v ∈ coneLatN σ :=
        Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hτσ)) hvN
      have hcu0 : coneCoord σ (toReal v) u₀ = coneCoord τ (toReal v) u₀ := by
        have := coneCoord_unique hσ_simp
          (fun u => if u ∈ τ then coneCoord τ (toReal v) u else 0)
          (hv_coord_in hσ hτσ) u₀ (hτσ hu₀τ)
        simpa [hu₀τ] using this
      exact isSimplicialCone_replace hσ_simp (hτσ hu₀τ) hvprim hvNσ
        (by rw [hcu0]; exact (hv_pos u₀ hu₀τ).ne')
    have hsub : insert v ρ ⊆ insert v (σ.erase u₀) :=
      Finset.insert_subset_insert v
        (fun u hu => Finset.mem_erase.mpr ⟨fun h => hu₀ρ (h ▸ hu), hρσ hu⟩)
    exact isSimplicialCone_mono hσ' hsub
  refine
    { cones := starSubdivisionCones F v
      empty_mem := by
        rw [mem_starSubdivisionCones]
        left
        refine ⟨F.empty_mem, ?_⟩
        rw [coneSet_empty, Set.mem_singleton_iff, toReal_eq_zero_iff]
        exact hvprim.1
      simplicial := by
        intro ρ hρ
        rw [mem_starSubdivisionCones] at hρ
        rcases hρ with ⟨hρ_mem, _⟩ | ⟨σ, hσ, hvσ, ρ₀, hρ₀σ, hvρ₀, rfl⟩
        · exact F.simplicial ρ hρ_mem
        · have hτσ := (hiff σ hσ).mp hvσ
          have hnot : ¬ τ ⊆ ρ₀ := fun h => hvρ₀ ((hiff ρ₀ (F.face_closed σ hσ ρ₀ hρ₀σ)).mpr h)
          exact hnew_simp hσ hτσ hρ₀σ hnot
      face_closed := by
        intro ρ hρ ρ' hρ'ρ
        rw [mem_starSubdivisionCones] at hρ ⊢
        rcases hρ with ⟨hρ_mem, hvρ⟩ | ⟨σ, hσ, hvσ, ρ₀, hρ₀σ, hvρ₀, rfl⟩
        · left
          exact ⟨F.face_closed ρ hρ_mem ρ' hρ'ρ, fun h => hvρ (coneSet_mono hρ'ρ h)⟩
        · by_cases hvρ' : v ∈ ρ'
          · right
            have her_sub : ρ'.erase v ⊆ ρ₀ := by
              intro u hu
              rcases Finset.mem_insert.mp (hρ'ρ (Finset.mem_of_mem_erase hu)) with h1 | h2
              · exact absurd h1 (Finset.mem_erase.mp hu).1
              · exact h2
            refine ⟨σ, hσ, hvσ, ρ'.erase v, Finset.Subset.trans her_sub hρ₀σ,
              fun h => hvρ₀ (coneSet_mono her_sub h), (Finset.insert_erase hvρ').symm⟩
          · left
            have hsub_ρ₀ : ρ' ⊆ ρ₀ := by
              intro u hu
              rcases Finset.mem_insert.mp (hρ'ρ hu) with h1 | h2
              · exact absurd (h1 ▸ hu) hvρ'
              · exact h2
            exact ⟨F.face_closed σ hσ ρ' (Finset.Subset.trans hsub_ρ₀ hρ₀σ),
              fun h => hvρ₀ (coneSet_mono hsub_ρ₀ h)⟩
      inter_face := by
        intro ρ₁ hρ₁ ρ₂ hρ₂
        apply Set.Subset.antisymm
        · rw [mem_starSubdivisionCones] at hρ₁ hρ₂
          rcases hρ₁ with ⟨h₁_mem, hv₁⟩ | ⟨σ₁, hσ₁, hvσ₁, ρ₁', hρ₁'σ₁, hvρ₁', rfl⟩
          · rcases hρ₂ with ⟨h₂_mem, _⟩ | ⟨σ₂, hσ₂, hvσ₂, ρ₂', hρ₂'σ₂, hvρ₂', rfl⟩
            · rw [F.inter_face ρ₁ h₁_mem ρ₂ h₂_mem]
            · have hτσ₂ := (hiff σ₂ hσ₂).mp hvσ₂
              have hv_not_ρ₂' : v ∉ ρ₂' := fun h => hv_not_mem_cone σ₂ hσ₂ (hρ₂'σ₂ h)
              rintro x ⟨hx₁, hx₂⟩
              have hxσ₂ : x ∈ coneSet σ₂ := hnew_sub hσ₂ hτσ₂ hρ₂'σ₂ hx₂
              have hx_inter : x ∈ coneSet (ρ₁ ∩ σ₂) := by
                rw [← F.inter_face ρ₁ h₁_mem σ₂ hσ₂]; exact ⟨hx₁, hxσ₂⟩
              have h_not_inter : ¬ τ ⊆ ρ₁ ∩ σ₂ := by
                intro hsub
                exact hv₁ ((hiff ρ₁ h₁_mem).mpr (Finset.Subset.trans hsub Finset.inter_subset_left))
              obtain ⟨u₀, hu₀τ, hu₀_not⟩ : ∃ u₀ ∈ τ, u₀ ∉ ρ₁ ∩ σ₂ :=
                Finset.not_subset.mp h_not_inter
              rcases hx₂ with ⟨c₂, hc₂, hx₂_eq⟩
              rcases hx_inter with ⟨cI, hcI, hxI_eq⟩
              have hx₂_in_σ₂ : x = ∑ u ∈ σ₂,
                  ((if u ∈ ρ₂' then c₂ u else 0) +
                   c₂ v * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u := by
                rw [hx₂_eq, Finset.sum_insert hv_not_ρ₂']
                conv_lhs => rw [hv_coord_in hσ₂ hτσ₂]
                rw [Finset.smul_sum]
                have h1 : ∑ u ∈ ρ₂', c₂ u • toReal u =
                    ∑ u ∈ σ₂, (if u ∈ ρ₂' then c₂ u else 0) • toReal u := by
                  rw [← Finset.sum_subset hρ₂'σ₂]
                  · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                  · intro u _ hu; simp [hu]
                rw [h1, add_comm, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun u _ => by rw [add_smul, mul_smul]
              have hxI_in_σ₂ : x = ∑ u ∈ σ₂,
                  (if u ∈ ρ₁ ∩ σ₂ then cI u else 0) • toReal u := by
                rw [hxI_eq]
                symm
                rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := ρ₁) (s₂ := σ₂))]
                · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                · intro u _ hu; simp [hu]
              have hcoeff := linear_comb_eq_iff (F.simplicial σ₂ hσ₂)
                (hx₂_in_σ₂.symm.trans hxI_in_σ₂)
              have hc2v_zero : c₂ v = 0 := by
                have h0 := hcoeff u₀ (hτσ₂ hu₀τ)
                simp only [hu₀τ, ↓reduceIte, hu₀_not] at h0
                have hnn1 : 0 ≤ (if u₀ ∈ ρ₂' then c₂ u₀ else 0) := by
                  split_ifs with h
                  · exact hc₂ u₀ (Finset.mem_insert_of_mem h)
                  · exact le_rfl
                have hnn2 : 0 ≤ c₂ v * coneCoord τ (toReal v) u₀ :=
                  mul_nonneg (hc₂ v (Finset.mem_insert_self _ _)) (hv_pos u₀ hu₀τ).le
                have hprod0 : c₂ v * coneCoord τ (toReal v) u₀ = 0 := by linarith
                exact (mul_eq_zero.mp hprod0).resolve_right (hv_pos u₀ hu₀τ).ne'
              have hsub_inter : ρ₁ ∩ ρ₂' ⊆ ρ₁ ∩ insert v ρ₂' :=
                Finset.inter_subset_inter_left (Finset.subset_insert v ρ₂')
              refine coneSet_mono hsub_inter ?_
              refine ⟨c₂, fun u hu => hc₂ u (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).2), ?_⟩
              rw [hx₂_eq, Finset.sum_insert hv_not_ρ₂', hc2v_zero, zero_smul, zero_add]
              rw [← Finset.sum_subset Finset.inter_subset_right]
              intro u hu₂ hu_not
              have hu_not_I : u ∉ ρ₁ ∩ σ₂ := fun h =>
                hu_not (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, hu₂⟩)
              have h0 := hcoeff u (hρ₂'σ₂ hu₂)
              simp only [hu₂, ↓reduceIte, hc2v_zero, zero_mul, add_zero, hu_not_I] at h0
              simp [h0]
          · rcases hρ₂ with ⟨h₂_mem, hv₂⟩ | ⟨σ₂, hσ₂, hvσ₂, ρ₂', hρ₂'σ₂, hvρ₂', rfl⟩
            · have hτσ₁ := (hiff σ₁ hσ₁).mp hvσ₁
              have hv_not_ρ₁' : v ∉ ρ₁' := fun h => hv_not_mem_cone σ₁ hσ₁ (hρ₁'σ₁ h)
              rintro x ⟨hx₁, hx₂⟩
              have hxσ₁ : x ∈ coneSet σ₁ := hnew_sub hσ₁ hτσ₁ hρ₁'σ₁ hx₁
              have hx_inter : x ∈ coneSet (ρ₂ ∩ σ₁) := by
                rw [← F.inter_face ρ₂ h₂_mem σ₁ hσ₁]; exact ⟨hx₂, hxσ₁⟩
              have h_not_inter : ¬ τ ⊆ ρ₂ ∩ σ₁ := by
                intro hsub
                exact hv₂ ((hiff ρ₂ h₂_mem).mpr (Finset.Subset.trans hsub Finset.inter_subset_left))
              obtain ⟨u₀, hu₀τ, hu₀_not⟩ := Finset.not_subset.mp h_not_inter
              rcases hx₁ with ⟨c₁, hc₁, hx₁_eq⟩
              rcases hx_inter with ⟨cI, hcI, hxI_eq⟩
              have hx₁_in_σ₁ : x = ∑ u ∈ σ₁,
                  ((if u ∈ ρ₁' then c₁ u else 0) +
                   c₁ v * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u := by
                rw [hx₁_eq, Finset.sum_insert hv_not_ρ₁']
                conv_lhs => rw [hv_coord_in hσ₁ hτσ₁]
                rw [Finset.smul_sum]
                have h1 : ∑ u ∈ ρ₁', c₁ u • toReal u =
                    ∑ u ∈ σ₁, (if u ∈ ρ₁' then c₁ u else 0) • toReal u := by
                  rw [← Finset.sum_subset hρ₁'σ₁]
                  · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                  · intro u _ hu; simp [hu]
                rw [h1, add_comm, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun u _ => by rw [add_smul, mul_smul]
              have hxI_in_σ₁ : x = ∑ u ∈ σ₁,
                  (if u ∈ ρ₂ ∩ σ₁ then cI u else 0) • toReal u := by
                rw [hxI_eq]
                symm
                rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := ρ₂) (s₂ := σ₁))]
                · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                · intro u _ hu; simp [hu]
              have hcoeff := linear_comb_eq_iff (F.simplicial σ₁ hσ₁)
                (hx₁_in_σ₁.symm.trans hxI_in_σ₁)
              have hc1v_zero : c₁ v = 0 := by
                have h0 := hcoeff u₀ (hτσ₁ hu₀τ)
                simp only [hu₀τ, ↓reduceIte, hu₀_not] at h0
                have hnn1 : 0 ≤ (if u₀ ∈ ρ₁' then c₁ u₀ else 0) := by
                  split_ifs with h
                  · exact hc₁ u₀ (Finset.mem_insert_of_mem h)
                  · exact le_rfl
                have hnn2 : 0 ≤ c₁ v * coneCoord τ (toReal v) u₀ :=
                  mul_nonneg (hc₁ v (Finset.mem_insert_self _ _)) (hv_pos u₀ hu₀τ).le
                have hprod0 : c₁ v * coneCoord τ (toReal v) u₀ = 0 := by linarith
                exact (mul_eq_zero.mp hprod0).resolve_right (hv_pos u₀ hu₀τ).ne'
              have hsub_inter : ρ₁' ∩ ρ₂ ⊆ insert v ρ₁' ∩ ρ₂ :=
                Finset.inter_subset_inter_right (Finset.subset_insert v ρ₁')
              refine coneSet_mono hsub_inter ?_
              refine ⟨c₁, fun u hu => hc₁ u (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).1), ?_⟩
              rw [hx₁_eq, Finset.sum_insert hv_not_ρ₁', hc1v_zero, zero_smul, zero_add]
              rw [← Finset.sum_subset Finset.inter_subset_left]
              intro u hu₁ hu_not
              have hu_not_I : u ∉ ρ₂ ∩ σ₁ := fun h =>
                hu_not (Finset.mem_inter.mpr ⟨hu₁, (Finset.mem_inter.mp h).1⟩)
              have h0 := hcoeff u (hρ₁'σ₁ hu₁)
              simp only [hu₁, ↓reduceIte, hc1v_zero, zero_mul, add_zero, hu_not_I] at h0
              simp [h0]
            · have hτσ₁ := (hiff σ₁ hσ₁).mp hvσ₁
              have hτσ₂ := (hiff σ₂ hσ₂).mp hvσ₂
              have hτ_inter : τ ⊆ σ₁ ∩ σ₂ := Finset.subset_inter hτσ₁ hτσ₂
              have hv_not_ρ₁' : v ∉ ρ₁' := fun h => hv_not_mem_cone σ₁ hσ₁ (hρ₁'σ₁ h)
              have hv_not_ρ₂' : v ∉ ρ₂' := fun h => hv_not_mem_cone σ₂ hσ₂ (hρ₂'σ₂ h)
              have hnot₁ : ¬ τ ⊆ ρ₁' := fun h =>
                hvρ₁' ((hiff ρ₁' (F.face_closed σ₁ hσ₁ ρ₁' hρ₁'σ₁)).mpr h)
              have hnot₂ : ¬ τ ⊆ ρ₂' := fun h =>
                hvρ₂' ((hiff ρ₂' (F.face_closed σ₂ hσ₂ ρ₂' hρ₂'σ₂)).mpr h)
              obtain ⟨u₁, hu₁τ, hu₁_not⟩ := Finset.not_subset.mp hnot₁
              obtain ⟨u₂, hu₂τ, hu₂_not⟩ := Finset.not_subset.mp hnot₂
              rintro x ⟨hx₁, hx₂⟩
              have hx_inter : x ∈ coneSet (σ₁ ∩ σ₂) := by
                rw [← F.inter_face σ₁ hσ₁ σ₂ hσ₂]
                exact ⟨hnew_sub hσ₁ hτσ₁ hρ₁'σ₁ hx₁, hnew_sub hσ₂ hτσ₂ hρ₂'σ₂ hx₂⟩
              rcases hx₁ with ⟨c₁, hc₁, hx₁_eq⟩
              rcases hx₂ with ⟨c₂, hc₂, hx₂_eq⟩
              rcases hx_inter with ⟨cI, hcI, hxI_eq⟩
              have hx₁_in_σ₁ : x = ∑ u ∈ σ₁,
                  ((if u ∈ ρ₁' then c₁ u else 0) +
                   c₁ v * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u := by
                rw [hx₁_eq, Finset.sum_insert hv_not_ρ₁']
                conv_lhs => rw [hv_coord_in hσ₁ hτσ₁]
                rw [Finset.smul_sum]
                have h1 : ∑ u ∈ ρ₁', c₁ u • toReal u =
                    ∑ u ∈ σ₁, (if u ∈ ρ₁' then c₁ u else 0) • toReal u := by
                  rw [← Finset.sum_subset hρ₁'σ₁]
                  · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                  · intro u _ hu; simp [hu]
                rw [h1, add_comm, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun u _ => by rw [add_smul, mul_smul]
              have hxI_in_σ₁ : x = ∑ u ∈ σ₁,
                  (if u ∈ σ₁ ∩ σ₂ then cI u else 0) • toReal u := by
                rw [hxI_eq]
                symm
                rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := σ₁) (s₂ := σ₂))]
                · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                · intro u _ hu; simp [hu]
              have hcoeff₁ := linear_comb_eq_iff (F.simplicial σ₁ hσ₁)
                (hx₁_in_σ₁.symm.trans hxI_in_σ₁)
              have hx₂_in_σ₂ : x = ∑ u ∈ σ₂,
                  ((if u ∈ ρ₂' then c₂ u else 0) +
                   c₂ v * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u := by
                rw [hx₂_eq, Finset.sum_insert hv_not_ρ₂']
                conv_lhs => rw [hv_coord_in hσ₂ hτσ₂]
                rw [Finset.smul_sum]
                have h1 : ∑ u ∈ ρ₂', c₂ u • toReal u =
                    ∑ u ∈ σ₂, (if u ∈ ρ₂' then c₂ u else 0) • toReal u := by
                  rw [← Finset.sum_subset hρ₂'σ₂]
                  · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                  · intro u _ hu; simp [hu]
                rw [h1, add_comm, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun u _ => by rw [add_smul, mul_smul]
              have hxI_in_σ₂ : x = ∑ u ∈ σ₂,
                  (if u ∈ σ₁ ∩ σ₂ then cI u else 0) • toReal u := by
                rw [hxI_eq]
                symm
                rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := σ₁) (s₂ := σ₂))]
                · exact Finset.sum_congr rfl fun u hu => by simp [hu]
                · intro u _ hu; simp [hu]
              have hcoeff₂ := linear_comb_eq_iff (F.simplicial σ₂ hσ₂)
                (hx₂_in_σ₂.symm.trans hxI_in_σ₂)
              have hc1v_ge : c₂ v ≤ c₁ v := by
                have hA := hcoeff₁ u₁ (hτσ₁ hu₁τ)
                have hB := hcoeff₂ u₁ (hτσ₂ hu₁τ)
                simp only [hu₁_not, ↓reduceIte, zero_add, hu₁τ, hτ_inter hu₁τ] at hA
                simp only [hu₁τ, ↓reduceIte, hτ_inter hu₁τ] at hB
                have hnn : 0 ≤ (if u₁ ∈ ρ₂' then c₂ u₁ else 0) := by
                  split_ifs with h
                  · exact hc₂ u₁ (Finset.mem_insert_of_mem h)
                  · exact le_rfl
                have hpos1 := hv_pos u₁ hu₁τ
                nlinarith
              have hc2v_ge : c₁ v ≤ c₂ v := by
                have hA := hcoeff₁ u₂ (hτσ₁ hu₂τ)
                have hB := hcoeff₂ u₂ (hτσ₂ hu₂τ)
                simp only [hu₂τ, ↓reduceIte, hτ_inter hu₂τ] at hA
                simp only [hu₂_not, ↓reduceIte, zero_add, hu₂τ, hτ_inter hu₂τ] at hB
                have hnn : 0 ≤ (if u₂ ∈ ρ₁' then c₁ u₂ else 0) := by
                  split_ifs with h
                  · exact hc₁ u₂ (Finset.mem_insert_of_mem h)
                  · exact le_rfl
                have hpos2 := hv_pos u₂ hu₂τ
                nlinarith
              have hcv_eq : c₁ v = c₂ v := le_antisymm hc2v_ge hc1v_ge
              have hcu_zero : ∀ u ∈ ρ₁', u ∉ ρ₂' → c₁ u = 0 := by
                intro u hu₁ hu₂
                by_cases hu_in_I : u ∈ σ₁ ∩ σ₂
                · have hA := hcoeff₁ u (hρ₁'σ₁ hu₁)
                  have hB := hcoeff₂ u (Finset.mem_inter.mp hu_in_I).2
                  simp only [hu₁, ↓reduceIte, hu_in_I] at hA
                  simp only [hu₂, ↓reduceIte, zero_add, hu_in_I] at hB
                  rw [hcv_eq] at hA
                  linarith
                · have hA := hcoeff₁ u (hρ₁'σ₁ hu₁)
                  simp only [hu₁, ↓reduceIte, hu_in_I] at hA
                  have hnn : 0 ≤ c₁ v * (if u ∈ τ then coneCoord τ (toReal v) u else 0) := by
                    apply mul_nonneg (hc₁ v (Finset.mem_insert_self _ _))
                    split_ifs with h
                    · exact (hv_pos u h).le
                    · exact le_rfl
                  have hnn1 : 0 ≤ c₁ u := hc₁ u (Finset.mem_insert_of_mem hu₁)
                  linarith
              have hinter_eq : insert v ρ₁' ∩ insert v ρ₂' = insert v (ρ₁' ∩ ρ₂') := by
                ext u; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
              rw [hinter_eq]
              refine ⟨c₁, fun u hu => ?_, ?_⟩
              · rcases Finset.mem_insert.mp hu with hEq | hu'
                · rw [hEq]; exact hc₁ v (Finset.mem_insert_self _ _)
                · exact hc₁ u (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu').1)
              · have hv_not_inter : v ∉ ρ₁' ∩ ρ₂' := fun h => hv_not_ρ₁' (Finset.mem_inter.mp h).1
                rw [hx₁_eq, Finset.sum_insert hv_not_ρ₁', Finset.sum_insert hv_not_inter]
                congr 1
                rw [← Finset.sum_subset Finset.inter_subset_left]
                intro u hu₁ hu_not
                have hu₂ : u ∉ ρ₂' := fun h => hu_not (Finset.mem_inter.mpr ⟨hu₁, h⟩)
                simp [hcu_zero u hu₁ hu₂]
        · exact Set.subset_inter (coneSet_mono Finset.inter_subset_left)
            (coneSet_mono Finset.inter_subset_right) }

lemma starSubdivide_isStarSubdivision (F : SimplicialFan n) {τ : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hτ_mem : τ ∈ F.cones) (hτ_card : 2 ≤ τ.card)
    (hvprim : IsPrimitive v) (hvN : v ∈ coneLatN τ)
    (hv_pos : ∀ u ∈ τ, 0 < coneCoord τ (toReal v) u) :
    IsStarSubdivision F v (starSubdivide F hτ_mem hτ_card hvprim hvN hv_pos) := by
  refine ⟨hvprim, ?_, fun ρ => mem_starSubdivisionCones⟩
  have hv_in_τ : toReal v ∈ coneSet τ :=
    ⟨coneCoord τ (toReal v), fun u hu => (hv_pos u hu).le, (coneCoord_sum hvN).symm⟩
  exact Set.mem_biUnion hτ_mem hv_in_τ

lemma starSubdivide_isRefinement (F : SimplicialFan n) {τ : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hτ_mem : τ ∈ F.cones) (hτ_card : 2 ≤ τ.card)
    (hvprim : IsPrimitive v) (hvN : v ∈ coneLatN τ)
    (hv_pos : ∀ u ∈ τ, 0 < coneCoord τ (toReal v) u) :
    IsRefinement (starSubdivide F hτ_mem hτ_card hvprim hvN hv_pos) F := by
  classical
  set F' := starSubdivide F hτ_mem hτ_card hvprim hvN hv_pos
  have hiff := mem_coneSet_iff_subset hτ_mem hvN hv_pos
  have hcone_sub : ∀ ρ ∈ F'.cones, ∃ σ ∈ F.cones, coneSet ρ ⊆ coneSet σ := by
    intro ρ hρ
    rw [show ρ ∈ F'.cones ↔ ρ ∈ starSubdivisionCones F v from Iff.rfl,
      mem_starSubdivisionCones] at hρ
    rcases hρ with ⟨hρ_mem, _⟩ | ⟨σ, hσ, hvσ, ρ₀, hρ₀σ, _, rfl⟩
    · exact ⟨ρ, hρ_mem, Set.Subset.refl _⟩
    · refine ⟨σ, hσ, ?_⟩
      rintro x ⟨c, hc, rfl⟩
      by_cases hvρ₀ : v ∈ ρ₀
      · rw [Finset.insert_eq_of_mem hvρ₀]
        exact coneSet_mono hρ₀σ ⟨c, fun u hu => hc u (Finset.mem_insert_of_mem hu), rfl⟩
      · rw [Finset.sum_insert hvρ₀]
        exact coneSet_add (coneSet_smul (hc v (Finset.mem_insert_self _ _)) hvσ)
          (coneSet_mono hρ₀σ ⟨c, fun u hu => hc u (Finset.mem_insert_of_mem hu), rfl⟩)
  refine ⟨?_, hcone_sub⟩
  apply Set.Subset.antisymm
  · rintro x hx
    rw [fanSupport, Set.mem_iUnion₂] at hx ⊢
    rcases hx with ⟨ρ, hρ, hxρ⟩
    obtain ⟨σ, hσ, hsub⟩ := hcone_sub ρ hρ
    exact ⟨σ, hσ, hsub hxρ⟩
  · rintro x hx
    rw [fanSupport, Set.mem_iUnion₂] at hx ⊢
    rcases hx with ⟨σ, hσ, hxσ⟩
    by_cases hvσ : toReal v ∈ coneSet σ
    · have hτσ : τ ⊆ σ := (hiff σ hσ).mp hvσ
      rcases hxσ with ⟨c, hc, hx_eq⟩
      have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀τ, hu₀_min⟩ := Finset.exists_min_image τ
        (fun u => c u / coneCoord τ (toReal v) u) hτ_ne
      set γ := c u₀ / coneCoord τ (toReal v) u₀
      have hγ_nn : 0 ≤ γ := div_nonneg (hc u₀ (hτσ hu₀τ)) (hv_pos u₀ hu₀τ).le
      have hv_not_er : toReal v ∉ coneSet (σ.erase u₀) := by
        intro h
        have hsub := (hiff (σ.erase u₀) (F.face_closed σ hσ _ (Finset.erase_subset u₀ σ))).mp h
        exact (Finset.notMem_erase u₀ σ) (hsub hu₀τ)
      have hmem_new : insert v (σ.erase u₀) ∈ F'.cones := by
        rw [show insert v (σ.erase u₀) ∈ F'.cones ↔
            insert v (σ.erase u₀) ∈ starSubdivisionCones F v from Iff.rfl,
          mem_starSubdivisionCones]
        exact Or.inr ⟨σ, hσ, hvσ, σ.erase u₀, Finset.erase_subset u₀ σ, hv_not_er, rfl⟩
      have hv_not_σ : v ∉ σ := by
        intro hv_in
        have hsing := F.face_closed σ hσ {v} (Finset.singleton_subset_iff.mpr hv_in)
        have hsub := (hiff {v} hsing).mp (mem_coneSet_self (Finset.mem_singleton_self v))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle; omega
      have hv_not_er' : v ∉ σ.erase u₀ := fun h => hv_not_σ (Finset.mem_of_mem_erase h)
      refine ⟨insert v (σ.erase u₀), hmem_new, ?_⟩
      refine ⟨fun u => if u = v then γ else
          c u - γ * (if u ∈ τ then coneCoord τ (toReal v) u else 0), ?_, ?_⟩
      · intro u hu
        dsimp only
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp [hγ_nn]
        · have hne : u ≠ v := fun h => hv_not_er' (h ▸ hu')
          simp only [hne, ↓reduceIte]
          split_ifs with huτ
          · have hle := hu₀_min u huτ
            have hpos := hv_pos u huτ
            have : γ * coneCoord τ (toReal v) u ≤ c u := (le_div_iff₀ hpos).mp hle
            linarith
          · rw [mul_zero, sub_zero]
            exact hc u (Finset.mem_of_mem_erase hu')
      · rw [Finset.sum_insert hv_not_er']
        simp only [↓reduceIte]
        have h1 : γ • toReal v =
            ∑ u ∈ σ, (γ * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u := by
          conv_lhs => rw [← coneCoord_sum hvN]
          rw [Finset.smul_sum, ← Finset.sum_subset hτσ]
          · exact Finset.sum_congr rfl fun u hu => by simp [hu, mul_smul]
          · intro u _ hu; simp [hu]
        have h2 : ∑ u ∈ σ.erase u₀,
            (if u = v then γ else
              c u - γ * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u =
            ∑ u ∈ σ, (c u - γ * (if u ∈ τ then coneCoord τ (toReal v) u else 0)) • toReal u := by
          rw [← Finset.sum_subset (Finset.erase_subset u₀ σ)]
          · refine Finset.sum_congr rfl fun u hu => ?_
            have hne : u ≠ v := fun h => hv_not_er' (h ▸ hu)
            simp [hne]
          · intro u huσ hu_er
            have hu_eq : u = u₀ := by
              by_contra hne; exact hu_er (Finset.mem_erase.mpr ⟨hne, huσ⟩)
            rw [hu_eq]
            simp only [hu₀τ, ↓reduceIte, γ]
            rw [div_mul_cancel₀ _ (hv_pos u₀ hu₀τ).ne', sub_self, zero_smul]
        rw [h1, h2, ← Finset.sum_add_distrib, hx_eq]
        exact Finset.sum_congr rfl fun u _ => by rw [← add_smul]; ring_nf
    · refine ⟨σ, ?_, hxσ⟩
      rw [show σ ∈ F'.cones ↔ σ ∈ starSubdivisionCones F v from Iff.rfl,
        mem_starSubdivisionCones]
      exact Or.inl ⟨hσ, hvσ⟩

lemma isRefinement_refl (F : SimplicialFan n) : IsRefinement F F :=
  ⟨rfl, fun σ hσ => ⟨σ, hσ, Set.Subset.refl _⟩⟩

lemma isRefinement_trans {F₂ F₁ F₀ : SimplicialFan n}
    (h₂₁ : IsRefinement F₂ F₁) (h₁₀ : IsRefinement F₁ F₀) : IsRefinement F₂ F₀ := by
  refine ⟨h₂₁.1.trans h₁₀.1, fun σ₂ hσ₂ => ?_⟩
  obtain ⟨σ₁, hσ₁, hsub₁⟩ := h₂₁.2 σ₂ hσ₂
  obtain ⟨σ₀, hσ₀, hsub₀⟩ := h₁₀.2 σ₁ hσ₁
  exact ⟨σ₀, hσ₀, Set.Subset.trans hsub₁ hsub₀⟩

/-! ### Section 7: The Step-by-Step Resolution Rule and Termination Proof -/

lemma fanMaxMult_pos (F : SimplicialFan n) : 0 < fanMaxMult F := by
  have h1 : 1 = coneMult (∅ : Finset (Fin n → ℤ)) := coneMult_empty.symm
  have h2 : coneMult (∅ : Finset (Fin n → ℤ)) ≤ fanMaxMult F :=
    Finset.le_sup (f := coneMult) F.empty_mem
  omega

lemma coneMult_le_fanMaxMult {F : SimplicialFan n} {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ F.cones) :
    coneMult σ ≤ fanMaxMult F :=
  Finset.le_sup (f := coneMult) hσ

/-- The set of cones of maximal multiplicity in `F`. -/
noncomputable def maxMultCones (F : SimplicialFan n) : Finset (Finset (Fin n → ℤ)) := by
  classical
  exact F.cones.filter (fun σ => coneMult σ = fanMaxMult F)

lemma maxMultCones_nonempty (F : SimplicialFan n) : (maxMultCones F).Nonempty := by
  classical
  have hne : F.cones.Nonempty := ⟨∅, F.empty_mem⟩
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image F.cones coneMult hne
  refine ⟨σ, Finset.mem_filter.mpr ⟨hσ, ?_⟩⟩
  apply le_antisymm (coneMult_le_fanMaxMult hσ)
  exact Finset.sup_le fun ρ hρ => hmax ρ hρ

/-- The minimal group exponent among all cones of maximal multiplicity in `F`. -/
noncomputable def fanMinExpOfMax (F : SimplicialFan n) : ℕ :=
  (maxMultCones F).inf' (maxMultCones_nonempty F) coneExp

lemma fanMinExpOfMax_le_maxMult (F : SimplicialFan n) :
    fanMinExpOfMax F ≤ fanMaxMult F := by
  classical
  obtain ⟨σ, hσ⟩ := maxMultCones_nonempty F
  have hmem := Finset.mem_filter.mp hσ
  calc fanMinExpOfMax F ≤ coneExp σ := Finset.inf'_le coneExp hσ
    _ ≤ coneMult σ := coneExp_le_coneMult (F.simplicial σ hmem.1)
    _ = fanMaxMult F := hmem.2

/-- The set of cones of maximal multiplicity and minimal exponent in `F`. -/
noncomputable def criticalCones (F : SimplicialFan n) : Finset (Finset (Fin n → ℤ)) := by
  classical
  exact (maxMultCones F).filter (fun σ => coneExp σ = fanMinExpOfMax F)

lemma criticalCones_nonempty (F : SimplicialFan n) : (criticalCones F).Nonempty := by
  classical
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image (maxMultCones F) coneExp (maxMultCones_nonempty F)
  refine ⟨σ, Finset.mem_filter.mpr ⟨hσ, ?_⟩⟩
  apply le_antisymm
  · exact Finset.le_inf' (maxMultCones_nonempty F) _ hmin
  · exact Finset.inf'_le coneExp hσ

/-- Existence of a single good star-subdivision step whenever `1 < fanMaxMult F`. -/
lemma exists_good_step (F : SimplicialFan n) (hM_gt : 1 < fanMaxMult F) :
    ∃ (v : Fin n → ℤ) (F' : SimplicialFan n),
      IsStarSubdivision F v F' ∧
      IsRefinement F' F ∧
      fanMaxMult F' ≤ fanMaxMult F ∧
      (∀ σ ∈ F.cones, coneMult σ < fanMaxMult F → toReal v ∉ coneSet σ ∧ σ ∈ F'.cones) ∧
      (fanMaxMult F' < fanMaxMult F ∨
       (fanMaxMult F' = fanMaxMult F ∧ fanMinExpOfMax F < fanMinExpOfMax F') ∨
       (fanMaxMult F' = fanMaxMult F ∧ fanMinExpOfMax F' = fanMinExpOfMax F ∧
         (criticalCones F').card < (criticalCones F).card)) := by
  classical
  set M := fanMaxMult F
  set e_min := fanMinExpOfMax F
  obtain ⟨τ, hτ_crit, hτ_min_card⟩ :=
    Finset.exists_min_image (criticalCones F) Finset.card (criticalCones_nonempty F)
  have hτ_max : τ ∈ maxMultCones F := (Finset.mem_filter.mp hτ_crit).1
  have hτ_exp : coneExp τ = e_min := (Finset.mem_filter.mp hτ_crit).2
  have hτ_mem : τ ∈ F.cones := (Finset.mem_filter.mp hτ_max).1
  have hτ_mult : coneMult τ = M := (Finset.mem_filter.mp hτ_max).2
  have hτ_simp : IsSimplicialCone τ := F.simplicial τ hτ_mem
  have hτ_proper : ∀ ρ : Finset (Fin n → ℤ), ρ ⊂ τ → coneMult ρ < coneMult τ := by
    intro ρ hρ
    have hρ_mem : ρ ∈ F.cones := F.face_closed τ hτ_mem ρ hρ.subset
    have hle : coneMult ρ ≤ M := coneMult_le_fanMaxMult hρ_mem
    rw [hτ_mult]
    refine lt_of_le_of_ne hle fun heq => ?_
    have hρ_exp : coneExp ρ = e_min := by
      rw [← hτ_exp]
      exact coneExp_eq_of_subset_of_mult_eq hτ_simp hρ.subset (heq.trans hτ_mult.symm)
    have hρ_crit : ρ ∈ criticalCones F :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hρ_mem, heq⟩, hρ_exp⟩
    have hcard_le := hτ_min_card ρ hρ_crit
    have hcard_lt := Finset.card_lt_card hρ
    omega
  have hτ_card : 2 ≤ τ.card := by
    by_contra hlt
    have hcases : τ.card = 0 ∨ τ.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, coneMult_empty] at hτ_mult; omega
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have hprim := hτ_simp.1 u (Finset.mem_singleton_self u)
      rw [coneMult_singleton hprim] at hτ_mult; omega
  obtain ⟨v, hvprim, hvN, hv_bounds, hv_drop⟩ :=
    exists_relint_subdivision_point hτ_simp (hτ_mult.symm ▸ hM_gt) hτ_proper
  have hv_pos : ∀ u ∈ τ, 0 < coneCoord τ (toReal v) u := fun u hu => (hv_bounds u hu).1
  set F' := starSubdivide F hτ_mem hτ_card hvprim hvN hv_pos
  have hiff := mem_coneSet_iff_subset hτ_mem hvN hv_pos
  have hv_not_mem_cone : ∀ σ ∈ F.cones, v ∉ σ := by
    intro σ hσ hvσ
    have hsing := F.face_closed σ hσ {v} (Finset.singleton_subset_iff.mpr hvσ)
    have hsub := (hiff {v} hsing).mp (mem_coneSet_self (Finset.mem_singleton_self v))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle; omega
  have hnew_prop : ∀ σ ∈ F.cones, toReal v ∈ coneSet σ →
      ∀ ρ₀ ⊆ σ, toReal v ∉ coneSet ρ₀ →
        let ρ := insert v ρ₀
        coneMult ρ < M ∨ (coneMult ρ = M ∧ e_min < coneExp ρ) := by
    intro σ hσ hvσ ρ₀ hρ₀σ hvρ₀
    have hτσ : τ ⊆ σ := (hiff σ hσ).mp hvσ
    have hMσ : coneMult σ = M :=
      le_antisymm (coneMult_le_fanMaxMult hσ)
        (hτ_mult ▸ coneMult_le_of_subset (F.simplicial σ hσ) hτσ)
    have hnot : ¬ τ ⊆ ρ₀ := fun h => hvρ₀ ((hiff ρ₀ (F.face_closed σ hσ ρ₀ hρ₀σ)).mpr h)
    obtain ⟨u₀, hu₀τ, hu₀_not⟩ := Finset.not_subset.mp hnot
    have hρ_sub : insert v ρ₀ ⊆ insert v (σ.erase u₀) :=
      Finset.insert_subset_insert v
        (fun u hu => Finset.mem_erase.mpr ⟨fun h => hu₀_not (h ▸ hu), hρ₀σ hu⟩)
    have hσ'_mem : insert v (σ.erase u₀) ∈ F'.cones := by
      rw [show insert v (σ.erase u₀) ∈ F'.cones ↔
          insert v (σ.erase u₀) ∈ starSubdivisionCones F v from Iff.rfl,
        mem_starSubdivisionCones]
      refine Or.inr ⟨σ, hσ, hvσ, σ.erase u₀, Finset.erase_subset u₀ σ, ?_, rfl⟩
      intro h
      have hsub := (hiff (σ.erase u₀) (F.face_closed σ hσ _ (Finset.erase_subset u₀ σ))).mp h
      exact (Finset.notMem_erase u₀ σ) (hsub hu₀τ)
    have hσ'_simp : IsSimplicialCone (insert v (σ.erase u₀)) := F'.simplicial _ hσ'_mem
    have hdrop := hv_drop σ (F.simplicial σ hσ) hτσ (hMσ.trans hτ_mult.symm) u₀ hu₀τ
    rw [hτ_mult, hτ_exp] at hdrop
    rcases hdrop with hlt | ⟨heq, hexp⟩
    · left
      exact lt_of_le_of_lt (coneMult_le_of_subset hσ'_simp hρ_sub) hlt
    · have hle : coneMult (insert v ρ₀) ≤ M :=
        heq ▸ coneMult_le_of_subset hσ'_simp hρ_sub
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inl hlt'
      · right
        refine ⟨heq', ?_⟩
        rw [coneExp_eq_of_subset_of_mult_eq hσ'_simp hρ_sub (heq'.trans heq.symm)]
        exact hexp
  have hM'_le : fanMaxMult F' ≤ M := by
    refine Finset.sup_le fun ρ hρ => ?_
    rw [show ρ ∈ F'.cones ↔ ρ ∈ starSubdivisionCones F v from Iff.rfl,
      mem_starSubdivisionCones] at hρ
    rcases hρ with ⟨hρ_mem, _⟩ | ⟨σ, hσ, hvσ, ρ₀, hρ₀σ, hvρ₀, rfl⟩
    · exact coneMult_le_fanMaxMult hρ_mem
    · rcases hnew_prop σ hσ hvσ ρ₀ hρ₀σ hvρ₀ with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  have huntouched : ∀ σ ∈ F.cones, coneMult σ < M → toReal v ∉ coneSet σ ∧ σ ∈ F'.cones := by
    intro σ hσ hlt
    have hv_not : toReal v ∉ coneSet σ := by
      intro hvσ
      have hτσ : τ ⊆ σ := (hiff σ hσ).mp hvσ
      have hle : M ≤ coneMult σ := hτ_mult ▸ coneMult_le_of_subset (F.simplicial σ hσ) hτσ
      omega
    refine ⟨hv_not, ?_⟩
    rw [show σ ∈ F'.cones ↔ σ ∈ starSubdivisionCones F v from Iff.rfl,
      mem_starSubdivisionCones]
    exact Or.inl ⟨hσ, hv_not⟩
  let S' := F'.cones.filter (fun ρ => coneMult ρ = M ∧ coneExp ρ ≤ e_min)
  have hS'_ssub : S' ⊂ criticalCones F := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨τ, hτ_crit, ?_⟩
      intro hτ_in
      have hτ_in' : τ ∈ F'.cones := (Finset.mem_filter.mp hτ_in).1
      rw [show τ ∈ F'.cones ↔ τ ∈ starSubdivisionCones F v from Iff.rfl,
        mem_starSubdivisionCones] at hτ_in'
      rcases hτ_in' with ⟨_, hv_not⟩ | ⟨_, _, _, ρ₀, _, _, heq⟩
      · exact hv_not ((hiff τ hτ_mem).mpr (Finset.Subset.refl τ))
      · exact hv_not_mem_cone τ hτ_mem (heq ▸ Finset.mem_insert_self v ρ₀)
    · intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hρ', hMρ, heρ⟩
      rw [show ρ ∈ F'.cones ↔ ρ ∈ starSubdivisionCones F v from Iff.rfl,
        mem_starSubdivisionCones] at hρ'
      rcases hρ' with ⟨hρ_mem, _⟩ | ⟨σ, hσ, hvσ, ρ₀, hρ₀σ, hvρ₀, rfl⟩
      · have hρ_max : ρ ∈ maxMultCones F := Finset.mem_filter.mpr ⟨hρ_mem, hMρ⟩
        have hge : e_min ≤ coneExp ρ := Finset.inf'_le coneExp hρ_max
        exact Finset.mem_filter.mpr ⟨hρ_max, le_antisymm heρ hge⟩
      · rcases hnew_prop σ hσ hvσ ρ₀ hρ₀σ hvρ₀ with hlt | ⟨_, hexp⟩
        · omega
        · omega
  refine ⟨v, F', starSubdivide_isStarSubdivision F hτ_mem hτ_card hvprim hvN hv_pos,
    starSubdivide_isRefinement F hτ_mem hτ_card hvprim hvN hv_pos,
    hM'_le, huntouched, ?_⟩
  rcases lt_or_eq_of_le hM'_le with hM_lt | hM_eq
  · exact Or.inl hM_lt
  · right
    by_cases hS'_emp : S' = ∅
    · left
      refine ⟨hM_eq, ?_⟩
      have hlt_all : ∀ ρ ∈ maxMultCones F', e_min < coneExp ρ := by
        intro ρ hρ
        rcases Finset.mem_filter.mp hρ with ⟨hρ', hMρ⟩
        rw [hM_eq] at hMρ
        by_contra hle
        push Not at hle
        have : ρ ∈ S' := Finset.mem_filter.mpr ⟨hρ', hMρ, hle⟩
        rw [hS'_emp] at this
        exact Finset.notMem_empty _ this
      obtain ⟨ρ, hρ, hmin⟩ :=
        Finset.exists_min_image (maxMultCones F') coneExp (maxMultCones_nonempty F')
      have he'_eq : fanMinExpOfMax F' = coneExp ρ :=
        le_antisymm (Finset.inf'_le coneExp hρ) (Finset.le_inf' (maxMultCones_nonempty F') _ hmin)
      rw [he'_eq]
      exact hlt_all ρ hρ
    · right
      have hS'_ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'_emp
      have he'_eq : fanMinExpOfMax F' = e_min := by
        apply le_antisymm
        · obtain ⟨ρ, hρS⟩ := hS'_ne
          have hρ_crit := hS'_ssub.subset hρS
          have hρ_max' : ρ ∈ maxMultCones F' :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρS).1,
              (Finset.mem_filter.mp hρS).2.1.trans hM_eq.symm⟩
          have h1 : fanMinExpOfMax F' ≤ coneExp ρ := Finset.inf'_le coneExp hρ_max'
          have h2 : coneExp ρ = e_min := (Finset.mem_filter.mp hρ_crit).2
          linarith
        · refine Finset.le_inf' (maxMultCones_nonempty F') _ fun ρ hρ => ?_
          rcases Finset.mem_filter.mp hρ with ⟨hρ', hMρ⟩
          rw [hM_eq] at hMρ
          by_contra hlt
          push Not at hlt
          have hρS : ρ ∈ S' := Finset.mem_filter.mpr ⟨hρ', hMρ, hlt.le⟩
          have hρ_crit := hS'_ssub.subset hρS
          have heq : coneExp ρ = e_min := (Finset.mem_filter.mp hρ_crit).2
          omega
      have hcrit_eq : criticalCones F' = S' := by
        ext ρ
        simp only [criticalCones, maxMultCones, S', Finset.mem_filter, hM_eq, he'_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3.le⟩
        · rintro ⟨h1, h2, h3⟩
          have hρS : ρ ∈ S' := Finset.mem_filter.mpr ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp (hS'_ssub.subset hρS)).2⟩
      refine ⟨hM_eq, he'_eq, ?_⟩
      rw [hcrit_eq]
      exact Finset.card_lt_card hS'_ssub

/-- The deterministic step-by-step resolution rule choosing a star subdivision center for any
simplicial fan `F` in `ℤ^n`. -/
noncomputable def resolutionRule (n : ℕ) (F : SimplicialFan n) : Fin n → ℤ :=
  if h : 1 < fanMaxMult F then
    Classical.choose (exists_good_step F h)
  else
    0

/-- The lexicographic termination measure `(M, M - e_min, #criticalCones)` in `ℕ × (ℕ × ℕ)`. -/
noncomputable def termMeasure (F : SimplicialFan n) : ℕ × (ℕ × ℕ) :=
  (fanMaxMult F, (fanMaxMult F - fanMinExpOfMax F, (criticalCones F).card))

/-- Lexicographic order on `ℕ × (ℕ × ℕ)`. -/
def lex3 : (ℕ × (ℕ × ℕ)) → (ℕ × (ℕ × ℕ)) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

lemma wf_lex3 : WellFounded lex3 :=
  WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

theorem main_proof :
    ∀ n : ℕ, ∃ choose : SimplicialFan n → (Fin n → ℤ),
      ∀ F : SimplicialFan n,
        ∃ (N : ℕ) (seq : Fin (N + 1) → SimplicialFan n),
          seq 0 = F ∧
          IsSmoothFan (seq (Fin.last N)) ∧
          IsRefinement (seq (Fin.last N)) F ∧
          ∀ (k : Fin N),
            1 < fanMaxMult (seq k.castSucc) ∧
            IsStarSubdivision (seq k.castSucc) (choose (seq k.castSucc)) (seq k.succ) ∧
            fanMaxMult (seq k.succ) ≤ fanMaxMult (seq k.castSucc) ∧
            ∀ σ ∈ (seq k.castSucc).cones,
              coneMult σ < fanMaxMult (seq k.castSucc) →
                toReal (choose (seq k.castSucc)) ∉ coneSet σ ∧ σ ∈ (seq k.succ).cones := by
  intro n
  refine ⟨resolutionRule n, ?_⟩
  intro F
  induction hM : termMeasure F using wf_lex3.induction generalizing F with
  | h m ih =>
    by_cases hgt : 1 < fanMaxMult F
    · have hspec := Classical.choose_spec (exists_good_step F hgt)
      obtain ⟨F', hstar, href, hM'_le, huntouched, hdec⟩ := hspec
      have hv_eq : resolutionRule n F = Classical.choose (exists_good_step F hgt) := by
        simp [resolutionRule, hgt]
      rw [← hv_eq] at hstar huntouched
      have hlex : lex3 (termMeasure F') m := by
        rw [← hM]
        unfold lex3
        rcases hdec with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Prod.Lex.left _ _ h1
        · have hsub_lt : fanMaxMult F - fanMinExpOfMax F' <
              fanMaxMult F - fanMinExpOfMax F := by
            have hle' := fanMinExpOfMax_le_maxMult F'
            omega
          simp only [termMeasure, h1]
          exact Prod.Lex.right (fanMaxMult F) (Prod.Lex.left _ _ hsub_lt)
        · simp only [termMeasure, h1, h2]
          exact Prod.Lex.right (fanMaxMult F)
            (Prod.Lex.right (fanMaxMult F - fanMinExpOfMax F) h3)
      obtain ⟨N', seq', hseq0, hsmooth', href', hsteps'⟩ := ih (termMeasure F') hlex F' rfl
      refine ⟨N' + 1, Fin.cons F seq', ?_, ?_, ?_, ?_⟩
      · simp
      · simpa [Fin.cons_last] using hsmooth'
      · simpa [Fin.cons_last] using isRefinement_trans href' href
      · intro k
        refine Fin.cases ?_ ?_ k
        · simpa [Fin.cons_zero, Fin.cons_succ, hseq0] using
            ⟨hgt, hstar, hM'_le, huntouched⟩
        · intro j
          simpa [Fin.cons_succ] using hsteps' j
    · refine ⟨0, fun _ => F, rfl, ?_, isRefinement_refl F, fun k => Fin.elim0 k⟩
      intro σ hσ
      have hle : coneMult σ ≤ 1 := le_trans (coneMult_le_fanMaxMult hσ) (not_lt.mp hgt)
      have hpos : 0 < coneMult σ := coneMult_pos (F.simplicial σ hσ)
      exact isSmoothCone_of_coneMult_eq_one (F.simplicial σ hσ) (by omega)

end OMA_mo_131040_Proof

theorem OMA.solution : type_of% @OMA.S_mo_131040.main :=
  OMA_mo_131040_Proof.main_proof

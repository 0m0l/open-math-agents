import OMAStatements.S_mo_219468

namespace Mo219468

open scoped TensorProduct BigOperators DirectSum
open LieAlgebra LieModule MvPolynomial OMA.S_mo_219468

lemma tp_map_sum_left {ι : Type*} {A : Type} [AddCommGroup A] [Module ℂ A]
    (s : Finset ι) (f : ι → A →ₗ[ℂ] A) (g : A →ₗ[ℂ] A) :
    TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g := by
  classical induction s using Finset.induction_on with
  | empty => apply TensorProduct.ext'; intro u v; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; apply TensorProduct.ext'; intro u v; simp [TensorProduct.add_tmul]

lemma tp_map_sum_right {ι : Type*} {A : Type} [AddCommGroup A] [Module ℂ A]
    (s : Finset ι) (f : A →ₗ[ℂ] A) (g : ι → A →ₗ[ℂ] A) :
    TensorProduct.map f (∑ i ∈ s, g i) = ∑ i ∈ s, TensorProduct.map f (g i) := by
  classical induction s using Finset.induction_on with
  | empty => apply TensorProduct.ext'; intro u v; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; apply TensorProduct.ext'; intro u v; simp [TensorProduct.tmul_add]

lemma lm_sum_comp {ι : Type*} {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : Finset ι) (f : ι → V →ₗ[ℂ] W) (g : U →ₗ[ℂ] V) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x; simp

lemma lm_comp_sum {ι : Type*} {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (s : Finset ι) (f : V →ₗ[ℂ] W) (g : ι → U →ₗ[ℂ] V) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  ext x; simp

lemma nontrivial_of_irred (L : Type) [LieRing L] [LieAlgebra ℂ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [LieModule.IsIrreducible ℂ L V] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact (bot_ne_top : (⊥ : LieSubmodule ℂ L V) ≠ ⊤)
    (by ext v; simp [Subsingleton.elim v 0])

lemma finrank_pos_of_irred (L : Type) [LieRing L] [LieAlgebra ℂ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V] :
    0 < Module.finrank ℂ V := by
  have := nontrivial_of_irred L V
  exact Module.finrank_pos

/-- Schur's lemma for finite-dimensional irreducible complex Lie modules: every `L`-equivariant
endomorphism is a scalar multiple of the identity. -/
lemma eq_smul_id_of_lieEnd {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]
    (T : V →ₗ[ℂ] V) (hT : ∀ (x : L) (v : V), T ⁅x, v⁆ = ⁅x, T v⁆) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have hnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : LieSubmodule ℂ L V) ≠ ⊤) (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  let E : LieSubmodule ℂ L V :=
    { toSubmodule := Module.End.eigenspace T c
      lie_mem := fun {x v} hv => by
        change v ∈ Module.End.eigenspace T c at hv
        change ⁅x, v⁆ ∈ Module.End.eigenspace T c
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [hT x v, hv, lie_smul] }
  have hne : E ≠ ⊥ := fun h => hc (congrArg LieSubmodule.toSubmodule h)
  have htop : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left hne
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have hv : v ∈ E := htop ▸ LieSubmodule.mem_top v
  simpa [E, Module.End.mem_eigenspace_iff] using hv

/-- The quadratic Casimir endomorphism attached to a basis `b` and its Killing-dual basis `b'`. -/
noncomputable def casimirEnd {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type*} [Fintype ι] (b b' : ι → L)
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] :
    V →ₗ[ℂ] V :=
  ∑ a : ι, toEnd ℂ L V (b a) ∘ₗ toEnd ℂ L V (b' a)

/-- The Casimir endomorphism commutes with the Lie action of `L`. -/
lemma casimirEnd_comm {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type*} [Fintype ι] (b b' : Module.Basis ι ℂ L)
    (hrep : ∀ (x : L) (a : ι), b.repr x a = killingForm ℂ L x (b' a))
    (hrep' : ∀ (x : L) (a : ι), b'.repr x a = killingForm ℂ L x (b a))
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (z : L) (v : V) :
    casimirEnd b b' V ⁅z, v⁆ = ⁅z, casimirEnd b b' V v⁆ := by
  have hmap : casimirEnd b b' V ∘ₗ toEnd ℂ L V z - toEnd ℂ L V z ∘ₗ casimirEnd b b' V = 0 := by
    simp only [casimirEnd, lm_sum_comp, lm_comp_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ a : ι,
        (toEnd ℂ L V (b a) ∘ₗ toEnd ℂ L V (b' a)) ∘ₗ toEnd ℂ L V z -
        toEnd ℂ L V z ∘ₗ (toEnd ℂ L V (b a) ∘ₗ toEnd ℂ L V (b' a)) =
        -(toEnd ℂ L V ⁅z, b a⁆ ∘ₗ toEnd ℂ L V (b' a)) -
         (toEnd ℂ L V (b a) ∘ₗ toEnd ℂ L V ⁅z, b' a⁆) := fun a => by
      ext u
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LieHom.map_lie, Ring.lie_def, Module.End.mul_apply, toEnd_apply_apply, lie_sub]
      abel
    simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    suffices h : ∑ a : ι, toEnd ℂ L V ⁅z, b a⁆ ∘ₗ toEnd ℂ L V (b' a) =
        -(∑ c : ι, toEnd ℂ L V (b c) ∘ₗ toEnd ℂ L V ⁅z, b' c⁆) by
      rw [h]; abel
    have hL : ∑ a : ι, toEnd ℂ L V ⁅z, b a⁆ ∘ₗ toEnd ℂ L V (b' a) =
        ∑ a : ι, ∑ c : ι, killingForm ℂ L ⁅z, b a⁆ (b' c) •
          (toEnd ℂ L V (b c) ∘ₗ toEnd ℂ L V (b' a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => rw [← b.sum_repr ⁅z, b a⁆]
      simp_rw [hrep, map_sum, map_smul, lm_sum_comp, LinearMap.smul_comp]
    have hR : ∑ c : ι, toEnd ℂ L V (b c) ∘ₗ toEnd ℂ L V ⁅z, b' c⁆ =
        ∑ c : ι, ∑ a : ι, killingForm ℂ L ⁅z, b' c⁆ (b a) •
          (toEnd ℂ L V (b c) ∘ₗ toEnd ℂ L V (b' a)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      conv_lhs => rw [← b'.sum_repr ⁅z, b' c⁆]
      simp_rw [hrep', map_sum, map_smul, lm_comp_sum, LinearMap.comp_smul]
    rw [hL, hR, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← neg_smul]
    refine congrArg (· • _) ?_
    have h1 : killingForm ℂ L ⁅z, b a⁆ (b' c) = -killingForm ℂ L (b a) ⁅z, b' c⁆ := by
      rw [show ⁅z, b a⁆ = -⁅b a, z⁆ from (lie_skew z (b a)).symm, map_neg, LinearMap.neg_apply, neg_inj]
      exact traceForm_apply_lie_apply ℂ L L (b a) z (b' c)
    rw [h1, traceForm_comm ℂ L L (b a) ⁅z, b' c⁆]
  have := DFunLike.congr_fun hmap v
  simpa [sub_eq_zero] using this

/-- On an irreducible finite-dimensional module `V` of Dynkin index `idx`, the Casimir acts by
the scalar `(finrank ℂ L) * idx / (finrank ℂ V)`. -/
lemma casimirEnd_eq_smul {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type*} [Fintype ι] (b b' : Module.Basis ι ℂ L)
    (hdual : ∀ a : ι, killingForm ℂ L (b a) (b' a) = 1)
    (hrep : ∀ (x : L) (a : ι), b.repr x a = killingForm ℂ L x (b' a))
    (hrep' : ∀ (x : L) (a : ι), b'.repr x a = killingForm ℂ L x (b a))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]
    {idx : ℚ} (hidx : HasDynkinIndex L V idx) :
    casimirEnd b b' V =
      (((Fintype.card ι : ℂ) * (idx : ℂ) / (Module.finrank ℂ V : ℂ))) • LinearMap.id := by
  obtain ⟨c, hc⟩ := eq_smul_id_of_lieEnd (casimirEnd b b' V) (casimirEnd_comm b b' hrep hrep' V)
  have htr1 : LinearMap.trace ℂ V (casimirEnd b b' V) = c * (Module.finrank ℂ V : ℂ) := by
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr2 : LinearMap.trace ℂ V (casimirEnd b b' V) = (Fintype.card ι : ℂ) * (idx : ℂ) := by
    simp only [casimirEnd, map_sum]
    have hterm : ∀ a : ι,
        LinearMap.trace ℂ V (toEnd ℂ L V (b a) ∘ₗ toEnd ℂ L V (b' a)) = (idx : ℂ) := fun a => by
      have := DFunLike.congr_fun (DFunLike.congr_fun hidx (b a)) (b' a)
      simpa [traceForm_apply_apply, hdual a] using this
    simp [hterm]
  have hd_pos : 0 < Module.finrank ℂ V := finrank_pos_of_irred L V
  have hd_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hc_eq : c = (Fintype.card ι : ℂ) * (idx : ℂ) / (Module.finrank ℂ V : ℂ) := by
    rw [eq_div_iff hd_ne, ← htr1, htr2]
  rw [hc, hc_eq]

/-- Every element of a simple complex Lie algebra acts tracelessly on any finite-dimensional
module. -/
lemma trace_toEnd_eq_zero_of_isSimple {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (x : L) :
    LinearMap.trace ℂ V (toEnd ℂ L V x) = 0 := by
  have hder : ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ = ⊤ := by
    rcases (LieAlgebra.IsSimple.eq_bot_or_eq_top
      ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆) with hbot | htop
    · exfalso
      have hab : IsLieAbelian L :=
        ⟨fun y z => by
          have hyz : ⁅y, z⁆ ∈ ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ :=
            LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
          simpa [hbot] using hyz⟩
      exact (LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := L)) hab
    · exact htop
  have hx : x ∈ lowerCentralSeries ℂ L L 1 := by
    change x ∈ ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆
    rw [hder]; trivial
  exact trace_toEnd_eq_zero_of_mem_lcs (R := ℂ) (L := L) (M := V) (le_refl 1) hx

/-- The crossed fourth-order Casimir trace identity
`∑_{a,b} tr_A(ρ(b_a) ρ(b_b) ρ(b'_a) ρ(b'_b)) = tr_A(C_A²) - (1/2) (dim L) i_A`. -/
lemma trace_crossed_casimir {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    {ι : Type*} [Fintype ι] (b b' : Module.Basis ι ℂ L)
    (hdual : ∀ a : ι, killingForm ℂ L (b a) (b' a) = 1)
    (hrep : ∀ (x : L) (a : ι), b.repr x a = killingForm ℂ L x (b' a))
    (hrep' : ∀ (x : L) (a : ι), b'.repr x a = killingForm ℂ L x (b a))
    (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [LieRingModule L A] [LieModule ℂ L A]
    {iA : ℚ} (hiA : HasDynkinIndex L A iA) :
    (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A
      (toEnd ℂ L A (b a) ∘ₗ toEnd ℂ L A (b d) ∘ₗ toEnd ℂ L A (b' a) ∘ₗ toEnd ℂ L A (b' d))) =
    LinearMap.trace ℂ A (casimirEnd b b' A ∘ₗ casimirEnd b b' A) -
      (2⁻¹ : ℂ) * (Fintype.card ι : ℂ) * (iA : ℂ) := by
  let ρ := toEnd ℂ L A
  have hadj : ∀ x : L, ∑ d : ι, ⁅b' d, ⁅b d, x⁆⁆ = x := by
    have hLidx : HasDynkinIndex L L 1 := by simp [HasDynkinIndex, killingForm]
    have hCL := casimirEnd_eq_smul b' b
      (fun a => by rw [traceForm_comm]; exact hdual a) hrep' hrep L hLidx
    have hcard : Module.finrank ℂ L = Fintype.card ι := Module.finrank_eq_card_basis b
    have hpos : 0 < Fintype.card ι := hcard ▸ finrank_pos_of_irred L L
    have hne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    intro x
    have hx := DFunLike.congr_fun hCL x
    rw [hcard, Rat.cast_one, mul_one, div_self hne, one_smul] at hx
    simpa [casimirEnd, LinearMap.sum_apply] using hx
  have htrC : LinearMap.trace ℂ A (casimirEnd b b' A) = (Fintype.card ι : ℂ) * (iA : ℂ) := by
    simp only [casimirEnd, map_sum]
    have ht : ∀ a : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ (b' a)) = (iA : ℂ) := fun a => by
      have := DFunLike.congr_fun (DFunLike.congr_fun hiA (b a)) (b' a)
      simpa [ρ, traceForm_apply_apply, hdual a] using this
    simp [ρ, ht]
  have hcomm1 : ∀ a d : ι,
      ρ (b a) ∘ₗ ρ (b d) ∘ₗ ρ (b' a) ∘ₗ ρ (b' d) =
      (ρ (b a) ∘ₗ ρ (b' a)) ∘ₗ (ρ (b d) ∘ₗ ρ (b' d)) +
      ρ (b a) ∘ₗ ρ ⁅b d, b' a⁆ ∘ₗ ρ (b' d) := fun a d => by
    ext v
    change ⁅b a, ⁅b d, ⁅b' a, ⁅b' d, v⁆⁆⁆⁆ =
      ⁅b a, ⁅b' a, ⁅b d, ⁅b' d, v⁆⁆⁆⁆ + ⁅b a, ⁅⁅b d, b' a⁆, ⁅b' d, v⁆⁆⁆
    have hbr : ⁅⁅b d, b' a⁆, ⁅b' d, v⁆⁆ = ⁅b d, ⁅b' a, ⁅b' d, v⁆⁆⁆ - ⁅b' a, ⁅b d, ⁅b' d, v⁆⁆⁆ :=
      lie_lie (b d) (b' a) ⁅b' d, v⁆
    rw [hbr, lie_sub]; abel
  have hsum1 : (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ (b d) ∘ₗ ρ (b' a) ∘ₗ ρ (b' d))) =
      (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A ((ρ (b a) ∘ₗ ρ (b' a)) ∘ₗ (ρ (b d) ∘ₗ ρ (b' d)))) +
      (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ ⁅b d, b' a⁆ ∘ₗ ρ (b' d))) := by
    simp_rw [← Finset.sum_add_distrib, ← map_add, ← hcomm1]
  rw [hsum1]
  have hC2 : (∑ a : ι, ∑ d : ι,
      LinearMap.trace ℂ A ((ρ (b a) ∘ₗ ρ (b' a)) ∘ₗ (ρ (b d) ∘ₗ ρ (b' d)))) =
      LinearMap.trace ℂ A (casimirEnd b b' A ∘ₗ casimirEnd b b' A) := by
    rw [casimirEnd, lm_sum_comp, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [lm_comp_sum, map_sum]
  rw [hC2]
  set S : ℂ := ∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ ⁅b d, b' a⁆ ∘ₗ ρ (b' d))
  suffices hS : 2 * S = -((Fintype.card ι : ℂ) * (iA : ℂ)) by
    have : S = -((2⁻¹ : ℂ) * (Fintype.card ι : ℂ) * (iA : ℂ)) := by
      linear_combination (2⁻¹ : ℂ) * hS
    rw [this, sub_eq_add_neg]
  have hcomm2 : ∀ a d : ι,
      ρ (b a) ∘ₗ ρ ⁅b d, b' a⁆ ∘ₗ ρ (b' d) =
      (ρ (b a) ∘ₗ ρ (b' d)) ∘ₗ ρ ⁅b d, b' a⁆ -
      ρ (b a) ∘ₗ ρ ⁅b' d, ⁅b d, b' a⁆⁆ := fun a d => by
    ext v
    change ⁅b a, ⁅⁅b d, b' a⁆, ⁅b' d, v⁆⁆⁆ =
      ⁅b a, ⁅b' d, ⁅⁅b d, b' a⁆, v⁆⁆⁆ - ⁅b a, ⁅⁅b' d, ⁅b d, b' a⁆⁆, v⁆⁆
    have hbr : ⁅⁅b' d, ⁅b d, b' a⁆⁆, v⁆ =
        ⁅b' d, ⁅⁅b d, b' a⁆, v⁆⁆ - ⁅⁅b d, b' a⁆, ⁅b' d, v⁆⁆ :=
      lie_lie (b' d) ⁅b d, b' a⁆ v
    rw [hbr, lie_sub]; abel
  have hsplit : S =
      (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ ⁅b d, b' a⁆ ∘ₗ ρ (b a) ∘ₗ ρ (b' d))) -
      (Fintype.card ι : ℂ) * (iA : ℂ) := by
    have hstep1 : S =
        (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ ⁅b d, b' a⁆ ∘ₗ ρ (b a) ∘ₗ ρ (b' d))) -
        (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ ⁅b' d, ⁅b d, b' a⁆⁆)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hcomm2 a d, map_sub, LinearMap.trace_comp_comm' (ρ (b a) ∘ₗ ρ (b' d)),
        LinearMap.comp_assoc]
    have hstep2 : (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ ⁅b' d, ⁅b d, b' a⁆⁆)) =
        (Fintype.card ι : ℂ) * (iA : ℂ) := by
      have ha : ∀ a : ι,
          (∑ d : ι, LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ ⁅b' d, ⁅b d, b' a⁆⁆)) =
          LinearMap.trace ℂ A (ρ (b a) ∘ₗ ρ (b' a)) := fun a => by
        rw [← map_sum, ← lm_comp_sum, ← map_sum, hadj (b' a)]
      rw [Finset.sum_congr rfl fun a _ => ha a, ← htrC, casimirEnd, map_sum]
    rw [hstep1, hstep2]
  have hanti : (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ ⁅b d, b' a⁆ ∘ₗ ρ (b a) ∘ₗ ρ (b' d))) =
      -S := by
    have hexp : ∀ x : L, ρ x = ∑ c : ι, killingForm ℂ L x (b' c) • ρ (b c) := fun x => by
      simpa only [hrep, map_sum, map_smul] using congrArg ρ (b.sum_repr x).symm
    have h1 : (∑ a : ι, ∑ d : ι, LinearMap.trace ℂ A (ρ ⁅b d, b' a⁆ ∘ₗ ρ (b a) ∘ₗ ρ (b' d))) =
        ∑ a : ι, ∑ c : ι, ∑ d : ι, killingForm ℂ L ⁅b d, b' a⁆ (b' c) *
          LinearMap.trace ℂ A (ρ (b c) ∘ₗ ρ (b a) ∘ₗ ρ (b' d)) :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hexp ⁅b d, b' a⁆, lm_sum_comp, map_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [LinearMap.smul_comp, map_smul, smul_eq_mul]
    have h2 : S = ∑ c : ι, ∑ a : ι, ∑ d : ι, killingForm ℂ L ⁅b d, b' c⁆ (b' a) *
          LinearMap.trace ℂ A (ρ (b c) ∘ₗ ρ (b a) ∘ₗ ρ (b' d)) :=
      Finset.sum_congr rfl fun c _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hexp ⁅b d, b' c⁆, lm_sum_comp, lm_comp_sum, map_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, smul_eq_mul]
    rw [h1, h2, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hk : killingForm ℂ L ⁅b d, b' a⁆ (b' c) = -killingForm ℂ L ⁅b d, b' c⁆ (b' a) := by
      have hinv : killingForm ℂ L ⁅b d, b' a⁆ (b' c) = -killingForm ℂ L (b' a) ⁅b d, b' c⁆ := by
        rw [show ⁅b d, b' a⁆ = -⁅b' a, b d⁆ from (lie_skew (b d) (b' a)).symm,
          map_neg, LinearMap.neg_apply, neg_inj]
        exact traceForm_apply_lie_apply ℂ L L (b' a) (b d) (b' c)
      rw [hinv, traceForm_comm ℂ L L (b' a) ⁅b d, b' c⁆]
    rw [hk, neg_mul]
  rw [hanti] at hsplit
  linear_combination hsplit

/-- For endomorphisms `f, g` of a finite-dimensional space `A`, the trace on `A ⊗ A` of
`swap ∘ (f ⊗ g)` is `tr_A(f ∘ g)`. -/
lemma trace_swap_tensorMap {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (f g : A →ₗ[ℂ] A) :
    LinearMap.trace ℂ (A ⊗[ℂ] A)
      ((TensorProduct.comm ℂ A A).toLinearMap ∘ₗ TensorProduct.map f g) =
    LinearMap.trace ℂ A (f ∘ₗ g) := by
  let e := Module.finBasis ℂ A
  let e2 := e.tensorProduct e
  rw [LinearMap.trace_eq_matrix_trace ℂ e2, LinearMap.trace_eq_matrix_trace ℂ e]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  have hrow : ∀ i j, LinearMap.toMatrix e2 e2
      ((TensorProduct.comm ℂ A A).toLinearMap ∘ₗ TensorProduct.map f g) (i, j) (i, j) =
      (e.repr (g (e j)) i) * (e.repr (f (e i)) j) := fun i j => by
    simp [e2, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  have hrhs : ∀ i, LinearMap.toMatrix e e (f ∘ₗ g) i i =
      ∑ j, (e.repr (g (e i)) j) * (e.repr (f (e j)) i) := fun i => by
    simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply]
    have hexp : f (g (e i)) = ∑ j, (e.repr (g (e i)) j) • f (e j) := by
      calc f (g (e i)) = f (∑ j, (e.repr (g (e i)) j) • e j) := congrArg f (e.sum_repr _).symm
        _ = ∑ j, f ((e.repr (g (e i)) j) • e j) := map_sum f _ _
        _ = ∑ j, (e.repr (g (e i)) j) • f (e j) := Finset.sum_congr rfl fun j _ => map_smul f _ _
    rw [hexp, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp_rw [hrow, hrhs]
  rw [Finset.sum_comm]

/-- Trace of an endomorphism preserving an internal direct-sum decomposition equals the sum of the
traces of its restrictions to the summands. -/
lemma trace_eq_sum_of_isInternal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {r : ℕ} (W : Fin r → Submodule ℂ V) (hint : DirectSum.IsInternal W)
    (T : V →ₗ[ℂ] V) (hT : ∀ k, ∀ v ∈ W k, T v ∈ W k) :
    LinearMap.trace ℂ V T =
      ∑ k : Fin r, LinearMap.trace ℂ (W k) (T.restrict (hT k)) := by
  classical
  let e : (⨁ k, W k) ≃ₗ[ℂ] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint
  have : FiniteDimensional ℂ (⨁ k, W k) := Module.Finite.equiv e.symm
  let S : (⨁ k, W k) →ₗ[ℂ] (⨁ k, W k) := DirectSum.lmap fun k => T.restrict (hT k)
  have hconj : T = e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap := by
    have h1 : T ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ S := by
      apply DirectSum.linearMap_ext; intro k; apply LinearMap.ext; rintro ⟨v, hv⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, S, DirectSum.lmap_lof]
      change T (DirectSum.coeLinearMap W (DirectSum.lof ℂ (Fin r) (fun i => W i) k ⟨v, hv⟩)) =
        DirectSum.coeLinearMap W (DirectSum.lof ℂ (Fin r) (fun i => W i) k ⟨T v, hT k v hv⟩)
      simp
    ext v
    have := DFunLike.congr_fun h1 (e.symm v)
    simpa using this
  have htr : LinearMap.trace ℂ V T = LinearMap.trace ℂ (⨁ k, W k) S := by
    rw [hconj, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    have : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.comp_id]
  rw [htr]
  let p : ∀ k, (⨁ j, W j) →ₗ[ℂ] W k := DirectSum.component ℂ (Fin r) (fun j => W j)
  let ι : ∀ k, W k →ₗ[ℂ] (⨁ j, W j) := DirectSum.lof ℂ (Fin r) (fun j => W j)
  have hS : S = ∑ k : Fin r, ι k ∘ₗ T.restrict (hT k) ∘ₗ p k := by
    apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, lm_sum_comp, LinearMap.sum_apply, S, DirectSum.lmap_lof]
    rw [Finset.sum_eq_single j]
    · simp [ι, p, DirectSum.component.lof_self]
    · intro k _ hkj
      have hp0 : p k (ι j x) = 0 := by
        change (DirectSum.of (fun i => ↥(W i)) j x) k = 0; rw [DirectSum.of_eq_of_ne (β := fun i => ↥(W i)) j k x hkj]
      rw [hp0, map_zero, map_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hS, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hpi : p k ∘ₗ ι k = LinearMap.id := by
    apply LinearMap.ext; intro x; simp [p, ι]
  rw [hpi, LinearMap.comp_id]

/-- The summand polynomial `(1 + 2 i_A ε_C) i_C² d_C⁻¹` of the quadratic Casimir sum rule. -/
noncomputable def casimirF : MvPolynomial (Fin 7) ℚ :=
  (1 + C 2 * X 2 * X 6) * X 5 ^ 2 * X 4

/-- The right-hand-side polynomial `4 i_A² + 32 i_A³ d_A⁻¹` of the quadratic Casimir sum rule. -/
noncomputable def casimirG : MvPolynomial (Fin 3) ℚ :=
  C 4 * X 2 ^ 2 + C 32 * X 2 ^ 3 * X 1

lemma evalSummand_casimirF (dA : ℕ) (iA : ℚ) (t : ℕ × ℚ × ℤ) :
    evalSummand casimirF dA iA t =
      (1 + 2 * iA * (t.2.2 : ℚ)) * t.2.1 ^ 2 * (t.1 : ℚ)⁻¹ := by
  simp [evalSummand, casimirF]

lemma evalRHS_casimirG (dA : ℕ) (iA : ℚ) :
    evalRHS casimirG dA iA = 4 * iA ^ 2 + 32 * iA ^ 3 * (dA : ℚ)⁻¹ := by
  simp [evalRHS, casimirG]

/-- Direct tensor-factor evaluation of `tr((id + 2 i_A swap) ∘ C_{A⊗A}²)` on `A ⊗ A`. -/
lemma trace_weighted_casimir_sq {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    {ι : Type*} [Fintype ι] (b b' : Module.Basis ι ℂ L)
    (hdual : ∀ a, killingForm ℂ L (b a) (b' a) = 1)
    (hrep : ∀ x a, b.repr x a = killingForm ℂ L x (b' a))
    (hrep' : ∀ x a, b'.repr x a = killingForm ℂ L x (b a))
    (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [LieRingModule L A] [LieModule ℂ L A] [LieModule.IsIrreducible ℂ L A]
    {dA : ℕ} (hdA : dA = Module.finrank ℂ A) {iA : ℚ} (hiA : HasDynkinIndex L A iA) :
    let P : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A := (TensorProduct.comm ℂ A A).toLinearMap
    let C2 : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A := casimirEnd b b' (A ⊗[ℂ] A)
    let D : ℂ := (Fintype.card ι : ℂ)
    LinearMap.trace ℂ (A ⊗[ℂ] A)
      ((LinearMap.id + ((2 : ℂ) * (iA : ℂ)) • P) ∘ₗ (C2 ∘ₗ C2)) =
    D ^ 2 * (4 * (iA : ℂ) ^ 2 + 32 * (iA : ℂ) ^ 3 / (dA : ℂ)) := by
  intro P C2 D
  have hdA_pos : 0 < dA := hdA ▸ finrank_pos_of_irred L A
  have hdA_ne : (dA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdA_pos.ne'
  let cA : ℂ := D * (iA : ℂ) / (dA : ℂ)
  have hCA : casimirEnd b b' A = cA • LinearMap.id := by
    simpa [cA, D, ← hdA] using casimirEnd_eq_smul b b' hdual hrep hrep' A hiA
  let Ω : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
    ∑ a, TensorProduct.map (toEnd ℂ L A (b a)) (toEnd ℂ L A (b' a))
  have hC2_eq : C2 = ((2 : ℂ) * cA) • LinearMap.id + (2 : ℂ) • Ω := by
    have hρ : ∀ x : L, toEnd ℂ L (A ⊗[ℂ] A) x =
        TensorProduct.map (toEnd ℂ L A x) LinearMap.id +
        TensorProduct.map LinearMap.id (toEnd ℂ L A x) := fun x =>
      TensorProduct.ext' fun u v => by simp [LieModule.toEnd_apply_apply]
    have hstep : C2 = TensorProduct.map (casimirEnd b b' A) LinearMap.id +
        TensorProduct.map LinearMap.id (casimirEnd b b' A) +
        ∑ a, (TensorProduct.map (toEnd ℂ L A (b a)) (toEnd ℂ L A (b' a)) +
              TensorProduct.map (toEnd ℂ L A (b' a)) (toEnd ℂ L A (b a))) := by
      simp only [C2, casimirEnd, hρ, LinearMap.add_comp, LinearMap.comp_add,
        Finset.sum_add_distrib, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
        tp_map_sum_left, tp_map_sum_right]
      abel
    have hΩ_sym : ∑ a, TensorProduct.map (toEnd ℂ L A (b' a)) (toEnd ℂ L A (b a)) = Ω := by
      have hL : ∀ a, toEnd ℂ L A (b' a) =
          ∑ c, killingForm ℂ L (b' a) (b' c) • toEnd ℂ L A (b c) := fun a => by
        simpa only [hrep, map_sum, map_smul] using congrArg (toEnd ℂ L A) (b.sum_repr (b' a)).symm
      have hR : ∀ c, toEnd ℂ L A (b' c) =
          ∑ a, killingForm ℂ L (b' c) (b' a) • toEnd ℂ L A (b a) := fun c => by
        simpa only [hrep, map_sum, map_smul] using congrArg (toEnd ℂ L A) (b.sum_repr (b' c)).symm
      calc ∑ a, TensorProduct.map (toEnd ℂ L A (b' a)) (toEnd ℂ L A (b a))
          = ∑ a, ∑ c, killingForm ℂ L (b' a) (b' c) •
              TensorProduct.map (toEnd ℂ L A (b c)) (toEnd ℂ L A (b a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [hL a, tp_map_sum_left]
                exact Finset.sum_congr rfl fun c _ => TensorProduct.map_smul_left _ _ _
        _ = ∑ c, ∑ a, killingForm ℂ L (b' c) (b' a) •
              TensorProduct.map (toEnd ℂ L A (b c)) (toEnd ℂ L A (b a)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by
                rw [traceForm_comm ℂ L L (b' a) (b' c)]
        _ = Ω := Finset.sum_congr rfl fun c _ => by
              rw [hR c, tp_map_sum_right]
              exact Finset.sum_congr rfl fun a _ => (TensorProduct.map_smul_right _ _ _).symm
    rw [hstep, Finset.sum_add_distrib, hΩ_sym, hCA, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, TensorProduct.map_id]
    apply LinearMap.ext; intro v; change (cA • v + cA • v) + (Ω v + Ω v) = (2 * cA) • v + (2 : ℂ) • Ω v; module
  have hC2_sq : C2 ∘ₗ C2 = ((4 : ℂ) * cA ^ 2) • LinearMap.id +
      ((8 : ℂ) * cA) • Ω + (4 : ℂ) • (Ω ∘ₗ Ω) := by
    rw [hC2_eq]; apply LinearMap.ext; intro v
    change ((2 * cA) • ((2 * cA) • v + (2 : ℂ) • Ω v) +
        (2 : ℂ) • Ω ((2 * cA) • v + (2 : ℂ) • Ω v)) =
      (4 * cA ^ 2) • v + (8 * cA) • Ω v + (4 : ℂ) • Ω (Ω v)
    rw [map_add, map_smul, map_smul]; module
  have htr_id : LinearMap.trace ℂ (A ⊗[ℂ] A) LinearMap.id = (dA : ℂ) ^ 2 := by
    rw [LinearMap.trace_id, Module.finrank_tensorProduct, ← hdA]; push_cast; ring
  have htr_Ω : LinearMap.trace ℂ (A ⊗[ℂ] A) Ω = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [LinearMap.trace_tensorProduct', trace_toEnd_eq_zero_of_isSimple A, zero_mul]
  have htr_Ω2 : LinearMap.trace ℂ (A ⊗[ℂ] A) (Ω ∘ₗ Ω) = D * (iA : ℂ) ^ 2 := by
    have hidx : ∀ x y : L,
        LinearMap.trace ℂ A (toEnd ℂ L A x ∘ₗ toEnd ℂ L A y) =
        (iA : ℂ) * killingForm ℂ L x y := fun x y => by
      simpa [traceForm_apply_apply] using DFunLike.congr_fun (DFunLike.congr_fun hiA x) y
    have hsum : ∀ a, ∑ c, killingForm ℂ L (b a) (b c) * killingForm ℂ L (b' a) (b' c) = 1 :=
      fun a => by
        have h1 : ∑ c, killingForm ℂ L (b a) (b c) * killingForm ℂ L (b' a) (b' c) =
            killingForm ℂ L (b' a) (∑ c, killingForm ℂ L (b a) (b c) • b' c) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]
        have h2 : ∑ c, killingForm ℂ L (b a) (b c) • b' c = b a := by
          simpa only [hrep'] using b'.sum_repr (b a)
        rw [h1, h2, traceForm_comm ℂ L L (b' a) (b a), hdual a]
    have hexp : LinearMap.trace ℂ (A ⊗[ℂ] A) (Ω ∘ₗ Ω) =
        ∑ a, ∑ c, ((iA : ℂ) * killingForm ℂ L (b a) (b c)) *
          ((iA : ℂ) * killingForm ℂ L (b' a) (b' c)) := by
      simp only [Ω, lm_sum_comp, lm_comp_sum, map_sum, ← TensorProduct.map_comp,
        LinearMap.trace_tensorProduct', hidx]
      exact Finset.sum_comm
    rw [hexp]
    calc ∑ a, ∑ c, ((iA : ℂ) * killingForm ℂ L (b a) (b c)) *
            ((iA : ℂ) * killingForm ℂ L (b' a) (b' c))
        = ∑ a, (iA : ℂ) ^ 2 *
            (∑ c, killingForm ℂ L (b a) (b c) * killingForm ℂ L (b' a) (b' c)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = D * (iA : ℂ) ^ 2 := by
            simp only [hsum, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
  have htr_C2_sq : LinearMap.trace ℂ (A ⊗[ℂ] A) (C2 ∘ₗ C2) =
      4 * D ^ 2 * (iA : ℂ) ^ 2 + 4 * D * (iA : ℂ) ^ 2 := by
    rw [hC2_sq, map_add, map_add, map_smul, map_smul, map_smul, htr_id, htr_Ω, htr_Ω2]
    simp only [smul_eq_mul, cA]; field_simp [hdA_ne]; ring
  have htr_P : LinearMap.trace ℂ (A ⊗[ℂ] A) P = (dA : ℂ) := by
    simpa [P, TensorProduct.map_id, LinearMap.trace_id, ← hdA] using
      trace_swap_tensorMap (LinearMap.id : A →ₗ[ℂ] A) LinearMap.id
  have htr_PΩ : LinearMap.trace ℂ (A ⊗[ℂ] A) (P ∘ₗ Ω) = D * (iA : ℂ) := by
    rw [lm_comp_sum, map_sum]
    have ht : ∀ a, LinearMap.trace ℂ (A ⊗[ℂ] A)
        (P ∘ₗ TensorProduct.map (toEnd ℂ L A (b a)) (toEnd ℂ L A (b' a))) = (iA : ℂ) := fun a => by
      rw [trace_swap_tensorMap]
      simpa [traceForm_apply_apply, hdual a] using
        DFunLike.congr_fun (DFunLike.congr_fun hiA (b a)) (b' a)
    rw [Finset.sum_congr rfl fun a _ => ht a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htr_PΩ2 : LinearMap.trace ℂ (A ⊗[ℂ] A) (P ∘ₗ (Ω ∘ₗ Ω)) =
      D ^ 2 * (iA : ℂ) ^ 2 / (dA : ℂ) - (2⁻¹ : ℂ) * D * (iA : ℂ) := by
    have h1 : LinearMap.trace ℂ (A ⊗[ℂ] A) (P ∘ₗ (Ω ∘ₗ Ω)) =
        ∑ a, ∑ c, LinearMap.trace ℂ A
          (toEnd ℂ L A (b a) ∘ₗ toEnd ℂ L A (b c) ∘ₗ toEnd ℂ L A (b' a) ∘ₗ toEnd ℂ L A (b' c)) := by
      have hΩ2 : P ∘ₗ (Ω ∘ₗ Ω) = ∑ a, ∑ c, P ∘ₗ TensorProduct.map
          (toEnd ℂ L A (b a) ∘ₗ toEnd ℂ L A (b c))
          (toEnd ℂ L A (b' a) ∘ₗ toEnd ℂ L A (b' c)) := by
        simp only [Ω, lm_sum_comp, lm_comp_sum, ← TensorProduct.map_comp]
        exact Finset.sum_comm
      rw [hΩ2, map_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [trace_swap_tensorMap, LinearMap.comp_assoc]
    rw [h1, trace_crossed_casimir b b' hdual hrep hrep' A hiA, hCA]
    have htrA : LinearMap.trace ℂ A
        ((cA • (LinearMap.id : A →ₗ[ℂ] A)) ∘ₗ (cA • (LinearMap.id : A →ₗ[ℂ] A))) =
        D ^ 2 * (iA : ℂ) ^ 2 / (dA : ℂ) := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, LinearMap.comp_id, map_smul,
        LinearMap.trace_id, smul_eq_mul, ← hdA]
      simp only [cA]; field_simp [hdA_ne]
    rw [htrA]
  have htr_PC2_sq : LinearMap.trace ℂ (A ⊗[ℂ] A) (P ∘ₗ (C2 ∘ₗ C2)) =
      16 * D ^ 2 * (iA : ℂ) ^ 2 / (dA : ℂ) - 2 * D * (iA : ℂ) := by
    rw [hC2_sq, LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul,
      LinearMap.comp_smul, LinearMap.comp_id, map_add, map_add, map_smul, map_smul, map_smul,
      htr_P, htr_PΩ, htr_PΩ2]
    simp only [smul_eq_mul, cA]; field_simp [hdA_ne]; ring
  simp only [LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp, map_add, map_smul,
    smul_eq_mul, htr_C2_sq, htr_PC2_sq]
  field_simp [hdA_ne]; ring

/-- The universal quadratic Casimir Clebsch-Gordan sum rule:
for every finite-dimensional complex simple Lie algebra `L`, every finite-dimensional irreducible
`L`-module `A`, and every signed Clebsch-Gordan decomposition of `A ⊗ A`,
`∑_k (1 + 2 i_A ε_k) i_k² / d_k = 4 i_A² + 32 i_A³ / d_A`. -/
theorem casimir_self_sum_rule : IsGeneralSelfSumRule casimirF casimirG := by
  intro L _ _ _ _ A _ _ _ _ _ _ dA iA terms hser
  classical
  rcases hser with ⟨hdA, hiA, r, W, f, hterms, hint, hk⟩
  have hkill_nd : (killingForm ℂ L).Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L
  have hkill_sym : (killingForm ℂ L).IsSymm := ⟨fun x y => traceForm_comm ℂ L L x y⟩
  let b := Module.finBasis ℂ L
  let b' := (killingForm ℂ L).dualBasis hkill_nd b
  let D : ℂ := (Module.finrank ℂ L : ℂ)
  have hD_pos : 0 < Module.finrank ℂ L := finrank_pos_of_irred L L
  have hD_ne : D ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hcard : ((Fintype.card (Fin (Module.finrank ℂ L)) : ℕ) : ℂ) = D := congrArg Nat.cast (Fintype.card_fin (Module.finrank ℂ L))
  have hdual : ∀ a, killingForm ℂ L (b a) (b' a) = 1 := fun a => by
    change killingForm ℂ L (b a) ((killingForm ℂ L).dualBasis hkill_nd b a) = 1
    rw [LinearMap.BilinForm.apply_dualBasis_right hkill_nd hkill_sym, if_pos rfl]
  have hrep : ∀ x a, b.repr x a = killingForm ℂ L x (b' a) := fun x a => by
    have h1 := (killingForm ℂ L).dualBasis_repr_apply hkill_nd b' x a
    have h2 : (killingForm ℂ L).dualBasis hkill_nd b' = b :=
      (killingForm ℂ L).dualBasis_dualBasis hkill_nd hkill_sym b
    rw [h2] at h1; exact h1
  have hrep' : ∀ x a, b'.repr x a = killingForm ℂ L x (b a) :=
    (killingForm ℂ L).dualBasis_repr_apply hkill_nd b
  let P : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A := (TensorProduct.comm ℂ A A).toLinearMap
  let C2 : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A := casimirEnd b b' (A ⊗[ℂ] A)
  let M : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A := (LinearMap.id + ((2 : ℂ) * (iA : ℂ)) • P) ∘ₗ (C2 ∘ₗ C2)
  have hM_rhs : LinearMap.trace ℂ (A ⊗[ℂ] A) M =
      D ^ 2 * (4 * (iA : ℂ) ^ 2 + 32 * (iA : ℂ) ^ 3 / (dA : ℂ)) := by
    simpa only [M, P, C2, hcard] using
      trace_weighted_casimir_sq b b' hdual hrep hrep' A hdA hiA
  have hC2_mem : ∀ k, ∀ v ∈ (W k).toSubmodule, C2 v ∈ (W k).toSubmodule := fun k v hv =>
    by simpa only [C2, casimirEnd, LinearMap.sum_apply, LinearMap.comp_apply, toEnd_apply_apply] using Submodule.sum_mem (W k).toSubmodule fun a _ => (W k).lie_mem ((W k).lie_mem hv)
  have hM_mem : ∀ k, ∀ v ∈ (W k).toSubmodule, M v ∈ (W k).toSubmodule := fun k v hv => by
    have hw : (C2 ∘ₗ C2) v ∈ (W k).toSubmodule := hC2_mem k _ (hC2_mem k v hv)
    have hPw : P ((C2 ∘ₗ C2) v) = ((f k).2.2 : ℂ) • (C2 ∘ₗ C2) v := (hk k).2.2.2.2 _ hw
    change (C2 ∘ₗ C2) v + ((2 : ℂ) * (iA : ℂ)) • P ((C2 ∘ₗ C2) v) ∈ (W k).toSubmodule; rw [hPw, smul_smul]
    exact (W k).toSubmodule.add_mem hw ((W k).toSubmodule.smul_mem (2 * (iA : ℂ) * ((f k).2.2 : ℂ)) hw)
  have hM_lhs : LinearMap.trace ℂ (A ⊗[ℂ] A) M =
      D ^ 2 * ∑ k : Fin r,
        (1 + 2 * (iA : ℂ) * ((f k).2.2 : ℂ)) * ((f k).2.1 : ℂ) ^ 2 / ((f k).1 : ℂ) := by
    rw [trace_eq_sum_of_isInternal (fun k => (W k).toSubmodule) hint M hM_mem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hirr, hdk, hik, _, hPk⟩ := hk k
    have := hirr
    have hCW : casimirEnd b b' (W k) =
        (D * ((f k).2.1 : ℂ) / ((f k).1 : ℂ)) • LinearMap.id := by
      simpa [hcard, ← hdk] using casimirEnd_eq_smul b b' hdual hrep hrep' (W k) hik
    have hC2_val : ∀ (v : A ⊗[ℂ] A) (hv : v ∈ W k),
        C2 v = ((casimirEnd b b' (W k)) ⟨v, hv⟩ : A ⊗[ℂ] A) := fun v hv => by
      simp only [C2, casimirEnd, LinearMap.sum_apply, LinearMap.comp_apply, toEnd_apply_apply,
        AddSubmonoidClass.coe_finsetSum]; rfl
    have hM_res : M.restrict (hM_mem k) =
        ((1 + 2 * (iA : ℂ) * ((f k).2.2 : ℂ)) *
          (D * ((f k).2.1 : ℂ) / ((f k).1 : ℂ)) ^ 2) • LinearMap.id := by
      apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
      have hcv : C2 v = (D * ((f k).2.1 : ℂ) / ((f k).1 : ℂ)) • v := by
        rw [hC2_val v hv, hCW]; rfl
      have hc2v : (C2 ∘ₗ C2) v = (D * ((f k).2.1 : ℂ) / ((f k).1 : ℂ)) ^ 2 • v := by
        change C2 (C2 v) = _; rw [hcv, map_smul, hcv, smul_smul, sq]
      have hPv : P v = ((f k).2.2 : ℂ) • v := hPk v hv
      change (C2 ∘ₗ C2) v + ((2 : ℂ) * (iA : ℂ)) • P ((C2 ∘ₗ C2) v) =
        ((1 + 2 * (iA : ℂ) * ((f k).2.2 : ℂ)) *
          (D * ((f k).2.1 : ℂ) / ((f k).1 : ℂ)) ^ 2) • v
      rw [hc2v, map_smul, hPv, smul_smul, smul_smul, ← add_smul]
      exact congrArg (· • v) (by ring)
    have hdk_pos : 0 < (f k).1 := hdk ▸ finrank_pos_of_irred L (W k)
    have hdk_ne : ((f k).1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdk_pos.ne'
    have hdk' : Module.finrank ℂ (W k).toSubmodule = (f k).1 := hdk.symm
    rw [hM_res, map_smul, LinearMap.trace_id, smul_eq_mul, hdk']
    field_simp [hdk_ne]
  have hEqC : (∑ k : Fin r,
        (1 + 2 * (iA : ℂ) * ((f k).2.2 : ℂ)) * ((f k).2.1 : ℂ) ^ 2 / ((f k).1 : ℂ)) =
      4 * (iA : ℂ) ^ 2 + 32 * (iA : ℂ) ^ 3 / (dA : ℂ) :=
    mul_left_cancel₀ (pow_ne_zero 2 hD_ne) (hM_lhs.symm.trans hM_rhs)
  apply (Rat.cast_injective (α := ℂ))
  have hL_cast : (((terms.map (evalSummand casimirF dA iA)).sum : ℚ) : ℂ) =
      ∑ k : Fin r,
        (1 + 2 * (iA : ℂ) * ((f k).2.2 : ℂ)) * ((f k).2.1 : ℂ) ^ 2 / ((f k).1 : ℂ) := by
    rw [hterms, List.map_ofFn, List.sum_ofFn, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.comp_apply, evalSummand_casimirF]; push_cast; rw [div_eq_mul_inv]
  have hR_cast : ((evalRHS casimirG dA iA : ℚ) : ℂ) =
      4 * (iA : ℂ) ^ 2 + 32 * (iA : ℂ) ^ 3 / (dA : ℂ) := by
    rw [evalRHS_casimirG]; push_cast; rw [div_eq_mul_inv]
  rw [hL_cast, hR_cast, hEqC]

/-- The classical sum rules do not imply the universal quadratic Casimir Clebsch-Gordan sum rule. -/
theorem main_disproof : ¬ (type_of% @OMA.S_mo_219468.main) := by
  intro hmain
  let terms : List (ℕ × ℚ × ℤ) := [(1, 0, 1), (2, 1, 1), (3, 4, 1), (3, 1, -1)]
  have hadm : AdmissibleSelfCGDatum 3 1 terms := by
    simp [AdmissibleSelfCGDatum, terms]
  have hcls : SatisfiesClassicalSelfRules 3 1 terms := by
    norm_num [SatisfiesClassicalSelfRules, terms]
  have heq := hmain casimirF casimirG casimir_self_sum_rule 3 1 terms hadm hcls
  simp only [terms, List.map, List.sum_cons, List.sum_nil, evalSummand_casimirF,
    evalRHS_casimirG] at heq
  norm_num at heq

end Mo219468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219468.main) := Mo219468.main_disproof

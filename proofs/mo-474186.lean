import OMAStatements.S_mo_474186
import Mathlib

namespace OMA_mo_474186

open scoped MonoidAlgebra

section Helpers

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Transporting a subrepresentation along a group automorphism of the acting group. -/
def subrepOrderIsoOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (ρ : Representation k G₂ V) :
    Subrepresentation ρ ≃o Subrepresentation (ρ.comp e.toMonoidHom) where
  toFun W :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g _ hv => W.apply_mem_toSubmodule (e g) hv }
  invFun W :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g _ hv => by
        simpa [e.apply_symm_apply] using W.apply_mem_toSubmodule (e.symm g) hv }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Twisting a semisimple representation by a group automorphism preserves semisimplicity. -/
lemma isSemisimple_comp_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (ρ : Representation k G₂ V) [hρ : Representation.IsSemisimpleRepresentation ρ] :
    Representation.IsSemisimpleRepresentation (ρ.comp e.toMonoidHom) :=
  (subrepOrderIsoOfMulEquiv e ρ).complementedLattice_iff.mp hρ

/-- Conjugation by an element `g : G` on a normal subgroup `N ⊴ G`, as a group automorphism. -/
def normalConjEquiv {N : Subgroup G} [hN : N.Normal] (g : G) : N ≃* N where
  toFun n := ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
  invFun n := ⟨g⁻¹ * n.1 * g, by simpa using hN.conj_mem n.1 n.2 g⁻¹⟩
  left_inv n := by ext; simp [mul_assoc]
  right_inv n := by ext; simp [mul_assoc]
  map_mul' a b := by ext; simp [mul_assoc]

/-- Translating an `N`-subrepresentation of `V` by `h : H` when `N ⊴ H`. -/
def translateSubrep {H : Subgroup G} {N : Subgroup G} [hN : N.Normal] (hNH : N ≤ H)
    (ρ : Representation k H V) (h : H) (W : Subrepresentation (ρ.comp (Subgroup.inclusion hNH))) :
    Subrepresentation (ρ.comp (Subgroup.inclusion hNH)) where
  toSubmodule := W.toSubmodule.map (ρ h)
  apply_mem_toSubmodule n := by
    rintro _ ⟨v, hv, rfl⟩
    let n' : N := ⟨h.1⁻¹ * n.1 * h.1, by simpa using hN.conj_mem n.1 n.2 h.1⁻¹⟩
    refine ⟨ρ (Subgroup.inclusion hNH n') v, W.apply_mem_toSubmodule n' hv, ?_⟩
    have hmul : h * Subgroup.inclusion hNH n' = Subgroup.inclusion hNH n * h := by
      ext
      simp [n', mul_assoc]
    change (ρ h) ((ρ (Subgroup.inclusion hNH n')) v) = (ρ (Subgroup.inclusion hNH n)) ((ρ h) v)
    rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply]

/-- Translation by `h : H` gives an order isomorphism on `N`-subrepresentations. -/
def translateSubrepOrderIso {H : Subgroup G} {N : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (ρ : Representation k H V) (h : H) :
    Subrepresentation (ρ.comp (Subgroup.inclusion hNH)) ≃o
      Subrepresentation (ρ.comp (Subgroup.inclusion hNH)) where
  toFun := translateSubrep hNH ρ h
  invFun := translateSubrep hNH ρ h⁻¹
  left_inv W := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have : (ρ h⁻¹) ((ρ h) w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rwa [this]
    · intro hv
      refine ⟨(ρ h) v, ⟨v, hv, rfl⟩, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  right_inv W := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have : (ρ h) ((ρ h⁻¹) w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rwa [this]
    · intro hv
      refine ⟨(ρ h⁻¹) v, ⟨v, hv, rfl⟩, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  map_rel_iff' {W₁ W₂} := by
    constructor
    · intro hle v hv
      have hmem : (ρ h) v ∈ (translateSubrep hNH ρ h W₂).toSubmodule := hle ⟨v, hv, rfl⟩
      rcases hmem with ⟨w, hw, hvw⟩
      have hvw' : v = w := by
        have h1 := congrArg (ρ h⁻¹) hvw
        simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] at h1
        exact h1.symm
      rwa [hvw']
    · intro hle x hx
      rcases hx with ⟨v, hv, hxv⟩
      exact ⟨v, hle hv, hxv⟩

/-- Step 1 (Clifford): restricting a finite-dimensional irreducible `H`-representation
to a normal subgroup `N ≤ H` (normal in `G`) yields a semisimple `N`-representation. -/
lemma isSemisimple_res_normal [FiniteDimensional k V]
    {H N : Subgroup G} [hN : N.Normal] (hNH : N ≤ H)
    (ρ : Representation k H V) [hIrr : ρ.IsIrreducible] :
    Representation.IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hNH)) := by
  let ι : N →* H := Subgroup.inclusion hNH
  let ρN : Representation k N V := ρ.comp ι
  have hIrrMod : IsSimpleModule k[H] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hIrr
  have hNontriv : Nontrivial V := IsSimpleModule.nontrivial k[H] ρ.asModule
  have hExPos : ∃ d : ℕ, ∃ W : Subrepresentation ρN, W ≠ ⊥ ∧ Module.finrank k W.toSubmodule = d := by
    refine ⟨Module.finrank k (⊤ : Subrepresentation ρN).toSubmodule, ⊤, ?_, rfl⟩
    intro htop
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmem : v ∈ (⊥ : Subrepresentation ρN).toSubmodule := by
      rw [← htop]
      exact Submodule.mem_top
    exact hv ((Submodule.mem_bot k).mp hmem)
  classical
  obtain ⟨W₀, hW₀_ne, hW₀_dim⟩ := Nat.find_spec hExPos
  have hW₀_atom : IsAtom W₀ := by
    refine ⟨hW₀_ne, fun W hlt => ?_⟩
    by_contra hne
    have hlt_sub : W.toSubmodule < W₀.toSubmodule := hlt
    have hlt_dim : Module.finrank k W.toSubmodule < Nat.find hExPos := by
      rw [← hW₀_dim]
      exact Submodule.finrank_lt_finrank_of_lt hlt_sub
    exact Nat.find_min hExPos hlt_dim ⟨W, hne, rfl⟩
  have hTransAtom : ∀ h : H, IsAtom (translateSubrep hNH ρ h W₀) := fun h =>
    ((translateSubrepOrderIso hNH ρ h).isAtom_iff W₀).mpr hW₀_atom
  let Usub : Submodule k V := ⨆ h : H, (translateSubrep hNH ρ h W₀).toSubmodule
  let U : Subrepresentation ρ :=
    { toSubmodule := Usub
      apply_mem_toSubmodule := fun h₁ v hv => by
        have hmap : Usub.map (ρ h₁) ≤ Usub := by
          rw [Submodule.map_iSup]
          refine iSup_le fun h => ?_
          have hcomp :
              ((translateSubrep hNH ρ h W₀).toSubmodule).map (ρ h₁) =
                (translateSubrep hNH ρ (h₁ * h) W₀).toSubmodule := by
            simp only [translateSubrep, map_mul]
            rw [← Submodule.map_comp]
            rfl
          rw [hcomp]
          exact le_iSup (fun h' : H => (translateSubrep hNH ρ h' W₀).toSubmodule) (h₁ * h)
        exact hmap ⟨v, hv, rfl⟩ }
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    apply hW₀_ne
    refine le_antisymm ?_ bot_le
    intro v hv
    have h1 : v ∈ (translateSubrep hNH ρ 1 W₀).toSubmodule := by
      refine ⟨v, hv, ?_⟩
      simp
    have hmem : v ∈ U :=
      (le_iSup (fun h' : H => (translateSubrep hNH ρ h' W₀).toSubmodule) 1) h1
    rw [hbot] at hmem
    exact hmem
  have hU_eq_top : U = ⊤ :=
    (eq_bot_or_eq_top U).resolve_left hU_ne_bot
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun h : H => (translateSubrep hNH ρ h W₀).asSubmodule) ?_ ?_
  · intro h
    have hatom : IsAtom (translateSubrep hNH ρ h W₀).asSubmodule :=
      ((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρN)).isAtom_iff _).mpr
        (hTransAtom h)
    have : IsSimpleModule k[N] (translateSubrep hNH ρ h W₀).asSubmodule :=
      isSimpleModule_iff_isAtom.mpr hatom
    infer_instance
  · ext v
    simp only [Submodule.mem_top, iff_true]
    have hvU : v ∈ Usub := by
      have : v ∈ U := by rw [hU_eq_top]; exact Submodule.mem_top
      exact this
    have hle : Usub ≤ (⨆ h : H, (translateSubrep hNH ρ h W₀).asSubmodule).restrictScalars k := by
      refine iSup_le fun h => ?_
      intro x hx
      exact (le_iSup (fun h' : H => (translateSubrep hNH ρ h' W₀).asSubmodule) h) hx
    exact hle hvU

/-- The canonical `N`-intertwining map from the `g`-twist of `V|_N` into `Ind_H^G(V)|_N`. -/
noncomputable def indTwistIntertwining {H N : Subgroup G} [hN : N.Normal] (hNH : N ≤ H)
    (ρ : Representation k H V) (g : G) :
    Representation.IntertwiningMap
      ((ρ.comp (Subgroup.inclusion hNH)).comp (normalConjEquiv (N := N) g).toMonoidHom)
      ((ρ.ind H.subtype).comp N.subtype) where
  toLinearMap := Representation.IndV.mk H.subtype ρ g
  isIntertwining' n := by
    ext v
    change Representation.IndV.mk H.subtype ρ g
        (ρ (Subgroup.inclusion hNH (normalConjEquiv (N := N) g n)) v) =
      (ρ.ind H.subtype) n.1 (Representation.IndV.mk H.subtype ρ g v)
    rw [Representation.ind_mk]
    let h : H := Subgroup.inclusion hNH (normalConjEquiv (N := N) g n)
    have h1 := Representation.Coinvariants.mk_self_apply
      (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ)
      h (MonoidAlgebra.single (g * n.1⁻¹) (1 : k) ⊗ₜ[k] v)
    simp only [Representation.tprod_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      TensorProduct.map_tmul, Representation.leftRegular,
      Representation.ofMulAction_single, smul_eq_mul] at h1
    have hmul : h.1 * (g * n.1⁻¹) = g := by
      simp [h, normalConjEquiv, mul_assoc]
    rw [hmul] at h1
    exact h1

/-- Step 2: Restricting `Ind_H^G(V)` to the normal subgroup `N ≤ H` gives a semisimple
`N`-representation. -/
lemma isSemisimple_ind_res_normal [FiniteDimensional k V]
    {H N : Subgroup G} [hN : N.Normal] (hNH : N ≤ H)
    (ρ : Representation k H V) [ρ.IsIrreducible] :
    Representation.IsSemisimpleRepresentation ((ρ.ind H.subtype).comp N.subtype) := by
  have hρN : Representation.IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hNH)) :=
    isSemisimple_res_normal hNH ρ
  let σN : Representation k N (Representation.IndV H.subtype ρ) :=
    (ρ.ind H.subtype).comp N.subtype
  let φ (g : G) :=
    Representation.IntertwiningMap.equivLinearMapAsModule
      ((ρ.comp (Subgroup.inclusion hNH)).comp (normalConjEquiv (N := N) g).toMonoidHom)
      σN (indTwistIntertwining hNH ρ g)
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun g : G => LinearMap.range (φ g)) ?_ ?_
  · intro g
    have hTw : Representation.IsSemisimpleRepresentation
        ((ρ.comp (Subgroup.inclusion hNH)).comp (normalConjEquiv (N := N) g).toMonoidHom) :=
      isSemisimple_comp_mulEquiv (normalConjEquiv (N := N) g) (ρ.comp (Subgroup.inclusion hNH))
    have hss : IsSemisimpleModule k[N]
        (Representation.asModule ((ρ.comp (Subgroup.inclusion hNH)).comp
          (normalConjEquiv (N := N) g).toMonoidHom)) :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hTw
    exact @IsSemisimpleModule.range _ _ _ _ _ _ _ _ hss (φ g)
  · ext x
    simp only [Submodule.mem_top, iff_true]
    induction x using Representation.Coinvariants.induction_on with
    | h t =>
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | tmul a v =>
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          rw [TensorProduct.zero_tmul, map_zero]
          exact Submodule.zero_mem _
        | add a₁ a₂ ha₁ ha₂ =>
          rw [TensorProduct.add_tmul, map_add]
          exact Submodule.add_mem _ ha₁ ha₂
        | single g r =>
          have hmem : Representation.IndV.mk H.subtype ρ g (r • v) ∈ LinearMap.range (φ g) :=
            ⟨r • v, rfl⟩
          have heq :
              Representation.Coinvariants.mk _ (MonoidAlgebra.single g r ⊗ₜ[k] v) =
                Representation.IndV.mk H.subtype ρ g (r • v) := by
            conv_lhs =>
              rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single,
                TensorProduct.smul_tmul]
            rfl
          rw [heq]
          exact (le_iSup (fun g' : G => LinearMap.range (φ g')) g) hmem
      | add t₁ t₂ ht₁ ht₂ =>
        rw [map_add]
        exact Submodule.add_mem _ ht₁ ht₂

/-- Step 3 (Relative Maschke): If a `G`-representation `σ` over a field of characteristic `0`
is semisimple when restricted to a finite-index normal subgroup `N ⊴ G`, then `σ` is semisimple. -/
lemma isSemisimple_of_normal_finiteIndex [CharZero k]
    {M : Type*} [AddCommGroup M] [Module k M]
    (σ : Representation k G M) (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex]
    [hσN : Representation.IsSemisimpleRepresentation (σ.comp N.subtype)] :
    Representation.IsSemisimpleRepresentation σ := by
  classical
  refine ⟨fun W => ?_⟩
  let WN : Subrepresentation (σ.comp N.subtype) :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun n _ hv => W.apply_mem_toSubmodule n.1 hv }
  obtain ⟨W₀', hcompl⟩ := hσN.exists_isCompl WN
  have hcompl_sub : IsCompl W.toSubmodule W₀'.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  let π₀ : M →ₗ[k] W.toSubmodule := W.toSubmodule.projectionOnto W₀'.toSubmodule hcompl_sub
  have hπ₀_left : ∀ w : W.toSubmodule, π₀ w.1 = w :=
    Submodule.projectionOnto_apply_left hcompl_sub
  have hπ₀_right : ∀ u : W₀'.toSubmodule, π₀ u.1 = 0 :=
    Submodule.projectionOnto_apply_right hcompl_sub
  have hπ₀_eqv : ∀ (n : N) (m : M), π₀ (σ n.1 m) = W.toRepresentation n.1 (π₀ m) := by
    intro n m
    have hmem_sup : m ∈ W.toSubmodule ⊔ W₀'.toSubmodule := by
      rw [hcompl_sub.sup_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem_sup with ⟨w, hw, u, hu, rfl⟩
    have hnw : σ n.1 w ∈ W.toSubmodule := W.apply_mem_toSubmodule n.1 hw
    have hnu : σ n.1 u ∈ W₀'.toSubmodule := W₀'.apply_mem_toSubmodule n hu
    rw [map_add, map_add, map_add, hπ₀_left ⟨w, hw⟩, hπ₀_right ⟨u, hu⟩, add_zero,
      hπ₀_left ⟨σ n.1 w, hnw⟩, hπ₀_right ⟨σ n.1 u, hnu⟩, add_zero]
    rfl
  let ψ : G → (M →ₗ[k] W.toSubmodule) :=
    fun g => (W.toRepresentation g⁻¹).comp (π₀.comp (σ g))
  have hψ_left : ∀ (g : G) (w : W.toSubmodule), ψ g w.1 = w := by
    intro g w
    change W.toRepresentation g⁻¹ (π₀ (σ g w.1)) = w
    have hgw : σ g w.1 ∈ W.toSubmodule := W.apply_mem_toSubmodule g w.2
    rw [hπ₀_left ⟨σ g w.1, hgw⟩]
    ext
    change σ g⁻¹ (σ g w.1) = w.1
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hψ_mul_left : ∀ (n : N) (g : G), ψ (n.1 * g) = ψ g := by
    intro n g
    ext m
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, map_mul, mul_inv_rev,
      Module.End.mul_apply, hπ₀_eqv n (σ g m)]
    have hcancel :
        (W.toRepresentation n.1⁻¹) ((W.toRepresentation n.1) (π₀ (σ g m))) = π₀ (σ g m) := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hcancel]
  have hψ_well : ∀ g₁ g₂ : G, (QuotientGroup.leftRel N).r g₁ g₂ → ψ g₁ = ψ g₂ := by
    intro g₁ g₂ hrel
    have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
    let n : N := ⟨g₂ * g₁⁻¹, by
      have := hN.conj_mem (g₁⁻¹ * g₂) hmem g₁
      simpa [mul_assoc] using this⟩
    have heq : g₂ = n.1 * g₁ := by simp [n, mul_assoc]
    rw [heq, hψ_mul_left n g₁]
  let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let ψQ : (G ⧸ N) → (M →ₗ[k] W.toSubmodule) :=
    fun q => Quotient.liftOn q ψ hψ_well
  let c : k := (Fintype.card (G ⧸ N) : k)
  have hc_ne : c ≠ 0 := by
    have hpos : 0 < Fintype.card (G ⧸ N) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  let P : M →ₗ[k] W.toSubmodule := c⁻¹ • ∑ q : G ⧸ N, ψQ q
  have hP_left : ∀ w : W.toSubmodule, P w.1 = w := by
    intro w
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : ∑ q : G ⧸ N, ψQ q w.1 = ∑ _q : G ⧸ N, w := by
      refine Finset.sum_congr rfl fun q _ => ?_
      induction q using Quotient.inductionOn with
      | h g => exact hψ_left g w
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul]
  have hP_eqv : ∀ (x : G) (m : M), P (σ x m) = W.toRepresentation x (P m) := by
    intro x m
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (fun q : G ⧸ N => q * (x : G ⧸ N))
      (Group.mulRight_bijective (x : G ⧸ N)) _ _ fun q => ?_
    induction q using Quotient.inductionOn with
    | h g =>
      change ψ g (σ x m) = W.toRepresentation x (ψ (g * x) m)
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, map_mul, mul_inv_rev,
        Module.End.mul_apply]
      have hcancel :
          (W.toRepresentation x) ((W.toRepresentation x⁻¹)
            ((W.toRepresentation g⁻¹) (π₀ ((σ g) ((σ x) m))))) =
            (W.toRepresentation g⁻¹) (π₀ ((σ g) ((σ x) m))) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hcancel]
  let K : Subrepresentation σ :=
    { toSubmodule := LinearMap.ker P
      apply_mem_toSubmodule := fun x m hm => by
        rw [LinearMap.mem_ker] at hm ⊢
        rw [hP_eqv x m, hm, map_zero] }
  refine ⟨K, ?_, ?_⟩
  · rw [disjoint_iff]
    apply Subrepresentation.toSubmodule_injective
    ext v
    simp only [Subrepresentation.toSubmodule_inf, Submodule.mem_inf, K, LinearMap.mem_ker]
    change v ∈ W.toSubmodule ∧ P v = 0 ↔ v ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    constructor
    · rintro ⟨hvW, hvK⟩
      have h2 : P v = ⟨v, hvW⟩ := hP_left ⟨v, hvW⟩
      have h3 : (⟨v, hvW⟩ : W.toSubmodule) = 0 := h2.symm.trans hvK
      exact congrArg Subtype.val h3
    · rintro rfl
      exact ⟨W.toSubmodule.zero_mem, map_zero P⟩
  · rw [codisjoint_iff]
    apply Subrepresentation.toSubmodule_injective
    ext m
    simp only [Subrepresentation.toSubmodule_sup, K]
    change m ∈ W.toSubmodule ⊔ LinearMap.ker P ↔ m ∈ (⊤ : Submodule k M)
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨(P m).1, (P m).2, m - (P m).1, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hP_left (P m), sub_self]

/-- Full algebraic theorem: for any finite-index subgroup `H ≤ G` and finite-dimensional
irreducible `H`-representation `ρ` over a field of characteristic `0`, `Ind_H^G(ρ)` is
semisimple. -/
lemma isSemisimple_ind_of_finiteIndex [CharZero k] [FiniteDimensional k V]
    (H : Subgroup G) [H.FiniteIndex] (ρ : Representation k H V) [ρ.IsIrreducible] :
    (ρ.ind H.subtype).IsSemisimpleRepresentation := by
  let N : Subgroup G := H.normalCore
  have hNH : N ≤ H := H.normalCore_le
  have : N.Normal := H.normalCore_normal
  have : N.FiniteIndex := H.finiteIndex_normalCore
  have : Representation.IsSemisimpleRepresentation ((ρ.ind H.subtype).comp N.subtype) :=
    isSemisimple_ind_res_normal hNH ρ
  exact isSemisimple_of_normal_finiteIndex (ρ.ind H.subtype) N

end Helpers

end OMA_mo_474186

theorem OMA.solution : type_of% @OMA.S_mo_474186.main := by
  intro k G V _ _ _ _ _ _ _ _ _ _ H ρ _
  have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact OMA_mo_474186.isSemisimple_ind_of_finiteIndex H.toSubgroup ρ

import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Simple groups of odd order with commutative centralizers

Suzuki (1957): a finite simple group of odd order in which the centralizer of each nontrivial
element is commutative is itself commutative.

The proof uses characters. The maximal commutative subgroups `A` partition the nontrivial elements.
Differences of induced linear characters of `A` have norm `2`. They give families of exceptional
irreducible characters, and these are all the nontrivial irreducible characters. An exceptional
character for one class of subgroups is an integer constant on each other class, and for two
classes at least one of the two constants is not zero because all families have even size.
Row and column orthogonality then contradict the class equation.

The completeness of the irreducible characters is adapted from the merged file `proofs/mo-260117`.

Credit: @bigdegenenergy
-/


namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

universe u v

structure CompleteIrrepSystem (k : Type u) (G : Type v)
    [Field k] [Group G] [Fintype G] where
  ι : Type v
  fintypeι : Fintype ι
  decEqι : DecidableEq ι
  V : ι → Type u
  addCommGroup : ∀ i, AddCommGroup (V i)
  module : ∀ i, Module k (V i)
  finDim : ∀ i, FiniteDimensional k (V i)
  rep : ∀ i, letI := addCommGroup i; letI := module i; Representation k G (V i)
  irred : ∀ i, letI := addCommGroup i; letI := module i; (rep i).IsIrreducible
  pairwise_noniso : ∀ i j,
    letI := addCommGroup i; letI := addCommGroup j; letI := module i; letI := module j
    Nonempty ((rep i).Equiv (rep j)) → i = j
  complete : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) [σ.IsIrreducible],
    ∃ i : ι, letI := addCommGroup i; letI := module i; Nonempty ((rep i).Equiv σ)

/-- Character of the `i`-th representation in a complete system. -/
noncomputable def systemChar {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) (g : G) : k :=
  letI := S.addCommGroup i
  letI := S.module i
  (S.rep i).character g

/-- Dimension of the `i`-th representation in a complete system. -/
noncomputable def systemDim {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) : Nat :=
  letI := S.addCommGroup i
  letI := S.module i
  Module.finrank k (S.V i)

lemma card_ne_zero {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G] [Fintype G] :
    (Nat.card G : k) ≠ 0 := by
  have hpos : 0 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

noncomputable instance instInvertibleCard {k : Type u} [Field k] [CharZero k] {G : Type v}
    [Group G] [Fintype G] : Invertible (Nat.card G : k) :=
  invertibleOfNonzero (card_ne_zero (k := k) (G := G))

section Part2

variable {k : Type u} {G : Type v}
  [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]

/-- Subspace of class functions G → k. -/
def ClassFun (k : Type u) (G : Type v) [Field k] [Group G] : Submodule k (G → k) where
  carrier := {f | ∀ g h : G, f (h * g * h⁻¹) = f g}
  add_mem' {f₁ f₂} h₁ h₂ g h := by simp [h₁ g h, h₂ g h]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf g h := by simp [hf g h]

noncomputable def classFunEquivConj (k : Type u) (G : Type v) [Field k] [Group G] :
    ClassFun k G ≃ₗ[k] (ConjClasses G → k) where
  toFun f := Quotient.lift (fun g => f.1 g) (by
    intro g₁ g₂ h
    rcases isConj_iff.mp h with ⟨x, rfl⟩
    exact (f.2 g₁ x).symm)
  map_add' f₁ f₂ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl
  map_smul' a f := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl
  invFun φ := ⟨fun g => φ (ConjClasses.mk g), fun g h =>
    congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm)⟩
  left_inv f := by
    apply Subtype.ext
    ext g
    rfl
  right_inv φ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl

noncomputable instance instFintypeConjClasses : Fintype (ConjClasses G) := by
  classical
  exact Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective

instance instFiniteDimensionalClassFun : FiniteDimensional k (ClassFun k G) :=
  (classFunEquivConj k G).symm.finiteDimensional

lemma finrank_classFun : Module.finrank k (ClassFun k G) = Nat.card (ConjClasses G) := by
  rw [(classFunEquivConj k G).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Maschke complement for any subrepresentation of a finite-dimensional representation. -/
lemma exists_subrep_compl {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) (U : Subrepresentation ρ) :
    ∃ U' : Subrepresentation ρ, U ⊓ U' = ⊥ ∧ U ⊔ U' = ⊤ := by
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl U.toSubmodule
  let π0 : W →ₗ[k] W := U.toSubmodule.subtype.comp (Submodule.linearProjOfIsCompl U.toSubmodule V hV)
  have hπ0_mem : ∀ w : W, π0 w ∈ U.toSubmodule := fun w =>
    (Submodule.linearProjOfIsCompl U.toSubmodule V hV w).2
  have hπ0_id : ∀ u ∈ U.toSubmodule, π0 u = u := fun u hu => by
    change ((Submodule.linearProjOfIsCompl U.toSubmodule V hV u) : W) = u
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hV ⟨u, hu⟩)
  let π : W →ₗ[k] W :=
    (Nat.card G : k)⁻¹ • ∑ g : G, (ρ g).comp (π0.comp (ρ g⁻¹))
  have hπ_mem : ∀ w : W, π w ∈ U.toSubmodule := fun w => by
    apply U.toSubmodule.smul_mem
    rw [LinearMap.sum_apply]
    apply U.toSubmodule.sum_mem
    intro g _
    exact U.apply_mem_toSubmodule g (hπ0_mem _)
  have hπ_id : ∀ u ∈ U.toSubmodule, π u = u := fun u hu => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ g (π0 (ρ g⁻¹ u)) = u := fun g => by
      rw [hπ0_id _ (U.apply_mem_toSubmodule g⁻¹ hu)]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (card_ne_zero (k := k) (G := G)), one_smul]
  have hπ_comm : ∀ h : G, ∀ w : W, π (ρ h w) = ρ h (π w) := fun h w => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      map_smul, map_sum]
    congr 1
    have hw : ρ h⁻¹ (ρ h w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)).symm
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply, hw]
  let U' : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker π
      apply_mem_toSubmodule := fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hπ_comm g w, hw, map_zero] }
  refine ⟨U', ?_, ?_⟩
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_inf]
    change _ = (⊥ : Submodule k W)
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxK⟩
    change π x = 0 at hxK
    rw [hπ_id x hxU] at hxK
    exact hxK
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_sup]
    change _ = (⊤ : Submodule k W)
    rw [eq_top_iff]
    intro w _
    rw [Submodule.mem_sup]
    refine ⟨π w, hπ_mem w, w - π w, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hπ_id (π w) (hπ_mem w), sub_self]

/-- Every nonzero finite-dimensional subrepresentation contains an irreducible one. -/
lemma exists_irred_le {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) :
    ∀ n : ℕ, ∀ U : Subrepresentation ρ, Module.finrank k U.toSubmodule = n → U ≠ ⊥ →
      ∃ M : Subrepresentation ρ, M ≤ U ∧ M.toRepresentation.IsIrreducible := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hUne
    by_cases hirr : ∀ N : Subrepresentation ρ, N ≤ U → N = ⊥ ∨ N = U
    · refine ⟨U, le_rfl, ?_⟩
      have hne : Nontrivial (Subrepresentation U.toRepresentation) := by
        refine ⟨⟨⊥, ⊤, ?_⟩⟩
        intro h
        apply hUne
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k W)
        rw [Submodule.eq_bot_iff]
        intro u hu
        have htop : (⊤ : Subrepresentation U.toRepresentation).toSubmodule =
            (⊥ : Subrepresentation U.toRepresentation).toSubmodule :=
          congr_arg Subrepresentation.toSubmodule h.symm
        have : (⟨u, hu⟩ : U.toSubmodule) ∈ (⊥ : Submodule k U.toSubmodule) := by
          have h2 : (⊤ : Submodule k U.toSubmodule) = ⊥ := htop
          rw [← h2]; exact Submodule.mem_top
        exact congr_arg Subtype.val ((Submodule.mem_bot k).mp this)
      refine ⟨fun N => ?_⟩
      let N' : Subrepresentation ρ :=
        { toSubmodule := N.toSubmodule.map U.toSubmodule.subtype
          apply_mem_toSubmodule := fun g w hw => by
            rcases Submodule.mem_map.mp hw with ⟨⟨u, hu⟩, huN, rfl⟩
            exact Submodule.mem_map.mpr ⟨⟨ρ g u, U.apply_mem_toSubmodule g hu⟩,
              N.apply_mem_toSubmodule g huN, rfl⟩ }
      have hN'le : N' ≤ U := fun w hw => by
        rcases Submodule.mem_map.mp hw with ⟨⟨u, hu⟩, _, rfl⟩
        exact hu
      rcases hirr N' hN'le with hbot | htop
      · left
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k U.toSubmodule)
        rw [Submodule.eq_bot_iff]
        intro ⟨u, hu⟩ huN
        have : u ∈ N'.toSubmodule := Submodule.mem_map.mpr ⟨⟨u, hu⟩, huN, rfl⟩
        have hb : N'.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hbot
        rw [hb] at this
        exact Subtype.ext ((Submodule.mem_bot k).mp this)
      · right
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊤ : Submodule k U.toSubmodule)
        rw [eq_top_iff]
        intro ⟨u, hu⟩ _
        have ht : N'.toSubmodule = U.toSubmodule := congr_arg Subrepresentation.toSubmodule htop
        have : u ∈ N'.toSubmodule := by rw [ht]; exact hu
        rcases Submodule.mem_map.mp this with ⟨⟨u', hu'⟩, hu'N, heq⟩
        have : (⟨u', hu'⟩ : U.toSubmodule) = ⟨u, hu⟩ := Subtype.ext heq
        rwa [← this]
    · push Not at hirr
      rcases hirr with ⟨N, hNle, hNbot, hNne⟩
      have hlt : Module.finrank k N.toSubmodule < n := by
        rw [← hn]
        apply Submodule.finrank_lt_finrank_of_lt
        exact lt_of_le_of_ne hNle (fun h => hNne (Subrepresentation.toSubmodule_injective h))
      obtain ⟨M, hMN, hMirr⟩ := ih _ hlt N rfl hNbot
      exact ⟨M, le_trans hMN hNle, hMirr⟩

/-- Transported regular representation of G on Fin (Fintype.card G) → k (in Type u). -/
noncomputable def regRep (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]
    (e : G ≃ Fin (Fintype.card G)) :
    Representation k G (Fin (Fintype.card G) → k) where
  toFun g :=
    { toFun := fun φ i => φ (e (g⁻¹ * e.symm i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ i; simp
  map_mul' g h := by
    refine LinearMap.ext fun φ => funext fun i => ?_
    change φ (e ((g * h)⁻¹ * e.symm i)) = φ (e (h⁻¹ * e.symm (e (g⁻¹ * e.symm i))))
    simp [mul_inv_rev, mul_assoc]

/-- Class function as element of ClassFun k G for the i-th irrep in S. -/
noncomputable def charClassFun (S : CompleteIrrepSystem k G) (i : S.ι) : ClassFun k G :=
  ⟨systemChar S i, fun g h => by
    letI := S.addCommGroup i
    letI := S.module i
    exact (S.rep i).char_conj g h⟩

lemma charClassFun_linearIndependent (S : CompleteIrrepSystem k G) :
    LinearIndependent k (charClassFun S) := by
  letI := S.fintypeι
  letI := S.decEqι
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  letI := S.addCommGroup j
  letI := S.module j
  letI := S.finDim j
  letI := S.irred j
  have h0 : (Nat.card G : k)⁻¹ * ∑ g : G,
      (∑ i : S.ι, c i * systemChar S i g) * systemChar S j g⁻¹ = 0 := by
    have hfun : ∀ g : G, ∑ i : S.ι, c i * systemChar S i g = 0 := fun g => by
      have h := congr_arg (fun f : ClassFun k G => f.1 g) hc
      simpa [charClassFun, smul_eq_mul] using h
    simp [hfun]
  have hsum : (Nat.card G : k)⁻¹ * ∑ g : G,
      (∑ i : S.ι, c i * systemChar S i g) * systemChar S j g⁻¹ = c j := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι, (Nat.card G : k)⁻¹ *
        ∑ g : G, c i * (systemChar S i g * systemChar S j g⁻¹) = if i = j then c j else 0 := by
      intro i
      letI := S.addCommGroup i
      letI := S.module i
      letI := S.finDim i
      letI := S.irred i
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
      change c i * ((Nat.card G : k)⁻¹ * ∑ g : G, (S.rep i).character g * (S.rep j).character g⁻¹) = _
      rw [horth]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (S.pairwise_noniso j i h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]
    simp
  rw [← hsum, h0]

lemma classFun_orth_eq_zero (S : CompleteIrrepSystem k G) (f : ClassFun k G)
    (horth : ∀ i : S.ι, ∑ g : G, f.1 g * systemChar S i g⁻¹ = 0) :
    f = 0 := by
  classical
  -- For any representation ρ, T_ρ = ∑ g, f g • ρ g⁻¹ is an intertwining map
  have hT_irred : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W) [σ.IsIrreducible],
      ∑ g : G, f.1 g • σ g⁻¹ = 0 := by
    intro W _ _ _ σ _
    obtain ⟨i, ⟨φ⟩⟩ := S.complete W σ
    letI := S.addCommGroup i
    letI := S.module i
    letI := S.finDim i
    letI := S.irred i
    let T : Representation.IntertwiningMap σ σ :=
      { toLinearMap := ∑ g : G, f.1 g • σ g⁻¹
        isIntertwining' := fun h => by
          ext w
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul]
          let e : G ≃ G :=
            { toFun := fun g => h * g * h⁻¹
              invFun := fun g => h⁻¹ * g * h
              left_inv := fun g => by group
              right_inv := fun g => by group }
          rw [← Fintype.sum_equiv e _ _ (fun g => by
            simp only [e, Equiv.coe_fn_mk, f.2 g h]
            have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])] }
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 T
    have hTeq : T.toLinearMap = c • LinearMap.id := by
      have h := congr_arg Representation.IntertwiningMap.toLinearMap hc
      ext w
      simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm w
    have htr : LinearMap.trace k W T.toLinearMap = 0 := by
      simp only [T, map_sum, map_smul, smul_eq_mul]
      have hch : ∀ g : G, LinearMap.trace k W (σ g⁻¹) = systemChar S i g⁻¹ := fun g => by
        change σ.character g⁻¹ = (S.rep i).character g⁻¹
        rw [Representation.char_iso φ]
      simp_rw [hch]
      exact horth i
    rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hdim0 : (Module.finrank k W : k) ≠ 0 := by
      have hneW : Nontrivial W := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have htop : (⊤ : Subrepresentation σ) = ⊥ := by
          apply Subrepresentation.toSubmodule_injective
          ext v; simp [Subsingleton.elim v 0]
        exact bot_ne_top htop.symm
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos)
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hdim0
    rw [hc0, zero_smul] at hTeq
    exact hTeq
  -- Apply to regular representation on Fin (Fintype.card G) → k
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let ρ := regRep k G e
  let Treg : (Fin (Fintype.card G) → k) →ₗ[k] (Fin (Fintype.card G) → k) :=
    ∑ g : G, f.1 g • ρ g⁻¹
  have hTreg_comm : ∀ h : G, ∀ w, Treg (ρ h w) = ρ h (Treg w) := fun h w => by
    simp only [Treg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    let econj : G ≃ G :=
      { toFun := fun g => h * g * h⁻¹
        invFun := fun g => h⁻¹ * g * h
        left_inv := fun g => by group
        right_inv := fun g => by group }
    rw [← Fintype.sum_equiv econj _ _ (fun g => by
      simp only [econj, Equiv.coe_fn_mk, f.2 g h]
      have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
      rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])]
  let U : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker Treg
      apply_mem_toSubmodule := fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hTreg_comm g w, hw, map_zero] }
  have hUtop : U = ⊤ := by
    by_contra hne
    obtain ⟨U', hinf, hsup⟩ := exists_subrep_compl ρ U
    have hU'ne : U' ≠ ⊥ := by
      intro hbot
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨M, hMU', hMirr⟩ := exists_irred_le ρ _ U' rfl hU'ne
    have hTM := hT_irred M.toSubmodule M.toRepresentation
    have hMU : M ≤ U := by
      intro w hwM
      change w ∈ LinearMap.ker Treg
      rw [LinearMap.mem_ker]
      have h0 := LinearMap.congr_fun hTM ⟨w, hwM⟩
      have hval := congr_arg Subtype.val h0
      simpa [Treg, Subrepresentation.toRepresentation] using hval
    have hMbot : M = ⊥ := by
      rw [← le_bot_iff, ← hinf]
      exact le_inf hMU hMU'
    have hneM : Nontrivial (Subrepresentation M.toRepresentation) := hMirr.toNontrivial
    obtain ⟨x, y, hxy⟩ := hneM
    apply hxy
    apply Subrepresentation.toSubmodule_injective
    ext ⟨v, hv⟩
    have hv0 : v = 0 := by
      have : M.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hMbot
      rw [this] at hv
      exact (Submodule.mem_bot k).mp hv
    have : (⟨v, hv⟩ : M.toSubmodule) = 0 := Subtype.ext hv0
    simp [this]
  have hTreg0 : Treg = 0 := by
    rw [← LinearMap.ker_eq_top]
    exact congr_arg Subrepresentation.toSubmodule hUtop
  apply Subtype.ext
  funext x
  have h0 : Treg (Pi.single (e 1) 1) (e x⁻¹) = 0 := by rw [hTreg0]; rfl
  have hcalc : Treg (Pi.single (e 1) 1) (e x⁻¹) = f.1 x := by
    simp only [Treg, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single x]
    · show f.1 x * (Pi.single (e 1) (1 : k) : Fin (Fintype.card G) → k)
        (e (x⁻¹⁻¹ * e.symm (e x⁻¹))) = f.1 x
      simp
    · intro g hgx
      show f.1 g * (Pi.single (e 1) (1 : k) : Fin (Fintype.card G) → k)
        (e (g⁻¹⁻¹ * e.symm (e x⁻¹))) = 0
      have hne : e (g * x⁻¹) ≠ e 1 := by
        intro heq
        apply hgx
        exact mul_inv_eq_one.mp (e.injective heq)
      simp [Pi.single_eq_of_ne hne]
  simpa using hcalc.symm.trans h0

lemma card_irrep_eq_card_conjClasses (S : CompleteIrrepSystem k G) :
    letI := S.fintypeι
    Fintype.card S.ι = Nat.card (ConjClasses G) := by
  letI := S.fintypeι
  letI := S.decEqι
  have hle2 : Fintype.card S.ι ≤ Module.finrank k (ClassFun k G) :=
    (charClassFun_linearIndependent S).fintype_card_le_finrank
  let ev : ClassFun k G →ₗ[k] (S.ι → k) :=
    { toFun := fun f i => ∑ g : G, f.1 g * systemChar S i g⁻¹
      map_add' := fun f₁ f₂ => by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext i
        simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    exact classFun_orth_eq_zero S f (fun i => congr_fun (LinearMap.mem_ker.mp hf) i)
  have hle1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hle1
  rw [finrank_classFun] at hle1 hle2
  omega

/-- Basis of ClassFun k G formed by the irreducible characters of S. -/
noncomputable def charBasis (S : CompleteIrrepSystem k G) :
    Module.Basis S.ι k (ClassFun k G) := by
  letI := S.fintypeι
  letI := S.decEqι
  refine basisOfLinearIndependentOfCardEqFinrank' (charClassFun S)
    (charClassFun_linearIndependent S) ?_
  rw [finrank_classFun, card_irrep_eq_card_conjClasses S]

lemma charBasis_apply (S : CompleteIrrepSystem k G) (i : S.ι) :
    charBasis S i = charClassFun S i := by
  simp [charBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

lemma classFun_expand (S : CompleteIrrepSystem k G) (f : ClassFun k G) :
    letI := S.fintypeι
    f = ∑ i : S.ι,
      ((Nat.card G : k)⁻¹ * ∑ g : G, f.1 g * systemChar S i g⁻¹) • charClassFun S i := by
  letI := S.fintypeι
  letI := S.decEqι
  have hsum := (charBasis S).sum_repr f
  have hcoeff : ∀ j : S.ι, (charBasis S).repr f j =
      (Nat.card G : k)⁻¹ * ∑ g : G, f.1 g * systemChar S j g⁻¹ := by
    intro j
    letI := S.addCommGroup j
    letI := S.module j
    letI := S.finDim j
    letI := S.irred j
    have hfg : ∀ g : G, f.1 g = ∑ i : S.ι, (charBasis S).repr f i * systemChar S i g := fun g => by
      have h := congr_arg (fun φ : ClassFun k G => φ.1 g) hsum.symm
      simpa [charBasis_apply, charClassFun, smul_eq_mul] using h
    simp_rw [hfg, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι, (Nat.card G : k)⁻¹ *
        ∑ g : G, (charBasis S).repr f i * (systemChar S i g * systemChar S j g⁻¹) =
          if i = j then (charBasis S).repr f j else 0 := by
      intro i
      letI := S.addCommGroup i
      letI := S.module i
      letI := S.finDim i
      letI := S.irred i
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
      change (charBasis S).repr f i *
        ((Nat.card G : k)⁻¹ * ∑ g : G, (S.rep i).character g * (S.rep j).character g⁻¹) = _
      rw [horth]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (S.pairwise_noniso j i h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]
    simp
  conv_lhs => rw [← hsum]
  congr 1
  ext i
  rw [hcoeff i, charBasis_apply]


end Part2

lemma isIrreducible_of_finrank_eq_one {k : Type u} [Field k] {G : Type v} [Group G]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (h1 : Module.finrank k V = 1) :
    ρ.IsIrreducible := by
  have hne : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h0 : Module.finrank k V = 0 := by
      have htop : (⊤ : Submodule k V) = ⊥ := congr_arg Subrepresentation.toSubmodule h.symm
      rw [← finrank_top k V, htop, finrank_bot]
    omega
  refine ⟨fun W => ?_⟩
  have hle : Module.finrank k W.toSubmodule ≤ 1 := by
    rw [← h1]; exact Submodule.finrank_le W.toSubmodule
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · left
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.finrank_eq_zero.mp h0
  · right
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.eq_top_of_finrank_eq (h1'.trans h1.symm)


/-- Irreducibility is transported along an equivalence. -/
theorem irreducible_of_equiv {k : Type u} [Field k] {G : Type v} [Group G] {V W : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (φ : ρ.Equiv σ) [hρ : ρ.IsIrreducible] : σ.IsIrreducible := by
  have hφ : ∀ g v, φ (ρ g v) = σ g (φ v) := fun g v =>
    LinearMap.congr_fun (φ.isIntertwining' g) v
  let back : Subrepresentation σ → Subrepresentation ρ := fun N =>
    { toSubmodule := N.toSubmodule.comap φ.toLinearMap
      apply_mem_toSubmodule := fun g v hv => by
        change φ (ρ g v) ∈ N.toSubmodule
        rw [hφ]
        exact N.apply_mem_toSubmodule g hv }
  have hback : Function.Injective back := by
    intro N N' h
    apply Subrepresentation.toSubmodule_injective
    ext w
    obtain ⟨v, rfl⟩ := φ.toLinearEquiv.surjective w
    have h1 : v ∈ (back N).toSubmodule ↔ v ∈ (back N').toSubmodule := by rw [h]
    exact h1
  have hbot : back ⊥ = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    change φ v = 0 ↔ v = 0
    exact φ.toLinearEquiv.map_eq_zero_iff
  have htop : back ⊤ = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  have hne : Nontrivial (Subrepresentation σ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have := hρ.toNontrivial
    exact bot_ne_top (hbot.symm.trans ((congrArg back h).trans htop))
  refine ⟨fun N => ?_⟩
  rcases hρ.eq_bot_or_eq_top (back N) with h | h
  · exact Or.inl (hback (h.trans hbot.symm))
  · exact Or.inr (hback (h.trans htop.symm))

/-- A complete system of irreducible representations exists. -/
theorem system_exists (G : Type) [Group G] [Fintype G] :
    ∃ S : CompleteIrrepSystem ℂ G, ∃ i, ∀ g, systemChar S i g = 1 := by
  classical
  let R := Σ n : ℕ, {ρ : Representation ℂ G (Fin n → ℂ) // ρ.IsIrreducible}
  let ch : R → ClassFun ℂ G := fun r => ⟨r.2.1.character, fun g h => r.2.1.char_conj g h⟩
  have hiso : ∀ r s : R, ch r = ch s → Nonempty (r.2.1.Equiv s.2.1) := by
    intro r s h
    have := r.2.2
    have := s.2.2
    have h1 := Representation.char_orthonormal s.2.1 r.2.1
    have h2 := Representation.char_orthonormal s.2.1 s.2.1
    rw [if_pos ⟨Representation.Equiv.refl _⟩] at h2
    have h3 : r.2.1.character = s.2.1.character := congrArg Subtype.val h
    rw [h3, h2] at h1
    by_contra hn
    rw [if_neg hn] at h1
    exact one_ne_zero h1
  have hli : LinearIndependent ℂ (fun c : Set.range ch => (c : ClassFun ℂ G)) := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    obtain ⟨r, hr⟩ := j.2
    have := r.2.2
    have h0 : (Nat.card G : ℂ)⁻¹ * ∑ g : G,
        (∑ i ∈ s, c i * i.1.1 g) * r.2.1.character g⁻¹ = 0 := by
      have hfun : ∀ g : G, ∑ i ∈ s, c i * i.1.1 g = 0 := fun g => by
        have h := congr_arg (fun f : ClassFun ℂ G => f.1 g) hc
        simpa [smul_eq_mul] using h
      simp [hfun]
    simp_rw [Finset.sum_mul, mul_assoc] at h0
    rw [Finset.sum_comm, Finset.mul_sum] at h0
    have hterm : ∀ i ∈ s, (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, c i * (i.1.1 g * r.2.1.character g⁻¹) = if i = j then c j else 0 := by
      intro i _
      obtain ⟨q, hq⟩ := i.2
      have := q.2.2
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal q.2.1 r.2.1
      have e : ∀ g, i.1.1 g = q.2.1.character g := fun g => by rw [← hq]
      simp_rw [e]
      rw [horth]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos (hiso r q (hr.trans hq.symm)), mul_one]
      · rw [if_neg hij, if_neg, mul_zero]
        rintro ⟨φ⟩
        apply hij
        apply Subtype.ext
        rw [← hq, ← hr]
        exact Subtype.ext (Representation.char_iso φ).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j, if_pos hj] at h0
    exact h0
  have hfin : Finite (Set.range ch) := hli.finite
  let _ : Fintype (Set.range ch) := Fintype.ofFinite _
  let e := Fintype.equivFin (Set.range ch)
  choose pick hpick using fun c : Set.range ch => c.2
  have hcomplete : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [σ.IsIrreducible],
      ∃ i : Set.range ch, Nonempty ((pick i).2.1.Equiv σ) := by
    intro W _ _ _ σ _
    let b := (Module.finBasis ℂ W).equivFun
    let σ' : Representation ℂ G (Fin (Module.finrank ℂ W) → ℂ) :=
      { toFun := fun g => b.toLinearMap ∘ₗ σ g ∘ₗ b.symm.toLinearMap
        map_one' := by ext; simp
        map_mul' := fun g h => by
          refine LinearMap.ext fun x => ?_
          simp }
    let φ : σ.Equiv σ' := Representation.Equiv.mk b (fun g => by
      refine LinearMap.ext fun x => ?_
      simp [σ'])
    have hσ' : σ'.IsIrreducible := irreducible_of_equiv φ
    let r : R := ⟨_, σ', hσ'⟩
    obtain ⟨ψ⟩ := hiso (pick ⟨ch r, r, rfl⟩) r (hpick ⟨ch r, r, rfl⟩)
    exact ⟨_, ⟨ψ.trans φ.symm⟩⟩
  let S : CompleteIrrepSystem ℂ G :=
    { ι := Set.range ch
      fintypeι := inferInstance
      decEqι := inferInstance
      V := fun i => Fin (pick i).1 → ℂ
      addCommGroup := fun i => inferInstance
      module := fun i => inferInstance
      finDim := fun i => inferInstance
      rep := fun i => (pick i).2.1
      irred := fun i => (pick i).2.2
      pairwise_noniso := fun i j ⟨φ⟩ => by
        apply Subtype.ext
        rw [← hpick i, ← hpick j]
        exact Subtype.ext (Representation.char_iso φ)
      complete := fun W _ _ _ σ _ => hcomplete W σ }
  let τ : Representation ℂ G ℂ := Representation.trivial ℂ G ℂ
  have hτ : τ.IsIrreducible := isIrreducible_of_finrank_eq_one τ (Module.finrank_self ℂ)
  obtain ⟨i, ⟨φ⟩⟩ := hcomplete ℂ τ
  refine ⟨S, i, fun g => ?_⟩
  change (pick i).2.1.character g = 1
  rw [Representation.char_iso φ]
  simp [Representation.character, τ]

/-- The facts on irreducible characters that are used below. -/
theorem irr_exists (G : Type) [Group G] [Fintype G] :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (χ : I → G → ℂ) (d : I → ℕ) (i0 : I),
      (∀ i g h, χ i (h * g * h⁻¹) = χ i g) ∧ (∀ i, χ i 1 = d i) ∧ (∀ i, 0 < d i) ∧
      (∀ g, χ i0 g = 1) ∧
      (∀ i, ∑ g, χ i g * χ i g⁻¹ = (Nat.card G : ℂ)) ∧
      (∀ f : G → ℂ, (∀ g h, f (h * g * h⁻¹) = f g) → ∀ g, f g =
        ∑ i, ((Nat.card G : ℂ)⁻¹ * ∑ x, f x * χ i x⁻¹) * χ i g) ∧
      (∀ (A : Subgroup G) [Fintype A] (l : A →* ℂˣ) i, ∃ m : ℕ,
        ∑ x : A, χ i x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card A * m) ∧
      Fintype.card I = Nat.card (ConjClasses G) := by
  obtain ⟨S, i0, hi0⟩ := system_exists G
  let _ := S.fintypeι
  let _ := S.decEqι
  have hG : (Nat.card G : ℂ) ≠ 0 := card_ne_zero (k := ℂ) (G := G)
  refine ⟨S.ι, inferInstance, inferInstance, systemChar S, systemDim S, i0, ?_, ?_, ?_, hi0,
    ?_, ?_, ?_, card_irrep_eq_card_conjClasses S⟩
  · intro i g h
    exact (charClassFun S i).2 g h
  · intro i
    let _ := S.addCommGroup i
    let _ := S.module i
    let _ := S.finDim i
    exact (S.rep i).char_one
  · intro i
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    have := S.irred i
    have hne : Nontrivial (S.V i) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have htop : (⊤ : Subrepresentation (S.rep i)) = ⊥ := by
        apply Subrepresentation.toSubmodule_injective
        ext v; simp [Subsingleton.elim v 0]
      have := (S.irred i).toNontrivial
      exact bot_ne_top htop.symm
    exact Module.finrank_pos (R := ℂ) (M := S.V i)
  · intro i
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    have := S.irred i
    have h := Representation.char_orthonormal (S.rep i) (S.rep i)
    rw [if_pos ⟨Representation.Equiv.refl _⟩] at h
    change ∑ g, (S.rep i).character g * (S.rep i).character g⁻¹ = _
    field_simp at h
    exact h
  · intro f hf g
    have h := congrArg (fun φ : ClassFun ℂ G => φ.1 g) (classFun_expand S ⟨f, hf⟩)
    simpa [charClassFun, smul_eq_mul] using h
  · intro A _ l i
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    let σ : Representation ℂ A (S.V i) := (S.rep i).comp A.subtype
    let ρ : Representation ℂ A ℂ :=
      { toFun := fun x => ((l x : ℂˣ) : ℂ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp [mul_comm] }
    have hA : (Nat.card A : ℂ) ≠ 0 := card_ne_zero (k := ℂ) (G := A)
    refine ⟨Module.finrank ℂ (Representation.IntertwiningMap ρ σ), ?_⟩
    have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
    rw [← h, mul_inv_cancel_left₀ hA]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ρ.character x⁻¹ = ((l x⁻¹ : ℂˣ) : ℂ) := by
      change LinearMap.trace ℂ ℂ (((l x⁻¹ : ℂˣ) : ℂ) • LinearMap.id) = _
      rw [map_smul, LinearMap.trace_id]; simp
    rw [h1]
    rfl

/-! ### Linear characters of a finite commutative group -/

theorem dual_finite {B : Type*} [Group B] [Finite B] (hc : ∀ x y : B, x * y = y * x) :
    Finite (B →* ℂˣ) := by
  let _ : CommGroup B := { mul_comm := hc }
  have h := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B ℂ
  exact Nat.finite_of_card_ne_zero (h ▸ Nat.card_pos.ne')

theorem dual_card {B : Type*} [Group B] [Finite B] (hc : ∀ x y : B, x * y = y * x) :
    Nat.card (B →* ℂˣ) = Nat.card B := by
  let _ : CommGroup B := { mul_comm := hc }
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B ℂ

theorem dual_sep {B : Type*} [Group B] [Finite B] (hc : ∀ x y : B, x * y = y * x) {x : B}
    (hx : x ≠ 1) : ∃ l : B →* ℂˣ, l x ≠ 1 := by
  let _ : CommGroup B := { mul_comm := hc }
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity B ℂ hx

theorem orth1 {B : Type*} [Group B] [Fintype B] [DecidableEq (B →* ℂˣ)] (l l' : B →* ℂˣ) :
    ∑ x, ((l x : ℂˣ) : ℂ) * ((l' x⁻¹ : ℂˣ) : ℂ) = if l = l' then (Nat.card B : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp_rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨y, hy⟩ : ∃ y, l y ≠ l' y := by
      by_contra hcon
      push Not at hcon
      exact h (MonoidHom.ext hcon)
    have h1 : ((l y : ℂˣ) : ℂ) * ((l' y⁻¹ : ℂˣ) : ℂ) ≠ 1 := by
      rw [← Units.val_mul, Ne, Units.val_eq_one, map_inv, mul_inv_eq_one]
      exact hy
    have h2 : (((l y : ℂˣ) : ℂ) * ((l' y⁻¹ : ℂˣ) : ℂ)) *
        ∑ x, ((l x : ℂˣ) : ℂ) * ((l' x⁻¹ : ℂˣ) : ℂ) =
        ∑ x, ((l x : ℂˣ) : ℂ) * ((l' x⁻¹ : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_
      simp only [Equiv.coe_mulLeft, map_mul, map_inv, mul_inv_rev, Units.val_mul]
      ring
    have h3 := sub_eq_zero.mpr h2
    rw [← sub_one_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

theorem orth2 {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)] [DecidableEq B]
    (hc : ∀ x y : B, x * y = y * x) (x : B) :
    ∑ l : B →* ℂˣ, ((l x : ℂˣ) : ℂ) = if x = 1 then (Nat.card B : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← dual_card hc, Nat.card_eq_fintype_card]
  · obtain ⟨k, hk⟩ := dual_sep hc h
    have h1 : ((k x : ℂˣ) : ℂ) ≠ 1 := by rwa [Ne, Units.val_eq_one]
    have h2 : ((k x : ℂˣ) : ℂ) * ∑ l : B →* ℂˣ, ((l x : ℂˣ) : ℂ) =
        ∑ l : B →* ℂˣ, ((l x : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun l => ?_
      simp
    have h3 := sub_eq_zero.mpr h2
    rw [← sub_one_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

theorem four1 {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)]
    (hc : ∀ x y : B, x * y = y * x) (f : B → ℂ) (m : (B →* ℂˣ) → ℕ)
    (hm : ∀ l, ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * m l) : f 1 = ∑ l, (m l : ℂ) := by
  classical
  have h0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ h0
  rw [Finset.mul_sum]
  simp_rw [← hm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth2 hc, inv_eq_one]
  simp [mul_comm]

theorem four2 {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)]
    (hc : ∀ x y : B, x * y = y * x) (f : B → ℂ) (m : (B →* ℂˣ) → ℕ)
    (hm : ∀ l, ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * m l) :
    ∑ x, f x * f x⁻¹ = Nat.card B * ∑ l, (m l : ℂ) ^ 2 := by
  classical
  have h0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ h0
  have e1 : (Nat.card B : ℂ) * (Nat.card B * ∑ l, (m l : ℂ) ^ 2) =
      ∑ l : B →* ℂˣ, (∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ)) * (∑ y, f y * ((l y⁻¹ : ℂˣ) : ℂ)) := by
    simp_rw [hm]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (B →* ℂˣ)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e2 : ∀ y, ∑ l : B →* ℂˣ, f x * ((l x⁻¹ : ℂˣ) : ℂ) * (f y * ((l y⁻¹ : ℂˣ) : ℂ)) =
      if y = x⁻¹ then Nat.card B * (f x * f y) else 0 := by
    intro y
    have e3 : ∀ l : B →* ℂˣ, f x * ((l x⁻¹ : ℂˣ) : ℂ) * (f y * ((l y⁻¹ : ℂˣ) : ℂ)) =
        f x * f y * ((l (x⁻¹ * y⁻¹) : ℂˣ) : ℂ) := by
      intro l; rw [map_mul, Units.val_mul]; ring
    simp_rw [e3]
    rw [← Finset.mul_sum, orth2 hc]
    have : x⁻¹ * y⁻¹ = 1 ↔ y = x⁻¹ := by
      rw [mul_inv_eq_one, eq_comm]
    simp only [this]
    split_ifs <;> ring
  simp_rw [e2]
  simp

/-! ### The maximal commutative subgroups -/

/-- The properties of the centralizers that are used: `A` is commutative, it is the centralizer
of each of its nontrivial elements, and distinct conjugates of `A` intersect trivially. -/
structure Good {G : Type} [Group G] (A : Subgroup G) : Prop where
  comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x
  cent : ∀ x ∈ A, x ≠ 1 → ∀ y, y * x = x * y → y ∈ A
  ti : ∀ x ∈ A, x ≠ 1 → ∀ t : G, t * x * t⁻¹ ∈ A → t ∈ Subgroup.normalizer (A : Set G)
  nt : ∃ x ∈ A, x ≠ 1
  out : ∃ t ∈ Subgroup.normalizer (A : Set G), t ∉ A

theorem cent_eq {G : Type} [Group G]
    (hCA : ∀ x : G, x ≠ 1 → IsMulCommutative (Subgroup.centralizer {x})) {x y : G}
    (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x * y = y * x) :
    Subgroup.centralizer {x} = Subgroup.centralizer {y} := by
  have key : ∀ {x y : G}, x ≠ 1 → x * y = y * x →
      Subgroup.centralizer {x} ≤ Subgroup.centralizer {y} := by
    intro x y hx hxy z hz
    have h1 : y ∈ Subgroup.centralizer {x} :=
      Subgroup.mem_centralizer_singleton_iff.mpr hxy.symm
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val ((hCA x hx).is_comm.comm ⟨z, hz⟩ ⟨y, h1⟩))
  exact le_antisymm (key hx hxy) (key hy hxy.symm)

theorem local_data {G : Type} [Group G] [Finite G] [Nontrivial G]
    (hCA : ∀ x : G, x ≠ 1 → IsMulCommutative (Subgroup.centralizer {x}))
    (hS : ∀ p, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G,
      ¬ Subgroup.normalizer P ≤ Subgroup.centralizer (P : Set G)) :
    ∃ (K : Type) (_ : Finite K) (_ : Nonempty K) (A : K → Subgroup G),
      (∀ k, Good (A k)) ∧
      (∀ j k x t, x ∈ A j → x ≠ 1 → t * x * t⁻¹ ∈ A k → j = k) ∧
      (∀ x, x ≠ 1 → ∃ k t, t * x * t⁻¹ ∈ A k) ∧
      (∀ j k, j ≠ k → Nat.card (A j) ≠ Nat.card (A k)) := by
  let M := {B : Subgroup G // ∃ x, x ≠ 1 ∧ B = Subgroup.centralizer {x}}
  let r : Setoid M :=
    { r := fun B B' => ∃ t : G, ∀ x, x ∈ B.1 ↔ t * x * t⁻¹ ∈ B'.1
      iseqv := by
        refine ⟨fun B => ⟨1, fun x => by simp⟩, ?_, ?_⟩
        · rintro B B' ⟨t, ht⟩
          refine ⟨t⁻¹, fun x => ?_⟩
          rw [ht]
          have : t * (t⁻¹ * x * t⁻¹⁻¹) * t⁻¹ = x := by group
          rw [this]
        · rintro B B' B'' ⟨t, ht⟩ ⟨s, hs⟩
          refine ⟨s * t, fun x => ?_⟩
          rw [ht, hs]
          have : s * (t * x * t⁻¹) * s⁻¹ = s * t * x * (s * t)⁻¹ := by group
          rw [this] }
  let A : Quotient r → Subgroup G := fun q => q.out.1
  -- each subgroup is the centralizer of its nontrivial elements
  have hM : ∀ (B : M) x, x ∈ B.1 → x ≠ 1 → B.1 = Subgroup.centralizer {x} := by
    rintro ⟨B, y, hy, rfl⟩ x hx hx1
    exact cent_eq hCA hy hx1 (Subgroup.mem_centralizer_singleton_iff.mp hx).symm
  have hconj : ∀ (x t z : G), z ∈ Subgroup.centralizer {x} ↔
      t * z * t⁻¹ ∈ Subgroup.centralizer {t * x * t⁻¹} := by
    intro x t z
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      calc t * z * t⁻¹ * (t * x * t⁻¹) = t * (z * x) * t⁻¹ := by group
        _ = t * (x * z) * t⁻¹ := by rw [h]
        _ = _ := by group
    · intro h
      calc z * x = t⁻¹ * (t * z * t⁻¹ * (t * x * t⁻¹)) * t := by group
        _ = t⁻¹ * (t * x * t⁻¹ * (t * z * t⁻¹)) * t := by rw [h]
        _ = _ := by group
  have hne1 : ∀ x t : G, x ≠ 1 → t * x * t⁻¹ ≠ 1 := fun x t hx h => hx (by
    rwa [mul_inv_eq_one, mul_eq_left] at h)
  have hrel : ∀ (B B' : M) x t, x ∈ B.1 → x ≠ 1 → t * x * t⁻¹ ∈ B'.1 →
      ∀ z, z ∈ B.1 ↔ t * z * t⁻¹ ∈ B'.1 := by
    intro B B' x t hx hx1 hxt z
    rw [hM B x hx hx1, hM B' _ hxt (hne1 x t hx1)]
    exact hconj x t z
  have hjk : ∀ j k x t, x ∈ A j → x ≠ 1 → t * x * t⁻¹ ∈ A k → j = k := by
    intro j k x t hx hx1 hxt
    rw [← Quotient.out_eq j, ← Quotient.out_eq k]
    exact Quotient.sound ⟨t, hrel _ _ x t hx hx1 hxt⟩
  have hnt : ∀ k, ∃ x ∈ A k, x ≠ 1 := by
    intro k
    obtain ⟨x, hx, h⟩ := (Quotient.out k).2
    exact ⟨x, by change x ∈ (Quotient.out k).1; rw [h]; exact
      Subgroup.mem_centralizer_singleton_iff.mpr rfl, hx⟩
  have hti : ∀ k, ∀ x ∈ A k, x ≠ 1 → ∀ t : G, t * x * t⁻¹ ∈ A k →
      t ∈ Subgroup.normalizer (A k : Set G) := by
    intro k x hx hx1 t ht
    rw [Subgroup.mem_normalizer_iff]
    exact hrel _ _ x t hx hx1 ht
  have hcent : ∀ k, ∀ x ∈ A k, x ≠ 1 → ∀ y, y * x = x * y → y ∈ A k := by
    intro k x hx hx1 y hy
    change y ∈ (Quotient.out k).1
    rw [hM _ x hx hx1]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hy
  have hcomm : ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, x * y = y * x := by
    intro k x hx y hy
    by_cases hx1 : x = 1
    · simp [hx1]
    · have hy' : y ∈ (Quotient.out k).1 := hy
      rw [hM _ x hx hx1] at hy'
      exact (Subgroup.mem_centralizer_singleton_iff.mp hy').symm
  -- Sylow subgroups
  have hsyl : ∀ k p, p.Prime → p ∣ Nat.card (A k) →
      ∃ P : Sylow p G, (P : Subgroup G) ≤ A k ∧ ∃ z ∈ P, z ≠ 1 := by
    intro k p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := A k) p hpd
    have hyo : orderOf (y : G) = p := by rw [Subgroup.orderOf_coe, hy]
    have hy1 : (y : G) ≠ 1 := by
      intro h; rw [h, orderOf_one] at hyo; exact hp.one_lt.ne hyo
    have hz : IsPGroup p (Subgroup.zpowers (y : G)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hyo, pow_one])
    obtain ⟨P, hP⟩ := hz.exists_le_sylow
    have hyP : (y : G) ∈ P := hP (Subgroup.mem_zpowers _)
    have hPn : Nontrivial P := ⟨⟨⟨y, hyP⟩, 1, fun h => hy1 (congrArg Subtype.val h)⟩⟩
    have := P.isPGroup'.center_nontrivial
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center P)
    have hzc : ∀ u ∈ P, u * (z : P) = (z : P) * u := fun u hu =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨u, hu⟩)
    have hz1' : ((z : P) : G) ≠ 1 := fun h => hz1 (Subtype.ext (Subtype.ext h))
    have hzA : ((z : P) : G) ∈ A k := hcent k y y.2 hy1 _ (hzc y hyP).symm
    exact ⟨P, fun u hu => hcent k _ hzA hz1' u (hzc u hu), _, (z : P).2, hz1'⟩
  have hprime : ∀ k, ∃ p, p.Prime ∧ p ∣ Nat.card (A k) := by
    intro k
    apply Nat.exists_prime_and_dvd
    obtain ⟨x, hx, hx1⟩ := hnt k
    intro h
    have := (Nat.card_eq_one_iff_unique.mp h).1
    exact hx1 (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A k) 1))
  have hout : ∀ k, ∃ t ∈ Subgroup.normalizer (A k : Set G), t ∉ A k := by
    intro k
    obtain ⟨p, hp, hpd⟩ := hprime k
    obtain ⟨P, hPA, z, hzP, hz1⟩ := hsyl k p hp hpd
    have h := hS p hp (hpd.trans (Subgroup.card_subgroup_dvd_card _)) P
    obtain ⟨t, ht, htc⟩ := SetLike.not_le_iff_exists.mp h
    refine ⟨t, hti k z (hPA hzP) hz1 t (hPA ((Subgroup.mem_normalizer_iff.mp ht z).mp hzP)), ?_⟩
    intro htA
    exact htc (Subgroup.mem_centralizer_iff.mpr fun u hu => hcomm k u (hPA hu) t htA)
  refine ⟨Quotient r, inferInstance, ?_, A, fun k => ⟨hcomm k, hcent k, hti k, hnt k, hout k⟩,
    hjk, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact ⟨⟦⟨_, x, hx, rfl⟩⟧⟩
  · intro x hx
    let B : M := ⟨_, x, hx, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : G, ∀ z, z ∈ B.1 ↔ t * z * t⁻¹ ∈ (Quotient.out ⟦B⟧).1 :=
      Setoid.symm (Quotient.mk_out B)
    exact ⟨⟦B⟧, t, (ht x).mp (Subgroup.mem_centralizer_singleton_iff.mpr rfl)⟩
  · intro j k hne hcard
    obtain ⟨p, hp, hpd⟩ := hprime j
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hPA, z, hzP, hz1⟩ := hsyl j p hp hpd
    obtain ⟨Q, hQA, -⟩ := hsyl k p hp (hcard ▸ hpd)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    apply hne
    apply hjk j k z g (hPA hzP) hz1
    apply hQA
    change g * z * g⁻¹ ∈ Q
    rw [← hg]
    exact Subgroup.smul_mem_pointwise_smul z (MulAut.conj g) (P : Subgroup G) hzP

/-! ### Induction from a maximal commutative subgroup -/

section Ind

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- Conjugation by an element of the normalizer. -/
def cj (A : Subgroup G) (t : Subgroup.normalizer (A : Set G)) : A →* A where
  toFun x := ⟨t * x * (t : G)⁻¹, (Subgroup.mem_normalizer_iff.mp t.2 x).mp x.2⟩
  map_one' := by simp
  map_mul' x y := Subtype.ext (by simp)

theorem cj_mul (A : Subgroup G) (s t : Subgroup.normalizer (A : Set G)) :
    cj A (s * t) = (cj A s).comp (cj A t) := by
  ext x; simp [cj, mul_assoc]

theorem cj_one (A : Subgroup G) : cj A 1 = MonoidHom.id A := by
  ext x; simp [cj]

/-- Extension by zero. -/
noncomputable def ex (A : Subgroup G) (l : A →* ℂˣ) (g : G) : ℂ :=
  if h : g ∈ A then ((l ⟨g, h⟩ : ℂˣ) : ℂ) else 0

theorem ex_coe (A : Subgroup G) (l : A →* ℂˣ) (x : A) : ex A l x = ((l x : ℂˣ) : ℂ) := by
  simp [ex]

/-- The induced class function, times the order of `A`. -/
noncomputable def Phi (A : Subgroup G) (l : A →* ℂˣ) (g : G) : ℂ := ∑ t : G, ex A l (t * g * t⁻¹)

theorem Phi_conj (A : Subgroup G) (l : A →* ℂˣ) (g h : G) :
    Phi A l (h * g * h⁻¹) = Phi A l g := by
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun t => congrArg _ ?_
  simp only [Equiv.coe_mulRight]; group

theorem Phi_one (A : Subgroup G) (l : A →* ℂˣ) : Phi A l 1 = Nat.card G := by
  have : ∀ t : G, ex A l (t * 1 * t⁻¹) = 1 := fun t => by
    have h : t * 1 * t⁻¹ = ((1 : A) : G) := by simp
    rw [h, ex_coe]; simp
  simp only [Phi, this]
  simp [Nat.card_eq_fintype_card]

theorem sum_sub (A : Subgroup G) (f : G → ℂ) (h : ∀ x, x ∉ A → f x = 0) :
    ∑ x, f x = ∑ x : A, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (¬ · ∈ A))
    (fun x hx => h x (Finset.mem_filter.mp hx).2), add_zero]
  exact Finset.sum_subtype _ (by simp) f

theorem Phi_sum (A : Subgroup G) (l : A →* ℂˣ) (F : G → ℂ) (hF : ∀ g h, F (h * g * h⁻¹) = F g) :
    ∑ g, Phi A l g * F g⁻¹ = Nat.card G * ∑ x : A, ((l x : ℂˣ) : ℂ) * F (x : G)⁻¹ := by
  simp_rw [Phi, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ t : G, ∑ g, ex A l (t * g * t⁻¹) * F g⁻¹ =
      ∑ x : A, ((l x : ℂˣ) : ℂ) * F (x : G)⁻¹ := by
    intro t
    have h2 : ∑ g, ex A l (t * g * t⁻¹) * F g⁻¹ = ∑ g, ex A l g * F g⁻¹ := by
      refine Fintype.sum_equiv (MulAut.conj t).toEquiv _ _ fun g => ?_
      change _ = ex A l (t * g * t⁻¹) * F (t * g * t⁻¹)⁻¹
      rw [← hF g⁻¹ t]
      congr 2; group
    rw [h2, sum_sub A]
    · simp_rw [ex_coe]
    · intro x hx; simp [ex, hx]
  simp_rw [h1]
  simp [Nat.card_eq_fintype_card]

theorem sum_inv {B : Type*} [Group B] [Fintype B] (f g : B → ℂ) :
    ∑ x, f x * g x⁻¹ = ∑ x, g x * f x⁻¹ := by
  refine Fintype.sum_equiv (Equiv.inv B) _ _ fun x => ?_
  simp [mul_comm]

/-- Expansion of the inner product of two differences of induced characters. -/
theorem parseval {I : Type} [Fintype I] (χ : I → G → ℂ)
    (hcl : ∀ i g h, χ i (h * g * h⁻¹) = χ i g)
    (hexp : ∀ f : G → ℂ, (∀ g h, f (h * g * h⁻¹) = f g) → ∀ g, f g =
        ∑ i, ((Nat.card G : ℂ)⁻¹ * ∑ x, f x * χ i x⁻¹) * χ i g)
    (A B : Subgroup G) (l1 l2 : A →* ℂˣ) (l3 l4 : B →* ℂˣ) (u1 u2 v1 v2 : I → ℂ)
    (h1 : ∀ i, ∑ x : A, χ i x * ((l1 x⁻¹ : ℂˣ) : ℂ) = Nat.card A * u1 i)
    (h2 : ∀ i, ∑ x : A, χ i x * ((l2 x⁻¹ : ℂˣ) : ℂ) = Nat.card A * u2 i)
    (h3 : ∀ i, ∑ x : B, χ i x * ((l3 x⁻¹ : ℂˣ) : ℂ) = Nat.card B * v1 i)
    (h4 : ∀ i, ∑ x : B, χ i x * ((l4 x⁻¹ : ℂˣ) : ℂ) = Nat.card B * v2 i) :
    (Nat.card A * Nat.card B * ∑ i, (u1 i - u2 i) * (v1 i - v2 i) =
      ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
        (Phi B l3 (x : G)⁻¹ - Phi B l4 (x : G)⁻¹)) ∧
    ∑ i, (u1 i - u2 i) * χ i 1 = 0 := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hA : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have co : ∀ (D : Subgroup G) (l : D →* ℂˣ) (w : I → ℂ),
      (∀ i, ∑ x : D, χ i x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card D * w i) →
      ∀ i, ∑ x, Phi D l x * χ i x⁻¹ = Nat.card G * (Nat.card D * w i) := by
    intro D l w h i
    rw [Phi_sum D l (χ i) (hcl i), ← h i]
    congr 1
    exact sum_inv (fun x : D => ((l x : ℂˣ) : ℂ)) (fun x : D => χ i x)
  let w : G → ℂ := fun g => Phi A l1 g - Phi A l2 g
  let w' : G → ℂ := fun g => Phi B l3 g - Phi B l4 g
  have hw : ∀ g h, w (h * g * h⁻¹) = w g := fun g h => by simp only [w, Phi_conj]
  have hw' : ∀ g h, w' (h * g * h⁻¹) = w' g := fun g h => by simp only [w', Phi_conj]
  have hwc : ∀ g, w g = ∑ i, (Nat.card A * (u1 i - u2 i)) * χ i g := by
    intro g
    rw [hexp w hw g]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [w, sub_mul, Finset.sum_sub_distrib]
    rw [co A l1 u1 h1, co A l2 u2 h2]
    field_simp
  have hwc' : ∀ i, ∑ x, χ i x * w' x⁻¹ = Nat.card G * (Nat.card B * (v1 i - v2 i)) := by
    intro i
    rw [sum_inv]
    simp only [w', sub_mul, Finset.sum_sub_distrib]
    rw [co B l3 v1 h3, co B l4 v2 h4]
    ring
  constructor
  · apply mul_left_cancel₀ hG
    have e1 : ∑ x, w x * w' x⁻¹ = Nat.card G * ∑ x : A,
        (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) * w' (x : G)⁻¹ := by
      simp only [w, sub_mul, Finset.sum_sub_distrib]
      rw [Phi_sum A l1 w' hw', Phi_sum A l2 w' hw']
      ring
    refine Eq.trans ?_ e1
    simp_rw [hwc, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hwc']
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have e1 := hwc 1
    simp only [w, Phi_one, sub_self, mul_assoc] at e1
    rw [← Finset.mul_sum] at e1
    exact (mul_eq_zero.mp e1.symm).resolve_left hA

variable {A : Subgroup G}

theorem Phi_good (hA : Good A) (l l' : A →* ℂˣ) (x : A) :
    Phi A l x - Phi A l' x = ∑ t : Subgroup.normalizer (A : Set G),
      (((l (cj A t x) : ℂˣ) : ℂ) - ((l' (cj A t x) : ℂˣ) : ℂ)) := by
  by_cases hx : x = 1
  · subst hx
    simp [Phi_one]
  · have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
    rw [Phi, Phi, ← Finset.sum_sub_distrib, sum_sub (Subgroup.normalizer (A : Set G))]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have h : (t : G) * x * (t : G)⁻¹ = ((cj A t x : A) : G) := rfl
      rw [h, ex_coe, ex_coe]
    · intro t ht
      have : t * x * t⁻¹ ∉ A := fun h => ht (hA.ti x x.2 hx1 t h)
      simp [ex, this]

/-- The number of elements of the normalizer that carry `l'` to `l`. -/
noncomputable def R (A : Subgroup G) (l l' : A →* ℂˣ) : ℂ :=
  ∑ t : Subgroup.normalizer (A : Set G), if l = l'.comp (cj A t) then 1 else 0

theorem pair_same (hA : Good A) (l1 l2 l3 l4 : A →* ℂˣ) :
    ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
        (Phi A l3 (x : G)⁻¹ - Phi A l4 (x : G)⁻¹) =
      Nat.card A * (R A l1 l3 - R A l1 l4 - R A l2 l3 + R A l2 l4) := by
  have h : ∀ x : A, Phi A l3 (x : G)⁻¹ - Phi A l4 (x : G)⁻¹ =
      ∑ t : Subgroup.normalizer (A : Set G),
      (((l3.comp (cj A t) x⁻¹ : ℂˣ) : ℂ) - ((l4.comp (cj A t) x⁻¹ : ℂˣ) : ℂ)) :=
    fun x => Phi_good hA l3 l4 x⁻¹
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ t : Subgroup.normalizer (A : Set G),
      ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
      (((l3.comp (cj A t) x⁻¹ : ℂˣ) : ℂ) - ((l4.comp (cj A t) x⁻¹ : ℂˣ) : ℂ)) =
      Nat.card A * ((if l1 = l3.comp (cj A t) then 1 else 0) -
        (if l1 = l4.comp (cj A t) then 1 else 0) - (if l2 = l3.comp (cj A t) then 1 else 0) +
        (if l2 = l4.comp (cj A t) then 1 else 0)) := by
    intro t
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, orth1]
    split_ifs <;> ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  simp only [R, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem pair_cross {B : Subgroup G} (h : ∀ x t : G, x ∈ A → x ≠ 1 → t * x * t⁻¹ ∉ B)
    (l1 l2 : A →* ℂˣ) (l3 l4 : B →* ℂˣ) :
    ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
        (Phi B l3 (x : G)⁻¹ - Phi B l4 (x : G)⁻¹) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x = 1
  · subst hx; simp
  · have hx1 : (x : G)⁻¹ ≠ 1 := fun h => hx (Subtype.ext (inv_eq_one.mp h))
    have h0 : ∀ l : B →* ℂˣ, Phi B l (x : G)⁻¹ = 0 := fun l =>
      Finset.sum_eq_zero fun t _ => by
        simp [ex, h _ t (A.inv_mem x.2) hx1]
    rw [h0, h0, sub_self, mul_zero]

/-- An element of the normalizer that fixes a nontrivial linear character lies in `A`. -/
theorem fix_mem (hA : Good A) {l : A →* ℂˣ} (hl : l ≠ 1) {t : Subgroup.normalizer (A : Set G)}
    (h : l.comp (cj A t) = l) : (t : G) ∈ A := by
  by_contra ht
  apply hl
  have hinj : Function.Injective (fun x : A => cj A t x * x⁻¹) := by
    intro x y hxy
    simp only at hxy
    have hz : cj A t (y⁻¹ * x) = y⁻¹ * x := by
      rw [map_mul, map_inv]
      have c := fun u v : A => (Subtype.ext (hA.comm u u.2 v v.2) : u * v = v * u)
      have h1 : cj A t x = cj A t y * y⁻¹ * x := by rw [← hxy]; group
      rw [h1]; group
    by_contra hne
    have hne' : ((y⁻¹ * x : A) : G) ≠ 1 := fun h =>
      hne (inv_mul_eq_one.mp (Subtype.ext h : y⁻¹ * x = 1)).symm
    apply ht
    apply hA.cent _ (y⁻¹ * x).2 hne'
    have h2 : (t : G) * (y⁻¹ * x : A) * (t : G)⁻¹ = (y⁻¹ * x : A) := congrArg Subtype.val hz
    exact mul_inv_eq_iff_eq_mul.mp h2
  have hsurj := Finite.surjective_of_injective hinj
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  have := DFunLike.congr_fun h x
  simp only [MonoidHom.comp_apply] at this
  simp [map_mul, this]

theorem fix_of_mem (hA : Good A) (l : A →* ℂˣ) {t : Subgroup.normalizer (A : Set G)}
    (ht : (t : G) ∈ A) : l.comp (cj A t) = l := by
  have : cj A t = MonoidHom.id A := by
    ext x
    change (t : G) * x * (t : G)⁻¹ = x
    rw [hA.comm t ht x x.2]; group
  rw [this]; rfl

theorem comp_inj (l l' : A →* ℂˣ) (t : Subgroup.normalizer (A : Set G)) :
    l.comp (cj A t) = l' ↔ l = l'.comp (cj A t⁻¹) := by
  constructor
  · rintro rfl
    rw [MonoidHom.comp_assoc, ← cj_mul, mul_inv_cancel, cj_one, MonoidHom.comp_id]
  · rintro rfl
    rw [MonoidHom.comp_assoc, ← cj_mul, inv_mul_cancel, cj_one, MonoidHom.comp_id]

theorem R_rel (hA : Good A) {l l' : A →* ℂˣ} (hl : l' ≠ 1)
    (h : ∃ t, l = l'.comp (cj A t)) : R A l l' = Nat.card A := by
  obtain ⟨s, rfl⟩ := h
  rw [R, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun x _ => ⟨x, Subgroup.le_normalizer x.2⟩ * s) ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cj_mul, ← MonoidHom.comp_assoc, fix_of_mem hA l' (t := ⟨x, _⟩) x.2]
  · intro x _ y _ hxy
    have := mul_right_cancel hxy
    exact Subtype.ext
      (congrArg (fun z : Subgroup.normalizer (A : Set G) => (z : G)) this)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have h1 : l'.comp (cj A (t * s⁻¹)) = l' := by
      rw [cj_mul, ← MonoidHom.comp_assoc, ← ht, MonoidHom.comp_assoc, ← cj_mul, mul_inv_cancel,
        cj_one, MonoidHom.comp_id]
    exact ⟨⟨_, fix_mem hA hl h1⟩, Finset.mem_univ _, by
      apply Subtype.ext; simp⟩

theorem R_nrel {l l' : A →* ℂˣ} (h : ¬ ∃ t, l = l'.comp (cj A t)) : R A l l' = 0 := by
  push Not at h
  simp [R, h]

theorem R_one : R A 1 1 = Nat.card (Subgroup.normalizer (A : Set G)) := by
  simp [R, Nat.card_eq_fintype_card]

theorem R_one_left {l : A →* ℂˣ} (hl : l ≠ 1) : R A 1 l = 0 := by
  apply R_nrel
  rintro ⟨t, ht⟩
  exact hl (((comp_inj l 1 t).mp ht.symm).trans (MonoidHom.one_comp _))

theorem R_one_right {l : A →* ℂˣ} (hl : l ≠ 1) : R A l 1 = 0 := by
  apply R_nrel
  rintro ⟨t, ht⟩
  exact hl (ht.trans (MonoidHom.one_comp _))

/-- Conjugacy of nontrivial linear characters. -/
def orb (A : Subgroup G) : Setoid {l : A →* ℂˣ // l ≠ 1} where
  r l l' := ∃ t, l.1 = l'.1.comp (cj A t)
  iseqv := by
    refine ⟨fun l => ⟨1, by rw [cj_one, MonoidHom.comp_id]⟩, ?_, ?_⟩
    · rintro l l' ⟨t, ht⟩
      exact ⟨t⁻¹, (comp_inj _ _ _).mp ht.symm⟩
    · rintro l l' l'' ⟨t, ht⟩ ⟨s, hs⟩
      exact ⟨s * t, by rw [ht, hs, cj_mul, MonoidHom.comp_assoc]⟩

theorem orb_card (hA : Good A) [Fintype {l : A →* ℂˣ // l ≠ 1}]
    (l' : {l : A →* ℂˣ // l ≠ 1}) :
    Nat.card A * (Finset.univ.filter fun l => (orb A).r l l').card =
      Nat.card (Subgroup.normalizer (A : Set G)) := by
  have h1 : ∑ l : {l : A →* ℂˣ // l ≠ 1}, R A l.1 l'.1 =
      Nat.card (Subgroup.normalizer (A : Set G)) := by
    simp only [R]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Subgroup.normalizer (A : Set G),
        (∑ l : {l : A →* ℂˣ // l ≠ 1}, if l.1 = l'.1.comp (cj A t) then (1 : ℂ) else 0) = 1 := by
      intro t
      have hne : l'.1.comp (cj A t) ≠ 1 := fun h =>
        l'.2 (((comp_inj _ _ t).mp h).trans (MonoidHom.one_comp _))
      rw [Fintype.sum_eq_single ⟨_, hne⟩]
      · simp
      · intro l hl
        rw [if_neg fun h => hl (Subtype.ext h)]
    simp [h2, Nat.card_eq_fintype_card]
  have h3 : ∀ l : {l : A →* ℂˣ // l ≠ 1}, R A l.1 l'.1 =
      if (orb A).r l l' then (Nat.card A : ℂ) else 0 := by
    intro l
    split_ifs with h
    · exact R_rel hA l'.2 h
    · exact R_nrel h
  simp_rw [h3] at h1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  rw [mul_comm]
  exact_mod_cast h1

/-- Sum over the nontrivial linear characters by orbits. -/
theorem orb_sum (hA : Good A) [Fintype {l : A →* ℂˣ // l ≠ 1}] [Fintype (Quotient (orb A))]
    {e : ℕ} (he : Nat.card (Subgroup.normalizer (A : Set G)) = Nat.card A * e)
    (f : {l : A →* ℂˣ // l ≠ 1} → ℂ) (hf : ∀ l l', (orb A).r l l' → f l = f l') :
    ∑ l, f l = e * ∑ τ : Quotient (orb A), f τ.out := by
  rw [← Finset.sum_fiberwise Finset.univ (fun l => (Quotient.mk (orb A) l)) f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : ∀ l, Quotient.mk (orb A) l = τ ↔ (orb A).r l τ.out := by
    intro l
    conv_lhs => rw [← Quotient.out_eq τ]
    exact Quotient.eq
  have h2 : ∀ l ∈ Finset.univ.filter (fun l => Quotient.mk (orb A) l = τ), f l = f τ.out :=
    fun l hl => hf _ _ ((h1 l).mp (Finset.mem_filter.mp hl).2)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp_rw [h1]
  have := orb_card hA τ.out
  rw [he] at this
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this

/-- Sum of a class function over the group. -/
theorem class_sum {K : Type} [Fintype K] (A : K → Subgroup G) (hA : ∀ k, Good (A k))
    (hjk : ∀ j k x t, x ∈ A j → x ≠ 1 → t * x * t⁻¹ ∈ A k → j = k)
    (hcov : ∀ x, x ≠ 1 → ∃ k t, t * x * t⁻¹ ∈ A k)
    (F : G → ℂ) (hF : ∀ g h, F (h * g * h⁻¹) = F g) :
    ∑ g, F g = F 1 + ∑ k, (Nat.card G : ℂ) / Nat.card (Subgroup.normalizer (A k : Set G)) *
      (∑ x : A k, F x - F 1) := by
  have h1 : ∀ k, ∑ g, ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
      Nat.card G * (∑ x : A k, F x - F 1) := by
    intro k
    rw [Finset.sum_comm]
    have h2 : ∀ t : G, ∑ g, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
        ∑ x : A k, F x - F 1 := by
      intro t
      have h3 : ∑ g, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
          ∑ g, (if g ∈ A k ∧ g ≠ 1 then F g else 0) := by
        refine Fintype.sum_equiv (MulAut.conj t).toEquiv _ _ fun g => ?_
        change _ = if t * g * t⁻¹ ∈ A k ∧ t * g * t⁻¹ ≠ 1 then F (t * g * t⁻¹) else 0
        rw [hF]
        have : t * g * t⁻¹ ≠ 1 ↔ g ≠ 1 := by
          rw [Ne, mul_inv_eq_one, mul_eq_left]
        simp only [this]
      rw [h3, sum_sub (A k) _ (fun x hx => by simp [hx])]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : A k)),
        ← Finset.add_sum_erase _ (fun x : A k => F x) (Finset.mem_univ (1 : A k))]
      have h4 : ∀ x ∈ Finset.univ.erase (1 : A k),
          (if (x : G) ∈ A k ∧ (x : G) ≠ 1 then F x else 0) = F x := by
        intro x hx
        rw [if_pos ⟨x.2, fun h => Finset.ne_of_mem_erase hx (Subtype.ext h)⟩]
      rw [Finset.sum_congr rfl h4]
      simp
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have h2 : ∀ g : G, g ≠ 1 → ∑ k, (Nat.card (Subgroup.normalizer (A k : Set G)) : ℂ)⁻¹ *
      ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) = F g := by
    intro g hg
    obtain ⟨k, s, hs⟩ := hcov g hg
    have hs1 : s * g * s⁻¹ ≠ 1 := by rwa [Ne, mul_inv_eq_one, mul_eq_left]
    have hst : ∀ t : G, t * s⁻¹ * (s * g * s⁻¹) * (t * s⁻¹)⁻¹ = t * g * t⁻¹ := fun t => by group
    rw [Fintype.sum_eq_single k]
    · have h3 : ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
          Nat.card (Subgroup.normalizer (A k : Set G)) * F g := by
        have h4 : ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
            ∑ t : G, (if t ∈ Subgroup.normalizer (A k : Set G) then F g else 0) := by
          refine Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun t => ?_
          change _ = if t * s⁻¹ ∈ Subgroup.normalizer (A k : Set G) then F g else 0
          have : (t * g * t⁻¹ ∈ A k ∧ g ≠ 1) ↔
              t * s⁻¹ ∈ Subgroup.normalizer (A k : Set G) := by
            rw [← hst t]
            exact ⟨fun h => (hA k).ti _ hs hs1 _ h.1,
              fun h => ⟨(Subgroup.mem_normalizer_iff.mp h _).mp hs, hg⟩⟩
          by_cases h : t * g * t⁻¹ ∈ A k ∧ g ≠ 1
          · rw [if_pos h, if_pos (this.mp h)]
          · rw [if_neg h, if_neg fun h' => h (this.mpr h')]
        rw [h4, sum_sub (Subgroup.normalizer (A k : Set G)) _ (fun x hx => by simp [hx])]
        simp [Nat.card_eq_fintype_card]
      rw [h3, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    · intro j hj
      rw [Finset.sum_eq_zero, mul_zero]
      intro t _
      rw [if_neg]
      rintro ⟨h, -⟩
      rw [← hst t] at h
      exact hj (hjk k j _ _ hs hs1 h).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  congr 1
  have h3 : ∑ g ∈ Finset.univ.erase (1 : G), F g = ∑ g : G,
      ∑ k, (Nat.card (Subgroup.normalizer (A k : Set G)) : ℂ)⁻¹ *
      ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) := by
    rw [← Finset.add_sum_erase _ (fun g : G => ∑ k, _) (Finset.mem_univ (1 : G))]
    rw [Finset.sum_congr rfl fun g hg => (h2 g (Finset.ne_of_mem_erase hg)).symm]
    simp
  rw [h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, h1]
  ring

end Ind

/-! ### Combinatorics of the multiplicities -/

/-- An integer vector of norm `2` and weighted degree `0` is a difference of two unit vectors. -/
theorem two_norm {I : Type*} [Fintype I] [DecidableEq I] (v d : I → ℤ) (hd : ∀ i, 0 < d i)
    (h2 : ∑ i, v i * v i = 2) (h0 : ∑ i, v i * d i = 0) :
    ∃ x y, x ≠ y ∧ ∀ i, v i = (if i = x then 1 else 0) - (if i = y then 1 else 0) := by
  have key : ∀ w : I → ℤ, ∑ i, w i * w i = 2 → ∑ i, w i * d i = 0 → ∃ x, 0 < w x := by
    intro w hw2 hw0
    by_contra h
    push Not at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos
      (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hd i).le)).mp hw0
    have h3 : ∀ i, w i = 0 := fun i =>
      (mul_eq_zero.mp (h1 i (Finset.mem_univ i))).resolve_right (hd i).ne'
    simp [h3] at hw2
  obtain ⟨x, hx⟩ := key v h2 h0
  obtain ⟨y, hy⟩ := key (fun i => - v i) (by simpa using h2) (by simpa using h0)
  have hxy : x ≠ y := by rintro rfl; omega
  have hle : ∀ s : Finset I, ∑ i ∈ s, v i * v i ≤ 2 := fun s => h2 ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => mul_self_nonneg (v i))
  have h3 := hle {x, y}
  rw [Finset.sum_pair hxy] at h3
  have hx1 : v x = 1 := by nlinarith
  have hy1 : v y = -1 := by nlinarith
  refine ⟨x, y, hxy, fun i => ?_⟩
  by_cases hix : i = x
  · subst hix; simp [hxy, hx1]
  · by_cases hiy : i = y
    · subst hiy; simp [hix, hy1]
    · have h4 := hle {i, x, y}
      rw [Finset.sum_insert (by simp [hix, hiy]), Finset.sum_pair hxy, hx1, hy1] at h4
      have : v i = 0 := by nlinarith [mul_self_nonneg (v i)]
      simp [hix, hiy, this]

theorem unit_prod {I : Type*} [Fintype I] [DecidableEq I] (x y z w : I) :
    ∑ i, (((if i = x then 1 else 0) - (if i = y then 1 else 0) : ℤ) *
      ((if i = z then 1 else 0) - (if i = w then 1 else 0))) =
    (if x = z then 1 else 0) - (if x = w then 1 else 0) - (if y = z then 1 else 0) +
      (if y = w then 1 else 0) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Vectors with pairwise differences of norm `2` form a star. -/
theorem star {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    (v : T → I → ℤ) (d : I → ℤ) (hd : ∀ i, 0 < d i) (hT : 2 ≤ Fintype.card T)
    (h2 : ∀ s t, s ≠ t → ∑ i, (v s i - v t i) * (v s i - v t i) = 2)
    (h1 : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → ∑ i, (v r i - v s i) * (v r i - v t i) = 1)
    (h0 : ∀ s t, ∑ i, (v s i - v t i) * d i = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ X : T → I, Function.Injective X ∧ ∃ n : I → ℤ,
      ∀ t i, v t i = n i + ε * (if i = X t then 1 else 0) := by
  obtain ⟨t0, t1, h01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card T)
  have hex : ∀ t, ∃ p : I × I, t ≠ t0 → p.1 ≠ p.2 ∧
      ∀ i, v t0 i - v t i = (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0) := by
    intro t
    by_cases ht : t = t0
    · obtain ⟨x, y, -, -⟩ := two_norm _ d hd (h2 t0 t1 h01) (h0 t0 t1)
      exact ⟨(x, y), fun h => absurd ht h⟩
    · obtain ⟨x, y, hxy, h⟩ := two_norm _ d hd (h2 t0 t (Ne.symm ht)) (h0 t0 t)
      exact ⟨(x, y), fun _ => ⟨hxy, h⟩⟩
  choose p hp using hex
  have hpair : ∀ s t, s ≠ t0 → t ≠ t0 → s ≠ t →
      ((p s).1 = (p t).1 ∧ (p s).2 ≠ (p t).2) ∨ ((p s).1 ≠ (p t).1 ∧ (p s).2 = (p t).2) := by
    intro s t hs ht hst
    have h := h1 t0 s t (Ne.symm hs) (Ne.symm ht) hst
    simp only [(hp s hs).2, (hp t ht).2] at h
    rw [unit_prod] at h
    have e1 := (hp s hs).1
    have e2 := (hp t ht).1
    by_cases c1 : (p s).1 = (p t).1
    · refine Or.inl ⟨c1, fun c2 => ?_⟩
      have c3 : (p s).1 ≠ (p t).2 := fun h => e2 (c1 ▸ h)
      have c4 : (p s).2 ≠ (p t).1 := fun h => e1 (c1.trans h.symm)
      rw [if_pos c1, if_pos c2, if_neg c3, if_neg c4] at h
      omega
    · refine Or.inr ⟨c1, ?_⟩
      by_contra c2
      rw [if_neg c1, if_neg c2] at h
      split_ifs at h <;> omega
  by_cases hA : ∀ t, t ≠ t0 → (p t).1 = (p t1).1
  · refine ⟨1, Or.inl rfl, fun t => if t = t0 then (p t1).1 else (p t).2, ?_,
      fun i => v t0 i - (if i = (p t1).1 then 1 else 0), ?_⟩
    · intro s t hst
      simp only at hst
      by_contra hne
      split_ifs at hst with a b b
      · exact hne (a.trans b.symm)
      · exact (hp t b).1 ((hA t b).trans hst)
      · exact (hp s a).1 ((hA s a).trans hst.symm)
      · rcases hpair s t a b hne with h | h
        · exact h.2 hst
        · exact h.1 ((hA s a).trans (hA t b).symm)
    · intro t i
      by_cases ht : t = t0
      · subst ht; simp
      · have := (hp t ht).2 i
        rw [hA t ht] at this
        simp only [ht, if_false]
        linarith
  · push Not at hA
    obtain ⟨s, hs, hsx⟩ := hA
    have hst1 : s ≠ t1 := fun h => hsx (by rw [h])
    have hs1 : (p s).2 = (p t1).2 := by
      rcases hpair s t1 hs h01.symm hst1 with h | h
      · exact absurd h.1 hsx
      · exact h.2
    have hB : ∀ t, t ≠ t0 → (p t).2 = (p t1).2 := by
      intro t ht
      by_cases c1 : t = t1
      · rw [c1]
      by_cases c2 : t = s
      · rw [c2, hs1]
      rcases hpair t t1 ht h01.symm c1 with h | h
      · rcases hpair t s ht hs c2 with h' | h'
        · exact absurd (h'.1.symm.trans h.1) hsx
        · exact h'.2.trans hs1
      · exact h.2
    refine ⟨-1, Or.inr rfl, fun t => if t = t0 then (p t1).2 else (p t).1, ?_,
      fun i => v t0 i + (if i = (p t1).2 then 1 else 0), ?_⟩
    · intro s t hst
      simp only at hst
      by_contra hne
      split_ifs at hst with a b b
      · exact hne (a.trans b.symm)
      · exact (hp t b).1 (hst.symm.trans (hB t b).symm)
      · exact (hp s a).1 (hst.trans (hB s a).symm)
      · rcases hpair s t a b hne with h | h
        · exact h.2 ((hB s a).trans (hB t b).symm)
        · exact h.1 hst
    · intro t i
      by_cases ht : t = t0
      · subst ht
        by_cases hi : i = (p t1).2 <;> simp [hi]
      · have := (hp t ht).2 i
        rw [hB t ht] at this
        simp only [ht, if_false]
        linarith

/-- The final numerical estimate. -/
theorem numeric {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] (s e a : K → ℕ) (N : ℕ)
    (C : K → K → ℤ) (hs2 : ∀ k, 2 ≤ s k) (hse : ∀ k, Even (s k)) (heo : ∀ k, Odd (e k))
    (he3 : ∀ k, 3 ≤ e k) (ha : ∀ k, a k = s k * e k + 1) (hane : ∀ j k, j ≠ k → a j ≠ a k)
    (haN : ∀ k, a k * e k ≤ N)
    (hpar : ∀ j k, j ≠ k → C j k ≠ 0 ∨ C k j ≠ 0)
    (hcol : ∀ k, ∑ j ∈ Finset.univ.erase k, (s j : ℝ) * (C j k : ℝ) ^ 2 ≤ e k - 1)
    (hrow : ∀ k, ∑ j ∈ Finset.univ.erase k, (C k j : ℝ) ^ 2 * (s j / a j) < e k / a k)
    (hcls : (1 : ℝ) = 1 / N + ∑ k, (s k : ℝ) / a k) : False := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  have hsq : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := fun z hz => by
    have : 1 ≤ z ^ 2 := by have := sq_nonneg z; have := pow_ne_zero 2 hz; omega
    exact_mod_cast this
  have hapos : ∀ j, (0 : ℝ) < a j := fun j => by rw [ha]; positivity
  have hE : (3 : ℝ) ≤ e k := by exact_mod_cast he3 k
  have hS : (2 : ℝ) ≤ s k := by exact_mod_cast hs2 k
  have hak : (a k : ℝ) = s k * e k + 1 := by rw [ha]; push_cast; ring
  have hNk : (a k : ℝ) * e k ≤ N := by exact_mod_cast haN k
  -- a bound `B` for the ratio
  have main : ∀ B : ℝ, 0 ≤ B → (∀ j, j ≠ k → (s j : ℝ) / a j ≤ s j * B) →
      1 < 1 / (N : ℝ) + e k / a k + s k / a k + (e k - 1) * B := by
    intro B hB0 hB
    have h1 : ∑ j ∈ Finset.univ.erase k, (s j : ℝ) / a j ≤
        ∑ j ∈ Finset.univ.erase k, (C k j : ℝ) ^ 2 * (s j / a j) +
        (∑ j ∈ Finset.univ.erase k, (s j : ℝ) * (C j k : ℝ) ^ 2) * B := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk := Finset.ne_of_mem_erase hj
      have hr : (0 : ℝ) ≤ s j / a j := by positivity
      have hb : (0 : ℝ) ≤ s j * B := by positivity
      rcases hpar j k hjk with h | h
      · have := hsq _ h
        have h3 := hB j hjk
        have h4 : (0 : ℝ) ≤ (C k j : ℝ) ^ 2 * (s j / a j) := by positivity
        nlinarith
      · have := hsq _ h
        have h4 : (0 : ℝ) ≤ s j * (C j k : ℝ) ^ 2 * B := by positivity
        nlinarith
    have h2 := hcls
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h2
    have h3 := hrow k
    have h4 := mul_le_mul_of_nonneg_right (hcol k) hB0
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by have := hapos k; positivity) hNk
  have hN1 : 1 / (N : ℝ) ≤ 1 / (a k * e k) :=
    one_div_le_one_div_of_le (by have := hapos k; positivity) hNk
  have hratio : ∀ j, (s j : ℝ) / a j ≤ 1 / e j := fun j => by
    have h3 : (3 : ℝ) ≤ e j := by exact_mod_cast he3 j
    rw [div_le_div_iff₀ (hapos j) (by linarith), ha]
    push_cast; linarith
  rcases (hs2 k).eq_or_lt with h2 | h2
  · -- `s k = 2`
    have hB : ∀ j, j ≠ k → (s j : ℝ) / a j ≤ s j * (1 / (2 * (e k + 2))) := by
      intro j hj
      refine (hratio j).trans ?_
      have hej := hk j (Finset.mem_univ j)
      have h3 : (3 : ℝ) ≤ e j := by exact_mod_cast he3 j
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      rcases (hs2 j).eq_or_lt with h | h
      · have hne : e j ≠ e k := fun h' => hane j k hj (by rw [ha, ha, h', ← h, ← h2])
        obtain ⟨x, hx⟩ := heo j
        obtain ⟨y, hy⟩ := heo k
        have : e k + 2 ≤ e j := by omega
        have : (e k : ℝ) + 2 ≤ e j := by exact_mod_cast this
        rw [← h]; push_cast; linarith
      · obtain ⟨x, hx⟩ := hse j
        have : 4 ≤ s j := by omega
        have h4 : (4 : ℝ) ≤ s j := by exact_mod_cast this
        have h5 : (e k : ℝ) ≤ e j := by exact_mod_cast hej
        nlinarith
    have h := main _ (by positivity) hB
    rw [← h2] at hak h
    push_cast at hak h
    have h6 : 1 / ((a k : ℝ) * e k) + e k / a k + 2 / a k +
        (e k - 1) * (1 / (2 * (e k + 2))) ≤ 1 := by
      rw [hak]
      have : (0 : ℝ) < e k := by linarith
      rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
        (by positivity), mul_one_div, div_add_div _ _ (by positivity) (by positivity),
        div_le_one (by positivity)]
      obtain ⟨t, ht⟩ : ∃ t : ℝ, (e k : ℝ) = t + 3 := ⟨e k - 3, by ring⟩
      have ht0 : 0 ≤ t := by linarith
      rw [ht, ← sub_nonneg]
      ring_nf
      positivity
    linarith
  · have hs4 : 4 ≤ s k := by obtain ⟨x, hx⟩ := hse k; omega
    have h4 : (4 : ℝ) ≤ s k := by exact_mod_cast hs4
    have hB : ∀ j, j ≠ k → (s j : ℝ) / a j ≤ s j * (1 / (2 * e k)) := by
      intro j hj
      refine (hratio j).trans ?_
      have hej : (e k : ℝ) ≤ e j := by exact_mod_cast hk j (Finset.mem_univ j)
      have h5 : (2 : ℝ) ≤ s j := by exact_mod_cast hs2 j
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h := main _ (by positivity) hB
    have e1 : (e k : ℝ) / a k ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (hapos k) (by norm_num), hak]; nlinarith
    have e2 : (s k : ℝ) / a k ≤ 1 / e k := hratio k
    have e3 : 1 / ((a k : ℝ) * e k) ≤ 1 / 39 := by
      apply one_div_le_one_div_of_le (by norm_num)
      rw [hak]; nlinarith
    have e4 : 1 / (e k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hE
    have e5 : ((e k : ℝ) - 1) * (1 / (2 * e k)) = 1 / 2 - 1 / 2 * (1 / e k) := by
      field_simp
    linarith

theorem comb {K I : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]
    (T : K → Type) [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] (e a : K → ℕ) (N : ℕ)
    (d : I → ℤ) (i0 : I) (m1 : K → I → ℤ) (m : ∀ k, T k → I → ℤ)
    (hs2 : ∀ k, 2 ≤ Fintype.card (T k)) (hse : ∀ k, Even (Fintype.card (T k)))
    (heo : ∀ k, Odd (e k)) (he3 : ∀ k, 3 ≤ e k)
    (ha : ∀ k, a k = Fintype.card (T k) * e k + 1) (hane : ∀ j k, j ≠ k → a j ≠ a k)
    (haN : ∀ k, a k * e k ≤ N) (hd : ∀ i, 0 < d i)
    (h1 : ∀ k s t, s ≠ t → ∑ i, (m k s i - m k t i) * (m k s i - m k t i) = 2)
    (h1' : ∀ k r s t, r ≠ s → r ≠ t → s ≠ t →
      ∑ i, (m k r i - m k s i) * (m k r i - m k t i) = 1)
    (h2 : ∀ k t, ∑ i, (m1 k i - m k t i) * (m1 k i - m k t i) = e k + 1)
    (h3 : ∀ k s t, s ≠ t → ∑ i, (m1 k i - m k t i) * (m k s i - m k t i) = 1)
    (h4 : ∀ j k, j ≠ k → ∀ s t s' t', ∑ i, (m j s i - m j t i) * (m k s' i - m k t' i) = 0)
    (h5 : ∀ j k, j ≠ k → ∀ t s' t', ∑ i, (m1 j i - m j t i) * (m k s' i - m k t' i) = 0)
    (h6 : ∀ j k, j ≠ k → ∀ t t', ∑ i, (m1 j i - m j t i) * (m1 k i - m k t' i) = 0)
    (hdeg : ∀ k s t, ∑ i, (m k s i - m k t i) * d i = 0)
    (h01 : ∀ k, m1 k i0 = 1) (h0 : ∀ k t, m k t i0 = 0)
    (hcount : Fintype.card I = 1 + ∑ k, Fintype.card (T k))
    (hdim : ∀ k i, d i = m1 k i + e k * ∑ t, m k t i)
    (hnorm : ∀ i, (N : ℝ) = (d i : ℝ) ^ 2 + ∑ k, (N : ℝ) / (a k * e k) *
      (a k * ((m1 k i : ℝ) ^ 2 + e k * ∑ t, (m k t i : ℝ) ^ 2) - (d i : ℝ) ^ 2))
    (hcls : (1 : ℝ) = 1 / N + ∑ k, (Fintype.card (T k) : ℝ) / a k) : False := by
  choose ε hε X hXinj n hmn using fun k =>
    star (m k) d hd (hs2 k) (h1 k) (h1' k) (hdeg k)
  have hεε : ∀ k, ε k * ε k = 1 := fun k => by rcases hε k with h | h <;> rw [h] <;> rfl
  have hε0 : ∀ k, ε k ≠ 0 := fun k => by rcases hε k with h | h <;> rw [h] <;> decide
  have hother : ∀ k (t : T k), ∃ s, s ≠ t := fun k t => by
    have : Nontrivial (T k) := Fintype.one_lt_card_iff_nontrivial.mp (hs2 k)
    exact exists_ne t
  -- `i0` is not exceptional
  have hX0 : ∀ k t, X k t ≠ i0 := by
    intro k t h
    obtain ⟨s, hs⟩ := hother k t
    have e1 := hmn k t i0
    have e2 := hmn k s i0
    rw [h0, if_pos h.symm] at e1
    rw [h0, if_neg (fun h' => hs (hXinj k (h'.symm.trans h.symm)))] at e2
    have := hε0 k
    simp at e1 e2
    omega
  have hn0 : ∀ k, n k i0 = 0 := fun k => by
    have : Nonempty (T k) := Fintype.card_pos_iff.mp (by have := hs2 k; omega)
    obtain ⟨t⟩ := this
    have e1 := hmn k t i0
    rw [h0, if_neg (fun h => hX0 k t h.symm)] at e1
    simpa using e1.symm
  -- different families are disjoint
  have hdisj : ∀ j k, j ≠ k → ∀ s t, X j s ≠ X k t := by
    intro j k hjk s t h
    obtain ⟨s', hs⟩ := hother j s
    obtain ⟨t', ht⟩ := hother k t
    have e1 := h4 j k hjk s s' t t'
    have e2 : ∀ i, (m j s i - m j s' i) * (m k t i - m k t' i) = ε j * ε k *
        (((if i = X j s then 1 else 0) - (if i = X j s' then 1 else 0)) *
        ((if i = X k t then 1 else 0) - (if i = X k t' then 1 else 0))) := by
      intro i; rw [hmn j s, hmn j s', hmn k t, hmn k t']; ring
    simp_rw [e2] at e1
    rw [← Finset.mul_sum, unit_prod, if_pos h, if_neg (fun h' => ht (hXinj k (h'.symm.trans h))),
      if_neg (fun h' => hs (hXinj j (h'.trans h.symm)))] at e1
    have := mul_ne_zero (hε0 j) (hε0 k)
    rcases mul_eq_zero.mp e1 with h' | h'
    · exact this h'
    · split_ifs at h' <;> omega
  -- all indices
  let E : Option (Σ k, T k) → I := fun o => o.elim i0 fun p => X p.1 p.2
  have hEinj : Function.Injective E := by
    rintro (_ | ⟨j, s⟩) (_ | ⟨k, t⟩) h
    · rfl
    · exact absurd h.symm (hX0 k t)
    · exact absurd h (hX0 j s)
    · by_cases hjk : j = k
      · subst hjk
        have : s = t := hXinj j h
        rw [this]
      · exact absurd h (hdisj j k hjk s t)
  have hE : Function.Bijective E := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hEinj, ?_⟩
    rw [Fintype.card_option, Fintype.card_sigma, hcount, add_comm]
  have hsum : ∀ f : I → ℤ, ∑ i, f i = f i0 + ∑ k, ∑ t, f (X k t) := by
    intro f
    rw [← hE.sum_comp, Fintype.sum_option, Fintype.sum_sigma]
    rfl
  -- the constants
  let b : K → I → ℤ := fun k i => m1 k i - n k i
  have hb : ∀ k t i, m1 k i - m k t i = b k i - ε k * (if i = X k t then 1 else 0) := by
    intro k t i; rw [hmn k t]; simp only [b]; ring
  have hconst : ∀ j k s t, b k (X j s) = b k (X j t) := by
    intro j k s t
    by_cases hst : s = t
    · rw [hst]
    have e2 : ∀ (r : T k) (f : I → ℤ), ∑ i, (b k i - ε k * (if i = X k r then 1 else 0)) * f i =
        ∑ i, b k i * f i - ε k * f (X k r) := by
      intro r f
      simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e3 : ∑ i, b k i * (m j s i - m j t i) = ε j * (b k (X j s) - b k (X j t)) := by
      have : ∀ i, b k i * (m j s i - m j t i) =
          ε j * ((if i = X j s then b k i else 0) - (if i = X j t then b k i else 0)) := by
        intro i; rw [hmn j s, hmn j t]; split_ifs <;> ring
      simp_rw [this]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    by_cases hjk : j = k
    · subst hjk
      have e1 := h3 j s t hst
      simp_rw [hb] at e1
      rw [e2, e3, hmn j s, hmn j t, if_pos rfl,
        if_neg (fun h => hst (hXinj j h).symm)] at e1
      have h9 := hεε j
      have : ε j * (b j (X j s) - b j (X j t)) = 0 := by linear_combination e1 - h9
      have := (mul_eq_zero.mp this).resolve_left (hε0 j)
      omega
    · obtain ⟨r, -⟩ : ∃ r : T k, True := by
        have : Nonempty (T k) := Fintype.card_pos_iff.mp (by have := hs2 k; omega)
        exact ⟨this.some, trivial⟩
      have e1 := h5 k j (Ne.symm hjk) r s t
      simp_rw [hb] at e1
      rw [e2, e3, hmn j s, hmn j t, if_neg (fun h => hdisj j k hjk s r h.symm),
        if_neg (fun h => hdisj j k hjk t r h.symm)] at e1
      have : ε j * (b k (X j s) - b k (X j t)) = 0 := by linear_combination e1
      have := (mul_eq_zero.mp this).resolve_left (hε0 j)
      omega
  have hne : ∀ k, Nonempty (T k) := fun k =>
    Fintype.card_pos_iff.mp (by have := hs2 k; omega)
  let t0 : ∀ k, T k := fun k => (hne k).some
  let C : K → K → ℤ := fun j k => b k (X j (t0 j))
  have hC : ∀ j k t, b k (X j t) = C j k := fun j k t => hconst j k t (t0 j)
  have hb0 : ∀ k, b k i0 = 1 := fun k => by simp only [b]; rw [h01, hn0]; rfl
  have hown : ∀ k, 0 ≤ (Fintype.card (T k) : ℤ) * C k k ^ 2 - 2 * ε k * C k k := by
    intro k
    have h2' : (2 : ℤ) ≤ Fintype.card (T k) := by exact_mod_cast hs2 k
    have h3 : 0 ≤ C k k ^ 2 - ε k * C k k := by
      rcases hε k with h | h <;> rw [h]
      · rcases le_or_gt (C k k) 0 with h | h <;> nlinarith
      · rcases le_or_gt 0 (C k k) with h | h <;> nlinarith
    nlinarith [sq_nonneg (C k k)]
  apply numeric (fun k => Fintype.card (T k)) e a N C hs2 hse heo he3 ha hane haN
  · -- parity
    intro j k hjk
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    have e1 := h6 j k hjk (t0 j) (t0 k)
    simp_rw [hb] at e1
    rw [hsum, hb0, hb0, if_neg (fun h => hX0 _ _ h.symm), if_neg (fun h => hX0 _ _ h.symm)] at e1
    have e2 : ∀ l, ∑ t, (b j (X l t) - ε j * (if X l t = X j (t0 j) then 1 else 0)) *
        (b k (X l t) - ε k * (if X l t = X k (t0 k) then 1 else 0)) =
        Fintype.card (T l) * (C l j * C l k) := by
      intro l
      simp_rw [hC]
      have : ∀ t, (C l j - ε j * (if X l t = X j (t0 j) then 1 else 0)) *
          (C l k - ε k * (if X l t = X k (t0 k) then 1 else 0)) = C l j * C l k := by
        intro t
        by_cases h1 : l = j
        · subst h1
          rw [if_neg (hdisj l k hjk _ _), c1]; ring
        · rw [if_neg (hdisj l j h1 _ _)]
          by_cases h2 : l = k
          · subst h2; rw [c2]; ring
          · rw [if_neg (hdisj l k h2 _ _)]; ring
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [e2] at e1
    have e3 : (2 : ℤ) ∣ ∑ l, (Fintype.card (T l) : ℤ) * (C l j * C l k) :=
      Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by exact_mod_cast (hse l).two_dvd) _
    simp only [mul_zero, sub_zero, mul_one] at e1
    omega
  · -- columns
    intro k
    have e1 := h2 k (t0 k)
    simp_rw [hb] at e1
    rw [hsum, hb0, if_neg (fun h => hX0 _ _ h.symm),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e1
    have e2 : ∑ t, (b k (X k t) - ε k * (if X k t = X k (t0 k) then 1 else 0)) *
        (b k (X k t) - ε k * (if X k t = X k (t0 k) then 1 else 0)) =
        Fintype.card (T k) * C k k ^ 2 - 2 * ε k * C k k + 1 := by
      simp_rw [hC, (hXinj k).eq_iff]
      have : ∀ t, (C k k - ε k * (if t = t0 k then 1 else 0)) *
          (C k k - ε k * (if t = t0 k then 1 else 0)) =
          C k k ^ 2 + (if t = t0 k then (1 - 2 * ε k * C k k) else 0) := by
        intro t
        split_ifs
        · linear_combination hεε k
        · ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp; ring
    have e3 : ∀ j ∈ Finset.univ.erase k,
        ∑ t, (b k (X j t) - ε k * (if X j t = X k (t0 k) then 1 else 0)) *
        (b k (X j t) - ε k * (if X j t = X k (t0 k) then 1 else 0)) =
        Fintype.card (T j) * C j k ^ 2 := by
      intro j hj
      simp_rw [hC, if_neg (hdisj j k (Finset.ne_of_mem_erase hj) _ _)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [e2, Finset.sum_congr rfl e3] at e1
    have e4 : ∑ j ∈ Finset.univ.erase k, (Fintype.card (T j) : ℤ) * C j k ^ 2 ≤ e k - 1 := by
      have := hown k
      simp only [mul_zero, sub_zero, mul_one] at e1
      linarith
    exact_mod_cast e4
  · -- rows
    intro k
    have hNpos : (0 : ℝ) < N := by
      have h := haN k
      have h3 := he3 k
      have h4 : 0 < a k := by rw [ha]; omega
      have : 0 < N := lt_of_lt_of_le (by positivity) h
      exact_mod_cast this
    have hak : ∀ j, (a j : ℝ) = Fintype.card (T j) * e j + 1 := fun j => by
      rw [ha]; push_cast; ring
    have hapos : ∀ j, (0 : ℝ) < a j := fun j => by rw [hak]; positivity
    have hepos : ∀ j, (0 : ℝ) < e j := fun j => by
      have := he3 j; exact_mod_cast (by omega : 0 < e j)
    set i := X k (t0 k) with hi
    have e1 := hnorm i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e1
    have hm1 : ∀ j, m1 j i = n j i + C k j := fun j => by
      have := hC k j (t0 k); simp only [b] at this; rw [← hi] at this; omega
    have e2 : ∀ j ∈ Finset.univ.erase k, (N : ℝ) / (a j * e j) *
        (a j * ((m1 j i : ℝ) ^ 2 + e j * ∑ t, (m j t i : ℝ) ^ 2) - (d i : ℝ) ^ 2) =
        N * ((C k j : ℝ) ^ 2 * (Fintype.card (T j) / a j)) := by
      intro j hj
      have hjk := Finset.ne_of_mem_erase hj
      have hm : ∀ t, m j t i = n j i := fun t => by
        rw [hmn j t, if_neg (hdisj k j (Ne.symm hjk) _ _)]; ring
      have hdi : (d i : ℝ) = n j i + C k j + e j * (Fintype.card (T j) * n j i) := by
        have h := hdim j i
        simp_rw [hm, hm1] at h
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact_mod_cast h
      simp_rw [hm, hm1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdi]
      have h1 := (hapos j).ne'
      have h2 := (hepos j).ne'
      rw [hak] at h1 ⊢
      push_cast
      field_simp
      ring
    have e3 : (N : ℝ) * (1 - e k / a k) ≤ (N : ℝ) / (a k * e k) *
        (a k * ((m1 k i : ℝ) ^ 2 + e k * ∑ t, (m k t i : ℝ) ^ 2) - (d i : ℝ) ^ 2) := by
      have hm : ∀ t, m k t i = n k i + ε k * (if t = t0 k then 1 else 0) := fun t => by
        rw [hmn k t]
        have : (i = X k t) ↔ (t = t0 k) := by
          rw [hi, (hXinj k).eq_iff, eq_comm]
        simp only [this]
      have hs1 : ∑ t, m k t i = Fintype.card (T k) * n k i + ε k := by
        simp_rw [hm]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp
      have hs3 : ∑ t, (m k t i) ^ 2 =
          Fintype.card (T k) * n k i ^ 2 + 2 * ε k * n k i + 1 := by
        have : ∀ t, (m k t i) ^ 2 = n k i ^ 2 +
            (if t = t0 k then (2 * ε k * n k i + 1) else 0) := by
          intro t
          rw [hm]
          split_ifs
          · linear_combination hεε k
          · ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp; ring
      have hs3' : ∑ t, (m k t i : ℝ) ^ 2 =
          Fintype.card (T k) * (n k i : ℝ) ^ 2 + 2 * ε k * n k i + 1 := by exact_mod_cast hs3
      have hdi : (d i : ℝ) = n k i + C k k + e k * (Fintype.card (T k) * n k i + ε k) := by
        have h := hdim k i
        rw [hs1, hm1] at h
        exact_mod_cast h
      have hεr : (ε k : ℝ) * ε k = 1 := by exact_mod_cast hεε k
      have ho : (0 : ℝ) ≤ Fintype.card (T k) * (C k k : ℝ) ^ 2 - 2 * ε k * C k k := by
        exact_mod_cast hown k
      rw [hs3', hdi, hm1]
      have h1 := hapos k
      have h2 := hepos k
      have e5 : (N : ℝ) * (1 - e k / a k) = (N : ℝ) / (a k * e k) * (e k * (a k - e k)) := by
        field_simp
      rw [e5]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sub_nonneg]
      have e6 : (a k : ℝ) * (((n k i + C k k : ℤ) : ℝ) ^ 2 +
          e k * (Fintype.card (T k) * (n k i : ℝ) ^ 2 + 2 * ε k * n k i + 1)) -
          (n k i + C k k + e k * (Fintype.card (T k) * n k i + ε k)) ^ 2 -
          e k * (a k - e k) =
          e k * (Fintype.card (T k) * (C k k : ℝ) ^ 2 - 2 * ε k * C k k) := by
        rw [hak]; push_cast
        linear_combination (-(e k : ℝ) ^ 2) * hεr
      rw [e6]
      positivity
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum] at e1
    have hdpos : (0 : ℝ) < (d i : ℝ) ^ 2 := by
      have : (0 : ℝ) < d i := by exact_mod_cast hd i
      positivity
    have e7 : (N : ℝ) * ∑ j ∈ Finset.univ.erase k,
        ((C k j : ℝ) ^ 2 * (Fintype.card (T j) / a j)) < N * (e k / a k) := by linarith
    exact lt_of_mul_lt_mul_left e7 hNpos.le
  · exact hcls

/-! ### The theorem of Suzuki -/

open scoped Classical in
/-- Suzuki: there is no finite group of odd order with commutative centralizers in which no
Sylow subgroup is central in its normalizer. -/
theorem suzuki {G : Type} [Group G] [Finite G] [Nontrivial G] (hodd : Odd (Nat.card G))
    (hCA : ∀ x : G, x ≠ 1 → IsMulCommutative (Subgroup.centralizer {x}))
    (hS : ∀ p, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G,
      ¬ Subgroup.normalizer P ≤ Subgroup.centralizer (P : Set G)) : False := by
  let _ := Fintype.ofFinite G
  obtain ⟨K, hK, hKn, A, hA, hjk, hcov, hne⟩ := local_data hCA hS
  let _ := Fintype.ofFinite K
  have hc : ∀ k, ∀ x y : A k, x * y = y * x := fun k x y =>
    Subtype.ext ((hA k).comm x x.2 y y.2)
  have hfin : ∀ k, Finite (A k →* ℂˣ) := fun k => dual_finite (hc k)
  let _ : ∀ k, Fintype (A k →* ℂˣ) := fun k => Fintype.ofFinite _
  let _ : ∀ k, Fintype (Quotient (orb (A k))) := fun k => Fintype.ofFinite _
  obtain ⟨I, _, _, χ, d, i0, hcl, hd1, hd, hi0, hnm, hexp, hint, hcount⟩ := irr_exists G
  choose m hm using fun k i l => hint (A k) l i
  let e : K → ℕ := fun k => (A k).relIndex (Subgroup.normalizer (A k : Set G))
  have hNe : ∀ k, Nat.card (Subgroup.normalizer (A k : Set G)) = Nat.card (A k) * e k := by
    intro k
    have h1 := ((A k).subgroupOf (Subgroup.normalizer (A k : Set G))).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv] at h1
    exact h1.symm
  have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ha0 : ∀ k, (Nat.card (A k) : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hepos : ∀ k, 0 < e k := fun k => by
    have h1 : 0 < Nat.card (A k) * e k := hNe k ▸ Nat.card_pos
    exact Nat.pos_of_mul_pos_left h1
  have he0 : ∀ k, (e k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hepos k).ne'
  -- multiplicities are constant on orbits
  have hinv : ∀ k i (l l' : {l : A k →* ℂˣ // l ≠ 1}), (orb (A k)).r l l' →
      m k i l.1 = m k i l'.1 := by
    rintro k i l l' ⟨t, ht⟩
    have hbij : Function.Bijective (cj (A k) t) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨cj (A k) t⁻¹, fun x => ?_, fun x => ?_⟩
      · have := DFunLike.congr_fun (cj_mul (A k) t⁻¹ t) x
        rw [inv_mul_cancel, cj_one] at this
        exact this.symm
      · have := DFunLike.congr_fun (cj_mul (A k) t t⁻¹) x
        rw [mul_inv_cancel, cj_one] at this
        exact this.symm
    have h1 : ∑ x : A k, χ i x * ((l.1 x⁻¹ : ℂˣ) : ℂ) =
        ∑ x : A k, χ i x * ((l'.1 x⁻¹ : ℂˣ) : ℂ) := by
      rw [← hbij.sum_comp (fun x : A k => χ i x * ((l'.1 x⁻¹ : ℂˣ) : ℂ))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : χ i (cj (A k) t x) = χ i x := hcl i x t
      rw [h2, ht, ← map_inv]
      rfl
    rw [hm, hm] at h1
    exact_mod_cast mul_left_cancel₀ (ha0 k) h1
  have hsplit : ∀ k (f : (A k →* ℂˣ) → ℂ),
      (∀ l l' : {l : A k →* ℂˣ // l ≠ 1}, (orb (A k)).r l l' → f l.1 = f l'.1) →
      ∑ l, f l = f 1 + e k * ∑ τ : Quotient (orb (A k)), f τ.out.1 := by
    intro k f hf
    rw [Fintype.sum_eq_add_sum_subtype_ne f 1, orb_sum (hA k) (hNe k) (fun l => f l.1) hf]
  have ha : ∀ k, Nat.card (A k) = Fintype.card (Quotient (orb (A k))) * e k + 1 := by
    intro k
    have h1 := hsplit k (fun _ => 1) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [← dual_card (hc k), Nat.card_eq_fintype_card]
    have h2 : (Fintype.card (A k →* ℂˣ) : ℂ) =
        ((Fintype.card (Quotient (orb (A k))) * e k + 1 : ℕ) : ℂ) := by
      rw [h1]; push_cast; ring
    exact_mod_cast h2
  have hacard : ∀ k, 1 < Nat.card (A k) := fun k => by
    obtain ⟨x, hx, hx1⟩ := (hA k).nt
    have : Nontrivial (A k) := ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have haodd : ∀ k, Odd (Nat.card (A k)) := fun k =>
    hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)
  have heodd : ∀ k, Odd (e k) := fun k =>
    (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card
      (Subgroup.normalizer (A k : Set G)))).of_dvd_nat (hNe k ▸ Dvd.intro_left _ rfl)
  have he3 : ∀ k, 3 ≤ e k := fun k => by
    have h1 : e k ≠ 1 := fun h => by
      obtain ⟨t, ht, htA⟩ := (hA k).out
      exact htA (Subgroup.relIndex_eq_one.mp h ht)
    obtain ⟨r, hr⟩ := heodd k
    omega
  have hTe : ∀ k, Even (Fintype.card (Quotient (orb (A k)))) := fun k => by
    have h1 := haodd k
    rw [ha k] at h1
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    have h2 := (h.mul (heodd k)).add_one
    exact (Nat.not_odd_iff_even.mpr h2) h1
  have hT2 : ∀ k, 2 ≤ Fintype.card (Quotient (orb (A k))) := fun k => by
    have h1 := hacard k
    rw [ha k] at h1
    have h2 : Fintype.card (Quotient (orb (A k))) ≠ 0 := fun h => by
      rw [h] at h1; simp at h1
    obtain ⟨r, hr⟩ := hTe k
    omega
  -- inner products
  have hpv := fun j k (l1 l2 : A j →* ℂˣ) (l3 l4 : A k →* ℂˣ) =>
    parseval χ hcl hexp (A j) (A k) l1 l2 l3 l4 (fun i => (m j i l1 : ℂ))
      (fun i => (m j i l2 : ℂ)) (fun i => (m k i l3 : ℂ)) (fun i => (m k i l4 : ℂ))
      (fun i => hm j i l1) (fun i => hm j i l2) (fun i => hm k i l3) (fun i => hm k i l4)
  have hcross : ∀ j k, j ≠ k → ∀ (l1 l2 : A j →* ℂˣ) (l3 l4 : A k →* ℂˣ),
      ∑ i, ((m j i l1 : ℤ) - m j i l2) * ((m k i l3 : ℤ) - m k i l4) = 0 := by
    intro j k hj l1 l2 l3 l4
    have h1 := (hpv j k l1 l2 l3 l4).1
    rw [pair_cross fun x t hx hx1 h => hj (hjk j k x t hx hx1 h)] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (ha0 j) (ha0 k))
    exact_mod_cast h2
  have hsame : ∀ k (l1 l2 l3 l4 : A k →* ℂˣ) (z : ℤ),
      R (A k) l1 l3 - R (A k) l1 l4 - R (A k) l2 l3 + R (A k) l2 l4 = Nat.card (A k) * z →
      ∑ i, ((m k i l1 : ℤ) - m k i l2) * ((m k i l3 : ℤ) - m k i l4) = z := by
    intro k l1 l2 l3 l4 z hz
    have h1 := (hpv k k l1 l2 l3 l4).1
    rw [pair_same (hA k), hz, mul_assoc] at h1
    have h2 := mul_left_cancel₀ (ha0 k) (mul_left_cancel₀ (ha0 k) h1)
    exact_mod_cast h2
  have hRs : ∀ k (s : Quotient (orb (A k))), R (A k) s.out.1 s.out.1 = Nat.card (A k) :=
    fun k s => R_rel (hA k) s.out.2 ((orb (A k)).refl _)
  have hRn : ∀ k (s t : Quotient (orb (A k))), s ≠ t → R (A k) s.out.1 t.out.1 = 0 :=
    fun k s t hst => R_nrel fun h => hst (Quotient.out_equiv_out.mp h)
  have hR1 : ∀ k, R (A k) 1 1 = Nat.card (A k) * e k := fun k => by
    rw [R_one, hNe]; push_cast; rfl
  have hRl : ∀ k (s : Quotient (orb (A k))), R (A k) 1 s.out.1 = 0 := fun k s =>
    R_one_left s.out.2
  have hRr : ∀ k (s : Quotient (orb (A k))), R (A k) s.out.1 1 = 0 := fun k s =>
    R_one_right s.out.2
  have hm0 : ∀ k (l : A k →* ℂˣ), m k i0 l = if l = 1 then 1 else 0 := by
    intro k l
    have h1 := hm k i0 l
    have h2 := orth1 (1 : A k →* ℂˣ) l
    simp only [MonoidHom.one_apply, Units.val_one] at h2
    simp only [hi0] at h1
    rw [h1] at h2
    by_cases hl : l = 1
    · rw [if_pos hl.symm] at h2
      rw [if_pos hl]
      exact_mod_cast mul_left_cancel₀ (ha0 k) (h2.trans (mul_one _).symm)
    · rw [if_neg (Ne.symm hl)] at h2
      rw [if_neg hl]
      exact_mod_cast (mul_eq_zero.mp h2).resolve_left (ha0 k)
  have hdimC : ∀ k i, (d i : ℂ) =
      m k i 1 + e k * ∑ τ : Quotient (orb (A k)), (m k i τ.out.1 : ℂ) := by
    intro k i
    rw [← hsplit k (fun l => (m k i l : ℂ)) (fun l l' h => by rw [hinv k i l l' h]),
      ← four1 (hc k) (fun x : A k => χ i x) (m k i) (hm k i)]
    exact (hd1 i).symm
  have hsqC : ∀ k i, ∑ x : A k, χ i x * χ i (x : G)⁻¹ = Nat.card (A k) *
      ((m k i 1 : ℂ) ^ 2 + e k * ∑ τ : Quotient (orb (A k)), (m k i τ.out.1 : ℂ) ^ 2) := by
    intro k i
    rw [← hsplit k (fun l => (m k i l : ℂ) ^ 2) (fun l l' h => by rw [hinv k i l l' h]),
      ← four2 (hc k) (fun x : A k => χ i x) (m k i) (hm k i)]
    rfl
  have hcs := class_sum A hA hjk hcov
  refine comb (fun k => Quotient (orb (A k))) e (fun k => Nat.card (A k)) (Nat.card G)
    (fun i => (d i : ℤ)) i0 (fun k i => (m k i 1 : ℤ)) (fun k τ i => (m k i τ.out.1 : ℤ))
    hT2 hTe heodd he3 ha hne ?_ (fun i => by exact_mod_cast hd i)
    ?_ ?_ ?_ ?_ (fun j k hj _ _ _ _ => hcross j k hj _ _ _ _)
    (fun j k hj _ _ _ => hcross j k hj _ _ _ _) (fun j k hj _ _ => hcross j k hj _ _ _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    rw [← hNe k]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
  · intro k s t hst
    apply hsame
    rw [hRs, hRs, hRn k s t hst, hRn k t s hst.symm]; push_cast; ring
  · intro k r s t hrs hrt hst
    apply hsame
    rw [hRs, hRn k r t hrt, hRn k s r hrs.symm, hRn k s t hst]; push_cast; ring
  · intro k t
    apply hsame
    rw [hR1, hRl, hRr, hRs]; push_cast; ring
  · intro k s t hst
    apply hsame
    rw [hRl, hRl, hRn k t s hst.symm, hRs]; push_cast; ring
  · intro k s t
    have h1 := (hpv k k s.out.1 t.out.1 1 1).2
    simp_rw [hd1] at h1
    exact_mod_cast h1
  · intro k
    rw [hm0, if_pos rfl]; rfl
  · intro k t
    rw [hm0, if_neg t.out.2]; rfl
  · -- the number of classes
    let F : G → ℂ := fun g => ∑ x : G, if x * g = g * x then 1 else 0
    have hF : ∀ g h, F (h * g * h⁻¹) = F g := by
      intro g h
      symm
      refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ fun x => ?_
      change _ = if h * x * h⁻¹ * (h * g * h⁻¹) = h * g * h⁻¹ * (h * x * h⁻¹) then (1 : ℂ) else 0
      have h1 : h * x * h⁻¹ * (h * g * h⁻¹) = h * (x * g) * h⁻¹ := by group
      have h2 : h * g * h⁻¹ * (h * x * h⁻¹) = h * (g * x) * h⁻¹ := by group
      rw [h1, h2]
      simp only [mul_left_inj, mul_right_inj]
    have h1 := hcs F hF
    have hF1 : F 1 = Nat.card G := by simp [F, Nat.card_eq_fintype_card]
    have hFA : ∀ k, ∑ x : A k, F x - F 1 = (Nat.card (A k) - 1) * Nat.card (A k) := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : A k))]
      have h2 : ∀ x ∈ Finset.univ.erase (1 : A k), F x = Nat.card (A k) := by
        intro x hx
        have hx1 : (x : G) ≠ 1 := fun h => Finset.ne_of_mem_erase hx (Subtype.ext h)
        have h3 : ∀ y : G, (y * x = x * y) ↔ y ∈ A k := fun y =>
          ⟨(hA k).cent x x.2 hx1 y, fun hy => (hA k).comm y hy x x.2⟩
        simp only [F, h3]
        rw [sum_sub (A k) _ (fun y hy => by simp [hy])]
        simp [Nat.card_eq_fintype_card]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, ← Nat.card_eq_fintype_card]
      push_cast
      ring
    have h4 : ∑ g, F g = Nat.card (ConjClasses G) * Nat.card G := by
      have h5 := card_comm_eq_card_conjClasses_mul_card G
      rw [← Nat.cast_mul, ← h5, Nat.card_eq_fintype_card, Fintype.card_subtype,
        ← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product_right]
      rfl
    rw [h4] at h1
    simp_rw [hFA, hNe] at h1
    rw [hF1] at h1
    have h6 : ∀ k, (Nat.card G : ℂ) / ((Nat.card (A k) * e k : ℕ) : ℂ) *
        ((Nat.card (A k) - 1) * Nat.card (A k)) =
        Nat.card G * Fintype.card (Quotient (orb (A k))) := by
      intro k
      have h7 := ha0 k
      have h8 := he0 k
      have h9 : (Nat.card (A k) : ℂ) - 1 = Fintype.card (Quotient (orb (A k))) * e k := by
        rw [ha k]; push_cast; ring
      rw [h9]; push_cast; field_simp
    simp_rw [h6] at h1
    rw [← Finset.mul_sum] at h1
    have h7 : (Nat.card G : ℂ) * Nat.card (ConjClasses G) =
        Nat.card G * (1 + ∑ k, (Fintype.card (Quotient (orb (A k))) : ℂ)) := by
      rw [mul_comm, h1]; ring
    rw [hcount]
    exact_mod_cast mul_left_cancel₀ hG0 h7
  · intro k i
    exact_mod_cast hdimC k i
  · intro i
    have h1 := hcs (fun g => χ i g * χ i g⁻¹) (fun g h => by
      have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
      simp only [this, hcl])
    rw [hnm] at h1
    simp only [inv_one, hd1, hsqC, hNe] at h1
    apply Complex.ofReal_injective
    push_cast
    push_cast at h1
    refine h1.trans ?_
    simp only [pow_two]
  · have h1 := hcs (fun _ => 1) (fun _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hNe] at h1
    have h6 : ∀ k, (Nat.card G : ℂ) / ((Nat.card (A k) * e k : ℕ) : ℂ) *
        (Nat.card (A k) - 1) =
        Nat.card G * (Fintype.card (Quotient (orb (A k))) / Nat.card (A k)) := by
      intro k
      have h7 := ha0 k
      have h8 := he0 k
      have h9 : (Nat.card (A k) : ℂ) - 1 = Fintype.card (Quotient (orb (A k))) * e k := by
        rw [ha k]; push_cast; ring
      rw [h9]; push_cast; field_simp
    simp_rw [h6] at h1
    rw [← Finset.mul_sum] at h1
    apply Complex.ofReal_injective
    push_cast
    apply mul_left_cancel₀ hG0
    rw [mul_add, mul_one_div_cancel hG0, mul_one]
    exact h1

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro S _ _ _ hodd _ hloc hCA
  exact (OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.suzuki hodd hCA fun p hp hd P => (hloc p hp hd).1 P).elim

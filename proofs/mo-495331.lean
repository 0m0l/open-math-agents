import OMAStatements.S_mo_495331
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Finite

/-!
# MathOverflow 495331: Von Neumann regular rings with arbitrary left and right global dimensions

We resolve Guillerme C. Cruz's question (MathOverflow 495331, May 28, 2025) unconditionally in
ZFC: for every pair `n m : ℕ∞` satisfying `1 ≤ n` and `n ≤ m`, there exists a von Neumann regular
ring `R` (in `Type`, and more generally in every universe `Type u`) with
`rightGlobalDim R = n` and `leftGlobalDim R = m`, with no continuum-hypothesis assumption and
attaining Osofsky's sharp minimal cardinality bound `ℵ_d` for `(1, d + 1)`.

## Proof outline

1. **Monomial tensor-product algebras `Ad d` (`d : ℕ`).** Let `K_d = Frac(𝔽_2[t_x : x ∈ Ω_d])`
   with `#Ω_d = ℵ_d` (`char K_d = 2`). For each `0 ≤ j ≤ d`, let `#Ω_j = ℵ_j`, embed `Ω_j ↪ Ω_d`
   to obtain distinct nonzero parameters `t_{j, α} ∈ K_d`, and form the unital finite-rank algebra
   `T_j = K_d · 1 ⊕ (V ⊗_{K_d} W_j)` where `V = (ℕ →₀ K_d)` and `W_j` has basis consisting of the
   coordinate functionals `v_m*` (`m : ℕ`) and the Vandermonde functionals `φ_{j, α}(v_k) =
   t_{j, α}^k` (`α : Ω_j`). Set `Ad d = T_0 ⊗_{K_d} T_1 ⊗_{K_d} ⋯ ⊗_{K_d} T_d`, realized directly
   as a monomial basis algebra on `∀ j : Fin (d + 1), Option (ℕ × (ℕ ⊕ Ω_j))`.
2. **Von Neumann regularity and `rightGlobalDim (Ad d) = 1`.** Filtering `Ad d` by the `2^{d+1}`
   subsets `S ⊆ Fin (d + 1)` in nondecreasing order of cardinality, each stratum `F_S` has
   countable row basis `S → ℕ` and left-nondegenerate pairing (by Vandermonde invertibility), so
   `F_S` is non-unital von Neumann regular and a countable direct sum of simple right modules.
   Brown-McCoy lifting makes `Ad d` von Neumann regular, while every right ideal of `Ad d` is
   countably generated, hence projective; a non-principal augmentation ideal gives `r.gldim = 1`.
3. **Exact left global dimension `leftGlobalDim (Ad d) = d + 1`.** For the upper bound, induction
   along the partial tensor products `AlgR r d` (`0 ≤ r ≤ d + 1`, starting from the field `K_d`
   at `r = 0`) bounds `pd M ≤ r` via `0 → I M → M → M / I M → 0`, left projectivity of `I`, and a
   Morita equivalence `I M ≃ (ℕ →₀ e_0 M)`. For the lower bound, the characteristic-2 Koszul
   complex of the commuting idempotents `P_{j, α} = 1 ⊗ ⋯ ⊗ (v_0 ⊗ φ_{j, α}) ⊗ ⋯ ⊗ 1` resolves
   `M_d = Ad d / L_d` by projectives of length `d + 1` (via an explicit contracting homotopy), and
   its top differential `∂_{d+1} : Q_{d+1} ↪ Q_d` has no `Ad d`-linear retraction by
   Kuratowski's `(d + 1)`-dimensional free-set theorem on `(ℵ_0, ℵ_1, …, ℵ_d)`.
4. **Infinite left dimension and product-opposite assembly.** Joining the `𝔽_2`-algebras `Ad d`
   inside `Ainf = 𝔽_2 · 1 + ⨁_{d : ℕ} Ad d` preserves von Neumann regularity and countable
   generation of all right ideals (`r.gldim = 1`) while central idempotents force `l.gldim = ⊤`.
   Finally `R_{n, m} = A_m × (A_n)ᵐᵒᵖ` is von Neumann regular with `(r.gldim, l.gldim) = (n, m)`.
-/

section


namespace Mathoverflow495331

open CategoryTheory CategoryTheory.Abelian

universe u

/-- Universe-polymorphic von Neumann regularity: `∀ a : R, ∃ x : R, a * x * a = a`. -/
def IsVonNeumannRegular (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ x : R, a * x * a = a

/-- Universe-polymorphic left global dimension of `R : Type u` in `ℕ∞`, defined via `Ext.{u}` on
`ModuleCat.{u} R`. -/
noncomputable def leftGlobalDim (R : Type u) [Ring R] : ℕ∞ :=
  let _ : HasExt.{u} (ModuleCat.{u} R) := hasExt_of_enoughProjectives.{u} (ModuleCat.{u} R)
  ⨆ (M : ModuleCat.{u} R) (N : ModuleCat.{u} R) (k : ℕ) (_ : Nontrivial (Ext.{u} M N k)), (k : ℕ∞)

/-- Universe-polymorphic right global dimension of `R : Type u` in `ℕ∞`. -/
noncomputable def rightGlobalDim (R : Type u) [Ring R] : ℕ∞ :=
  leftGlobalDim.{u} Rᵐᵒᵖ

end Mathoverflow495331

end

namespace Mathoverflow495331.Proof

open CategoryTheory CategoryTheory.Abelian Cardinal
open Mathoverflow495331

universe u

/-! ### Section 1. Homological algebra, `Ext`, and global dimension toolkit -/

section Homological

/-- Canonical `HasExt.{u}` instance on `ModuleCat.{u} R` for `R : Type u`. -/
instance modHasExt (R : Type u) [Ring R] : HasExt.{u} (ModuleCat.{u} R) :=
  hasExt_of_enoughProjectives.{u} (ModuleCat.{u} R)

/-- Projective dimension at most `n` in `ModuleCat.{u} R`, stated directly via vanishing of
`Ext.{u}` in all degrees strictly above `n`. -/
def HasPDLE {R : Type u} [Ring R] (M : ModuleCat.{u} R) (n : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, n < k → ∀ (N : ModuleCat.{u} R), Subsingleton (Ext.{u} M N k)

lemma hasPDLE_iff {R : Type u} [Ring R] (M : ModuleCat.{u} R) (n : ℕ) :
    HasPDLE M n ↔
      ∀ ⦃k : ℕ⦄, n < k → ∀ (N : ModuleCat.{u} R) (e : Ext.{u} M N k), e = 0 :=
  ⟨fun h _ hk N e => (h hk N).elim e 0,
    fun h _ hk N => ⟨fun a b => (h hk N a).trans (h hk N b).symm⟩⟩

lemma hasPDLE_mono {R : Type u} [Ring R] {M : ModuleCat.{u} R} {m n : ℕ}
    (h : HasPDLE M m) (hmn : m ≤ n) : HasPDLE M n :=
  fun _ hk N => h (lt_of_le_of_lt hmn hk) N

lemma hasPDLE_zero_of_projective {R : Type u} [Ring R] (P : Type u)
    [AddCommGroup P] [Module R P] [Module.Projective R P] :
    HasPDLE (ModuleCat.of R P) 0 := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  rw [hasPDLE_iff]
  intro k hk N e
  obtain _ | k' := k
  · omega
  · have _ : Projective (ModuleCat.of R P) := inferInstance
    exact Ext.eq_zero_of_projective e

lemma projective_of_hasPDLE_zero {R : Type u} [Ring R] (P : Type u)
    [AddCommGroup P] [Module R P] (hP : HasPDLE (ModuleCat.of R P) 0) :
    Module.Projective R P := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  let K := LinearMap.ker f
  let S := ShortComplex.moduleCatMk (X₁ := K) (X₂ := P →₀ R) K.subtype f (by ext x; exact x.2)
  have hS : S.ShortExact :=
    { exact := (S.moduleCat_exact_iff_range_eq_ker).2 (Submodule.range_subtype K)
      mono_f := (ModuleCat.mono_iff_injective S.f).2 Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective S.g).2 hf }
  have hsub : Subsingleton (Ext.{u} (ModuleCat.of R P) (ModuleCat.of R K) 1) :=
    hP Nat.zero_lt_one (ModuleCat.of R K)
  have hz : (Ext.mk₀ (𝟙 (ModuleCat.of R P))).comp hS.extClass (zero_add 1) = 0 :=
    hsub.elim _ _
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R P) hS
    (Ext.mk₀ (𝟙 (ModuleCat.of R P))) (zero_add 1) hz
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
  refine ⟨φ.hom, ?_⟩
  have hcomp : φ ≫ S.g = 𝟙 (ModuleCat.of R P) := by
    apply Ext.homEquiv₀.symm.injective
    simp only [Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀] at hx₂ ⊢
    exact hx₂
  exact ModuleCat.hom_ext_iff.mp hcomp

lemma hasPDLE_of_retract {R : Type u} [Ring R]
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (i : A →ₗ[R] B) (r : B →ₗ[R] A) (hri : r.comp i = LinearMap.id)
    {n : ℕ} (hB : HasPDLE (ModuleCat.of R B) n) :
    HasPDLE (ModuleCat.of R A) n := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  rw [hasPDLE_iff] at hB ⊢
  intro k hk N e
  have hid : ModuleCat.ofHom i ≫ ModuleCat.ofHom r = 𝟙 (ModuleCat.of R A) :=
    ModuleCat.hom_ext hri
  rw [← e.mk₀_id_comp, ← hid, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hB hk N ((Ext.mk₀ (ModuleCat.ofHom r)).comp e (zero_add k)), Ext.comp_zero]

lemma hasPDLE_of_linearEquiv {R : Type u} [Ring R]
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) {n : ℕ} (hB : HasPDLE (ModuleCat.of R B) n) :
    HasPDLE (ModuleCat.of R A) n :=
  hasPDLE_of_retract e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply) hB

lemma shortExact_mk {R : Type u} [Ring R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    (ShortComplex.moduleCatMk f g
      (LinearMap.range_le_ker_iff.mp hfg.le)).ShortExact :=
  { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 hfg
    mono_f := (ModuleCat.mono_iff_injective _).2 hf
    epi_g := (ModuleCat.epi_iff_surjective _).2 hg }

lemma shortExact_submodule {R : Type u} [Ring R]
    {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    (ShortComplex.moduleCatMk N.subtype N.mkQ
      (LinearMap.range_le_ker_iff.mp
        (by rw [Submodule.range_subtype, Submodule.ker_mkQ]))).ShortExact :=
  shortExact_mk N.subtype N.mkQ Subtype.val_injective (Submodule.mkQ_surjective N)
    ((Submodule.range_subtype N).trans (Submodule.ker_mkQ N).symm)

lemma hasPDLE_ext_mid {R : Type u} [Ring R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {n : ℕ} (hA : HasPDLE (ModuleCat.of R A) n) (hC : HasPDLE (ModuleCat.of R C) n) :
    HasPDLE (ModuleCat.of R B) n := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  have hS := shortExact_mk f g hf hg hfg
  rw [hasPDLE_iff] at hA hC ⊢
  intro k hk N e
  obtain ⟨x₃, rfl⟩ := Ext.contravariant_sequence_exact₂ hS N e (hA hk N _)
  rw [hC hk N x₃]; exact Ext.comp_zero _ _ _ _ _

lemma hasPDLE_ext_right {R : Type u} [Ring R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {n : ℕ} (hA : HasPDLE (ModuleCat.of R A) n) (hB : HasPDLE (ModuleCat.of R B) (n + 1)) :
    HasPDLE (ModuleCat.of R C) (n + 1) := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  have hS := shortExact_mk f g hf hg hfg
  rw [hasPDLE_iff] at hA hB ⊢
  intro k hk N e
  obtain _ | k' := k
  · omega
  · obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N e (hB hk N _) (add_comm 1 k')
    rw [hA (by omega) N x₁]; exact Ext.comp_zero _ _ _ _ _

lemma hasPDLE_ext_left {R : Type u} [Ring R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {n : ℕ} (hB : HasPDLE (ModuleCat.of R B) n) (hC : HasPDLE (ModuleCat.of R C) (n + 1)) :
    HasPDLE (ModuleCat.of R A) n := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  have hS := shortExact_mk f g hf hg hfg
  rw [hasPDLE_iff] at hB hC ⊢
  intro k hk N e
  obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS N e (add_comm 1 k)
    (hC (Nat.add_lt_add_right hk 1) N _)
  rw [hB hk N x₂]; exact Ext.comp_zero _ _ _ _ _

lemma leftGlobalDim_le_of_forall_hasPDLE {R : Type u} [Ring R] (n : ℕ)
    (h : ∀ M : ModuleCat.{u} R, HasPDLE M n) :
    Mathoverflow495331.leftGlobalDim.{u} R ≤ (n : ℕ∞) := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  by_contra hlt
  have hnk : n < k := by
    have hlt' : (n : ℕ∞) < (k : ℕ∞) := not_le.mp hlt
    exact Nat.cast_lt.mp hlt'
  have hsub : Subsingleton (Ext.{u} M N k) := h M hnk N
  exact false_of_nontrivial_of_subsingleton (Ext.{u} M N k)

lemma le_leftGlobalDim_of_nontrivial {R : Type u} [Ring R]
    (M N : ModuleCat.{u} R) (k : ℕ)
    (h : @Nontrivial (@Ext.{u} (ModuleCat.{u} R) _ _ (modHasExt R) M N k)) :
    (k : ℕ∞) ≤ Mathoverflow495331.leftGlobalDim.{u} R := by
  unfold Mathoverflow495331.leftGlobalDim
  exact le_iSup_of_le M (le_iSup_of_le N (le_iSup_of_le k (le_iSup_of_le h le_rfl)))

lemma nontrivial_ext_one_of_nonsplit {R : Type u} [Ring R]
    {A P C : Type u} [AddCommGroup A] [AddCommGroup P] [AddCommGroup C]
    [Module R A] [Module R P] [Module R C]
    (f : A →ₗ[R] P) (g : P →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hns : ¬ ∃ s : P →ₗ[R] A, s.comp f = LinearMap.id) :
    @Nontrivial (@Ext.{u} (ModuleCat.{u} R) _ _ (modHasExt R)
      (ModuleCat.of R C) (ModuleCat.of R A) 1) := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  have hS := shortExact_mk f g hf hg hfg
  by_contra hnot
  have hsub : Subsingleton (Ext.{u} (ModuleCat.of R C) (ModuleCat.of R A) 1) :=
    not_nontrivial_iff_subsingleton.mp hnot
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R A)
    (Ext.mk₀ (𝟙 (ModuleCat.of R A))) (rfl : 1 + 0 = 1) (hsub.elim _ _)
  obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
  have hcomp : ModuleCat.ofHom f ≫ ψ = 𝟙 (ModuleCat.of R A) := by
    apply Ext.homEquiv₀.symm.injective
    simp only [Ext.homEquiv₀_symm_apply] at hx₂ ⊢
    exact (Ext.mk₀_comp_mk₀ _ _).symm.trans hx₂
  exact hns ⟨ψ.hom, ModuleCat.hom_ext_iff.mp hcomp⟩

lemma nontrivial_ext_succ_of_ses_proj {R : Type u} [Ring R]
    {A P C N : Type u} [AddCommGroup A] [AddCommGroup P] [AddCommGroup C] [AddCommGroup N]
    [Module R A] [Module R P] [Module R C] [Module R N] [Module.Projective R P]
    (f : A →ₗ[R] P) (g : P →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {k : ℕ} (hk : 1 ≤ k)
    (hnt : @Nontrivial (@Ext.{u} (ModuleCat.{u} R) _ _ (modHasExt R)
      (ModuleCat.of R A) (ModuleCat.of R N) k)) :
    @Nontrivial (@Ext.{u} (ModuleCat.{u} R) _ _ (modHasExt R)
      (ModuleCat.of R C) (ModuleCat.of R N) (1 + k)) := by
  let _ : HasExt.{u} (ModuleCat.{u} R) := modHasExt R
  have hS := shortExact_mk f g hf hg hfg
  obtain ⟨e, he⟩ := exists_ne (0 : Ext.{u} (ModuleCat.of R A) (ModuleCat.of R N) k)
  refine ⟨⟨hS.extClass.comp e rfl, 0, fun hz => he ?_⟩⟩
  obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R N) e rfl hz
  have hP := hasPDLE_zero_of_projective (R := R) P
  rw [(hP (by omega : 0 < k) (ModuleCat.of R N)).elim x₂ 0]; exact Ext.comp_zero _ _ _ _ _

/-! #### Kaplansky's theorem for left hereditary rings -/

/-- Every submodule of a free left module over a left hereditary ring is projective. -/
lemma projective_submodule_free_of_hereditary {R : Type u} [Ring R]
    (hher : ∀ I : Submodule R R, Module.Projective R I)
    (ι : Type u) (N : Submodule R (ι →₀ R)) :
    Module.Projective R N := by
  classical
  let ltRel : ι → ι → Prop := WellOrderingRel
  have hwf : IsWellFounded ι ltRel := inferInstance
  have hwo : IsWellOrder ι ltRel := inferInstance
  let fle : ι → Submodule R (ι →₀ R) := fun i =>
    { carrier := { x | ∀ j, x j ≠ 0 → ¬ ltRel i j }
      add_mem' := fun {a b} ha hb j hj => by
        by_cases h1 : a j = 0
        · rw [Finsupp.add_apply, h1, zero_add] at hj
          exact hb j hj
        · exact ha j h1
      zero_mem' := fun _ h => (h rfl).elim
      smul_mem' := fun r {a} ha j hj =>
        ha j fun h0 => hj (by rw [Finsupp.smul_apply, h0, smul_eq_mul, mul_zero]) }
  let flt : ι → Submodule R (ι →₀ R) := fun i =>
    { carrier := { x | ∀ j, x j ≠ 0 → ltRel j i }
      add_mem' := fun {a b} ha hb j hj => by
        by_cases h1 : a j = 0
        · rw [Finsupp.add_apply, h1, zero_add] at hj
          exact hb j hj
        · exact ha j h1
      zero_mem' := fun _ h => (h rfl).elim
      smul_mem' := fun r {a} ha j hj =>
        ha j fun h0 => hj (by rw [Finsupp.smul_apply, h0, smul_eq_mul, mul_zero]) }
  let Ni : ι → Submodule R (ι →₀ R) := fun i => N ⊓ fle i
  let evalI : ∀ i : ι, Ni i →ₗ[R] R := fun i =>
    (Finsupp.lapply i).comp (Ni i).subtype
  let Ii : ι → Submodule R R := fun i => LinearMap.range (evalI i)
  have hproj : ∀ i : ι, Module.Projective R (Ii i) := fun i => hher (Ii i)
  have hlift : ∀ i : ι, ∃ σ : Ii i →ₗ[R] Ni i,
      (evalI i).rangeRestrict.comp σ = LinearMap.id := fun i =>
    Module.projective_lifting_property (evalI i).rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict (evalI i))
  choose σ hσ using hlift
  have hσ_eval : ∀ (i : ι) (r : Ii i), ((σ i r).1 : ι →₀ R) i = r.1 := fun i r =>
    congr_arg Subtype.val (LinearMap.congr_fun (hσ i) r)
  let σN : ∀ i : ι, Ii i →ₗ[R] N := fun i =>
    { toFun := fun r => ⟨(σ i r).1, (σ i r).2.1⟩
      map_add' := fun a b => Subtype.ext (congr_arg (fun z => z.1) (map_add (σ i) a b))
      map_smul' := fun c a => Subtype.ext (congr_arg (fun z => z.1) (map_smul (σ i) c a)) }
  let Φ : (Π₀ i : ι, Ii i) →ₗ[R] N := DFinsupp.lsum ℕ σN
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ hfeq
    rw [← sub_eq_zero]
    set f := f₁ - f₂
    have hf : Φ f = 0 := by rw [map_sub, hfeq, sub_self]
    by_contra hne
    have hsup : f.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      ext i
      by_contra hfi
      have : i ∈ f.support := (DFinsupp.mem_support_toFun f i).mpr fun h => hfi (by rw [h]; rfl)
      rw [hemp] at this
      exact Finset.notMem_empty i this
    let S : Set ι := (f.support : Set ι)
    have hmax : ∃ m ∈ f.support, ∀ j ∈ f.support, ¬ ltRel m j := by
      refine Finset.induction_on f.support (fun h => (Finset.not_nonempty_empty h).elim)
        (fun a s _ ih _ => ?_) hsup
      by_cases hs : s.Nonempty
      · obtain ⟨m, hm, hms⟩ := ih hs
        by_cases hma : ltRel m a
        · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact irrefl_of ltRel _
          · exact fun haj => hms j hjs (IsTrans.trans m a j hma haj)
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact hma
          · exact hms j hjs
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨a, Finset.mem_singleton_self a, fun j hj =>
          by rw [Finset.mem_singleton.mp hj]; exact irrefl_of ltRel a⟩
    obtain ⟨m, hm, hmaxm⟩ := hmax
    have hfm : f m ≠ 0 := (DFinsupp.mem_support_toFun f m).mp hm
    have hval : ((Φ f).1 : ι →₀ R) m = 0 := by
      rw [LinearMap.mem_ker.mp hf]
      rfl
    have hsum : ((Φ f).1 : ι →₀ R) m = (f m).1 := by
      have hΦf : Φ f = f.sum (fun i r => σN i r) := by dsimp [Φ]; exact DFinsupp.sumAddHom_apply _ _
      rw [hΦf]
      have h1 : ((DFinsupp.sum f (fun i r => σN i r)).1 : ι →₀ R) m =
          ∑ i ∈ f.support, ((σN i (f i)).1 : ι →₀ R) m := by
        rw [DFinsupp.sum]
        have hcoe : (∑ i ∈ f.support, σN i (f i) : N).1 =
            ∑ i ∈ f.support, (σN i (f i)).1 := AddSubmonoidClass.coe_finsetSum _ _
        rw [hcoe, Finsupp.finsetSum_apply]
      rw [h1, Finset.sum_eq_single m]
      · exact hσ_eval m (f m)
      · intro i hi him
        by_contra hnz
        have hlt_mi : ltRel m i := by
          rcases trichotomous_of ltRel i m with h1 | h2 | h3
          · exact ((σ i (f i)).2.2 m hnz h1).elim
          · exact (him h2).elim
          · exact h3
        exact hmaxm i hi hlt_mi
      · intro hnm
        exact (hnm hm).elim
    apply hfm
    exact Subtype.ext (hsum.symm.trans hval)
  have hΦ_surj : Function.Surjective Φ := by
    have hstep : ∀ (i : ι) (x : N), x.1 ∈ flt i → x ∈ LinearMap.range Φ := by
      intro i
      refine hwf.wf.induction (C := fun i => ∀ x : N, x.1 ∈ flt i → x ∈ LinearMap.range Φ)
        i fun i ih x hxi => ?_
      by_cases hx0 : x = 0
      · rw [hx0]
        exact Submodule.zero_mem _
      · have hsup : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr
          (fun h => hx0 (Subtype.ext h))
        have hmax : ∃ m ∈ x.1.support, ∀ j ∈ x.1.support, ¬ ltRel m j := by
          refine Finset.induction_on x.1.support (fun h => (Finset.not_nonempty_empty h).elim)
            (fun a s _ ih _ => ?_) hsup
          by_cases hs : s.Nonempty
          · obtain ⟨m, hm, hms⟩ := ih hs
            by_cases hma : ltRel m a
            · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact irrefl_of ltRel _
              · exact fun haj => hms j hjs (IsTrans.trans m a j hma haj)
            · refine ⟨m, Finset.mem_insert_of_mem hm, fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact hma
              · exact hms j hjs
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
            exact ⟨a, Finset.mem_singleton_self a, fun j hj =>
              by rw [Finset.mem_singleton.mp hj]; exact irrefl_of ltRel a⟩
        obtain ⟨m, hm, hmaxm⟩ := hmax
        have hmi : ltRel m i := hxi m (Finsupp.mem_support_iff.mp hm)
        have hxle : x.1 ∈ fle m := fun j hj => hmaxm j (Finsupp.mem_support_iff.mpr hj)
        have hxm_mem : x.1 m ∈ Ii m := ⟨⟨x.1, x.2, hxle⟩, rfl⟩
        let r : Ii m := ⟨x.1 m, hxm_mem⟩
        let y : N := x - σN m r
        have hylt : y.1 ∈ flt m := by
          intro j hj
          have hnot : ¬ ltRel m j := by
            intro hmj
            apply hj
            change x.1 j - (σ m r).1 j = 0
            have h1 : x.1 j = 0 := by
              by_contra hnz
              exact hxle j hnz hmj
            have h2 : (σ m r).1 j = 0 := by
              by_contra hnz
              exact (σ m r).2.2 j hnz hmj
            rw [h1, h2, sub_self]
          have hne_jm : j ≠ m := by
            intro hjm; apply hj
            have hsub_j : y.1 j = x.1 j - (σ m r).1 j := rfl
            have hrm : x.1 m = (σ m r).1 m := (hσ_eval m r).symm
            rw [hsub_j, hjm, hrm, sub_self]
          rcases trichotomous_of ltRel j m with h1 | h2 | h3
          · exact h1
          · exact (hne_jm h2).elim
          · exact (hnot h3).elim
        have hy_mem : y ∈ LinearMap.range Φ := ih m hmi y hylt
        have hσ_mem : σN m r ∈ LinearMap.range Φ :=
          ⟨DFinsupp.single m r, by simp [Φ]⟩
        have hxeq : x = y + σN m r := Subtype.ext (sub_add_cancel x.1 (σN m r).1).symm
        rw [hxeq]
        exact Submodule.add_mem _ hy_mem hσ_mem
    intro x
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [map_zero, hx0]⟩
    · have hsup : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr
        (fun h => hx0 (Subtype.ext h))
      have hmax : ∃ m ∈ x.1.support, ∀ j ∈ x.1.support, ¬ ltRel m j := by
        refine Finset.induction_on x.1.support (fun h => (Finset.not_nonempty_empty h).elim)
          (fun a s _ ih _ => ?_) hsup
        by_cases hs : s.Nonempty
        · obtain ⟨m, hm, hms⟩ := ih hs
          by_cases hma : ltRel m a
          · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · exact irrefl_of ltRel _
            · exact fun haj => hms j hjs (IsTrans.trans m a j hma haj)
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun j hj => ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · exact hma
            · exact hms j hjs
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          exact ⟨a, Finset.mem_singleton_self a, fun j hj =>
            by rw [Finset.mem_singleton.mp hj]; exact irrefl_of ltRel a⟩
      obtain ⟨m, hm, hmaxm⟩ := hmax
      have hxle : x.1 ∈ fle m := fun j hj => hmaxm j (Finsupp.mem_support_iff.mpr hj)
      let r : Ii m := ⟨x.1 m, ⟨⟨x.1, x.2, hxle⟩, rfl⟩⟩
      let y : N := x - σN m r
      have hylt : y.1 ∈ flt m := by
        intro j hj
        have hnot : ¬ ltRel m j := by
          intro hmj
          apply hj
          change x.1 j - (σ m r).1 j = 0
          have h1 : x.1 j = 0 := by
            by_contra hnz; exact hxle j hnz hmj
          have h2 : (σ m r).1 j = 0 := by
            by_contra hnz; exact (σ m r).2.2 j hnz hmj
          rw [h1, h2, sub_self]
        have hne_jm : j ≠ m := by
          intro hjm; apply hj
          have hsub_j : y.1 j = x.1 j - (σ m r).1 j := rfl
          have hrm : x.1 m = (σ m r).1 m := (hσ_eval m r).symm
          rw [hsub_j, hjm, hrm, sub_self]
        rcases trichotomous_of ltRel j m with h1 | h2 | h3
        · exact h1
        · exact (hne_jm h2).elim
        · exact (hnot h3).elim
      obtain ⟨fy, hfy⟩ := hstep m y hylt
      refine ⟨fy + DFinsupp.single m r, ?_⟩
      rw [map_add, hfy]
      have hs : Φ (DFinsupp.single m r) = σN m r := by simp [Φ]
      rw [hs]
      exact Subtype.ext (sub_add_cancel x.1 (σN m r).1)
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

lemma leftGlobalDim_le_one_of_hereditary {R : Type u} [Ring R]
    (hher : ∀ I : Submodule R R, Module.Projective R I) :
    Mathoverflow495331.leftGlobalDim.{u} R ≤ 1 := by
  refine leftGlobalDim_le_of_forall_hasPDLE 1 fun M => ?_
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hπ : Function.Surjective π :=
    Finsupp.linearCombination_surjective R Function.surjective_id
  let K := LinearMap.ker π
  have _ : Module.Projective R K := projective_submodule_free_of_hereditary hher M K
  exact hasPDLE_ext_right K.subtype π Subtype.val_injective hπ (Submodule.range_subtype K)
    (hasPDLE_zero_of_projective K)
    (hasPDLE_mono (hasPDLE_zero_of_projective (M →₀ R)) (Nat.zero_le 1))

/-! #### Countably generated ideals over von Neumann regular rings -/

/-- Left ideal generated by a single element `e : R`, i.e. `R * e`. -/
def leftIdealOf (R : Type u) [Ring R] (e : R) : Submodule R R :=
  LinearMap.range (LinearMap.mulRight R e)

lemma mem_leftIdealOf {R : Type u} [Ring R] {e x : R} :
    x ∈ leftIdealOf R e ↔ ∃ r : R, r * e = x := Iff.rfl

lemma mem_leftIdealOf_iff_mul_eq {R : Type u} [Ring R] {e x : R} (he : e * e = e) :
    x ∈ leftIdealOf R e ↔ x * e = x := by
  constructor
  · rintro ⟨r, rfl⟩
    change r * e * e = r * e
    rw [mul_assoc, he]
  · intro h
    exact ⟨x, h⟩

lemma projective_leftIdealOf_idempotent {R : Type u} [Ring R] (e : R) (he : e * e = e) :
    Module.Projective R (leftIdealOf R e) := by
  let r : R →ₗ[R] leftIdealOf R e := (LinearMap.mulRight R e).rangeRestrict
  refine Module.Projective.of_split (leftIdealOf R e).subtype r ?_
  ext x
  exact (mem_leftIdealOf_iff_mul_eq he).mp x.2

/-- Every countably generated left ideal of a von Neumann regular ring is projective. -/
lemma projective_of_countably_gen_leftIdeal {R : Type u} [Ring R]
    (hvnr : Mathoverflow495331.IsVonNeumannRegular R)
    (I : Submodule R R)
    (hcg : ∃ a : ℕ → R, (∀ n, a n ∈ I) ∧ ∀ x ∈ I, x ∈ Submodule.span R (Set.range a)) :
    Module.Projective R I := by
  classical
  obtain ⟨a, haI, hspan⟩ := hcg
  choose v hv using hvnr
  let step : R → ℕ → R × R := fun f n =>
    let b := a n * (1 - f)
    let e := v b * b
    (f + e - f * e, e)
  let fe : ℕ → R × R := fun n =>
    Nat.rec ((0 : R), (0 : R)) (fun k p => step p.1 k) n
  let f : ℕ → R := fun n => (fe n).1
  let e : ℕ → R := fun n => (step (f n) n).2
  have hf_succ : ∀ n, f (n + 1) = f n + e n - f n * e n := fun _ => rfl
  have he_idem : ∀ n, e n * e n = e n := by
    intro n
    dsimp only [e, step]
    rw [mul_assoc (v _), ← mul_assoc (a n * (1 - f n)), hv]
  have hef_zero : ∀ n, f n * f n = f n → e n * f n = 0 := by
    intro n hfn
    dsimp only [e, step]
    rw [mul_assoc, mul_assoc, sub_mul, one_mul, hfn, sub_self, mul_zero, mul_zero]
  have hf_idem : ∀ n, f n * f n = f n := by
    intro n
    induction n with
    | zero => change (0 : R) * 0 = 0; rw [mul_zero]
    | succ n ih =>
      have hefn := hef_zero n ih
      have hen := he_idem n
      rw [hf_succ]
      have h1 : (f n + e n - f n * e n) * f n = f n := by
        rw [sub_mul, add_mul, ih, hefn, mul_assoc, hefn, mul_zero, add_zero, sub_zero]
      have h2 : (f n + e n - f n * e n) * e n = e n := by
        rw [sub_mul, add_mul, hen, mul_assoc, hen, add_comm (f n * e n), add_sub_cancel_right]
      have h3 : (f n + e n - f n * e n) * (f n * e n) = f n * e n := by
        rw [← mul_assoc, h1]
      rw [mul_sub, mul_add, h1, h2, h3]
  have hfI : ∀ n, f n ∈ I := by
    intro n
    induction n with
    | zero => exact I.zero_mem
    | succ n ih =>
      have heI : e n ∈ I := by
        dsimp only [e, step]
        rw [mul_sub, mul_one]
        exact I.smul_mem (v _) (I.sub_mem (haI n) (I.smul_mem (a n) ih))
      rw [hf_succ]
      exact I.sub_mem (I.add_mem ih heI) (I.smul_mem (f n) heI)
  have heI : ∀ n, e n ∈ I := by
    intro n
    dsimp only [e, step]
    rw [mul_sub, mul_one]
    exact I.smul_mem (v _) (I.sub_mem (haI n) (I.smul_mem (a n) (hfI n)))
  have hfe_le : ∀ k n, k < n → e k * f n = e k := by
    intro k n hkn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hf_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
      · have ih' := ih hlt
        rw [mul_sub, mul_add, ih', ← mul_assoc (e k) (f n) (e n), ih', add_sub_cancel_right]
      · have hefn := hef_zero k (hf_idem k)
        have hek := he_idem k
        rw [mul_sub, mul_add, hefn, hek, zero_add, ← mul_assoc, hefn, zero_mul, sub_zero]
  have han_span : ∀ n, a n ∈ Submodule.span R (Set.range fun k : Fin (n + 1) => e k.val) := by
    have hf_span : ∀ m, f m ∈ Submodule.span R (Set.range fun k : Fin m => e k.val) := by
      intro m
      induction m with
      | zero => exact Submodule.zero_mem _
      | succ m ih =>
        let sub := Submodule.span R (Set.range fun k : Fin (m + 1) => e k.val)
        have hfm : f m ∈ sub := Submodule.span_mono
          (by rintro _ ⟨k, rfl⟩; exact ⟨k.castSucc, rfl⟩) ih
        have hem : e m ∈ sub := Submodule.subset_span ⟨Fin.last m, rfl⟩
        rw [hf_succ]
        exact sub.sub_mem (sub.add_mem hfm hem) (sub.smul_mem (f m) hem)
    intro n
    let sub := Submodule.span R (Set.range fun k : Fin (n + 1) => e k.val)
    have hbn : a n * (1 - f n) = a n * (1 - f n) * e n := by
      dsimp only [e, step]
      rw [← mul_assoc, hv]
    have h1 : a n * (1 - f n) ∈ sub := by
      rw [hbn]
      exact sub.smul_mem _ (Submodule.subset_span ⟨Fin.last n, rfl⟩)
    have h2 : a n * f n ∈ sub := sub.smul_mem (a n) (Submodule.span_mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨k.castSucc, rfl⟩) (hf_span n))
    have h3 : a n = a n * (1 - f n) + a n * f n := by
      rw [mul_sub, mul_one, sub_add_cancel]
    rw [h3]
    exact sub.add_mem h1 h2
  have _ : ∀ n : ℕ, Module.Projective R (leftIdealOf R (e n)) :=
    fun n => projective_leftIdealOf_idempotent (e n) (he_idem n)
  let ιn : ∀ n : ℕ, leftIdealOf R (e n) →ₗ[R] I := fun n =>
    { toFun := fun x => ⟨x.1, by
        obtain ⟨r, hr⟩ := x.2
        rw [← hr]
        exact I.smul_mem r (heI n)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : (Π₀ n : ℕ, leftIdealOf R (e n)) →ₗ[R] I := DFinsupp.lsum ℕ ιn
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    by_contra hne
    have hsup : g.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      ext n
      by_contra hgn
      have : n ∈ g.support := (DFinsupp.mem_support_toFun g n).mpr fun h => hgn (by rw [h]; rfl)
      rw [hemp] at this
      exact Finset.notMem_empty n this
    let m := g.support.max' hsup
    have hm : m ∈ g.support := Finset.max'_mem g.support hsup
    have hgm : g m ≠ 0 := (DFinsupp.mem_support_toFun g m).mp hm
    have hsum0 : (∑ n ∈ g.support, (g n).1 : R) = 0 := by
      have h0 : (Φ g : I).1 = 0 := by rw [LinearMap.mem_ker.mp hg]; rfl
      rw [← h0]
      have hΦg : Φ g = g.sum (fun n x => ιn n x) := by dsimp [Φ]; exact DFinsupp.sumAddHom_apply _ _
      rw [hΦg, DFinsupp.sum]
      exact (Submodule.coe_sum I (fun n => ιn n (g n)) g.support).symm
    have hmul : (∑ n ∈ g.support, (g n).1) * (1 - f m) = (g m).1 := by
      rw [Finset.sum_mul, Finset.sum_eq_single m]
      · obtain ⟨r, hr⟩ := (g m).2
        change r * e m = (g m).1 at hr
        rw [← hr, mul_sub, mul_one, mul_assoc, hef_zero m (hf_idem m), mul_zero, sub_zero]
      · intro k hk hkm
        have hlt : k < m := lt_of_le_of_ne (Finset.le_max' g.support k hk) hkm
        obtain ⟨r, hr⟩ := (g k).2
        change r * e k = (g k).1 at hr
        rw [← hr, mul_sub, mul_one, mul_assoc, hfe_le k m hlt, sub_self]
      · intro hnm; exact (hnm hm).elim
    rw [hsum0, zero_mul] at hmul
    exact hgm (Subtype.ext hmul.symm)
  have hΦ_surj : Function.Surjective Φ := by
    have he_mem : ∀ k, (⟨e k, heI k⟩ : I) ∈ LinearMap.range Φ := fun k =>
      ⟨DFinsupp.single k ⟨e k, ⟨1, one_mul _⟩⟩, by ext; simp [Φ, ιn]⟩
    have ha_mem : ∀ n, a n ∈ Submodule.map I.subtype (LinearMap.range Φ) := by
      intro n
      refine Submodule.span_le.mpr ?_ (han_span n)
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨e k.val, heI k.val⟩, he_mem k.val, rfl⟩
    intro x
    have hx : x.1 ∈ Submodule.map I.subtype (LinearMap.range Φ) := by
      refine Submodule.span_le.mpr ?_ (hspan x.1 x.2)
      rintro _ ⟨n, rfl⟩
      exact ha_mem n
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨g, Subtype.ext hyx⟩
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

lemma isVNR_mulOpposite {R : Type u} [Ring R]
    (h : Mathoverflow495331.IsVonNeumannRegular R) :
    Mathoverflow495331.IsVonNeumannRegular Rᵐᵒᵖ := by
  intro a
  obtain ⟨x, hx⟩ := h a.unop
  refine ⟨MulOpposite.op x, ?_⟩
  apply MulOpposite.unop_injective
  simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using hx

/-- A right ideal of `R`, represented as a left ideal of `Rᵐᵒᵖ`, being countably generated. -/
def AllRightIdealsCountablyGen (R : Type u) [Ring R] : Prop :=
  ∀ I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
    ∃ a : ℕ → Rᵐᵒᵖ, (∀ n, a n ∈ I) ∧ ∀ x ∈ I, x ∈ Submodule.span Rᵐᵒᵖ (Set.range a)

lemma rightGlobalDim_eq_one_of_countably_gen {R : Type u} [Ring R]
    (hvnr : Mathoverflow495331.IsVonNeumannRegular R)
    (hcg : AllRightIdealsCountablyGen R)
    (hnp : ∃ I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, ¬ ∃ a ∈ I, ∀ x ∈ I, ∃ r : Rᵐᵒᵖ, r * a = x) :
    Mathoverflow495331.rightGlobalDim.{u} R = 1 := by
  have hle : Mathoverflow495331.rightGlobalDim.{u} R ≤ 1 :=
    leftGlobalDim_le_one_of_hereditary fun I =>
      projective_of_countably_gen_leftIdeal (isVNR_mulOpposite hvnr) I (hcg I)
  obtain ⟨I, hI⟩ := hnp
  have hnt := nontrivial_ext_one_of_nonsplit I.subtype I.mkQ
    Subtype.val_injective (Submodule.mkQ_surjective I)
    ((Submodule.range_subtype I).trans (Submodule.ker_mkQ I).symm)
    (by
      rintro ⟨s, hs⟩
      refine hI ⟨(s 1).1, (s 1).2, fun x hx => ⟨x, ?_⟩⟩
      have h1 : s x = x • s 1 := by
        conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul]
      have h2 : (s x).1 = x :=
        congr_arg Subtype.val (LinearMap.congr_fun hs ⟨x, hx⟩)
      have h3 : (x • s 1).1 = x * (s 1).1 := rfl
      rw [h1] at h2
      exact h3.symm.trans h2)
  have hge : (1 : ℕ∞) ≤ Mathoverflow495331.rightGlobalDim.{u} R :=
    le_leftGlobalDim_of_nontrivial _ _ 1 hnt
  exact le_antisymm hle hge

/-! #### Restriction of scalars, ring equivalences, opposite rings, and products -/

/-- Pullback of a left `S`-module along a ring homomorphism `φ : R →+* S`, packaged as a fresh
type copy in `Type u`. -/
structure RestrictMod {R S : Type u} [Ring R] [Ring S] (_φ : R →+* S) (M : Type u) where
  val : M

section RestrictInstances

variable {R S : Type u} [Ring R] [Ring S] (φ : R →+* S) (M : Type u)
  [AddCommGroup M] [Module S M]

instance : AddCommGroup (RestrictMod φ M) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc _ _ _ := congr_arg RestrictMod.mk (add_assoc _ _ _)
  zero_add _ := congr_arg RestrictMod.mk (zero_add _)
  add_zero _ := congr_arg RestrictMod.mk (add_zero _)
  neg_add_cancel _ := congr_arg RestrictMod.mk (neg_add_cancel _)
  add_comm _ _ := congr_arg RestrictMod.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congr_arg RestrictMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congr_arg RestrictMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congr_arg RestrictMod.mk (succ_nsmul _ _)
  zsmul_zero' _ := congr_arg RestrictMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congr_arg RestrictMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congr_arg RestrictMod.mk (SubNegMonoid.zsmul_neg' _ _)

instance : Module R (RestrictMod φ M) where
  smul r a := ⟨φ r • a.val⟩
  one_smul a := congr_arg RestrictMod.mk (by rw [map_one, one_smul])
  mul_smul r₁ r₂ a := congr_arg RestrictMod.mk (by
    change φ (r₁ * r₂) • a.val = φ r₁ • (φ r₂ • a.val); rw [map_mul, mul_smul])
  smul_zero r := congr_arg RestrictMod.mk (smul_zero _)
  smul_add r a b := congr_arg RestrictMod.mk (smul_add _ _ _)
  add_smul r₁ r₂ a := congr_arg RestrictMod.mk (by
    change φ (r₁ + r₂) • a.val = φ r₁ • a.val + φ r₂ • a.val; rw [map_add, add_smul])
  zero_smul a := congr_arg RestrictMod.mk (by rw [map_zero, zero_smul])

/-- Pullback of an `S`-linear map along `φ : R →+* S`. -/
def restrictMap {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M →ₗ[S] N) : RestrictMod φ M →ₗ[R] RestrictMod φ N where
  toFun a := ⟨f a.val⟩
  map_add' a b := congr_arg RestrictMod.mk (map_add f a.val b.val)
  map_smul' r a := congr_arg RestrictMod.mk (map_smul f (φ r) a.val)

lemma restrictMap_comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module S A] [Module S B] [Module S C] (g : B →ₗ[S] C) (f : A →ₗ[S] B) :
    (restrictMap φ g).comp (restrictMap φ f) = restrictMap φ (g.comp f) := rfl

lemma restrictMap_id : restrictMap φ (LinearMap.id : M →ₗ[S] M) = LinearMap.id := rfl

noncomputable def restrictMod_finsupp (α : Type u) :
    RestrictMod φ (α →₀ S) ≃ₗ[R] (α →₀ RestrictMod φ S) where
  toFun x := x.val.mapRange (fun s => (⟨s⟩ : RestrictMod φ S)) rfl
  invFun f := ⟨f.mapRange (fun a => a.val) rfl⟩
  left_inv x := by
    cases x
    apply congr_arg RestrictMod.mk
    ext i
    rfl
  right_inv f := by
    ext i
    rfl
  map_add' a b := by
    ext i
    rfl
  map_smul' r a := by
    ext i
    change (⟨φ r * a.val i⟩ : RestrictMod φ S) = ⟨φ r * a.val i⟩
    rfl

end RestrictInstances

/-- If `φ : R →+* S` is surjective and `e : R` is an idempotent such that `φ e = 1` and
`∀ r, φ (r * e) = φ r` with `ker φ = {r | r * e = 0}`, then `RestrictMod φ S` is projective
over `R`, and for every `S`-module `M`, `Ext^k_S(M, N) ≠ 0` implies
`Ext^k_R(RestrictMod φ M, RestrictMod φ N) ≠ 0`. -/
lemma projective_restrict_of_central_idem {R S : Type u} [Ring R] [Ring S]
    (φ : R →+* S) (hsurj : Function.Surjective φ)
    (e : R) (he : e * e = e) (hφe : φ e = 1)
    (hker : ∀ r : R, φ r = 0 → r * e = 0) :
    ∀ (P : Type u) [AddCommGroup P] [Module S P] [Module.Projective S P],
      Module.Projective R (RestrictMod φ P) := by
  have hS : Module.Projective R (RestrictMod φ S) := by
    have _ : Module.Projective R (leftIdealOf R e) := projective_leftIdealOf_idempotent e he
    let eqv : leftIdealOf R e ≃ₗ[R] RestrictMod φ S :=
      { toFun := fun x => ⟨φ x.1⟩
        invFun := fun s => ⟨(Function.surjInv hsurj s.val) * e, ⟨_, rfl⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          have h1 : φ (Function.surjInv hsurj (φ x.1) - x.1) = 0 := by
            rw [map_sub, Function.surjInv_eq hsurj, sub_self]
          have h2 := hker _ h1
          rw [sub_mul, (mem_leftIdealOf_iff_mul_eq he).mp x.2, sub_eq_zero] at h2
          exact h2
        right_inv := fun s => by
          cases s
          apply congr_arg RestrictMod.mk
          rw [map_mul, hφe, mul_one, Function.surjInv_eq hsurj]
        map_add' := fun a b => congr_arg RestrictMod.mk (map_add φ a.1 b.1)
        map_smul' := fun r a => congr_arg RestrictMod.mk (map_mul φ r a.1) }
    exact Module.Projective.of_equiv' eqv
  classical
  intro P _ _ hP
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  have _ : Module.Projective R (P →₀ RestrictMod φ S) :=
    Module.Projective.of_equiv' (finsuppLequivDFinsupp R).symm
  have _ : Module.Projective R (RestrictMod φ (P →₀ S)) :=
    Module.Projective.of_equiv' (restrictMod_finsupp φ P).symm
  exact Module.Projective.of_split (restrictMap φ s)
    (restrictMap φ (Finsupp.linearCombination S id))
    (by rw [restrictMap_comp, hs, restrictMap_id])

/-- A surjective ring homomorphism `φ : R →+* S` cut out by an idempotent `e` yields an
exact, fully faithful, projective-preserving functor, hence `leftGlobalDim S ≤ leftGlobalDim R`. -/
lemma leftGlobalDim_le_of_central_idem {R S : Type u} [Ring R] [Ring S]
    (φ : R →+* S) (hsurj : Function.Surjective φ)
    (e : R) (he : e * e = e) (hφe : φ e = 1)
    (hker : ∀ r : R, φ r = 0 → r * e = 0) :
    Mathoverflow495331.leftGlobalDim.{u} S ≤ Mathoverflow495331.leftGlobalDim.{u} R := by
  have hproj := projective_restrict_of_central_idem φ hsurj e he hφe hker
  have hpres : ∀ (k : ℕ), 1 ≤ k →
      ∀ (M N : ModuleCat.{u} S),
        @Nontrivial (@Ext.{u} (ModuleCat.{u} S) _ _ (modHasExt S) M N k) →
        @Nontrivial (@Ext.{u} (ModuleCat.{u} R) _ _ (modHasExt R)
          (ModuleCat.of R (RestrictMod φ M)) (ModuleCat.of R (RestrictMod φ N)) k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      intro M N hnt
      let π : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
      have hπ : Function.Surjective π :=
        Finsupp.linearCombination_surjective S Function.surjective_id
      let K := LinearMap.ker π
      have hS := shortExact_mk (A := K) K.subtype π Subtype.val_injective hπ
        (Submodule.range_subtype K)
      rcases k' with _ | k''
      · by_contra hnotR
        have hsubR : Subsingleton (Ext.{u} (ModuleCat.of R (RestrictMod φ M))
            (ModuleCat.of R (RestrictMod φ N)) 1) := not_nontrivial_iff_subsingleton.mp hnotR
        obtain ⟨z, hz⟩ := exists_ne (0 : Ext.{u} M N 1)
        apply hz
        have _ : Projective (ModuleCat.of S (M →₀ S)) := inferInstance
        obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N z
          (Ext.eq_zero_of_projective (P := ModuleCat.of S (M →₀ S)) _) (rfl : 1 + 0 = 1)
        obtain ⟨fK, rfl⟩ := Ext.homEquiv₀.symm.surjective x₁
        have hSR := shortExact_mk (R := R) (A := RestrictMod φ K)
          (B := RestrictMod φ (M →₀ S)) (C := RestrictMod φ M)
          (restrictMap (M := K) (N := M →₀ S) φ K.subtype) (restrictMap φ π)
          (fun ⟨_⟩ ⟨_⟩ hab => congr_arg RestrictMod.mk
            (Subtype.ext (congr_arg RestrictMod.val hab)))
          (fun m => let ⟨x, hx⟩ := hπ m.val; ⟨⟨x⟩, congr_arg RestrictMod.mk hx⟩)
          (by
            ext x
            simp only [LinearMap.mem_range, LinearMap.mem_ker]
            constructor
            · rintro ⟨a, rfl⟩
              exact congr_arg RestrictMod.mk a.val.2
            · intro hx
              exact ⟨⟨⟨x.val, congr_arg RestrictMod.val hx⟩⟩, rfl⟩)
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hSR
          (ModuleCat.of R (RestrictMod φ N)) (Ext.mk₀ (ModuleCat.ofHom (restrictMap φ fK.hom)))
          (rfl : 1 + 0 = 1) (hsubR.elim _ _)
        obtain ⟨gR, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
        have hgR : ModuleCat.ofHom (restrictMap (M := K) (N := M →₀ S) φ K.subtype) ≫ gR =
            ModuleCat.ofHom (restrictMap φ fK.hom) := by
          apply Ext.homEquiv₀.symm.injective
          simp only [Ext.homEquiv₀_symm_apply] at hx₂ ⊢
          exact (Ext.mk₀_comp_mk₀ _ _).symm.trans hx₂
        let gS : (M →₀ S) →ₗ[S] N :=
          { toFun := fun x => (gR.hom ⟨x⟩).val
            map_add' := fun x y => congr_arg RestrictMod.val (map_add gR.hom ⟨x⟩ ⟨y⟩)
            map_smul' := fun c x => by
              obtain ⟨r, rfl⟩ := hsurj c
              exact congr_arg RestrictMod.val (map_smul gR.hom r ⟨x⟩) }
        have hfac : ModuleCat.ofHom K.subtype ≫ ModuleCat.ofHom gS = fK :=
          ModuleCat.hom_ext (LinearMap.ext fun a =>
            congr_arg RestrictMod.val (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgR) ⟨a⟩))
        let S0 := ShortComplex.moduleCatMk (X₁ := K) (X₂ := M →₀ S) K.subtype π
          (by ext x; exact LinearMap.mem_ker.mp x.2)
        let gMor : S0.X₂ ⟶ N := ModuleCat.ofHom gS
        have h1 : Ext.homEquiv₀.symm fK =
            (Ext.mk₀ S0.f).comp (Ext.mk₀ gMor) (zero_add 0) := by
          rw [Ext.homEquiv₀_symm_apply]
          exact (congr_arg Ext.mk₀ hfac.symm).trans (Ext.mk₀_comp_mk₀ S0.f gMor).symm
        have h2 : hS.extClass.comp (Ext.mk₀ S0.f) (add_zero 1) = 0 := hS.extClass_comp
        calc hS.extClass.comp (Ext.homEquiv₀.symm fK) (add_zero 1)
            = hS.extClass.comp ((Ext.mk₀ S0.f).comp (Ext.mk₀ gMor) (zero_add 0))
                (add_zero 1) := by rw [h1]
          _ = (hS.extClass.comp (Ext.mk₀ S0.f) (add_zero 1)).comp
                (Ext.mk₀ gMor) (add_zero 1) :=
              (Ext.comp_assoc_of_second_deg_zero hS.extClass (Ext.mk₀ S0.f)
                (Ext.mk₀ gMor) (add_zero 1)).symm
          _ = 0 := by rw [h2]; exact Ext.zero_comp _ _ _ _ _
      · have hntK : @Nontrivial (@Ext.{u} (ModuleCat.{u} S) _ _ (modHasExt S)
            (ModuleCat.of S K) N (k'' + 1)) := by
          let _ : HasExt.{u} (ModuleCat.{u} S) := modHasExt S
          obtain ⟨z, hz⟩ := exists_ne (0 : Ext.{u} M N (k'' + 2))
          have _ : Projective (ModuleCat.of S (M →₀ S)) := inferInstance
          obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N z
            (Ext.eq_zero_of_projective (P := ModuleCat.of S (M →₀ S)) _) (add_comm 1 (k'' + 1))
          exact ⟨⟨x₁, 0, fun h0 => hz (by rw [h0]; exact Ext.comp_zero _ _ _ _ _)⟩⟩
        have hntKR := ih (Nat.succ_pos k'') (ModuleCat.of S K) N hntK
        have _ : Module.Projective R (RestrictMod φ (M →₀ S)) := hproj (M →₀ S)
        have hres := nontrivial_ext_succ_of_ses_proj (A := RestrictMod φ K)
          (P := RestrictMod φ (M →₀ S)) (C := RestrictMod φ M) (N := RestrictMod φ N)
          (restrictMap (M := K) (N := M →₀ S) φ K.subtype) (restrictMap φ π)
          (fun ⟨_⟩ ⟨_⟩ hab => congr_arg RestrictMod.mk
            (Subtype.ext (congr_arg RestrictMod.val hab)))
          (fun m => let ⟨x, hx⟩ := hπ m.val; ⟨⟨x⟩, congr_arg RestrictMod.mk hx⟩)
          (by
            ext x
            simp only [LinearMap.mem_range, LinearMap.mem_ker]
            exact ⟨fun ⟨a, ha⟩ => ha ▸ congr_arg RestrictMod.mk a.val.2,
              fun hx => ⟨⟨⟨x.val, congr_arg RestrictMod.val hx⟩⟩, rfl⟩⟩)
          (Nat.succ_pos k'') hntKR
        rwa [Nat.add_comm 1 (k'' + 1)] at hres
  let _ : HasExt.{u} (ModuleCat.{u} S) := modHasExt S
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  rcases k with _ | k'
  · exact bot_le
  · exact le_leftGlobalDim_of_nontrivial _ _ (k' + 1) (hpres (k' + 1) (Nat.succ_pos k') M N hnt)

lemma hasPDLE_restrict_of_central_idem {R S : Type u} [Ring R] [Ring S]
    (φ : R →+* S) (hsurj : Function.Surjective φ)
    (e : R) (he : e * e = e) (hφe : φ e = 1)
    (hker : ∀ r : R, φ r = 0 → r * e = 0) :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module S M],
      HasPDLE (ModuleCat.of S M) n → HasPDLE (ModuleCat.of R (RestrictMod φ M)) n := by
  have hproj := projective_restrict_of_central_idem φ hsurj e he hφe hker
  intro n
  induction n with
  | zero =>
    intro M _ _ hM
    have _ : Module.Projective S M := projective_of_hasPDLE_zero M hM
    have _ : Module.Projective R (RestrictMod φ M) := hproj M
    exact hasPDLE_zero_of_projective (RestrictMod φ M)
  | succ n ih =>
    intro M _ _ hM
    let π : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
    have hπ : Function.Surjective π :=
      Finsupp.linearCombination_surjective S Function.surjective_id
    let K := LinearMap.ker π
    have hK : HasPDLE (ModuleCat.of S K) n :=
      hasPDLE_ext_left (A := K) K.subtype π Subtype.val_injective hπ (Submodule.range_subtype K)
        (hasPDLE_mono (hasPDLE_zero_of_projective (M →₀ S)) (Nat.zero_le n)) hM
    have hKR : HasPDLE (ModuleCat.of R (RestrictMod φ K)) n := ih K hK
    have _ : Module.Projective R (RestrictMod φ (M →₀ S)) := hproj (M →₀ S)
    exact hasPDLE_ext_right (A := RestrictMod φ K) (B := RestrictMod φ (M →₀ S))
      (C := RestrictMod φ M) (restrictMap (M := K) (N := M →₀ S) φ K.subtype) (restrictMap φ π)
      (fun ⟨_⟩ ⟨_⟩ hab => congr_arg RestrictMod.mk
            (Subtype.ext (congr_arg RestrictMod.val hab)))
      (fun m => let ⟨x, hx⟩ := hπ m.val; ⟨⟨x⟩, congr_arg RestrictMod.mk hx⟩)
      (by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ congr_arg RestrictMod.mk a.val.2,
          fun hx => ⟨⟨⟨x.val, congr_arg RestrictMod.val hx⟩⟩, rfl⟩⟩)
      hKR (hasPDLE_mono (hasPDLE_zero_of_projective _) (Nat.zero_le (n + 1)))

lemma leftGlobalDim_congr_ringEquiv {R S : Type u} [Ring R] [Ring S] (f : R ≃+* S) :
    Mathoverflow495331.leftGlobalDim.{u} R = Mathoverflow495331.leftGlobalDim.{u} S := by
  refine le_antisymm ?_ ?_
  · exact leftGlobalDim_le_of_central_idem f.symm.toRingHom f.symm.surjective
      1 (mul_one 1) (map_one _) (fun r hr => by
        rw [mul_one]; exact f.symm.injective (hr.trans (map_zero _).symm))
  · exact leftGlobalDim_le_of_central_idem f.toRingHom f.surjective
      1 (mul_one 1) (map_one _) (fun r hr => by
        rw [mul_one]; exact f.injective (hr.trans (map_zero _).symm))

lemma leftGlobalDim_prod (A B : Type u) [Ring A] [Ring B] :
    Mathoverflow495331.leftGlobalDim.{u} (A × B) =
      max (Mathoverflow495331.leftGlobalDim.{u} A)
        (Mathoverflow495331.leftGlobalDim.{u} B) := by
  have hgeA : Mathoverflow495331.leftGlobalDim.{u} A ≤
      Mathoverflow495331.leftGlobalDim.{u} (A × B) :=
    leftGlobalDim_le_of_central_idem (RingHom.fst A B) Prod.fst_surjective
      (1, 0) (by ext <;> simp) rfl (fun r hr => Prod.ext ((mul_one r.1).trans hr) (mul_zero r.2))
  have hgeB : Mathoverflow495331.leftGlobalDim.{u} B ≤
      Mathoverflow495331.leftGlobalDim.{u} (A × B) :=
    leftGlobalDim_le_of_central_idem (RingHom.snd A B) Prod.snd_surjective
      (0, 1) (by ext <;> simp) rfl (fun r hr => Prod.ext (mul_zero r.1) ((mul_one r.2).trans hr))
  refine le_antisymm ?_ (max_le hgeA hgeB)
  by_cases htop : max (Mathoverflow495331.leftGlobalDim.{u} A)
      (Mathoverflow495331.leftGlobalDim.{u} B) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    have hAn : Mathoverflow495331.leftGlobalDim.{u} A ≤ (n : ℕ∞) :=
      le_trans (le_max_left _ _) hn.symm.le
    have hBn : Mathoverflow495331.leftGlobalDim.{u} B ≤ (n : ℕ∞) :=
      le_trans (le_max_right _ _) hn.symm.le
    have hpdA : ∀ M : ModuleCat.{u} A, HasPDLE M n := by
      intro M k hk N
      by_contra hns
      have hnt := not_subsingleton_iff_nontrivial.mp hns
      have hle := le_trans (le_leftGlobalDim_of_nontrivial M N k hnt) hAn
      exact not_lt.mpr (Nat.cast_le.mp hle) hk
    have hpdB : ∀ M : ModuleCat.{u} B, HasPDLE M n := by
      intro M k hk N
      by_contra hns
      have hnt := not_subsingleton_iff_nontrivial.mp hns
      have hle := le_trans (le_leftGlobalDim_of_nontrivial M N k hnt) hBn
      exact not_lt.mpr (Nat.cast_le.mp hle) hk
    refine leftGlobalDim_le_of_forall_hasPDLE n fun M => ?_
    let e1 : A × B := (1, 0)
    let e2 : A × B := (0, 1)
    let M1 : Submodule (A × B) M :=
      { carrier := { m | e2 • m = 0 }
        add_mem' := fun {x y} hx hy => by change e2 • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
        zero_mem' := smul_zero e2
        smul_mem' := fun r {x} hx => by
          change e2 • (r • x) = 0
          have hc : e2 * r = r * e2 := by ext <;> simp [e2]
          rw [← mul_smul, hc, mul_smul, hx, smul_zero] }
    let M2 : Submodule (A × B) M :=
      { carrier := { m | e1 • m = 0 }
        add_mem' := fun {x y} hx hy => by change e1 • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
        zero_mem' := smul_zero e1
        smul_mem' := fun r {x} hx => by
          change e1 • (r • x) = 0
          have hc : e1 * r = r * e1 := by ext <;> simp [e1]
          rw [← mul_smul, hc, mul_smul, hx, smul_zero] }
    let instA : Module A M1 :=
      { smul := fun a x => (a, (0 : B)) • x
        one_smul := fun x => Subtype.ext (by
          have h1 : (1 : A × B) = e1 + e2 := by ext <;> simp [e1, e2]
          have h2 := one_smul (A × B) x.1
          rw [h1, add_smul, x.2, add_zero] at h2
          exact h2)
        mul_smul := fun a₁ a₂ x => Subtype.ext (by
          change (a₁ * a₂, (0 : B)) • x.1 = (a₁, (0 : B)) • ((a₂, (0 : B)) • x.1)
          rw [← mul_smul]; congr 1; ext <;> simp)
        smul_zero := fun a => Subtype.ext (smul_zero ((a, (0 : B)) : A × B))
        smul_add := fun a x y => Subtype.ext (smul_add ((a, (0 : B)) : A × B) x.1 y.1)
        add_smul := fun a₁ a₂ x => Subtype.ext (by
          change (a₁ + a₂, (0 : B)) • x.1 = (a₁, (0 : B)) • x.1 + (a₂, (0 : B)) • x.1
          rw [← add_smul]; congr 1; ext <;> simp)
        zero_smul := fun x => Subtype.ext (by
          change ((0 : A), (0 : B)) • x.1 = 0
          exact zero_smul (A × B) x.1) }
    let instB : Module B M2 :=
      { smul := fun b x => ((0 : A), b) • x
        one_smul := fun x => Subtype.ext (by
          have h1 : (1 : A × B) = e1 + e2 := by ext <;> simp [e1, e2]
          have h2 := one_smul (A × B) x.1
          rw [h1, add_smul, x.2, zero_add] at h2
          exact h2)
        mul_smul := fun b₁ b₂ x => Subtype.ext (by
          change ((0 : A), b₁ * b₂) • x.1 = ((0 : A), b₁) • (((0 : A), b₂) • x.1)
          rw [← mul_smul]; congr 1; ext <;> simp)
        smul_zero := fun b => Subtype.ext (smul_zero (((0 : A), b) : A × B))
        smul_add := fun b x y => Subtype.ext (smul_add (((0 : A), b) : A × B) x.1 y.1)
        add_smul := fun b₁ b₂ x => Subtype.ext (by
          change ((0 : A), b₁ + b₂) • x.1 = ((0 : A), b₁) • x.1 + ((0 : A), b₂) • x.1
          rw [← add_smul]; congr 1; ext <;> simp)
        zero_smul := fun x => Subtype.ext (by
          change ((0 : A), (0 : B)) • x.1 = 0
          exact zero_smul (A × B) x.1) }
    have hM1 : HasPDLE (ModuleCat.of (A × B) M1) n := by
      have h1 := @hasPDLE_restrict_of_central_idem (A × B) A _ _ (RingHom.fst A B)
        Prod.fst_surjective e1 (by ext <;> simp [e1]) rfl
        (fun r hr => Prod.ext ((mul_one r.1).trans hr) (mul_zero r.2))
        n M1 _ instA (hpdA (@ModuleCat.of A _ M1 _ instA))
      let eq1 : M1 ≃ₗ[A × B] @RestrictMod (A × B) A _ _ (RingHom.fst A B) M1 :=
        { toFun := fun x => ⟨x⟩
          invFun := fun x => x.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => congr_arg RestrictMod.mk (Subtype.ext (by
            have hr : r = (r.1, 0) + (0, r.2) * e2 := by ext <;> simp [e2]
            change r • x.1 = (r.1, (0 : B)) • x.1
            conv_lhs => rw [hr, add_smul, mul_smul, x.2, smul_zero, add_zero])) }
      exact @hasPDLE_of_linearEquiv (A × B) _ M1 _ _ _
        (@instAddCommGroupRestrictMod (A × B) A _ _ (RingHom.fst A B) M1 _)
        (@instModuleRestrictMod (A × B) A _ _ (RingHom.fst A B) M1 _ instA) eq1 n h1
    have hM2 : HasPDLE (ModuleCat.of (A × B) M2) n := by
      have h2 := @hasPDLE_restrict_of_central_idem (A × B) B _ _ (RingHom.snd A B)
        Prod.snd_surjective e2 (by ext <;> simp [e2]) rfl
        (fun r hr => Prod.ext (mul_zero r.1) ((mul_one r.2).trans hr))
        n M2 _ instB (hpdB (@ModuleCat.of B _ M2 _ instB))
      let eq2 : M2 ≃ₗ[A × B] @RestrictMod (A × B) B _ _ (RingHom.snd A B) M2 :=
        { toFun := fun x => ⟨x⟩
          invFun := fun x => x.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => congr_arg RestrictMod.mk (Subtype.ext (by
            have hr : r = (0, r.2) + (r.1, 0) * e1 := by ext <;> simp [e1]
            change r • x.1 = ((0 : A), r.2) • x.1
            conv_lhs => rw [hr, add_smul, mul_smul, x.2, smul_zero, add_zero])) }
      exact @hasPDLE_of_linearEquiv (A × B) _ M2 _ _ _
        (@instAddCommGroupRestrictMod (A × B) B _ _ (RingHom.snd A B) M2 _)
        (@instModuleRestrictMod (A × B) B _ _ (RingHom.snd A B) M2 _ instB) eq2 n h2
    let p2 : M →ₗ[A × B] M2 :=
      { toFun := fun m => ⟨e2 • m, by
          change e1 • (e2 • m) = 0
          rw [← mul_smul]
          have h0 : e1 * e2 = 0 := by ext <;> simp [e1, e2]
          rw [h0, zero_smul]⟩
        map_add' := fun x y => Subtype.ext (smul_add e2 x y)
        map_smul' := fun r x => Subtype.ext (by
          change e2 • (r • x) = r • (e2 • x)
          rw [← mul_smul, ← mul_smul]
          congr 1; ext <;> simp [e2]) }
    exact hasPDLE_ext_mid M1.subtype p2 Subtype.val_injective
      (fun y => ⟨y.1, Subtype.ext (by
        have h1 : (1 : A × B) = e1 + e2 := by ext <;> simp [e1, e2]
        have h2 := one_smul (A × B) y.1
        rw [h1, add_smul, y.2, zero_add] at h2
        exact h2)⟩)
      (by
        ext m
        simp only [LinearMap.mem_range, Submodule.coe_subtype, Subtype.exists, exists_prop,
          exists_eq_right, LinearMap.mem_ker]
        exact ⟨fun hm => Subtype.ext hm, fun hm => congr_arg Subtype.val hm⟩)
      hM1 hM2

lemma rightGlobalDim_prod (A B : Type u) [Ring A] [Ring B] :
    Mathoverflow495331.rightGlobalDim.{u} (A × B) =
      max (Mathoverflow495331.rightGlobalDim.{u} A)
        (Mathoverflow495331.rightGlobalDim.{u} B) := by
  let eqv : (A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ :=
    { toFun := fun x => (MulOpposite.op x.unop.1, MulOpposite.op x.unop.2)
      invFun := fun p => MulOpposite.op (p.1.unop, p.2.unop)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact (leftGlobalDim_congr_ringEquiv eqv).trans (leftGlobalDim_prod Aᵐᵒᵖ Bᵐᵒᵖ)

lemma rightGlobalDim_mulOpposite (R : Type u) [Ring R] :
    Mathoverflow495331.rightGlobalDim.{u} Rᵐᵒᵖ =
      Mathoverflow495331.leftGlobalDim.{u} R := by
  let eqv : (Rᵐᵒᵖ)ᵐᵒᵖ ≃+* R :=
    { toFun := fun x => x.unop.unop
      invFun := fun r => MulOpposite.op (MulOpposite.op r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact leftGlobalDim_congr_ringEquiv eqv

lemma isVNR_prod {A B : Type u} [Ring A] [Ring B]
    (hA : Mathoverflow495331.IsVonNeumannRegular A)
    (hB : Mathoverflow495331.IsVonNeumannRegular B) :
    Mathoverflow495331.IsVonNeumannRegular (A × B) := by
  intro ⟨a, b⟩
  obtain ⟨x, hx⟩ := hA a
  obtain ⟨y, hy⟩ := hB b
  exact ⟨(x, y), Prod.ext hx hy⟩

end Homological

/-! ### Section 2. Kuratowski's `(d + 1)`-dimensional free-set theorem in ZFC -/

section Kuratowski

/-- Standard set of cardinality `ℵ_j` in `Type u`. -/
abbrev AlephSet (j : ℕ) : Type u := (Cardinal.aleph.{u} (j : Ordinal)).out

lemma mk_alephSet (j : ℕ) : #(AlephSet.{u} j) = Cardinal.aleph.{u} (j : Ordinal) :=
  Cardinal.mk_out _

lemma aleph0_le_aleph_nat (j : ℕ) : Cardinal.aleph0.{u} ≤ Cardinal.aleph.{u} (j : Ordinal) := by
  rw [← Cardinal.aleph_zero]
  exact Cardinal.aleph_le_aleph.mpr bot_le

lemma mk_pi_alephSet (m : ℕ) :
    #(∀ j : Fin (m + 1), AlephSet.{u} j.val) = Cardinal.aleph.{u} (m : Ordinal) := by
  induction m with
  | zero =>
    have eqv : (∀ j : Fin 1, AlephSet.{u} j.val) ≃ AlephSet.{u} 0 :=
      { toFun := fun f => f 0
        invFun := fun a j => cast (by simp [Fin.eq_zero j]) a
        left_inv := fun f => funext fun j => by cases Fin.eq_zero j; rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr eqv, mk_alephSet, Nat.cast_zero]
  | succ m ih =>
    let eqv : (∀ j : Fin (m + 2), AlephSet.{u} j.val) ≃
        AlephSet.{u} (m + 1) × (∀ j : Fin (m + 1), AlephSet.{u} j.val) :=
      (Fin.snocEquiv (fun j : Fin (m + 2) => AlephSet.{u} j.val)).symm
    rw [Cardinal.mk_congr eqv, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      ih, mk_alephSet, mul_comm]
    have hle : Cardinal.aleph.{u} (m : Ordinal) ≤ Cardinal.aleph.{u} ((m + 1 : ℕ) : Ordinal) :=
      Cardinal.aleph_le_aleph.mpr (Nat.cast_le.mpr (Nat.le_succ m))
    have hinf : Cardinal.aleph0.{u} ≤ Cardinal.aleph.{u} ((m + 1 : ℕ) : Ordinal) :=
      aleph0_le_aleph_nat (m + 1)
    exact Cardinal.mul_eq_right hinf hle (ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos
      (aleph0_le_aleph_nat m)))

/-- Kuratowski's free-set theorem (1951): for any types `Ω 0, …, Ω d` with `#(Ω j) ≥ ℵ_j` and
any finite-set assignments `F j : (∏_{i ≠ j} Ω i) → Finset (Ω j)`, there exists a tuple
`α : ∏_j Ω j` avoiding every `F j` simultaneously. Pure ZFC (no CH/GCH). -/
lemma kuratowski_free_tuple :
    ∀ (d : ℕ) (Ω : Fin (d + 1) → Type u)
      (_ : ∀ j : Fin (d + 1), Cardinal.aleph.{u} (j.val : Ordinal) ≤ #(Ω j))
      (F : ∀ j : Fin (d + 1),
        (∀ i : {i : Fin (d + 1) // i ≠ j}, Ω i.val) → Finset (Ω j)),
      ∃ α : ∀ j : Fin (d + 1), Ω j,
        ∀ j : Fin (d + 1), α j ∉ F j (fun i => α i.val)
  | 0, Ω, hcard, F => by
    have hinf_c : Cardinal.aleph0.{u} ≤ #(Ω 0) :=
      le_trans (aleph0_le_aleph_nat 0) (hcard 0)
    have _ : Infinite (Ω 0) := Cardinal.infinite_iff.mpr hinf_c
    let f0 : ∀ i : {i : Fin 1 // i ≠ 0}, Ω i.val :=
      fun i => (i.2 (Subsingleton.elim i.1 0)).elim
    obtain ⟨a0, ha0⟩ := Infinite.exists_notMem_finset (F 0 f0)
    refine ⟨fun j => cast (congr_arg Ω (Fin.eq_zero j).symm) a0, fun j => ?_⟩
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hfeq : (fun i : {i : Fin 1 // i ≠ 0} =>
        cast (congr_arg Ω (Fin.eq_zero i.1).symm) a0) = f0 :=
      funext fun i => (i.2 (Fin.eq_zero i.1)).elim
    rw [hfeq]
    exact ha0
  | d + 1, Ω, hcard, F => by
    classical
    have hemb : ∀ j : Fin (d + 1), Nonempty (AlephSet.{u} j.val ↪ Ω j.castSucc) := fun j => by
      rw [← Cardinal.le_def, mk_alephSet]
      exact hcard j.castSucc
    let ι : ∀ j : Fin (d + 1), AlephSet.{u} j.val ↪ Ω j.castSucc := fun j => (hemb j).some
    let P : Type u := ∀ j : Fin (d + 1), AlephSet.{u} j.val
    let castLast : P → (∀ i : {i : Fin (d + 2) // i ≠ Fin.last (d + 1)}, Ω i.val) :=
      fun p i =>
        let j : Fin (d + 1) := i.1.castPred i.2
        cast (congr_arg Ω (Fin.castSucc_castPred i.1 i.2)) (ι j (p j))
    let B : Set (Ω (Fin.last (d + 1))) :=
      ⋃ p : P, (F (Fin.last (d + 1)) (castLast p) : Set (Ω (Fin.last (d + 1))))
    have hB_le : #B ≤ Cardinal.aleph.{u} (d : Ordinal) := by
      have h1 : #B ≤ Cardinal.sum (fun p : P =>
          #(F (Fin.last (d + 1)) (castLast p) : Set (Ω (Fin.last (d + 1))))) :=
        Cardinal.mk_iUnion_le_sum_mk
      have h2 : Cardinal.sum (fun p : P =>
          #(F (Fin.last (d + 1)) (castLast p) : Set (Ω (Fin.last (d + 1))))) ≤
          Cardinal.sum (fun _ : P => Cardinal.aleph0.{u}) :=
        Cardinal.sum_le_sum _ _ fun p => by
          exact le_of_lt (by simp [Cardinal.natCast_lt_aleph0])
      have h3 : Cardinal.sum (fun _ : P => Cardinal.aleph0.{u}) =
          Cardinal.aleph.{u} (d : Ordinal) := by
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, mk_pi_alephSet d]
        refine le_antisymm ?_ (by
          have := mul_le_mul_right Cardinal.one_le_aleph0.{u} (Cardinal.aleph.{u} (d : Ordinal))
          rwa [mul_one] at this)
        calc Cardinal.aleph.{u} (d : Ordinal) * Cardinal.aleph0.{u}
            ≤ Cardinal.aleph.{u} (d : Ordinal) * Cardinal.aleph.{u} (d : Ordinal) :=
              mul_le_mul_right (aleph0_le_aleph_nat d) _
          _ = Cardinal.aleph.{u} (d : Ordinal) := Cardinal.mul_eq_self (aleph0_le_aleph_nat d)
      exact le_trans h1 (le_trans h2 h3.le)
    have hB_lt : #B < #(Ω (Fin.last (d + 1))) := by
      refine lt_of_le_of_lt hB_le (lt_of_lt_of_le ?_ (hcard (Fin.last (d + 1))))
      exact Cardinal.aleph_lt_aleph.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self d))
    have hex : ∃ aLast : Ω (Fin.last (d + 1)), aLast ∉ B := by
      by_contra hall
      have huniv : B = Set.univ := Set.eq_univ_of_forall fun a =>
        Classical.byContradiction fun h => hall ⟨a, h⟩
      rw [huniv, Cardinal.mk_univ] at hB_lt
      exact lt_irrefl _ hB_lt
    obtain ⟨aLast, haLast⟩ := hex
    let extendSub : ∀ (j : Fin (d + 1)),
        (∀ i : {i : Fin (d + 1) // i ≠ j}, AlephSet.{u} i.val) →
        (∀ i : {i : Fin (d + 2) // i ≠ j.castSucc}, Ω i.val) :=
      fun j q i =>
        if h : i.1 = Fin.last (d + 1) then
          cast (congr_arg Ω h.symm) aLast
        else
          let i' : Fin (d + 1) := i.1.castPred h
          have hne : i' ≠ j := fun heq =>
            i.2 (by have := congr_arg Fin.castSucc heq; rwa [Fin.castSucc_castPred] at this)
          cast (congr_arg Ω (Fin.castSucc_castPred i.1 h)) (ι i' (q ⟨i', hne⟩))
    let F' : ∀ j : Fin (d + 1),
        (∀ i : {i : Fin (d + 1) // i ≠ j}, AlephSet.{u} i.val) →
        Finset (AlephSet.{u} j.val) :=
      fun j q => (F j.castSucc (extendSub j q)).preimage (ι j) (ι j).injective.injOn
    obtain ⟨p, hp⟩ := kuratowski_free_tuple d (fun j => AlephSet.{u} j.val)
      (fun j => (mk_alephSet j.val).ge) F'
    let α : ∀ j : Fin (d + 2), Ω j := Fin.snoc (α := Ω) (fun j => ι j (p j)) aLast
    refine ⟨α, fun j => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · have hfn : (fun i : {i : Fin (d + 2) // i ≠ Fin.last (d + 1)} => α i.val) =
          castLast p := by
        funext i
        dsimp only [α, castLast]
        rcases i with ⟨iv, hiv⟩; revert hiv
        refine Fin.lastCases (fun hiv => (hiv rfl).elim) (fun k _ => ?_) iv
        dsimp only; rw [Fin.snoc_castSucc]; simp only [Fin.castPred_castSucc]; rfl
      rw [hfn]
      intro hmem
      exact haLast (Set.mem_iUnion.mpr ⟨p, by simpa [α, Fin.snoc_last] using hmem⟩)
    · intro j'
      have hfn : (fun i : {i : Fin (d + 2) // i ≠ j'.castSucc} => α i.val) =
          extendSub j' (fun i => p i.val) := by
        funext i
        dsimp only [α, extendSub]
        rcases i with ⟨iv, hiv⟩; revert hiv
        refine Fin.lastCases (fun _ => ?_) (fun k _ => ?_) iv
        · dsimp only; rw [dif_pos rfl, Fin.snoc_last]; rfl
        · dsimp only; rw [dif_neg (Fin.castSucc_ne_last k), Fin.snoc_castSucc]
          simp only [Fin.castPred_castSucc]; rfl
      rw [hfn]
      have hα : α j'.castSucc = ι j' (p j') := Fin.snoc_castSucc _ _ j'
      rw [hα]
      intro hmem
      exact hp j' (Finset.mem_preimage.mpr hmem)

end Kuratowski

/-! ### Section 3. The monomial tensor-product algebra `AlgR r d` and Vandermonde pairing -/

section MonomialAlgebra

/-- Characteristic-2 rational function field `Frac(𝔽_2[X_x : x ∈ AlephSet d])` in `Type u`. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev BaseField (d : ℕ) : Type u :=
  FractionRing (MvPolynomial (AlephSet.{u} d) (ZMod 2))

lemma baseField_add_self {d : ℕ} (c : BaseField.{u} d) : c + c = 0 := by
  have h2 : (2 : BaseField.{u} d) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    have h2p : (2 : MvPolynomial (AlephSet.{u} d) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (AlephSet.{u} d) (ZMod 2)) 2,
        h2z, map_zero]
    rw [← map_ofNat (algebraMap (MvPolynomial (AlephSet.{u} d) (ZMod 2)) (BaseField.{u} d)) 2,
      h2p, map_zero]
  rw [← two_mul, h2, zero_mul]

lemma baseField_neg_eq {d : ℕ} (c : BaseField.{u} d) : -c = c :=
  neg_eq_iff_add_eq_zero.mpr (baseField_add_self c)

/-- Chosen embedding `AlephSet j ↪ AlephSet d` for `j ≤ d`. -/
noncomputable def alephEmb {j d : ℕ} (h : j ≤ d) : AlephSet.{u} j ↪ AlephSet.{u} d :=
  Classical.choice (by
    rw [← Cardinal.le_def, mk_alephSet, mk_alephSet]
    exact Cardinal.aleph_le_aleph.mpr (Nat.cast_le.mpr h))

/-- Distinct nonzero parameter `t_{j, a} ∈ BaseField d` for `a : AlephSet j` (`j ≤ d`). -/
noncomputable def paramVal {j d : ℕ} (h : j ≤ d) (a : AlephSet.{u} j) : BaseField.{u} d :=
  algebraMap (MvPolynomial (AlephSet.{u} d) (ZMod 2)) (BaseField.{u} d)
    (MvPolynomial.X (alephEmb.{u} h a))

lemma paramVal_ne_zero {j d : ℕ} (h : j ≤ d) (a : AlephSet.{u} j) :
    paramVal.{u} h a ≠ 0 := by
  intro hz
  have hinj := IsFractionRing.injective
    (MvPolynomial (AlephSet.{u} d) (ZMod 2)) (BaseField.{u} d)
  have hX : (MvPolynomial.X (alephEmb.{u} h a) :
      MvPolynomial (AlephSet.{u} d) (ZMod 2)) = 0 :=
    hinj (hz.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero (alephEmb.{u} h a) hX

lemma paramVal_injective {j d : ℕ} (h : j ≤ d) :
    Function.Injective (paramVal.{u} h) := by
  intro a b hab
  have hinj := IsFractionRing.injective
    (MvPolynomial (AlephSet.{u} d) (ZMod 2)) (BaseField.{u} d)
  have hX := MvPolynomial.X_injective (R := ZMod 2) (hinj hab)
  exact (alephEmb.{u} h).injective hX

/-- Basis index for the functional space `W_j = V*_fin ⊕ ⨁_{a : AlephSet j} K φ_{j, a}`. -/
abbrev FuncBasis (j : ℕ) : Type u := ℕ ⊕ AlephSet.{u} j

/-- Evaluation of a functional basis element `w : FuncBasis j` on `v_k` (`k : ℕ`). -/
noncomputable def evalFunc {j d : ℕ} (h : j ≤ d) (w : FuncBasis.{u} j) (k : ℕ) :
    BaseField.{u} d :=
  match w with
  | Sum.inl m => if m = k then 1 else 0
  | Sum.inr a => (paramVal.{u} h a) ^ k

/-- Linear independence (left non-degeneracy) of the pairing `evalFunc h : W_j × V → K_d`. -/
lemma evalFunc_nondeg {j d : ℕ} (h : j ≤ d) (f : FuncBasis.{u} j →₀ BaseField.{u} d)
    (hf : ∀ k : ℕ, f.sum (fun w c => c * evalFunc.{u} h w k) = 0) : f = 0 := by
  classical
  let Mset : Finset ℕ := f.support.biUnion fun w =>
    match w with
    | Sum.inl m => {m}
    | Sum.inr _ => ∅
  let Aset : Finset (AlephSet.{u} j) := f.support.biUnion fun w =>
    match w with
    | Sum.inl _ => ∅
    | Sum.inr a => {a}
  let N : ℕ := Mset.sup id + 1
  have hM_gt : ∀ m ∈ Mset, m < N := fun m hm =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  have hA_zero : ∀ a ∈ Aset, f (Sum.inr a) = 0 := by
    let n := Aset.card
    let eA : Fin n ≃ Aset := (Fintype.equivFinOfCardEq (Fintype.card_coe Aset)).symm
    let v : Fin n → BaseField.{u} d := fun i => paramVal.{u} h (eA i).1
    let u : Fin n → BaseField.{u} d := fun i =>
      f (Sum.inr (eA i).1) * (v i) ^ N
    have hmul : Matrix.vecMul u (Matrix.vandermonde v) = 0 := by
      ext s
      change ∑ i : Fin n, u i * v i ^ (s : ℕ) = 0
      have hrow : ∑ i : Fin n, u i * v i ^ (s : ℕ) =
          ∑ a ∈ Aset, f (Sum.inr a) * (paramVal.{u} h a) ^ (N + s.val) := by
        have h1 : ∑ i : Fin n, u i * v i ^ (s : ℕ) =
            ∑ x : Aset, f (Sum.inr x.1) * (paramVal.{u} h x.1) ^ (N + s.val) :=
          Fintype.sum_equiv eA _ _ fun i => by
            dsimp only [u, v]
            rw [mul_assoc, ← pow_add]
        rw [h1, Finset.univ_eq_attach]; exact Finset.sum_attach Aset fun a =>
            f (Sum.inr a) * (paramVal.{u} h a) ^ (N + s.val)
      rw [hrow, ← hf (N + s.val), Finsupp.sum]
      have hsub : Aset.image Sum.inr ⊆ f.support := by
        intro w hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨w', hw', hwa⟩ := Finset.mem_biUnion.mp ha
        cases w' with
        | inl _ => exact (Finset.notMem_empty a hwa).elim
        | inr a' =>
          rw [Finset.mem_singleton.mp hwa]
          exact hw'
      rw [← Finset.sum_subset hsub]
      · exact (Finset.sum_image (f := fun w => f w * evalFunc.{u} h w (N + s.val))
            fun _ _ _ _ he => Sum.inr.inj he).symm
      · intro w hw hnot
        cases w with
        | inr a =>
          exfalso
          exact hnot (Finset.mem_image.mpr ⟨a,
            Finset.mem_biUnion.mpr ⟨Sum.inr a, hw, Finset.mem_singleton_self a⟩, rfl⟩)
        | inl m =>
          have hm : m < N := hM_gt m
            (Finset.mem_biUnion.mpr ⟨Sum.inl m, hw, Finset.mem_singleton_self m⟩)
          have hne : m ≠ N + s.val := by omega
          simp only [evalFunc, hne, ↓reduceIte, mul_zero]
    have hdet : (Matrix.vandermonde v).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun heq => ?_
      have hik : k = i := eA.injective (Subtype.ext (paramVal_injective h heq))
      exact (ne_of_gt (Finset.mem_Ioi.mp hk)) hik
    have hu0 : u = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hmul
    intro a ha
    let idx : Fin n := eA.symm ⟨a, ha⟩
    have hui : u idx = 0 := congr_fun hu0 idx
    have heidx : (eA idx).1 = a := congr_arg Subtype.val (eA.apply_symm_apply ⟨a, ha⟩)
    dsimp only [u, v] at hui
    rw [heidx] at hui
    exact (mul_eq_zero.mp hui).resolve_right (pow_ne_zero N (paramVal_ne_zero h a))
  have hf_inr : ∀ a : AlephSet.{u} j, f (Sum.inr a) = 0 := by
    intro a
    by_cases hmem : Sum.inr a ∈ f.support
    · exact hA_zero a (Finset.mem_biUnion.mpr ⟨Sum.inr a, hmem, Finset.mem_singleton_self a⟩)
    · exact Finsupp.notMem_support_iff.mp hmem
  ext w
  cases w with
  | inr a => exact hf_inr a
  | inl m =>
    have hfm := hf m
    rw [Finsupp.sum, Finset.sum_eq_single (Sum.inl m)] at hfm
    · simp only [evalFunc, ↓reduceIte, mul_one] at hfm
      exact hfm
    · intro w' _ hne
      cases w' with
      | inr a => rw [hf_inr a, zero_mul]
      | inl m' =>
        have hmm : m' ≠ m := fun he => hne (congr_arg Sum.inl he)
        simp only [evalFunc, hmm, ↓reduceIte, mul_zero]
    · intro hnot
      simp only [Finsupp.notMem_support_iff.mp hnot, zero_mul]

/-- Basis index for the `j`-th tensor factor `T_j = K_d · 1 ⊕ (V ⊗_{K_d} W_j)`.
Here `none` represents `1` and `some (k, w)` represents `v_k ⊗ w`. -/
abbrev FactorBasis (j : ℕ) : Type u := Option (ℕ × FuncBasis.{u} j)

/-- Monomial multiplication on `FactorBasis j`: product of two basis elements is a scalar times
a single basis element. -/
noncomputable def factorMul {j d : ℕ} (h : j ≤ d)
    (b₁ b₂ : FactorBasis.{u} j) : BaseField.{u} d × FactorBasis.{u} j :=
  match b₁, b₂ with
  | none, b => (1, b)
  | some p, none => (1, some p)
  | some (k₁, w₁), some (k₂, w₂) => (evalFunc.{u} h w₁ k₂, some (k₁, w₂))

lemma factorMul_none_left {j d : ℕ} (h : j ≤ d) (b : FactorBasis.{u} j) :
    factorMul.{u} h none b = (1, b) := rfl

lemma factorMul_none_right {j d : ℕ} (h : j ≤ d) (b : FactorBasis.{u} j) :
    factorMul.{u} h b none = (1, b) := by cases b <;> rfl

lemma factorMul_assoc_snd {j d : ℕ} (h : j ≤ d) (a b c : FactorBasis.{u} j) :
    (factorMul.{u} h (factorMul.{u} h a b).2 c).2 =
      (factorMul.{u} h a (factorMul.{u} h b c).2).2 := by
  cases a <;> cases b <;> cases c <;> rfl

lemma factorMul_assoc_fst {j d : ℕ} (h : j ≤ d) (a b c : FactorBasis.{u} j) :
    (factorMul.{u} h a b).1 * (factorMul.{u} h (factorMul.{u} h a b).2 c).1 =
      (factorMul.{u} h b c).1 * (factorMul.{u} h a (factorMul.{u} h b c).2).1 := by
  cases a <;> cases b <;> cases c <;> simp [factorMul, mul_comm]

/-- Basis index for the partial tensor product `T_0 ⊗_{K_d} ⋯ ⊗_{K_d} T_{r-1}`. -/
abbrev TupleBasis (r : ℕ) : Type u := ∀ j : Fin r, FactorBasis.{u} j.val

/-- Identity basis tuple `(none, …, none)`. -/
def tupleOne (r : ℕ) : TupleBasis.{u} r := fun _ => none

/-- Coordinatewise scalar and basis part of the product of two basis tuples (`r ≤ d + 1`). -/
noncomputable def tupleMulCoeff {r d : ℕ} (hr : r ≤ d + 1)
    (b₁ b₂ : TupleBasis.{u} r) : BaseField.{u} d :=
  ∏ j : Fin r, (factorMul.{u} (by omega : j.val ≤ d) (b₁ j) (b₂ j)).1

noncomputable def tupleMulBasis {r d : ℕ} (hr : r ≤ d + 1)
    (b₁ b₂ : TupleBasis.{u} r) : TupleBasis.{u} r :=
  fun j => (factorMul.{u} (by omega : j.val ≤ d) (b₁ j) (b₂ j)).2

lemma tupleMul_one_left {r d : ℕ} (hr : r ≤ d + 1) (b : TupleBasis.{u} r) :
    tupleMulCoeff.{u} hr (tupleOne r) b = 1 ∧
      tupleMulBasis.{u} hr (tupleOne r) b = b :=
  ⟨Finset.prod_eq_one fun _ _ => rfl, funext fun _ => rfl⟩

lemma tupleMul_one_right {r d : ℕ} (hr : r ≤ d + 1) (b : TupleBasis.{u} r) :
    tupleMulCoeff.{u} hr b (tupleOne r) = 1 ∧
      tupleMulBasis.{u} hr b (tupleOne r) = b :=
  ⟨Finset.prod_eq_one fun j _ => congr_arg Prod.fst (factorMul_none_right _ (b j)),
    funext fun j => congr_arg Prod.snd (factorMul_none_right _ (b j))⟩

lemma tupleMulBasis_assoc {r d : ℕ} (hr : r ≤ d + 1) (a b c : TupleBasis.{u} r) :
    tupleMulBasis.{u} hr (tupleMulBasis.{u} hr a b) c =
      tupleMulBasis.{u} hr a (tupleMulBasis.{u} hr b c) :=
  funext fun j => factorMul_assoc_snd _ (a j) (b j) (c j)

lemma tupleMulCoeff_assoc {r d : ℕ} (hr : r ≤ d + 1) (a b c : TupleBasis.{u} r) :
    tupleMulCoeff.{u} hr a b * tupleMulCoeff.{u} hr (tupleMulBasis.{u} hr a b) c =
      tupleMulCoeff.{u} hr a (tupleMulBasis.{u} hr b c) * tupleMulCoeff.{u} hr b c := by
  rw [mul_comm (tupleMulCoeff.{u} hr a (tupleMulBasis.{u} hr b c))]
  dsimp only [tupleMulCoeff, tupleMulBasis]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => factorMul_assoc_fst _ (a j) (b j) (c j)

/-- The `K_d`-algebra `AlgR r d hr = T_0 ⊗_{K_d} ⋯ ⊗_{K_d} T_{r-1}` in `Type u`. -/
structure AlgR (r d : ℕ) (_hr : r ≤ d + 1) : Type u where
  val : TupleBasis.{u} r →₀ BaseField.{u} d

namespace AlgR

variable {r d : ℕ} {hr : r ≤ d + 1}

lemma ext {x y : AlgR.{u} r d hr} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congr_arg AlgR.mk h

/-- Single basis element `c • b` in `AlgR r d hr`. -/
noncomputable def single (b : TupleBasis.{u} r) (c : BaseField.{u} d) : AlgR.{u} r d hr :=
  ⟨Finsupp.single b c⟩

/-- Bilinear multiplication on `AlgR r d hr`. -/
noncomputable def mul (x y : AlgR.{u} r d hr) : AlgR.{u} r d hr :=
  ⟨x.val.sum fun b₁ c₁ => y.val.sum fun b₂ c₂ =>
    Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂)⟩

noncomputable instance : AddCommGroup (AlgR.{u} r d hr) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

lemma zero_val : (0 : AlgR.{u} r d hr).val = 0 := rfl
lemma add_val (x y : AlgR.{u} r d hr) : (x + y).val = x.val + y.val := rfl
lemma neg_val (x : AlgR.{u} r d hr) : (-x).val = -x.val := rfl
lemma sub_val (x y : AlgR.{u} r d hr) : (x - y).val = x.val - y.val := rfl

lemma mul_zero' (x : AlgR.{u} r d hr) : mul x 0 = 0 :=
  ext (by simp [mul, zero_val])

lemma zero_mul' (x : AlgR.{u} r d hr) : mul 0 x = 0 :=
  ext (by simp [mul, zero_val])

lemma mul_add' (x y z : AlgR.{u} r d hr) : mul x (y + z) = mul x y + mul x z := ext <| by
  have hinner : ∀ (b₁ : TupleBasis.{u} r) (c₁ : BaseField.{u} d),
      (y.val + z.val).sum (fun b₂ c₂ =>
        Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂)) =
      y.val.sum (fun b₂ c₂ =>
        Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂)) +
      z.val.sum (fun b₂ c₂ =>
        Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂)) :=
    fun b₁ c₁ => Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by rw [mul_add, add_mul, Finsupp.single_add])
  simp only [mul, add_val, hinner, Finsupp.sum_add]

lemma add_mul' (x y z : AlgR.{u} r d hr) : mul (x + y) z = mul x z + mul y z := ext <| by
  dsimp only [mul, add_val]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun b₁ d₁ d₂ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun b₂ c₂ => ?_
  rw [add_mul, add_mul, Finsupp.single_add]

lemma single_mul_single (b₁ b₂ : TupleBasis.{u} r) (c₁ c₂ : BaseField.{u} d) :
    mul (single (hr := hr) b₁ c₁) (single (hr := hr) b₂ c₂) =
      single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂) := ext <| by
  dsimp only [mul, single]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma single_zero (b : TupleBasis.{u} r) : single (hr := hr) b 0 = 0 :=
  ext (Finsupp.single_zero b)

lemma single_add (b : TupleBasis.{u} r) (c₁ c₂ : BaseField.{u} d) :
    single (hr := hr) b (c₁ + c₂) = single b c₁ + single b c₂ :=
  ext (Finsupp.single_add b c₁ c₂)

lemma mul_assoc' (x y z : AlgR.{u} r d hr) :
    mul (mul x y) z = mul x (mul y z) := by
  have hz0 : (⟨0⟩ : AlgR.{u} r d hr) = 0 := rfl
  have hmk : ∀ b c f, (⟨Finsupp.single b c + f⟩ : AlgR.{u} r d hr) = single b c + ⟨f⟩ :=
    fun _ _ _ => rfl
  have h1 : ∀ b₁ c₁ b₂ c₂ b₃ c₃,
      mul (mul (single (hr := hr) b₁ c₁) (single b₂ c₂)) (single b₃ c₃) =
        mul (single b₁ c₁) (mul (single b₂ c₂) (single b₃ c₃)) := by
    intro b₁ c₁ b₂ c₂ b₃ c₃
    simp only [single_mul_single, tupleMulBasis_assoc]
    congr 1
    have ha := tupleMulCoeff_assoc hr b₁ b₂ b₃
    calc c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂ * c₃ *
          tupleMulCoeff.{u} hr (tupleMulBasis.{u} hr b₁ b₂) b₃
        = c₁ * c₂ * c₃ * (tupleMulCoeff.{u} hr b₁ b₂ *
            tupleMulCoeff.{u} hr (tupleMulBasis.{u} hr b₁ b₂) b₃) := by ring
      _ = c₁ * c₂ * c₃ * (tupleMulCoeff.{u} hr b₁ (tupleMulBasis.{u} hr b₂ b₃) *
            tupleMulCoeff.{u} hr b₂ b₃) := by rw [ha]
      _ = c₁ * (c₂ * c₃ * tupleMulCoeff.{u} hr b₂ b₃) *
            tupleMulCoeff.{u} hr b₁ (tupleMulBasis.{u} hr b₂ b₃) := by ring
  have h2 : ∀ b₁ c₁ b₂ c₂,
      mul (mul (single (hr := hr) b₁ c₁) (single b₂ c₂)) z =
        mul (single b₁ c₁) (mul (single b₂ c₂) z) := by
    intro b₁ c₁ b₂ c₂; rcases z with ⟨fz⟩
    refine Finsupp.induction fz (by rw [hz0, mul_zero', mul_zero', mul_zero'])
      fun b₃ c₃ f _ _ ih => ?_
    rw [hmk, mul_add', mul_add', mul_add', h1, ih]
  have h3 : ∀ b₁ c₁,
      mul (mul (single (hr := hr) b₁ c₁) y) z = mul (single b₁ c₁) (mul y z) := by
    intro b₁ c₁; rcases y with ⟨fy⟩
    refine Finsupp.induction fy (by rw [hz0, mul_zero', zero_mul', mul_zero'])
      fun b₂ c₂ f _ _ ih => ?_
    rw [hmk, mul_add', add_mul', add_mul', mul_add', h2, ih]
  rcases x with ⟨fx⟩
  refine Finsupp.induction fx (by rw [hz0, zero_mul', zero_mul', zero_mul'])
    fun b₁ c₁ f _ _ ih => ?_
  rw [hmk, add_mul', add_mul', add_mul', h3, ih]

noncomputable instance : Ring (AlgR.{u} r d hr) where
  one := single (tupleOne r) 1
  mul := mul
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib := mul_add'
  right_distrib := add_mul'
  one_mul x := by
    rcases x with ⟨fx⟩
    refine Finsupp.induction fx (mul_zero' (single (tupleOne r) 1)) fun b c f _ _ ih => ?_
    have h1 := mul_add' (hr := hr) (single (tupleOne r) 1) (single b c) ⟨f⟩
    have h2 : mul (hr := hr) (single (tupleOne r) 1) ⟨f⟩ = ⟨f⟩ := ih
    refine h1.trans ?_; rw [h2, single_mul_single]
    obtain ⟨hc, hb⟩ := tupleMul_one_left (d := d) hr b
    rw [hc, hb, one_mul, mul_one]; rfl
  mul_one x := by
    rcases x with ⟨fx⟩
    refine Finsupp.induction fx (zero_mul' (single (tupleOne r) 1)) fun b c f _ _ ih => ?_
    have h1 := add_mul' (hr := hr) (single b c) ⟨f⟩ (single (tupleOne r) 1)
    have h2 : mul (hr := hr) ⟨f⟩ (single (tupleOne r) 1) = ⟨f⟩ := ih
    refine h1.trans ?_; rw [h2, single_mul_single]
    obtain ⟨hc, hb⟩ := tupleMul_one_right (d := d) hr b
    rw [hc, hb, mul_one, mul_one]; rfl
  mul_assoc := mul_assoc'

lemma single_mul_single' (b₁ b₂ : TupleBasis.{u} r) (c₁ c₂ : BaseField.{u} d) :
    (single (hr := hr) b₁ c₁) * (single (hr := hr) b₂ c₂) =
      single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂) :=
  single_mul_single b₁ b₂ c₁ c₂

lemma one_def : (1 : AlgR.{u} r d hr) = single (tupleOne r) 1 := rfl

noncomputable instance : Module (BaseField.{u} d) (AlgR.{u} r d hr) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul _ x.val)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.val)
  zero_smul x := ext (zero_smul _ x.val)

lemma smul_single (c₁ c₂ : BaseField.{u} d) (b : TupleBasis.{u} r) :
    c₁ • single (hr := hr) b c₂ = single b (c₁ * c₂) :=
  ext (Finsupp.smul_single' c₁ b c₂)

lemma smul_mul_assoc' (c : BaseField.{u} d) (x y : AlgR.{u} r d hr) :
    (c • x) * y = c • (x * y) := ext <| by
  change (c • x.val).sum (fun b₁ c₁ => y.val.sum fun b₂ c₂ =>
    Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂)) =
    c • x.val.sum (fun b₁ c₁ => y.val.sum fun b₂ c₂ =>
      Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂))
  rw [Finsupp.sum_smul_index' (fun _ => by
    rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by
      rw [zero_mul, zero_mul, Finsupp.single_zero]), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun b₁ _ => ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun b₂ _ => ?_
  rw [Finsupp.smul_single', smul_eq_mul]; congr 1; ring

lemma mul_smul_comm' (c : BaseField.{u} d) (x y : AlgR.{u} r d hr) :
    x * (c • y) = c • (x * y) := ext <| by
  change x.val.sum (fun b₁ c₁ => (c • y.val).sum fun b₂ c₂ =>
    Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂)) =
    c • x.val.sum (fun b₁ c₁ => y.val.sum fun b₂ c₂ =>
      Finsupp.single (tupleMulBasis.{u} hr b₁ b₂) (c₁ * c₂ * tupleMulCoeff.{u} hr b₁ b₂))
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun b₁ c₁ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by rw [mul_zero, zero_mul, Finsupp.single_zero]),
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun b₂ _ => ?_
  rw [Finsupp.smul_single']; congr 1; ring

lemma induction_on {motive : AlgR.{u} r d hr → Prop} (x : AlgR.{u} r d hr)
    (h0 : motive 0)
    (hadd : ∀ b c y, b ∉ y.val.support → c ≠ 0 → motive y → motive (single b c + y)) :
    motive x := by
  rcases x with ⟨f⟩
  refine Finsupp.induction f h0 fun b c g hb hc ih => hadd b c ⟨g⟩ hb hc ih

/-- Embedding of `ZMod 2` into `AlgR r d hr` via `0 ↦ 0, 1 ↦ 1`. -/
noncomputable def zmodHom : ZMod 2 →+* AlgR.{u} r d hr where
  toFun c := if c = 0 then 0 else 1
  map_zero' := rfl
  map_one' := if_neg one_ne_zero
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb, mul_ne_zero ha hb]
  map_add' a b := by
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx => by
      match x with
      | 0 => exact (hx rfl).elim
      | 1 => rfl
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · rw [hz2 a ha, hz2 b hb]
        have h11 : (1 : AlgR.{u} r d hr) + 1 = 0 := by
          rw [one_def, ← single_add, baseField_add_self, single_zero]
        have h11z : (1 : ZMod 2) + 1 = 0 := rfl
        have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
        simp [h11z, h10, h11]

end AlgR

end MonomialAlgebra

/-! ### Section 4. Stratum structure, von Neumann regularity, and `rightGlobalDim = 1` -/

section StrataAndRightDim

/-- The active stratum `S(b) = {j | b j ≠ none}` of a basis tuple `b : TupleBasis r`. -/
def tupleStratum {r : ℕ} (b : TupleBasis.{u} r) : Finset (Fin r) :=
  Finset.univ.filter fun j => (b j).isSome

lemma tupleStratum_one (r : ℕ) : tupleStratum (tupleOne.{u} r) = ∅ := by
  ext j; simp [tupleStratum, tupleOne]

lemma tupleStratum_mul {r d : ℕ} (hr : r ≤ d + 1) (b₁ b₂ : TupleBasis.{u} r) :
    tupleStratum (tupleMulBasis.{u} hr b₁ b₂) = tupleStratum b₁ ∪ tupleStratum b₂ := by
  ext j
  simp only [tupleStratum, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  change ((factorMul.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le j.2 hr)) (b₁ j) (b₂ j)).2).isSome =
      true ↔
    (b₁ j).isSome = true ∨ (b₂ j).isSome = true
  cases b₁ j with
  | none => cases b₂ j <;> simp [factorMul]
  | some p =>
    rcases p with ⟨_, _⟩
    cases b₂ j with
    | none => simp [factorMul]
    | some q => rcases q with ⟨_, _⟩; simp [factorMul]

/-- Row and column types for the stratum `S ⊆ Fin r`. Note `RowS S` is countable! -/
abbrev RowS {r : ℕ} (S : Finset (Fin r)) : Type := ∀ _ : S, ℕ
abbrev ColS {r : ℕ} (S : Finset (Fin r)) : Type u := ∀ j : S, FuncBasis.{u} j.1.val

/-- Construct a basis tuple in stratum `S` from a row `k : RowS S` and column `w : ColS S`. -/
def mkStratumTuple {r : ℕ} (S : Finset (Fin r)) (k : RowS S) (w : ColS.{u} S) :
    TupleBasis.{u} r :=
  fun j => if h : j ∈ S then some (k ⟨j, h⟩, w ⟨j, h⟩) else none

lemma mkStratumTuple_stratum {r : ℕ} (S : Finset (Fin r)) (k : RowS S) (w : ColS.{u} S) :
    tupleStratum (mkStratumTuple.{u} S k w) = S := by
  ext j
  by_cases h : j ∈ S <;> simp [tupleStratum, mkStratumTuple, h]

lemma mkStratumTuple_inj {r : ℕ} (S : Finset (Fin r))
    {k₁ k₂ : RowS S} {w₁ w₂ : ColS.{u} S}
    (h : mkStratumTuple.{u} S k₁ w₁ = mkStratumTuple.{u} S k₂ w₂) :
    k₁ = k₂ ∧ w₁ = w₂ := by
  constructor
  · funext ⟨j, hj⟩
    have hj' := congr_fun h j
    simp only [mkStratumTuple, hj, ↓reduceDIte, Option.some.injEq] at hj'
    exact (Prod.mk.inj hj').1
  · funext ⟨j, hj⟩
    have hj' := congr_fun h j
    simp only [mkStratumTuple, hj, ↓reduceDIte, Option.some.injEq] at hj'
    exact (Prod.mk.inj hj').2

lemma exists_mkStratumTuple {r : ℕ} {S : Finset (Fin r)} {b : TupleBasis.{u} r}
    (hb : tupleStratum b = S) :
    ∃ (k : RowS S) (w : ColS.{u} S), b = mkStratumTuple.{u} S k w := by
  have hsome : ∀ j : S, (b j.1).isSome = true := fun j => by
    have : j.1 ∈ tupleStratum b := hb ▸ j.2
    exact (Finset.mem_filter.mp this).2
  let k : RowS S := fun j => ((b j.1).get (hsome j)).1
  let w : ColS.{u} S := fun j => ((b j.1).get (hsome j)).2
  refine ⟨k, w, funext fun j => ?_⟩
  dsimp only [mkStratumTuple]
  by_cases hj : j ∈ S
  · rw [dif_pos hj]
    have hget : some ((b j).get (hsome ⟨j, hj⟩)) = b j := Option.some_get _
    exact hget.symm
  · rw [dif_neg hj]
    have hnot : j ∉ tupleStratum b := hb ▸ hj
    simp only [tupleStratum, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    cases hbj : b j with
    | none => rfl
    | some p => rw [hbj] at hnot; simp at hnot

/-- Pairing `⟨w, k⟩ = ∏_{j ∈ S} evalFunc (w j) (k j)` on stratum `S`. -/
noncomputable def pairS {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (w : ColS.{u} S) (k : RowS S) : BaseField.{u} d :=
  ∏ j : S, evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le j.1.2 hr)) (w j) (k j)

/-- Point functional `δ_m ∈ ColS S` with `pairS S (deltaCol S m) k = (if m = k then 1 else 0)`. -/
def deltaCol {r : ℕ} (S : Finset (Fin r)) (m : RowS S) : ColS.{u} S :=
  fun j => Sum.inl (m j)

lemma pairS_deltaCol {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (m k : RowS S) :
    pairS.{u} hr S (deltaCol S m) k = if m = k then 1 else 0 := by
  classical
  dsimp only [pairS, deltaCol, evalFunc]
  by_cases h : m = k
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ j : S, m j ≠ k j := by
      by_contra hall
      exact h (funext fun j => Classical.byContradiction fun hj => hall ⟨j, hj⟩)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma mkStratumTuple_mul {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (k₁ k₂ : RowS S) (w₁ w₂ : ColS.{u} S) :
    AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) 1 *
      AlgR.single (hr := hr) (mkStratumTuple.{u} S k₂ w₂) 1 =
      AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₂) (pairS.{u} hr S w₁ k₂) := by
  rw [AlgR.single_mul_single', one_mul, one_mul]
  congr 1
  · funext j
    dsimp only [tupleMulBasis, mkStratumTuple]
    by_cases hj : j ∈ S <;> simp [hj, factorMul]
  · dsimp only [tupleMulCoeff, pairS, mkStratumTuple]
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun j _ hj => by simp [hj, factorMul]),
      ← Finset.prod_attach S]
    simp only [Finset.univ_eq_attach]
    exact Finset.prod_congr rfl fun j _ => by simp [j.2, factorMul]

/-- Left non-degeneracy of the tensor-product pairing `pairS hr S`. -/
lemma pairS_nondeg {r d : ℕ} (hr : r ≤ d + 1) :
    ∀ (S : Finset (Fin r)) (Φ : ColS.{u} S →₀ BaseField.{u} d),
      (∀ k : RowS S, Φ.sum (fun w c => c * pairS.{u} hr S w k) = 0) → Φ = 0 := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro Φ hΦ
    refine Finsupp.ext fun w => ?_
    have h0 := hΦ (fun j => (Finset.notMem_empty j.1 j.2).elim)
    rw [Finsupp.sum, Finset.sum_eq_single w] at h0
    · have hp : pairS.{u} hr ∅ w (fun j => (Finset.notMem_empty j.1 j.2).elim) = 1 :=
        Finset.prod_eq_one fun j _ => (Finset.notMem_empty j.1 j.2).elim
      rwa [hp, mul_one] at h0
    · intro w' _ hne
      exact (hne (funext fun j => (Finset.notMem_empty j.1 j.2).elim)).elim
    · intro hnot
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  · intro a T haT ih Φ hΦ
    by_contra hne
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, Φ w₀ ≠ 0 := by
      by_contra hall
      exact hne (Finsupp.ext fun w => Classical.byContradiction fun hw => hall ⟨w, hw⟩)
    let wHead : FuncBasis.{u} a.val := w₀ ⟨a, Finset.mem_insert_self a T⟩
    let slice : FuncBasis.{u} a.val → (ColS.{u} T →₀ BaseField.{u} d) := fun wa =>
      { support := (Φ.support.filter fun w =>
          w ⟨a, Finset.mem_insert_self a T⟩ = wa).image
          (fun w (j : T) => w ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        toFun := fun wT => Φ (fun j =>
          if h : j.1 = a then cast (by rw [h]) wa
          else wT ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩)
        mem_support_toFun := fun wT => by
          simp only [Finset.mem_image, Finset.mem_filter, Finsupp.mem_support_iff]
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
            convert hw1 with j
            by_cases h : j.1 = a
            · rcases j with ⟨jv, hjv⟩; dsimp only at h; subst h; simp [hw2]
            · simp [h]
          · intro hnz
            refine ⟨fun j => if h : j.1 = a then cast (by rw [h]) wa
              else wT ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩,
              ⟨hnz, by simp⟩, funext fun j => dif_neg (fun he : j.1 = a => haT (he ▸ j.2))⟩ }
    have hslice_ne : slice wHead ≠ 0 := by
      intro hz
      apply hw₀
      have hval : slice wHead (fun j => w₀ ⟨j.1, Finset.mem_insert_of_mem j.2⟩) = 0 := by
        rw [hz]; rfl
      rw [← hval]; symm; change Φ _ = Φ w₀; congr 1; funext ⟨jv, hjv⟩
      by_cases h : jv = a
      · subst h; simp [wHead]
      · simp [h]
    have hex_kT : ∃ kT : RowS T,
        (slice wHead).sum (fun wT c => c * pairS.{u} hr T wT kT) ≠ 0 := by
      by_contra hall
      exact hslice_ne (ih (slice wHead) fun kT =>
        Classical.byContradiction fun hk => hall ⟨kT, hk⟩)
    obtain ⟨kT, hkT⟩ := hex_kT
    let Wset : Finset (FuncBasis.{u} a.val) :=
      Φ.support.image fun w => w ⟨a, Finset.mem_insert_self a T⟩
    let ψ : FuncBasis.{u} a.val →₀ BaseField.{u} d :=
      Finsupp.onFinset Wset
        (fun wa => (slice wa).sum (fun wT c => c * pairS.{u} hr T wT kT))
        (fun wa hnz => by
          by_contra hnot
          apply hnz
          have hs0 : slice wa = 0 := by
            ext wT
            by_contra hwz
            have hmem : (fun j : (insert a T : Finset (Fin r)) =>
                if h : j.1 = a then cast (by rw [h]) wa
                else wT ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩) ∈ Φ.support :=
              Finsupp.mem_support_iff.mpr hwz
            apply hnot
            refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
            simp
          rw [hs0, Finsupp.sum_zero_index])
    have hψ_zero : ∀ ka : ℕ, ψ.sum (fun wa c =>
        c * evalFunc.{u} (by have := a.2; omega : a.val ≤ d) wa ka) = 0 := by
      intro ka
      let k : RowS (insert a T) := fun j =>
        if h : j.1 = a then ka else kT ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      rw [← hΦ k]
      have h1 : ψ.sum (fun wa c =>
          c * evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le a.2 hr)) wa ka) =
          ∑ wa ∈ Wset, ((slice wa).sum (fun wT c => c * pairS.{u} hr T wT kT)) *
            evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le a.2 hr)) wa ka :=
        Finsupp.sum_of_support_subset ψ (Finsupp.support_onFinset_subset) _ (fun _ _ => zero_mul _)
      rw [h1]
      have h2 : ∀ wa ∈ Wset,
          ((slice wa).sum (fun wT c => c * pairS.{u} hr T wT kT)) *
            evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le a.2 hr)) wa ka =
          ∑ w ∈ Φ.support with w ⟨a, Finset.mem_insert_self a T⟩ = wa,
            Φ w * pairS.{u} hr (insert a T) w k := by
        intro wa _
        rw [Finsupp.sum, Finset.sum_mul]
        change ∑ wT ∈ (Φ.support.filter fun w =>
            w ⟨a, Finset.mem_insert_self a T⟩ = wa).image
            (fun w (j : T) => w ⟨j.1, Finset.mem_insert_of_mem j.2⟩), _ = _
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hwa : w ⟨a, Finset.mem_insert_self a T⟩ = wa := (Finset.mem_filter.mp hw).2
          have hweq : (fun j : (insert a T : Finset (Fin r)) =>
              if h : j.1 = a then cast (by rw [h]) wa
              else w ⟨j.1, Finset.mem_insert_of_mem
                ((Finset.mem_insert.mp j.2).resolve_left h)⟩) = w := by
            funext ⟨jv, hjv⟩
            by_cases h : jv = a
            · subst h; simp [hwa]
            · simp [h]
          change Φ _ * pairS.{u} hr T _ kT *
            evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le a.2 hr)) wa ka = _
          rw [hweq, mul_assoc]
          congr 1
          dsimp only [pairS]
          rw [mul_comm]
          let ef : Fin r → BaseField.{u} d := fun jv =>
            if hjv : jv ∈ insert a T then
              evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le jv.2 hr)) (w ⟨jv, hjv⟩) (k ⟨jv, hjv⟩)
            else 0
          have hsplit : ∏ j : (insert a T : Finset (Fin r)),
              evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le j.1.2 hr)) (w j) (k j) =
              evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le a.2 hr))
                (w ⟨a, Finset.mem_insert_self a T⟩)
                (k ⟨a, Finset.mem_insert_self a T⟩) *
              ∏ j : T, evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le j.1.2 hr))
                (w ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                (k ⟨j.1, Finset.mem_insert_of_mem j.2⟩) := by
            have hL : ∏ j : (insert a T : Finset (Fin r)),
                evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le j.1.2 hr)) (w j) (k j) =
                ∏ jv ∈ insert a T, ef jv := by
              rw [← Finset.prod_attach (insert a T)]; simp only [Finset.univ_eq_attach]
              exact Finset.prod_congr rfl fun j _ => by dsimp only [ef]; rw [dif_pos j.2]
            have hR : ∏ j : T, evalFunc.{u} (Nat.le_of_lt_succ (lt_of_lt_of_le j.1.2 hr))
                (w ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                (k ⟨j.1, Finset.mem_insert_of_mem j.2⟩) = ∏ jv ∈ T, ef jv := by
              rw [← Finset.prod_attach T]; simp only [Finset.univ_eq_attach]
              exact Finset.prod_congr rfl fun j _ => by
                dsimp only [ef]; rw [dif_pos (Finset.mem_insert_of_mem j.2)]
            rw [hL, hR, Finset.prod_insert haT]; congr 1
            exact dif_pos (Finset.mem_insert_self a T)
          rw [hsplit, hwa]
          congr 1
          · simp [k]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hja : j.1 ≠ a := fun he => haT (he ▸ j.2)
            simp [k, hja]
        · intro w₁ hw₁ w₂ hw₂ hres
          have h1a := (Finset.mem_filter.mp hw₁).2
          have h2a := (Finset.mem_filter.mp hw₂).2
          funext ⟨jv, hjv⟩
          by_cases h : jv = a
          · subst h; exact h1a.trans h2a.symm
          · have hjT : jv ∈ T := (Finset.mem_insert.mp hjv).resolve_left h
            exact congr_fun hres ⟨jv, hjT⟩
      rw [Finset.sum_congr rfl h2, ← Finset.sum_biUnion]
      · have hbi : Wset.biUnion (fun wa => Φ.support.filter fun w =>
            w ⟨a, Finset.mem_insert_self a T⟩ = wa) = Φ.support := by
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_filter, Wset, Finset.mem_image]
          exact ⟨fun ⟨_, _, hw, _⟩ => hw, fun hw => ⟨_, ⟨w, hw, rfl⟩, hw, rfl⟩⟩
        rw [hbi, Finsupp.sum]
      · intro wa₁ _ wa₂ _ h12 s hs1 hs2 w hw
        exact (h12 ((Finset.mem_filter.mp (hs1 hw)).2.symm.trans
          (Finset.mem_filter.mp (hs2 hw)).2)).elim
    have hψ0 := evalFunc_nondeg (by have := a.2; omega : a.val ≤ d) ψ hψ_zero
    apply hkT
    change ψ wHead = 0
    rw [hψ0]; rfl

/-- The `K_d`-subspace `F_S` of `AlgR r d hr` spanned by basis tuples with stratum equal to `S`. -/
def inStratum {r d : ℕ} {hr : r ≤ d + 1} (S : Finset (Fin r)) (x : AlgR.{u} r d hr) : Prop :=
  ∀ b ∈ x.val.support, tupleStratum b = S

lemma inStratum_zero {r d : ℕ} {hr : r ≤ d + 1} (S : Finset (Fin r)) :
    inStratum S (0 : AlgR.{u} r d hr) := fun _ hb => (Finset.notMem_empty _ hb).elim

lemma inStratum_add {r d : ℕ} {hr : r ≤ d + 1} {S : Finset (Fin r)}
    {x y : AlgR.{u} r d hr} (hx : inStratum S x) (hy : inStratum S y) :
    inStratum S (x + y) := fun b hb => by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
  · exact hx b h1
  · exact hy b h2

lemma inStratum_smul {r d : ℕ} {hr : r ≤ d + 1} {S : Finset (Fin r)}
    (c : BaseField.{u} d) {x : AlgR.{u} r d hr} (hx : inStratum S x) :
    inStratum S (c • x) := fun b hb => hx b (Finsupp.support_smul hb)

lemma inStratum_single {r d : ℕ} {hr : r ≤ d + 1} {S : Finset (Fin r)}
    {b : TupleBasis.{u} r} (hb : tupleStratum b = S) (c : BaseField.{u} d) :
    inStratum S (AlgR.single (hr := hr) b c) := fun _ hb' =>
  (Finset.mem_singleton.mp (Finsupp.support_single_subset hb')) ▸ hb

lemma inStratum_mul {r d : ℕ} {hr : r ≤ d + 1} {S₁ S₂ : Finset (Fin r)}
    {x y : AlgR.{u} r d hr} (hx : inStratum S₁ x) (hy : inStratum S₂ y) :
    inStratum (S₁ ∪ S₂) (x * y) := by
  intro b hb
  classical
  obtain ⟨b₁, hb₁, hb'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
  obtain ⟨b₂, hb₂, hb''⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb')
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hb'')
  rw [heq, tupleStratum_mul, hx b₁ hb₁, hy b₂ hb₂]

/-- Operator representation of an element `x` in stratum `S` on the row space `RowS S →₀ K_d`. -/
noncomputable def stratumOp {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (x : AlgR.{u} r d hr) : (RowS S →₀ BaseField.{u} d) →ₗ[BaseField.{u} d]
      (RowS S →₀ BaseField.{u} d) :=
  Finsupp.linearCombination (BaseField.{u} d) fun k =>
    x.val.sum fun b c =>
      if hb : tupleStratum b = S then
        let k₁ : RowS S := fun j => ((b j.1).get (by
          have : j.1 ∈ tupleStratum b := hb ▸ j.2
          exact (Finset.mem_filter.mp this).2)).1
        let w₁ : ColS.{u} S := fun j => ((b j.1).get (by
          have : j.1 ∈ tupleStratum b := hb ▸ j.2
          exact (Finset.mem_filter.mp this).2)).2
        Finsupp.single k₁ (c * pairS.{u} hr S w₁ k)
      else 0

lemma stratumOp_single_apply {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (k₁ k : RowS S) (w₁ : ColS.{u} S) (c : BaseField.{u} d) :
    stratumOp.{u} hr S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c)
      (Finsupp.single k 1) = Finsupp.single k₁ (c * pairS.{u} hr S w₁ k) := by
  dsimp only [stratumOp, AlgR.single]
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.sum_single_index (by simp)]
  rw [dif_pos (mkStratumTuple_stratum S k₁ w₁)]
  have hk : (fun j : S => (((mkStratumTuple.{u} S k₁ w₁) j.1).get (by
      simp [mkStratumTuple, j.2])).1) = k₁ := by
    funext j; simp [mkStratumTuple, j.2]
  have hw : (fun j : S => (((mkStratumTuple.{u} S k₁ w₁) j.1).get (by
      simp [mkStratumTuple, j.2])).2) = w₁ := by
    funext j; simp [mkStratumTuple, j.2]
  rw [hk, hw]

lemma stratumOp_add {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (x y : AlgR.{u} r d hr) :
    stratumOp.{u} hr S (x + y) = stratumOp.{u} hr S x + stratumOp.{u} hr S y := by
  refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, stratumOp,
    Finsupp.linearCombination_single, one_smul, AlgR.add_val]
  refine Finsupp.sum_add_index' (fun b => by split_ifs <;> simp) (fun b c₁ c₂ => ?_)
  split_ifs
  · rw [add_mul, Finsupp.single_add]
  · simp

lemma stratumOp_mul {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    {x y : AlgR.{u} r d hr} (hx : inStratum S x) (hy : inStratum S y) :
    stratumOp.{u} hr S (x * y) = (stratumOp.{u} hr S x).comp (stratumOp.{u} hr S y) := by
  classical
  have hsingle : ∀ k₁ w₁ c₁ k₂ w₂ c₂,
      stratumOp.{u} hr S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁ *
        AlgR.single (hr := hr) (mkStratumTuple.{u} S k₂ w₂) c₂) =
      (stratumOp.{u} hr S (AlgR.single (mkStratumTuple.{u} S k₁ w₁) c₁)).comp
        (stratumOp.{u} hr S (AlgR.single (mkStratumTuple.{u} S k₂ w₂) c₂)) := by
    intro k₁ w₁ c₁ k₂ w₂ c₂
    have hmul : AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁ *
        AlgR.single (hr := hr) (mkStratumTuple.{u} S k₂ w₂) c₂ =
        AlgR.single (mkStratumTuple.{u} S k₁ w₂) (c₁ * c₂ * pairS.{u} hr S w₁ k₂) := by
      have h1 := mkStratumTuple_mul hr S k₁ k₂ w₁ w₂
      have hc1 : AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁ =
          c₁ • AlgR.single (mkStratumTuple.{u} S k₁ w₁) 1 := by
        rw [AlgR.smul_single, mul_one]
      have hc2 : AlgR.single (hr := hr) (mkStratumTuple.{u} S k₂ w₂) c₂ =
          c₂ • AlgR.single (mkStratumTuple.{u} S k₂ w₂) 1 := by
        rw [AlgR.smul_single, mul_one]
      rw [hc1, hc2, AlgR.smul_mul_assoc', AlgR.mul_smul_comm', h1,
        AlgR.smul_single, AlgR.smul_single, mul_assoc]
    refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hmul, stratumOp_single_apply]
    have hlin : (stratumOp.{u} hr S (AlgR.single (mkStratumTuple.{u} S k₁ w₁) c₁))
        (Finsupp.single k₂ (c₂ * pairS.{u} hr S w₂ k)) =
        (c₂ * pairS.{u} hr S w₂ k) •
          (stratumOp.{u} hr S (AlgR.single (mkStratumTuple.{u} S k₁ w₁) c₁))
            (Finsupp.single k₂ 1) := by
      rw [← map_smul, Finsupp.smul_single', mul_one]
    rw [hlin, stratumOp_single_apply, Finsupp.smul_single']
    congr 1; ring
  have hleft : ∀ k₁ w₁ c₁,
      stratumOp.{u} hr S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁ * y) =
      (stratumOp.{u} hr S (AlgR.single (mkStratumTuple.{u} S k₁ w₁) c₁)).comp
        (stratumOp.{u} hr S y) := by
    intro k₁ w₁ c₁
    exact AlgR.induction_on (motive := fun y => inStratum S y →
      stratumOp.{u} hr S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁ * y) =
      (stratumOp.{u} hr S (AlgR.single (mkStratumTuple.{u} S k₁ w₁) c₁)).comp
        (stratumOp.{u} hr S y)) y (fun _ => by
      ext; simp [stratumOp, AlgR.zero_val]) (fun b₂ c₂ y' hb₂ hc₂ ih hy => by
    have hsupp : b₂ ∈ (AlgR.single (hr := hr) b₂ c₂ + y').val.support := by
      refine Finsupp.mem_support_iff.mpr ?_
      change Finsupp.single b₂ c₂ b₂ + y'.val b₂ ≠ 0
      rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb₂, add_zero]
      exact hc₂
    have hy' : inStratum S y' := fun b hb => hy b (Finsupp.mem_support_iff.mpr (by
      change Finsupp.single b₂ c₂ b + y'.val b ≠ 0
      rw [Finsupp.single_apply, if_neg (fun he : b₂ = b => hb₂ (he.symm ▸ hb)), zero_add]
      exact Finsupp.mem_support_iff.mp hb))
    obtain ⟨k₂, w₂, rfl⟩ := exists_mkStratumTuple (hy b₂ hsupp)
    rw [mul_add, stratumOp_add, stratumOp_add, LinearMap.comp_add, hsingle, ih hy']) hy
  refine AlgR.induction_on (motive := fun x => inStratum S x →
    stratumOp.{u} hr S (x * y) = (stratumOp.{u} hr S x).comp (stratumOp.{u} hr S y))
    x (fun _ => LinearMap.ext fun v => by
      have h0 : stratumOp.{u} hr S (0 : AlgR.{u} r d hr) = 0 := by
        ext k m; simp [stratumOp, AlgR.zero_val]
      simp [h0])
    (fun b₁ c₁ x' hb₁ hc₁ ih hx => ?_) hx
  have hsupp : b₁ ∈ (AlgR.single (hr := hr) b₁ c₁ + x').val.support := by
    refine Finsupp.mem_support_iff.mpr ?_
    change Finsupp.single b₁ c₁ b₁ + x'.val b₁ ≠ 0
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb₁, add_zero]
    exact hc₁
  have hx' : inStratum S x' := fun b hb => hx b (Finsupp.mem_support_iff.mpr (by
    change Finsupp.single b₁ c₁ b + x'.val b ≠ 0
    rw [Finsupp.single_apply, if_neg (fun he : b₁ = b => hb₁ (he.symm ▸ hb)), zero_add]
    exact Finsupp.mem_support_iff.mp hb))
  obtain ⟨k₁, w₁, rfl⟩ := exists_mkStratumTuple (hx b₁ hsupp)
  rw [add_mul, stratumOp_add, stratumOp_add, LinearMap.add_comp, hleft, ih hx']

/-- Row decomposition of `x ∈ F_S` into `rowCoeff S x k₀ : ColS S →₀ K_d`. -/
noncomputable def rowCoeff {r d : ℕ} {hr : r ≤ d + 1} (S : Finset (Fin r))
    (x : AlgR.{u} r d hr) (k₀ : RowS S) : ColS.{u} S →₀ BaseField.{u} d := by
  classical
  let supp : Finset (ColS.{u} S) :=
    x.val.support.biUnion fun b =>
      if hb : tupleStratum b = S then
        let k₁ : RowS S := fun j => ((b j.1).get (by
          have : j.1 ∈ tupleStratum b := hb ▸ j.2; exact (Finset.mem_filter.mp this).2)).1
        let w₁ : ColS.{u} S := fun j => ((b j.1).get (by
          have : j.1 ∈ tupleStratum b := hb ▸ j.2; exact (Finset.mem_filter.mp this).2)).2
        if k₁ = k₀ then {w₁} else ∅
      else ∅
  exact Finsupp.onFinset supp (fun w => x.val (mkStratumTuple.{u} S k₀ w)) fun w hnz => by
    have hmem : mkStratumTuple.{u} S k₀ w ∈ x.val.support := Finsupp.mem_support_iff.mpr hnz
    refine Finset.mem_biUnion.mpr ⟨mkStratumTuple.{u} S k₀ w, hmem, ?_⟩
    rw [dif_pos (mkStratumTuple_stratum S k₀ w)]
    have hk : (fun j : S => (((mkStratumTuple.{u} S k₀ w) j.1).get (by
        simp [mkStratumTuple, j.2])).1) = k₀ := funext fun j => by simp [mkStratumTuple, j.2]
    have hw : (fun j : S => (((mkStratumTuple.{u} S k₀ w) j.1).get (by
        simp [mkStratumTuple, j.2])).2) = w := funext fun j => by simp [mkStratumTuple, j.2]
    rw [if_pos hk, hw]
    exact Finset.mem_singleton_self w

lemma stratumOp_eval_eq_rowCoeff {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    {x : AlgR.{u} r d hr} (hx : inStratum S x) (k k₀ : RowS S) :
    stratumOp.{u} hr S x (Finsupp.single k 1) k₀ =
      (rowCoeff S x k₀).sum (fun w c => c * pairS.{u} hr S w k) := by
  classical
  have h1 : ∀ k₁ w₁ c₁,
      (rowCoeff S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁) k₀).sum
        (fun w c => c * pairS.{u} hr S w k) =
      (if k₁ = k₀ then c₁ * pairS.{u} hr S w₁ k else 0) := by
    intro k₁ w₁ c₁
    by_cases hk : k₁ = k₀
    · subst hk
      rw [if_pos rfl]
      by_cases hc : c₁ = 0
      · subst hc
        have h0 : rowCoeff S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) 0) k₁ = 0 := by
          ext w; simp [rowCoeff, AlgR.single]
        rw [h0, Finsupp.sum_zero_index, zero_mul]
      · have heq : rowCoeff S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁) k₁ =
            Finsupp.single w₁ c₁ := by
          ext w
          change (Finsupp.single (mkStratumTuple.{u} S k₁ w₁) c₁) (mkStratumTuple.{u} S k₁ w) =
            Finsupp.single w₁ c₁ w
          by_cases hw : w₁ = w
          · subst hw; exact Finsupp.single_eq_same.trans Finsupp.single_eq_same.symm
          · have hne : mkStratumTuple.{u} S k₁ w₁ ≠ mkStratumTuple.{u} S k₁ w :=
              fun he => hw (mkStratumTuple_inj S he).2
            rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hw)]
        rw [heq, Finsupp.sum_single_index (zero_mul _)]
    · rw [if_neg hk]
      have h0 : rowCoeff S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c₁) k₀ = 0 := by
        ext w
        change (Finsupp.single (mkStratumTuple.{u} S k₁ w₁) c₁) (mkStratumTuple.{u} S k₀ w) = 0
        exact Finsupp.single_eq_of_ne fun he => hk (mkStratumTuple_inj S he).1.symm
      rw [h0, Finsupp.sum_zero_index]
  refine AlgR.induction_on (motive := fun x => inStratum S x →
    stratumOp.{u} hr S x (Finsupp.single k 1) k₀ =
      (rowCoeff S x k₀).sum (fun w c => c * pairS.{u} hr S w k)) x (fun _ => by
    have h0 : rowCoeff S (0 : AlgR.{u} r d hr) k₀ = 0 := by ext w; rfl
    rw [h0, Finsupp.sum_zero_index]
    simp [stratumOp, AlgR.zero_val]) (fun b c y hb hc ih hx => ?_) hx
  have hsupp : b ∈ (AlgR.single (hr := hr) b c + y).val.support := Finsupp.mem_support_iff.mpr (by
    change Finsupp.single b c b + y.val b ≠ 0
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb, add_zero]; exact hc)
  have hy : inStratum S y := fun b' hb' => hx b' (Finsupp.mem_support_iff.mpr (by
    change Finsupp.single b c b' + y.val b' ≠ 0
    rw [Finsupp.single_apply, if_neg (fun he : b = b' => hb (he.symm ▸ hb')), zero_add]
    exact Finsupp.mem_support_iff.mp hb'))
  obtain ⟨k₁, w₁, rfl⟩ := exists_mkStratumTuple (hx b hsupp)
  have hrc : rowCoeff S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c + y) k₀ =
      rowCoeff S (AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w₁) c) k₀ + rowCoeff S y k₀ := by
    ext w; rfl
  rw [stratumOp_add, LinearMap.add_apply, Finsupp.add_apply, stratumOp_single_apply,
    hrc, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    h1, ih hy, Finsupp.single_apply]

lemma stratumOp_inj {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    {x : AlgR.{u} r d hr} (hx : inStratum S x)
    (hop : stratumOp.{u} hr S x = 0) : x = 0 := by
  have hrc : ∀ k₀ : RowS S, rowCoeff S x k₀ = 0 := fun k₀ =>
    pairS_nondeg hr S (rowCoeff S x k₀) fun k => by
      rw [← stratumOp_eval_eq_rowCoeff hr S hx k k₀, hop]; rfl
  apply AlgR.ext; refine Finsupp.ext fun b => ?_
  by_cases hb : b ∈ x.val.support
  · obtain ⟨k₀, w₀, rfl⟩ := exists_mkStratumTuple (hx b hb)
    change rowCoeff S x k₀ w₀ = 0
    rw [hrc k₀]; rfl
  · exact Finsupp.notMem_support_iff.mp hb

/-- Every single stratum `F_S` is non-unital von Neumann regular. -/
lemma stratum_vnr {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    {x : AlgR.{u} r d hr} (hx : inStratum S x) :
    ∃ y : AlgR.{u} r d hr, inStratum S y ∧ x * y * x = x := by
  classical
  let K := BaseField.{u} d
  let T := stratumOp.{u} hr S x
  let Rset : Finset (RowS S) := x.val.support.biUnion fun b =>
    if hb : tupleStratum b = S then
      {fun j => ((b j.1).get (by
        have : j.1 ∈ tupleStratum b := hb ▸ j.2; exact (Finset.mem_filter.mp this).2)).1}
    else ∅
  have hrange_supp : ∀ v : RowS S →₀ K, (T v).support ⊆ Rset := by
    intro v k hk
    have hTv : T v = v.sum (fun k' c' => c' • T (Finsupp.single k' 1)) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      rw [Finsupp.sum, map_sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun k' _ => by
        rw [show Finsupp.single k' (v k') = v k' • Finsupp.single k' 1 by
          rw [Finsupp.smul_single', mul_one], map_smul]
    rw [hTv] at hk
    obtain ⟨k', _, hk'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hk)
    have hk'' := Finsupp.support_smul hk'
    have hTk' : (T (Finsupp.single k' 1)).support ⊆ Rset := by
      intro m hm
      have hT1 : T (Finsupp.single k' 1) = x.val.sum fun b c =>
          if hb : tupleStratum b = S then
            Finsupp.single (fun j : S => ((b j.1).get (by
              have : j.1 ∈ tupleStratum b := hb ▸ j.2
              exact (Finset.mem_filter.mp this).2)).1)
              (c * pairS.{u} hr S (fun j : S => ((b j.1).get (by
                have : j.1 ∈ tupleStratum b := hb ▸ j.2
                exact (Finset.mem_filter.mp this).2)).2) k')
          else 0 := by
        change Finsupp.linearCombination K _ (Finsupp.single k' (1 : K)) = _
        rw [Finsupp.linearCombination_single, one_smul]
      rw [hT1] at hm
      obtain ⟨b, hb, hmb⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hm)
      rw [dif_pos (hx b hb)] at hmb
      have hmeq := Finset.mem_singleton.mp (Finsupp.support_single_subset hmb)
      refine Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩
      rw [dif_pos (hx b hb), hmeq]; exact Finset.mem_singleton_self _
    exact hTk' hk''
  let U := LinearMap.range T
  have hdual_gen : ∀ (n : ℕ) (s : Finset (RowS S)), s.card = n →
      ∀ (W : Submodule K (RowS S →₀ K)), (∀ w ∈ W, w.support ⊆ s) →
      ∃ (m : ℕ) (bU : Fin m → W) (dc : Fin m → RowS S → K),
        ∀ w : W, w.1 = ∑ i : Fin m, (∑ k ∈ s, dc i k * w.1 k) • (bU i).1 := by
    intro n
    induction n with
    | zero =>
      intro s hs W hW
      refine ⟨0, Fin.elim0, Fin.elim0, fun w => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finsupp.support_eq_empty.mp
        (Finset.subset_empty.mp (Finset.card_eq_zero.mp hs ▸ hW w.1 w.2))
    | succ n ih =>
      intro s hs W hW
      by_cases hne : ∃ w₀ : W, w₀.1 ≠ 0
      · obtain ⟨w₀, hw₀⟩ := hne
        obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hw₀
        have hk₀s : k₀ ∈ s := hW w₀.1 w₀.2 hk₀
        have hc₀ : w₀.1 k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
        let s' := s.erase k₀
        let W' : Submodule K (RowS S →₀ K) :=
          { carrier := { v | v ∈ W ∧ v k₀ = 0 }
            zero_mem' := ⟨W.zero_mem, rfl⟩
            add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
            smul_mem' := fun c _ ha => ⟨W.smul_mem c ha.1, by simp [ha.2]⟩ }
        have hW' : ∀ v ∈ W', v.support ⊆ s' := fun v hv k hk =>
          Finset.mem_erase.mpr
            ⟨fun he => Finsupp.mem_support_iff.mp hk (he ▸ hv.2), hW v hv.1 hk⟩
        obtain ⟨m', b', dc', hrec⟩ :=
          ih s' (by rw [Finset.card_erase_of_mem hk₀s, hs]; omega) W' hW'
        let dc0 : RowS S → K := fun k => if k = k₀ then (w₀.1 k₀)⁻¹ else 0
        let dcs : Fin m' → RowS S → K := fun i k =>
          if k = k₀ then -(w₀.1 k₀)⁻¹ * (∑ j ∈ s', dc' i j * w₀.1 j) else dc' i k
        refine ⟨m' + 1, Fin.cons w₀ (fun i => ⟨(b' i).1, (b' i).2.1⟩),
          Fin.cons dc0 dcs, fun w => ?_⟩
        let v : W' := ⟨w.1 - ((w₀.1 k₀)⁻¹ * w.1 k₀) • w₀.1,
          W.sub_mem w.2 (W.smul_mem _ w₀.2), sub_eq_zero.mpr <|
            (one_mul (w.1 k₀)).symm.trans <| by rw [← inv_mul_cancel₀ hc₀, mul_right_comm]; rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h0 : ∑ k ∈ s, dc0 k * w.1 k = (w₀.1 k₀)⁻¹ * w.1 k₀ := by
          simp [dc0, ite_mul, hk₀s]
        have hi : ∀ i : Fin m', ∑ k ∈ s, dcs i k * w.1 k = ∑ j ∈ s', dc' i j * v.1 j := by
          intro i
          rw [← Finset.add_sum_erase s _ hk₀s]
          have hhead : dcs i k₀ * w.1 k₀ =
              (-(w₀.1 k₀)⁻¹ * (∑ j ∈ s', dc' i j * w₀.1 j)) * w.1 k₀ := by simp [dcs]
          have hrest : ∑ k ∈ s', dcs i k * w.1 k = ∑ j ∈ s', dc' i j * w.1 j :=
            Finset.sum_congr rfl fun j hj => by simp [dcs, Finset.ne_of_mem_erase hj]
          rw [hhead, hrest]
          have hfac : (-(w₀.1 k₀)⁻¹ * (∑ j ∈ s', dc' i j * w₀.1 j)) * w.1 k₀ =
              -((w₀.1 k₀)⁻¹ * w.1 k₀) * (∑ j ∈ s', dc' i j * w₀.1 j) := by ring
          rw [hfac, Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          change _ = dc' i j * (w.1 j - ((w₀.1 k₀)⁻¹ * w.1 k₀) * w₀.1 j); ring
        rw [h0, Finset.sum_congr rfl (fun i _ => by rw [hi i]), ← hrec v]
        exact (add_sub_cancel _ _).symm
      · have h0 : ∀ w : W, w.1 = 0 := fun w => Classical.not_not.mp fun h => hne ⟨w, h⟩
        exact ⟨0, Fin.elim0, Fin.elim0, fun w => by simp [h0 w]⟩
  obtain ⟨m, bU, dualCoord, hrepr⟩ :=
    hdual_gen Rset.card Rset rfl U (by rintro _ ⟨v, rfl⟩; exact hrange_supp v)
  let bCoeff : Fin m → U → K := fun i u => ∑ k ∈ Rset, dualCoord i k * u.1 k
  have hdual : ∀ (i : Fin m) (u : U), ∑ k ∈ Rset, dualCoord i k * u.1 k = bCoeff i u :=
    fun _ _ => rfl
  have hpre : ∀ i : Fin m, ∃ z : RowS S →₀ K, T z = (bU i).1 := fun i => (bU i).2
  choose z hz using hpre
  let y : AlgR.{u} r d hr :=
    ∑ i : Fin m, (z i).sum fun kz cz =>
      ∑ k ∈ Rset, AlgR.single (hr := hr) (mkStratumTuple.{u} S kz (deltaCol S k))
        (cz * dualCoord i k)
  have hyS : inStratum S y := by
    have hsum : ∀ {α : Type _} (s : Finset α) (g : α → AlgR.{u} r d hr),
        (∀ a ∈ s, inStratum S (g a)) → inStratum S (∑ a ∈ s, g a) := by
      classical
      intro α s g
      refine Finset.induction_on s (fun _ => inStratum_zero S) fun a t hat ih hgt => ?_
      rw [Finset.sum_insert hat]
      exact inStratum_add (hgt a (Finset.mem_insert_self a t))
        (ih fun a' ha' => hgt a' (Finset.mem_insert_of_mem ha'))
    refine hsum Finset.univ _ fun i _ => ?_
    rw [Finsupp.sum]
    refine hsum (z i).support _ fun kz _ => hsum Rset _ fun k _ =>
      inStratum_single (mkStratumTuple_stratum S kz (deltaCol S k)) _
  refine ⟨y, hyS, ?_⟩
  have hsum_op : ∀ {α : Type _} (s : Finset α) (g : α → AlgR.{u} r d hr),
      stratumOp.{u} hr S (∑ a ∈ s, g a) = ∑ a ∈ s, stratumOp.{u} hr S (g a) := by
    classical
    intro α s g
    refine Finset.induction_on s (by ext; simp [stratumOp, AlgR.zero_val]) fun a t hat ih => ?_
    rw [Finset.sum_insert hat, stratumOp_add, ih, Finset.sum_insert hat]
  have hy_apply : ∀ u : U, stratumOp.{u} hr S y u.1 = ∑ i : Fin m, (bCoeff i u) • z i := by
    intro u
    have hu_sum : u.1 = ∑ k₀ ∈ Rset, (u.1 k₀) • Finsupp.single k₀ (1 : K) := by
      obtain ⟨v, hv⟩ := u.2
      have hsub : u.1.support ⊆ Rset := hv ▸ hrange_supp v
      conv_lhs => rw [← Finsupp.sum_single u.1]
      rw [Finsupp.sum, ← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun k₀ _ => by rw [Finsupp.smul_single', mul_one]
      · intro k₀ _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
    dsimp only [y]
    rw [hsum_op Finset.univ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum, hsum_op (z i).support, LinearMap.sum_apply]
    have hterm : ∀ kz ∈ (z i).support,
        (stratumOp.{u} hr S (∑ k ∈ Rset,
          AlgR.single (hr := hr) (mkStratumTuple.{u} S kz (deltaCol S k))
            (z i kz * dualCoord i k))) u.1 =
        Finsupp.single kz (z i kz * bCoeff i u) := by
      intro kz _
      rw [hsum_op Rset]
      conv_lhs => rw [hu_sum]
      rw [LinearMap.sum_apply]
      have hcoll : ∀ k ∈ Rset,
          (stratumOp.{u} hr S (AlgR.single (hr := hr) (mkStratumTuple.{u} S kz (deltaCol S k))
            (z i kz * dualCoord i k))) (∑ k₀ ∈ Rset, u.1 k₀ • Finsupp.single k₀ (1 : K)) =
          Finsupp.single kz (z i kz * (dualCoord i k * u.1 k)) := by
        intro k hk
        rw [map_sum, Finset.sum_eq_single k]
        · rw [map_smul, stratumOp_single_apply, pairS_deltaCol, if_pos rfl, mul_one,
            Finsupp.smul_single']
          congr 1; ring
        · intro k' _ hne
          rw [map_smul, stratumOp_single_apply, pairS_deltaCol, if_neg (Ne.symm hne),
            mul_zero, Finsupp.single_zero, smul_zero]
        · intro hnot; exact (hnot hk).elim
      rw [Finset.sum_congr rfl hcoll, ← Finsupp.single_finsetSum, ← Finset.mul_sum, hdual i u]
    rw [Finset.sum_congr rfl hterm]
    conv_rhs => rw [← Finsupp.sum_single (z i), Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun kz _ => ?_
    rw [Finsupp.smul_single', mul_comm]
  have hxyx_sub : inStratum S (x * y * x - x) := by
    have hxy : inStratum S (x * y) := by
      have h := inStratum_mul hx hyS; rwa [Finset.union_idempotent] at h
    have hxyx : inStratum S (x * y * x) := by
      have h := inStratum_mul hxy hx; rwa [Finset.union_idempotent] at h
    have hneg : inStratum S (-x) := by
      have h := inStratum_smul (-1 : K) hx; rwa [neg_one_smul] at h
    rw [sub_eq_add_neg]
    exact inStratum_add hxyx hneg
  have hop_eq : stratumOp.{u} hr S (x * y * x) = T := by
    have hxy : inStratum S (x * y) := by
      have h := inStratum_mul hx hyS; rwa [Finset.union_idempotent] at h
    rw [stratumOp_mul hr S hxy hx, stratumOp_mul hr S hx hyS]
    refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    let u : U := ⟨T (Finsupp.single k 1), ⟨Finsupp.single k 1, rfl⟩⟩
    change T (stratumOp.{u} hr S y u.1) = u.1
    rw [hy_apply u, map_sum]
    have hsum_bU : ∑ i : Fin m, T ((bCoeff i u) • z i) =
        ∑ i : Fin m, (bCoeff i u) • (bU i).1 :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul, hz i]
    rw [hsum_bU, ← hrepr u]
  have hdiff : x * y * x - x = 0 := by
    refine stratumOp_inj hr S hxyx_sub ?_
    have hadd := stratumOp_add hr S (x * y * x - x) x
    rw [sub_add_cancel, hop_eq] at hadd
    exact LinearMap.ext fun v => add_right_cancel (congr($hadd.symm v).trans (zero_add (T v)).symm)
  exact sub_eq_zero.mp hdiff

/-- Projection of `x : AlgR r d hr` onto a single stratum `S`. -/
noncomputable def projStratum {r d : ℕ} {hr : r ≤ d + 1} (S : Finset (Fin r))
    (x : AlgR.{u} r d hr) : AlgR.{u} r d hr := by
  classical
  exact ⟨x.val.filter fun b => tupleStratum b = S⟩

lemma inStratum_proj {r d : ℕ} {hr : r ≤ d + 1} (S : Finset (Fin r))
    (x : AlgR.{u} r d hr) : inStratum S (projStratum S x) := by
  classical
  intro b hb
  by_contra hne
  exact (Finsupp.mem_support_iff.mp hb) (Finsupp.filter_apply_neg _ x.val hne)

lemma projStratum_add {r d : ℕ} {hr : r ≤ d + 1} (S : Finset (Fin r))
    (x y : AlgR.{u} r d hr) :
    projStratum S (x + y) = projStratum S x + projStratum S y := by
  classical
  exact AlgR.ext (by ext b; by_cases h : tupleStratum b = S <;>
    simp [projStratum, AlgR.add_val, h])

/-- Filtration by minimum stratum size `|S(b)| ≥ k`. -/
def inFiltration {r d : ℕ} {hr : r ≤ d + 1} (k : ℕ) (x : AlgR.{u} r d hr) : Prop :=
  ∀ b ∈ x.val.support, k ≤ (tupleStratum b).card

lemma inFiltration_add {r d : ℕ} {hr : r ≤ d + 1} {k : ℕ} {x y : AlgR.{u} r d hr}
    (hx : inFiltration k x) (hy : inFiltration k y) : inFiltration k (x + y) := fun b hb => by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
  · exact hx b h1
  · exact hy b h2

lemma inFiltration_neg {r d : ℕ} {hr : r ≤ d + 1} {k : ℕ} {x : AlgR.{u} r d hr}
    (hx : inFiltration k x) : inFiltration k (-x) := fun b hb =>
  hx b (by rwa [AlgR.neg_val, Finsupp.support_neg] at hb)

lemma inFiltration_mul_left {r d : ℕ} {hr : r ≤ d + 1} {k : ℕ}
    (x : AlgR.{u} r d hr) {y : AlgR.{u} r d hr} (hy : inFiltration k y) :
    inFiltration k (x * y) := by
  classical
  intro b hb
  obtain ⟨b₁, _, hb'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
  obtain ⟨b₂, hb₂, hb''⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb')
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb''), tupleStratum_mul]
  exact le_trans (hy b₂ hb₂) (Finset.card_le_card Finset.subset_union_right)

lemma inFiltration_mul_right {r d : ℕ} {hr : r ≤ d + 1} {k : ℕ}
    {x : AlgR.{u} r d hr} (hx : inFiltration k x) (y : AlgR.{u} r d hr) :
    inFiltration k (x * y) := by
  classical
  intro b hb
  obtain ⟨b₁, hb₁, hb'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
  obtain ⟨b₂, _, hb''⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb')
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb''), tupleStratum_mul]
  exact le_trans (hx b₁ hb₁) (Finset.card_le_card Finset.subset_union_left)

lemma projStratum_mul_of_filtration {r d : ℕ} {hr : r ≤ d + 1} {k : ℕ}
    (S : Finset (Fin r)) (hS : S.card = k)
    {x y : AlgR.{u} r d hr} (hx : inFiltration k x) (hy : inFiltration k y) :
    projStratum S (x * y) = projStratum S x * projStratum S y := by
  classical
  have hdecomp : ∀ z : AlgR.{u} r d hr, inFiltration k z →
      ∃ z' : AlgR.{u} r d hr, z = projStratum S z + z' ∧
        ∀ b ∈ z'.val.support, k ≤ (tupleStratum b).card ∧ tupleStratum b ≠ S := by
    intro z hz
    refine ⟨⟨z.val.filter fun b => ¬ (tupleStratum b = S)⟩,
      AlgR.ext (Finsupp.ext fun b => by
        symm; change (if tupleStratum b = S then z.val b else 0) +
          (if ¬ tupleStratum b = S then z.val b else 0) = z.val b
        by_cases h : tupleStratum b = S <;> simp [h]), fun b hb => ?_⟩
    have hne : tupleStratum b ≠ S := fun hs =>
      (Finsupp.mem_support_iff.mp hb) (by simp [hs])
    have hzb : b ∈ z.val.support := Finsupp.mem_support_iff.mpr fun h0 =>
      (Finsupp.mem_support_iff.mp hb) (by change (if _ then z.val b else 0) = 0; simp [h0])
    exact ⟨hz b hzb, hne⟩
  obtain ⟨x', hx_eq, hx'⟩ := hdecomp x hx
  obtain ⟨y', hy_eq, hy'⟩ := hdecomp y hy
  have hzero : ∀ u v : AlgR.{u} r d hr,
      (∀ b₁ ∈ u.val.support, ∀ b₂ ∈ v.val.support, tupleStratum b₁ ∪ tupleStratum b₂ ≠ S) →
      projStratum S (u * v) = 0 := by
    intro u v huv
    apply AlgR.ext; ext b
    by_contra hnz
    have hS_eq : tupleStratum b = S := by
      by_contra hne; exact hnz (Finsupp.filter_apply_neg _ _ hne)
    have hsupp : b ∈ (u * v).val.support := Finsupp.mem_support_iff.mpr fun h0 =>
      hnz (by change (if tupleStratum b = S then (u * v).val b else 0) = 0; simp [h0])
    obtain ⟨b₁, hb₁, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hsupp)
    obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
    rw [heq, tupleStratum_mul] at hS_eq
    exact huv b₁ hb₁ b₂ hb₂ hS_eq
  have hne_left : ∀ b₁ b₂ : TupleBasis.{u} r,
      k ≤ (tupleStratum b₁).card → tupleStratum b₁ ≠ S →
      tupleStratum b₁ ∪ tupleStratum b₂ ≠ S := by
    intro b₁ b₂ hcard hne hun
    have hsub : tupleStratum b₁ ⊆ S := hun ▸ Finset.subset_union_left
    exact hne (Finset.eq_of_subset_of_card_le hsub (hS ▸ hcard))
  have hne_right : ∀ b₁ b₂ : TupleBasis.{u} r,
      k ≤ (tupleStratum b₂).card → tupleStratum b₂ ≠ S →
      tupleStratum b₁ ∪ tupleStratum b₂ ≠ S := by
    intro b₁ b₂ hcard hne hun
    have hsub : tupleStratum b₂ ⊆ S := hun ▸ Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hsub (hS ▸ hcard))
  conv_lhs => rw [hx_eq, hy_eq, add_mul, mul_add, mul_add]
  simp only [projStratum_add]
  rw [hzero x' (projStratum S y) (fun b₁ hb₁ b₂ _ => hne_left b₁ b₂ (hx' b₁ hb₁).1 (hx' b₁ hb₁).2),
    hzero x' y' (fun b₁ hb₁ b₂ _ => hne_left b₁ b₂ (hx' b₁ hb₁).1 (hx' b₁ hb₁).2),
    hzero (projStratum S x) y' (fun b₁ _ b₂ hb₂ => hne_right b₁ b₂ (hy' b₂ hb₂).1 (hy' b₂ hb₂).2),
    add_zero, add_zero, add_zero]
  have hps : inStratum S (projStratum S x * projStratum S y) := by
    have h := inStratum_mul (inStratum_proj S x) (inStratum_proj S y)
    rwa [Finset.union_idempotent] at h
  apply AlgR.ext; ext b
  change (if tupleStratum b = S then (projStratum S x * projStratum S y).val b else 0) = _
  by_cases hb : tupleStratum b = S
  · exact if_pos hb
  · rw [if_neg hb]
    symm
    exact Finsupp.notMem_support_iff.mp fun hm => hb (hps b hm)

/-- Brown-McCoy lifting proves `AlgR r d hr` is von Neumann regular for all `r ≤ d + 1`. -/
lemma isVNR_algR {r d : ℕ} (hr : r ≤ d + 1) :
    Mathoverflow495331.IsVonNeumannRegular (AlgR.{u} r d hr) := by
  classical
  have hfilt : ∀ (t : ℕ) (x : AlgR.{u} r d hr),
      inFiltration (r + 1 - t) x → ∃ y : AlgR.{u} r d hr, x * y * x = x := by
    intro t
    induction t with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by
        apply AlgR.ext; ext b
        by_contra hnz
        have hle := hx b (Finsupp.mem_support_iff.mpr hnz)
        have hcard : (tupleStratum b).card ≤ r :=
          le_trans (Finset.card_le_univ _) (by simp)
        omega
      exact ⟨0, by rw [hx0, zero_mul, zero_mul]⟩
    | succ t ih =>
      intro x hx
      by_cases htr : r + 1 ≤ t
      · have hsub : r + 1 - (t + 1) = r + 1 - t := by omega
        exact ih x (hsub ▸ hx)
      · let k := r + 1 - (t + 1)
        have hk_succ : r + 1 - t = k + 1 := by omega
        let strata : Finset (Finset (Fin r)) := Finset.univ.filter fun S => S.card = k
        have hys : ∀ S : Finset (Fin r), ∃ yS : AlgR.{u} r d hr,
            inStratum S yS ∧ projStratum S x * yS * projStratum S x = projStratum S x :=
          fun S => stratum_vnr hr S (inStratum_proj S x)
        choose yS hyS using hys
        let y : AlgR.{u} r d hr := ∑ S ∈ strata, yS S
        have hy_filt : inFiltration k y := by
          have hsum : ∀ s : Finset (Finset (Fin r)), s ⊆ strata →
              inFiltration k (∑ S ∈ s, yS S) := fun s =>
            Finset.induction_on s
              (fun _ _ hb => (Finset.notMem_empty _ hb).elim)
              (fun S s hSs ihs hsub => by
                rw [Finset.sum_insert hSs]
                refine inFiltration_add (fun b hb => ?_)
                  (ihs (Finset.Subset.trans (Finset.subset_insert S s) hsub))
                rw [(hyS S).1 b hb,
                  (Finset.mem_filter.mp (hsub (Finset.mem_insert_self S s))).2])
          exact hsum strata Finset.Subset.rfl
        have hy_proj : ∀ S ∈ strata, projStratum S y = yS S := by
          intro S hS
          have hsum_p : ∀ s : Finset (Finset (Fin r)),
              projStratum S (∑ T ∈ s, yS T) = ∑ T ∈ s, projStratum S (yS T) := fun s =>
            Finset.induction_on s
              (by rw [Finset.sum_empty, Finset.sum_empty]; exact AlgR.ext (Finsupp.ext
                    fun b => by change (if _ then (0 : BaseField.{u} d) else 0) = 0; simp))
              (fun T s hTs ihs => by rw [Finset.sum_insert hTs, projStratum_add, ihs,
                Finset.sum_insert hTs])
          rw [hsum_p strata, Finset.sum_eq_single S]
          · apply AlgR.ext; ext b
            change (if tupleStratum b = S then (yS S).val b else 0) = (yS S).val b
            by_cases hb : tupleStratum b = S
            · exact if_pos hb
            · rw [if_neg hb]; symm
              exact Finsupp.notMem_support_iff.mp fun hm => hb ((hyS S).1 b hm)
          · intro T _ hTS
            apply AlgR.ext; ext b
            change (if tupleStratum b = S then (yS T).val b else 0) = 0
            by_cases hb : tupleStratum b = S
            · rw [if_pos hb]
              exact Finsupp.notMem_support_iff.mp fun hm => hTS (((hyS T).1 b hm).symm.trans hb)
            · exact if_neg hb
          · intro hnot; exact (hnot hS).elim
        let x' : AlgR.{u} r d hr := x - x * y * x
        have hx'_filt : inFiltration (k + 1) x' := by
          have hxyx : inFiltration k (x * y * x) :=
            inFiltration_mul_right (inFiltration_mul_right hx y) x
          have hdiff : inFiltration k x' := by
            rw [show x' = x + -(x * y * x) from sub_eq_add_neg _ _]
            exact inFiltration_add hx (inFiltration_neg hxyx)
          intro b hb
          have hge : k ≤ (tupleStratum b).card := hdiff b hb
          by_contra hlt
          have heq : (tupleStratum b).card = k := by omega
          let S := tupleStratum b
          have hSm : S ∈ strata := Finset.mem_filter.mpr ⟨Finset.mem_univ S, heq⟩
          have hp0 : projStratum S x' = 0 := by
            have hp1 : projStratum S (x * y * x) = projStratum S x := by
              rw [projStratum_mul_of_filtration S heq (inFiltration_mul_right hx y) hx,
                projStratum_mul_of_filtration S heq hx hy_filt, hy_proj S hSm, (hyS S).2]
            have hp2 := projStratum_add S x' (x * y * x)
            dsimp only [x'] at hp2
            rw [sub_add_cancel, hp1] at hp2
            exact add_right_cancel (hp2.symm.trans (zero_add _).symm)
          have hpb : (projStratum S x').val b = x'.val b := if_pos rfl
          rw [hp0] at hpb
          exact Finsupp.mem_support_iff.mp hb hpb.symm
        obtain ⟨z, hz⟩ := ih x' (hk_succ.symm ▸ hx'_filt)
        refine ⟨y + (1 - y * x) * z * (1 - x * y), ?_⟩
        have h1 : x * ((1 - y * x) * z * (1 - x * y)) * x = x' * z * x' := by
          have hl : x * (1 - y * x) = x' := by rw [mul_sub, mul_one, ← mul_assoc]
          have hr' : (1 - x * y) * x = x' := by rw [sub_mul, one_mul]
          calc x * ((1 - y * x) * z * (1 - x * y)) * x
              = (x * (1 - y * x)) * z * ((1 - x * y) * x) := by simp only [mul_assoc]
            _ = x' * z * x' := by rw [hl, hr']
        rw [mul_add, add_mul, h1, hz]
        dsimp only [x']
        abel
  intro x
  exact hfilt (r + 1) x (by rw [Nat.sub_self]; intro _ _; exact Nat.zero_le _)

/-- Every right `F_S`-invariant subgroup of `F_S` is countably generated over `F_S`. -/
lemma stratum_right_countably_gen {r d : ℕ} (hr : r ≤ d + 1) (S : Finset (Fin r))
    (M : Set (AlgR.{u} r d hr))
    (h0 : (0 : AlgR.{u} r d hr) ∈ M)
    (hsub : ∀ {a b}, a ∈ M → b ∈ M → a - b ∈ M)
    (hMS : ∀ {a}, a ∈ M → inStratum S a)
    (hmul : ∀ {a z}, a ∈ M → inStratum S z → a * z ∈ M)
    (_hscalar : ∀ {a} (c : BaseField.{u} d), a ∈ M → c • a ∈ M) :
    ∃ g : ℕ → AlgR.{u} r d hr, (∀ n, g n ∈ M) ∧
      ∀ x ∈ M, ∃ (s : Finset ℕ) (z : ℕ → AlgR.{u} r d hr) (c : ℕ → BaseField.{u} d),
        (∀ n ∈ s, inStratum S (z n)) ∧
        x = ∑ n ∈ s, (c n • g n + g n * z n) := by
  classical
  have _ : Countable (RowS S) := inferInstance
  have _ : Nonempty (RowS S) := ⟨fun _ => 0⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (RowS S)
  let inPref : ℕ → AlgR.{u} r d hr → Prop := fun N x =>
    ∀ k : RowS S, rowCoeff S x k ≠ 0 → ∃ i < N, enum i = k
  have hsingle_row_sim : ∀ (k₀ : RowS S) (Φ Ψ : ColS.{u} S →₀ BaseField.{u} d),
      Φ ≠ 0 → ∃ z : AlgR.{u} r d hr, inStratum S z ∧
        (Φ.sum fun w c => AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) c) * z =
        (Ψ.sum fun w c => AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) c) := by
    intro k₀ Φ Ψ hΦ
    have hex_k : ∃ k₁ : RowS S, Φ.sum (fun w c => c * pairS.{u} hr S w k₁) ≠ 0 := by
      by_contra hall
      exact hΦ (pairS_nondeg hr S Φ fun k₁ =>
        Classical.byContradiction fun hk => hall ⟨k₁, hk⟩)
    obtain ⟨k₁, hk₁⟩ := hex_k
    let lam := Φ.sum (fun w c => c * pairS.{u} hr S w k₁)
    let z : AlgR.{u} r d hr :=
      Ψ.sum fun w' c' => AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w') (lam⁻¹ * c')
    have hzS : inStratum S z := by
      dsimp only [z]; rw [Finsupp.sum]
      refine Finset.induction_on Ψ.support (inStratum_zero S) fun w' t hwt ih => ?_
      rw [Finset.sum_insert hwt]
      exact inStratum_add (inStratum_single (mkStratumTuple_stratum S k₁ w') _) ih
    refine ⟨z, hzS, ?_⟩
    have hmul_one : ∀ w' c',
        (Φ.sum fun w c => AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) c) *
          AlgR.single (mkStratumTuple.{u} S k₁ w') (lam⁻¹ * c') =
        AlgR.single (mkStratumTuple.{u} S k₀ w') c' := by
      intro w' c'
      rw [Finsupp.sum, Finset.sum_mul]
      have hterm : ∀ w ∈ Φ.support,
          AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) (Φ w) *
            AlgR.single (mkStratumTuple.{u} S k₁ w') (lam⁻¹ * c') =
          AlgR.single (mkStratumTuple.{u} S k₀ w')
            ((Φ w * pairS.{u} hr S w k₁) * (lam⁻¹ * c')) := by
        intro w _
        have h1 := mkStratumTuple_mul hr S k₀ k₁ w w'
        have ha : AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) (Φ w) =
            Φ w • AlgR.single (mkStratumTuple.{u} S k₀ w) 1 := by
          rw [AlgR.smul_single, mul_one]
        have hb : AlgR.single (hr := hr) (mkStratumTuple.{u} S k₁ w') (lam⁻¹ * c') =
            (lam⁻¹ * c') • AlgR.single (mkStratumTuple.{u} S k₁ w') 1 := by
          rw [AlgR.smul_single, mul_one]
        rw [ha, hb, AlgR.smul_mul_assoc', AlgR.mul_smul_comm', h1,
          AlgR.smul_single, AlgR.smul_single]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm]
      have hcoll : ∀ (s : Finset (ColS.{u} S)) (f : ColS.{u} S → BaseField.{u} d),
          ∑ w ∈ s, AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w') (f w) =
            AlgR.single (mkStratumTuple.{u} S k₀ w') (∑ w ∈ s, f w) :=
        fun s f => Finset.induction_on s (AlgR.single_zero _).symm fun w t hwt ih => by
          rw [Finset.sum_insert hwt, ih, ← AlgR.single_add, Finset.sum_insert hwt]
      rw [hcoll, ← Finset.sum_mul]
      change AlgR.single _ (lam * (lam⁻¹ * c')) = _
      rw [← mul_assoc, mul_inv_cancel₀ hk₁, one_mul]
    dsimp only [z]
    change _ * (∑ w' ∈ Ψ.support, _) = ∑ w' ∈ Ψ.support, _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w' _ => hmul_one w' (Ψ w')
  have hrow_mul : ∀ (x z : AlgR.{u} r d hr) (k₀ : RowS S),
      inStratum S x → inStratum S z →
      rowCoeff S x k₀ = 0 → rowCoeff S (x * z) k₀ = 0 := by
    intro x z k₀ hxS hzS hxk
    refine pairS_nondeg hr S _ fun k => ?_
    have h1 := stratumOp_eval_eq_rowCoeff hr S
      (by have h := inStratum_mul hxS hzS; rwa [Finset.union_idempotent] at h) k k₀
    rw [← h1, stratumOp_mul hr S hxS hzS, LinearMap.comp_apply]
    let v := stratumOp.{u} hr S z (Finsupp.single k 1)
    have hv : stratumOp.{u} hr S x v =
        v.sum (fun k' c' => c' • stratumOp.{u} hr S x (Finsupp.single k' 1)) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      rw [Finsupp.sum, map_sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun k' _ => by
        rw [show Finsupp.single k' (v k') = v k' • Finsupp.single k' 1 by
          rw [Finsupp.smul_single', mul_one], map_smul]
    rw [show stratumOp.{u} hr S x (stratumOp.{u} hr S z (Finsupp.single k 1)) =
      stratumOp.{u} hr S x v from rfl, hv]
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [Finsupp.smul_apply, stratumOp_eval_eq_rowCoeff hr S hxS k' k₀, hxk,
      Finsupp.sum_zero_index, smul_zero]
  have hrow_eq : ∀ (x z : AlgR.{u} r d hr) (k₀ : RowS S),
      inStratum S x → inStratum S z →
      rowCoeff S (x * z) k₀ =
        rowCoeff S (((rowCoeff S x k₀).sum fun w c =>
          AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) c) * z) k₀ := by
    intro x z k₀ hxS hzS
    let xk : AlgR.{u} r d hr := (rowCoeff S x k₀).sum fun w c =>
      AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w) c
    have hxkS : inStratum S xk := by
      dsimp only [xk]; rw [Finsupp.sum]
      refine Finset.induction_on (rowCoeff S x k₀).support (inStratum_zero S) fun w t hwt ih => ?_
      rw [Finset.sum_insert hwt]
      exact inStratum_add (inStratum_single (mkStratumTuple_stratum S k₀ w) _) ih
    have hdiffS : inStratum S (x - xk) := by
      rw [sub_eq_add_neg]
      exact inStratum_add hxS (by
        have h := inStratum_smul (-1 : BaseField.{u} d) hxkS; rwa [neg_one_smul] at h)
    have hrc_xk : rowCoeff S xk k₀ = rowCoeff S x k₀ := by
      ext w
      change xk.val (mkStratumTuple.{u} S k₀ w) = x.val (mkStratumTuple.{u} S k₀ w)
      dsimp only [xk]
      rw [Finsupp.sum]
      have hval : (∑ w' ∈ (rowCoeff S x k₀).support,
          AlgR.single (hr := hr) (mkStratumTuple.{u} S k₀ w') (rowCoeff S x k₀ w')).val
            (mkStratumTuple.{u} S k₀ w) =
          ∑ w' ∈ (rowCoeff S x k₀).support,
            (Finsupp.single (mkStratumTuple.{u} S k₀ w') (rowCoeff S x k₀ w'))
              (mkStratumTuple.{u} S k₀ w) := by
        refine Finset.induction_on (rowCoeff S x k₀).support rfl fun w' t hwt ih => ?_
        rw [Finset.sum_insert hwt, AlgR.add_val, Finsupp.add_apply, ih, Finset.sum_insert hwt]
        rfl
      rw [hval]
      by_cases hw : w ∈ (rowCoeff S x k₀).support
      · rw [Finset.sum_eq_single w]
        · rw [Finsupp.single_eq_same]; rfl
        · intro w' _ hne
          exact Finsupp.single_eq_of_ne fun he => hne (mkStratumTuple_inj S he).2.symm
        · intro hnot; exact (hnot hw).elim
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hw).symm
        · intro w' hw'
          exact Finsupp.single_eq_of_ne fun he => hw ((mkStratumTuple_inj S he).2 ▸ hw')
    have hrc_diff : rowCoeff S (x - xk) k₀ = 0 := by
      ext w
      change x.val _ - xk.val _ = 0
      exact sub_eq_zero.mpr (congr_fun (congr_arg DFunLike.coe hrc_xk) w).symm
    have hzero := hrow_mul (x - xk) z k₀ hdiffS hzS hrc_diff
    ext w
    have hw := congr_fun (congr_arg DFunLike.coe hzero) w
    rw [sub_mul] at hw
    exact sub_eq_zero.mp hw
  have hpref_gen : ∀ N : ℕ, ∃ gN : AlgR.{u} r d hr, gN ∈ M ∧ inPref (N + 1) gN ∧
      (∀ x ∈ M, inPref (N + 1) x → ∃ z : AlgR.{u} r d hr, inStratum S z ∧
        inPref N (x - gN * z)) := by
    intro N
    by_cases hex : ∃ x ∈ M, inPref (N + 1) x ∧ rowCoeff S x (enum N) ≠ 0
    · obtain ⟨gN, hgM, hgP, hgR⟩ := hex
      refine ⟨gN, hgM, hgP, fun x hxM hxP => ?_⟩
      by_cases hprev : ∃ i < N, enum i = enum N
      · refine ⟨0, inStratum_zero S, ?_⟩
        rw [mul_zero, sub_zero]
        intro k hk
        obtain ⟨i, hi, rfl⟩ := hxP k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ⟨i, hlt, rfl⟩
        · exact hprev
      · obtain ⟨z, hzS, hz⟩ := hsingle_row_sim (enum N)
          (rowCoeff S gN (enum N)) (rowCoeff S x (enum N)) hgR
        refine ⟨z, hzS, fun k hk => ?_⟩
        have hrc_gz : rowCoeff S (gN * z) (enum N) = rowCoeff S x (enum N) := by
          rw [hrow_eq gN z (enum N) (hMS hgM) hzS, hz]
          ext w
          let xk : AlgR.{u} r d hr := (rowCoeff S x (enum N)).sum fun w' c' =>
            AlgR.single (hr := hr) (mkStratumTuple.{u} S (enum N) w') c'
          change xk.val (mkStratumTuple.{u} S (enum N) w) =
            x.val (mkStratumTuple.{u} S (enum N) w)
          dsimp only [xk]; rw [Finsupp.sum]
          have hv : (∑ w' ∈ (rowCoeff S x (enum N)).support,
              AlgR.single (hr := hr) (mkStratumTuple.{u} S (enum N) w')
                (rowCoeff S x (enum N) w')).val (mkStratumTuple.{u} S (enum N) w) =
              ∑ w' ∈ (rowCoeff S x (enum N)).support,
                (Finsupp.single (mkStratumTuple.{u} S (enum N) w')
                  (rowCoeff S x (enum N) w')) (mkStratumTuple.{u} S (enum N) w) :=
            Finset.induction_on (rowCoeff S x (enum N)).support rfl fun w' t hwt ih => by
              rw [Finset.sum_insert hwt, AlgR.add_val, Finsupp.add_apply, ih,
                Finset.sum_insert hwt]; rfl
          rw [hv]
          by_cases hw : w ∈ (rowCoeff S x (enum N)).support
          · rw [Finset.sum_eq_single w]
            · rw [Finsupp.single_eq_same]; rfl
            · intro w' _ hne
              exact Finsupp.single_eq_of_ne fun he => hne (mkStratumTuple_inj S he).2.symm
            · intro hnot; exact (hnot hw).elim
          · rw [Finset.sum_eq_zero]
            · exact (Finsupp.notMem_support_iff.mp hw).symm
            · intro w' hw'; exact Finsupp.single_eq_of_ne fun he =>
                hw ((mkStratumTuple_inj S he).2 ▸ hw')
        have hk_ne : k ≠ enum N := by
          intro hke; subst hke; apply hk
          ext w
          change x.val _ - (gN * z).val _ = 0
          exact sub_eq_zero.mpr (congr_fun (congr_arg DFunLike.coe hrc_gz) w).symm
        have hor : rowCoeff S x k ≠ 0 ∨ rowCoeff S gN k ≠ 0 := by
          by_contra hboth
          have hb1 : rowCoeff S x k = 0 := Classical.byContradiction fun h => hboth (Or.inl h)
          have hb2 : rowCoeff S gN k = 0 := Classical.byContradiction fun h => hboth (Or.inr h)
          have hboth : rowCoeff S x k = 0 ∧ rowCoeff S gN k = 0 := ⟨hb1, hb2⟩
          apply hk
          have hgz0 := hrow_mul gN z k (hMS hgM) hzS hboth.2
          ext w
          change rowCoeff S x k w - rowCoeff S (gN * z) k w = 0
          rw [hboth.1, hgz0]; simp
        rcases hor with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := hxP k h1
          exact ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun he => hk_ne (he ▸ rfl)), rfl⟩
        · obtain ⟨i, hi, rfl⟩ := hgP k h2
          exact ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun he => hk_ne (he ▸ rfl)), rfl⟩
    · refine ⟨0, h0, fun _ h => (h (by ext; rfl)).elim, fun x hxM hxP => ⟨0, inStratum_zero S, ?_⟩⟩
      rw [zero_mul, sub_zero]
      intro k hk
      obtain ⟨i, hi, rfl⟩ := hxP k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ⟨i, hlt, rfl⟩
      · exact (hex ⟨x, hxM, hxP, hk⟩).elim
  choose g hgM _ hgStep using hpref_gen
  refine ⟨g, hgM, ?_⟩
  have hind : ∀ (N : ℕ) (x : AlgR.{u} r d hr), x ∈ M → inPref N x →
      ∃ (z : ℕ → AlgR.{u} r d hr), (∀ n ∈ Finset.range N, inStratum S (z n)) ∧
        x = ∑ n ∈ Finset.range N, g n * z n := by
    intro N
    induction N with
    | zero =>
      intro x hxM hxP
      have hx0 : x = 0 := by
        apply AlgR.ext; ext b
        by_contra hnz
        obtain ⟨k₀, w₀, rfl⟩ := exists_mkStratumTuple (hMS hxM b (Finsupp.mem_support_iff.mpr hnz))
        have hrc : rowCoeff S x k₀ ≠ 0 := fun hz => hnz (by
          change rowCoeff S x k₀ w₀ = 0; rw [hz]; rfl)
        obtain ⟨i, hi, _⟩ := hxP k₀ hrc
        omega
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp [hx0]⟩
    | succ N ih =>
      intro x hxM hxP
      obtain ⟨zN, hzNS, hremP⟩ := hgStep N x hxM hxP
      have hremM : x - g N * zN ∈ M := hsub hxM (hmul (hgM N) hzNS)
      obtain ⟨z, hzS, hz_eq⟩ := ih (x - g N * zN) hremM hremP
      let z' : ℕ → AlgR.{u} r d hr := fun n => if n = N then zN else z n
      refine ⟨z', fun n hn => ?_, ?_⟩
      · by_cases h : n = N
        · simp [z', h, hzNS]
        · simp only [z', h, ↓reduceIte]
          exact hzS n (Finset.mem_range.mpr
            (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) h))
      · rw [Finset.sum_range_succ]
        have hsum_eq : ∑ n ∈ Finset.range N, g n * z' n = ∑ n ∈ Finset.range N, g n * z n :=
          Finset.sum_congr rfl fun n hn => by
            simp [z', ne_of_lt (Finset.mem_range.mp hn)]
        rw [hsum_eq, ← hz_eq]
        simp only [z', ↓reduceIte]
        abel
  intro x hxM
  let Kset : Finset (RowS S) := x.val.support.biUnion fun b =>
    if hb : tupleStratum b = S then
      {fun j => ((b j.1).get (by
        have : j.1 ∈ tupleStratum b := hb ▸ j.2; exact (Finset.mem_filter.mp this).2)).1}
    else ∅
  have hidx : ∀ k : RowS S, ∃ i : ℕ, enum i = k := henum
  choose idx hidx using hidx
  let N : ℕ := (Kset.image idx).sup id + 1
  have hxP : inPref N x := by
    intro k hk
    obtain ⟨w, hw⟩ : ∃ w, rowCoeff S x k w ≠ 0 := by
      by_contra hall
      exact hk (Finsupp.ext fun w => Classical.byContradiction fun hw => hall ⟨w, hw⟩)
    have hmem : mkStratumTuple.{u} S k w ∈ x.val.support := Finsupp.mem_support_iff.mpr hw
    have hkK : k ∈ Kset := by
      refine Finset.mem_biUnion.mpr ⟨mkStratumTuple.{u} S k w, hmem, ?_⟩
      rw [dif_pos (mkStratumTuple_stratum S k w)]
      have heq : (fun j : S => (((mkStratumTuple.{u} S k w) j.1).get (by
          simp [mkStratumTuple, j.2])).1) = k := funext fun j => by simp [mkStratumTuple, j.2]
      rw [heq]; exact Finset.mem_singleton_self k
    refine ⟨idx k, Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_image_of_mem idx hkK)), hidx k⟩
  obtain ⟨z, hzS, hxeq⟩ := hind N x hxM hxP
  refine ⟨Finset.range N, z, fun _ => 0, hzS, ?_⟩
  simpa only [zero_smul, zero_add] using hxeq

/-- Every right ideal of `AlgR r d hr` is countably generated. -/
lemma allRightIdealsCountablyGen_algR {r d : ℕ} (hr : r ≤ d + 1) :
    AllRightIdealsCountablyGen (AlgR.{u} r d hr) := by
  classical
  let R := AlgR.{u} r d hr
  intro I
  let J : Set R := { x | MulOpposite.op x ∈ I }
  have hJ0 : (0 : R) ∈ J := I.zero_mem
  have hJadd : ∀ {a b}, a ∈ J → b ∈ J → a + b ∈ J := fun ha hb => I.add_mem ha hb
  have hJsub : ∀ {a b}, a ∈ J → b ∈ J → a - b ∈ J := fun ha hb => I.sub_mem ha hb
  -- Build a list of all subsets of `Fin r` sorted by nondecreasing cardinality:
  let strataList : List (Finset (Fin r)) :=
    (List.range (r + 1)).flatMap fun k =>
      (Finset.univ.filter fun S : Finset (Fin r) => S.card = k).toList
  have hnodup : strataList.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => Finset.nodup_toList _, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun k₁ _ k₂ _ hne S h1 h2 => ?_
    have hc1 := (Finset.mem_filter.mp (Finset.mem_toList.mp h1)).2
    have hc2 := (Finset.mem_filter.mp (Finset.mem_toList.mp h2)).2
    exact hne (hc1.symm.trans hc2)
  have hmem_all : ∀ S : Finset (Fin r), S ∈ strataList := by
    intro S
    rw [List.mem_flatMap]
    refine ⟨S.card, List.mem_range.mpr (Nat.lt_succ_of_le
      (le_trans (Finset.card_le_univ S) (by simp))), ?_⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩)
  have hsorted : strataList.Pairwise (fun S₁ S₂ => S₁.card ≤ S₂.card) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun k _ => List.Pairwise.imp_of_mem (fun {S₁ S₂} h1 h2 _ => by
      rw [(Finset.mem_filter.mp (Finset.mem_toList.mp h1)).2,
        (Finset.mem_filter.mp (Finset.mem_toList.mp h2)).2])
      (List.pairwise_of_forall (l := _) (fun _ _ => trivial)), ?_⟩
    have hrange_pw : (List.range (r + 1)).Pairwise (· < ·) := List.pairwise_lt_range
    refine hrange_pw.imp fun {k₁ k₂} hlt S₁ h1 S₂ h2 => ?_
    rw [(Finset.mem_filter.mp (Finset.mem_toList.mp h1)).2,
      (Finset.mem_filter.mp (Finset.mem_toList.mp h2)).2]
    exact le_of_lt hlt
  have htail_cg : ∀ (L : List (Finset (Fin r))),
      L.Pairwise (fun S₁ S₂ => S₁.card ≤ S₂.card) →
      (∀ S₁ ∈ L, ∀ S₂ : Finset (Fin r), S₁.card < S₂.card → S₂ ∈ L) →
      ∃ a : ℕ → R, (∀ n, a n ∈ J) ∧
        ∀ x ∈ J, (∀ b ∈ x.val.support, tupleStratum b ∈ L) →
          MulOpposite.op x ∈ Submodule.span Rᵐᵒᵖ (Set.range fun n => MulOpposite.op (a n)) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨fun _ => 0, fun _ => hJ0, fun x _ hx => ?_⟩
      have hx0 : x = 0 := by
        apply AlgR.ext; ext b
        by_contra hnz
        exact List.not_mem_nil (hx b (Finsupp.mem_support_iff.mpr hnz))
      rw [hx0]; exact Submodule.zero_mem _
    | cons S rest ih =>
      intro hpw hup
      have hpw' : rest.Pairwise (fun S₁ S₂ => S₁.card ≤ S₂.card) := (List.pairwise_cons.mp hpw).2
      have hle_rest : ∀ T ∈ rest, S.card ≤ T.card := (List.pairwise_cons.mp hpw).1
      have hup' : ∀ S₁ ∈ rest, ∀ S₂ : Finset (Fin r), S₁.card < S₂.card → S₂ ∈ rest := by
        intro S₁ h1 S₂ hlt
        have hScard : S.card < S₂.card := lt_of_le_of_lt (hle_rest S₁ h1) hlt
        rcases List.mem_cons.mp (hup S₁ (List.mem_cons_of_mem S h1) S₂ hlt) with rfl | hm
        · exact (lt_irrefl _ hScard).elim
        · exact hm
      obtain ⟨aRest, haRestJ, haRestSpan⟩ := ih hpw' hup'
      let inCur : R → Prop := fun x => ∀ b ∈ x.val.support, tupleStratum b ∈ S :: rest
      let inNext : R → Prop := fun x => ∀ b ∈ x.val.support, tupleStratum b ∈ rest
      have hcur_mul : ∀ x z : R, inCur x → inStratum S z →
          projStratum S (x * z) = projStratum S x * z ∧ inCur (x * z) := by
        intro x z hx hz
        have hinc : inCur (x * z) := by
          intro b hb
          obtain ⟨b₁, hb₁, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
          obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2),
            tupleStratum_mul, hz b₂ hb₂]
          rcases List.mem_cons.mp (hx b₁ hb₁) with hEq | hMem
          · rw [hEq, Finset.union_idempotent]; exact List.mem_cons_self
          · by_cases hsub : S ⊆ tupleStratum b₁
            · rw [Finset.union_eq_left.mpr hsub]; exact List.mem_cons_of_mem S hMem
            · have hlt : (tupleStratum b₁).card < (tupleStratum b₁ ∪ S).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_union_left, fun he => hsub (he ▸ Finset.subset_union_right)⟩)
              exact hup _ (List.mem_cons_of_mem S hMem) _ hlt
        refine ⟨?_, hinc⟩
        let x' : R := ⟨x.val.filter fun b => ¬ (tupleStratum b = S)⟩
        have hxeq : x = projStratum S x + x' := AlgR.ext (Finsupp.ext fun b => by
          change x.val b = (if tupleStratum b = S then x.val b else 0) +
            (if ¬ tupleStratum b = S then x.val b else 0)
          by_cases h : tupleStratum b = S <;> simp [h])
        conv_lhs => rw [hxeq, add_mul, projStratum_add]
        have hx'z : projStratum S (x' * z) = 0 := by
          apply AlgR.ext; ext b
          by_contra hnz
          have hbS : tupleStratum b = S := by
            by_contra hne; exact hnz (Finsupp.filter_apply_neg _ _ hne)
          have hsupp : b ∈ (x' * z).val.support := Finsupp.mem_support_iff.mpr fun h0 =>
            hnz (by change (if tupleStratum b = S then (x' * z).val b else 0) = 0; simp [h0])
          obtain ⟨b₁, hb₁, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hsupp)
          obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
          have hb1ne : tupleStratum b₁ ≠ S := fun hs =>
            (Finsupp.mem_support_iff.mp hb₁) (by simp [x', hs])
          have hb1x : b₁ ∈ x.val.support := Finsupp.mem_support_iff.mpr fun h0 =>
            (Finsupp.mem_support_iff.mp hb₁) (by change (if _ then x.val b₁ else 0) = 0; simp [h0])
          have hmem_rest : tupleStratum b₁ ∈ rest :=
            (List.mem_cons.mp (hx b₁ hb1x)).resolve_left hb1ne
          have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
          rw [heq, tupleStratum_mul, hz b₂ hb₂] at hbS
          exact hb1ne (Finset.eq_of_subset_of_card_le
            (hbS ▸ Finset.subset_union_left) (hle_rest _ hmem_rest))
        rw [hx'z, add_zero]
        have hps : inStratum S (projStratum S x * z) := by
          have h := inStratum_mul (inStratum_proj S x) hz; rwa [Finset.union_idempotent] at h
        apply AlgR.ext; ext b
        change (if tupleStratum b = S then (projStratum S x * z).val b else 0) = _
        by_cases hb : tupleStratum b = S
        · exact if_pos hb
        · rw [if_neg hb]; symm
          exact Finsupp.notMem_support_iff.mp fun hm => hb (hps b hm)
      let MS : Set R := { p | ∃ x ∈ J, inCur x ∧ projStratum S x = p }
      have hMS0 : (0 : R) ∈ MS := ⟨0, hJ0, fun _ h => (Finset.notMem_empty _ h).elim, by
        apply AlgR.ext; exact Finsupp.ext fun b => by
                  change (if _ then (0 : BaseField.{u} d) else 0) = 0; simp⟩
      have hMSsub : ∀ {p q}, p ∈ MS → q ∈ MS → p - q ∈ MS := by
        rintro _ _ ⟨x, hxJ, hxC, rfl⟩ ⟨y, hyJ, hyC, rfl⟩
        refine ⟨x - y, hJsub hxJ hyJ, fun b hb => ?_, ?_⟩
        · rcases Finset.mem_union.mp (Finsupp.support_sub hb) with h1 | h2
          · exact hxC b h1
          · exact hyC b h2
        · apply AlgR.ext; ext b
          change (if tupleStratum b = S then x.val b - y.val b else 0) =
            (if tupleStratum b = S then x.val b else 0) -
            (if tupleStratum b = S then y.val b else 0)
          split_ifs <;> simp
      have hMSmul : ∀ {p z}, p ∈ MS → inStratum S z → p * z ∈ MS := by
        rintro _ z ⟨x, hxJ, hxC, rfl⟩ hzS
        obtain ⟨hp, hinc⟩ := hcur_mul x z hxC hzS
        exact ⟨x * z, I.smul_mem (MulOpposite.op z) hxJ, hinc, hp⟩
      have hMSsc : ∀ {p} (c : BaseField.{u} d), p ∈ MS → c • p ∈ MS := by
        rintro _ c ⟨x, hxJ, hxC, rfl⟩
        have hcx : c • x = x * AlgR.single (tupleOne r) c := by
          conv_rhs => rw [show AlgR.single (hr := hr) (tupleOne r) c =
            c • (1 : R) by rw [AlgR.one_def, AlgR.smul_single, mul_one]]
          rw [AlgR.mul_smul_comm', mul_one]
        refine ⟨c • x, hcx ▸ I.smul_mem (MulOpposite.op _) hxJ,
          fun b hb => hxC b (Finsupp.support_smul hb), ?_⟩
        apply AlgR.ext; ext b
        change (if tupleStratum b = S then c * x.val b else 0) =
          c * (if tupleStratum b = S then x.val b else 0)
        split_ifs <;> simp
      obtain ⟨gS, hgSM, hgSgen⟩ := stratum_right_countably_gen hr S MS hMS0 hMSsub
        (by rintro _ ⟨x, _, _, rfl⟩; exact inStratum_proj S x) hMSmul hMSsc
      choose liftX hliftJ hliftC hliftP using hgSM
      let aAll : ℕ → R := fun n =>
        if n % 2 = 0 then liftX (n / 2) else aRest (n / 2)
      refine ⟨aAll, fun n => ?_, fun x hxJ hxC => ?_⟩
      · dsimp only [aAll]
        split_ifs
        · exact hliftJ _
        · exact haRestJ _
      · obtain ⟨s, z, c, hzS, hpx⟩ := hgSgen (projStratum S x) ⟨x, hxJ, hxC, rfl⟩
        let approx : R := ∑ n ∈ s,
          (liftX n * (AlgR.single (tupleOne r) (c n) + z n))
        have hcs : ∀ (y : R) (k : BaseField.{u} d),
            y * AlgR.single (tupleOne r) k = k • y := by
          intro y k
          conv_lhs => rw [show AlgR.single (hr := hr) (tupleOne r) k =
            k • (1 : R) by rw [AlgR.one_def, AlgR.smul_single, mul_one]]
          rw [AlgR.mul_smul_comm', mul_one]
        have happroxJ : approx ∈ J := by
          dsimp only [approx]
          have hsumJ : ∀ t : Finset ℕ,
              (∑ n ∈ t, liftX n * (AlgR.single (tupleOne r) (c n) + z n)) ∈ J :=
            fun s_ind => Finset.induction_on s_ind hJ0 fun n t hnt iht => by
              rw [Finset.sum_insert hnt]
              exact hJadd (I.smul_mem (MulOpposite.op _) (hliftJ n)) iht
          exact hsumJ s
        have happroxC : inCur approx := by
          have hsumC : ∀ t : Finset ℕ, t ⊆ s →
              inCur (∑ n ∈ t, liftX n * (AlgR.single (tupleOne r) (c n) + z n)) :=
            fun s_ind => Finset.induction_on s_ind
              (fun _ _ hb => (Finset.notMem_empty _ hb).elim)
              (fun n t hnt iht hsub => by
                rw [Finset.sum_insert hnt]
                intro b hb
                rcases Finset.mem_union.mp (Finsupp.support_add hb) with h1 | h2
                · rw [mul_add, hcs] at h1
                  rcases Finset.mem_union.mp (Finsupp.support_add h1) with h1a | h1b
                  · exact hliftC n b (Finsupp.support_smul h1a)
                  · exact (hcur_mul (liftX n) (z n) (hliftC n)
                      (hzS n (hsub (Finset.mem_insert_self n t)))).2 b h1b
                · exact iht (Finset.Subset.trans (Finset.subset_insert n t) hsub) b h2)
          exact hsumC s Finset.Subset.rfl
        have happroxP : projStratum S approx = projStratum S x := by
          rw [hpx]
          have hsumP : ∀ t : Finset ℕ, t ⊆ s →
              projStratum S (∑ n ∈ t, liftX n * (AlgR.single (tupleOne r) (c n) + z n)) =
              ∑ n ∈ t, (c n • gS n + gS n * z n) :=
            fun s_ind => Finset.induction_on s_ind
              (fun _ => AlgR.ext (Finsupp.ext fun b => by
                  change (if _ then (0 : BaseField.{u} d) else 0) = 0; simp))
              (fun n t hnt iht hsub => by
                rw [Finset.sum_insert hnt, projStratum_add,
                  iht (Finset.Subset.trans (Finset.subset_insert n t) hsub),
                  Finset.sum_insert hnt]
                congr 1
                rw [mul_add, projStratum_add, hcs,
                  (hcur_mul (liftX n) (z n) (hliftC n)
                    (hzS n (hsub (Finset.mem_insert_self n t)))).1, hliftP n]
                congr 1
                rw [← hliftP n]
                apply AlgR.ext; ext b
                change (if tupleStratum b = S then c n * (liftX n).val b else 0) =
                  c n * (if tupleStratum b = S then (liftX n).val b else 0)
                split_ifs <;> simp)
          exact hsumP s Finset.Subset.rfl
        have hrem_next : inNext (x - approx) := by
          intro b hb
          have hcur : tupleStratum b ∈ S :: rest := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hb) with h1 | h2
            · exact hxC b h1
            · exact happroxC b h2
          rcases List.mem_cons.mp hcur with hEq | hMem
          · exfalso
            apply Finsupp.mem_support_iff.mp hb
            have h1 : (projStratum S x).val b = x.val b := if_pos hEq
            have h2 : (projStratum S approx).val b = approx.val b := if_pos hEq
            change x.val b - approx.val b = 0
            rw [← h1, ← h2, happroxP, sub_self]
          · exact hMem
        let spanAll := Submodule.span Rᵐᵒᵖ (Set.range fun n => MulOpposite.op (aAll n))
        have hrem_span : MulOpposite.op (x - approx) ∈ spanAll := by
          refine Submodule.span_mono ?_ (haRestSpan (x - approx) (hJsub hxJ happroxJ) hrem_next)
          rintro _ ⟨n, rfl⟩
          refine ⟨2 * n + 1, ?_⟩
          have hmod : (2 * n + 1) % 2 = 1 := by omega
          have hdiv : (2 * n + 1) / 2 = n := by omega
          simp [aAll, hmod, hdiv]
        have happrox_span : MulOpposite.op approx ∈ spanAll := by
          dsimp only [approx]
          rw [show MulOpposite.op (∑ i ∈ _, _) = ∑ i ∈ _, MulOpposite.op _ from
            map_sum MulOpposite.opAddEquiv _ _]
          refine Submodule.sum_mem spanAll fun n _ => ?_
          have hmul_op : MulOpposite.op (liftX n * (AlgR.single (tupleOne r) (c n) + z n)) =
              MulOpposite.op (AlgR.single (tupleOne r) (c n) + z n) •
                MulOpposite.op (liftX n) := rfl
          rw [hmul_op]
          refine spanAll.smul_mem _ (Submodule.subset_span ⟨2 * n, ?_⟩)
          have hmod : (2 * n) % 2 = 0 := by omega
          have hdiv : (2 * n) / 2 = n := by omega
          simp [aAll, hmod, hdiv]
        have hxeq : MulOpposite.op x = MulOpposite.op (x - approx) + MulOpposite.op approx := by
          rw [← MulOpposite.op_add, sub_add_cancel]
        rw [hxeq]
        exact spanAll.add_mem hrem_span happrox_span
  obtain ⟨a, haJ, haSpan⟩ := htail_cg strataList hsorted (fun _ _ S₂ _ => hmem_all S₂)
  refine ⟨fun n => MulOpposite.op (a n), haJ, fun x hx => ?_⟩
  simpa only [MulOpposite.op_unop] using
    haSpan x.unop ((MulOpposite.op_unop x).symm ▸ hx) (fun b _ => hmem_all _)

/-- Our main asymmetric von Neumann regular ring `Ad d` (`d : ℕ`) of dimensions `(1, d + 1)`. -/
abbrev Ad (d : ℕ) : Type u := AlgR.{u} (d + 1) d (le_refl (d + 1))

lemma isVNR_Ad (d : ℕ) : Mathoverflow495331.IsVonNeumannRegular (Ad.{u} d) :=
  isVNR_algR (le_refl (d + 1))

lemma rightGlobalDim_Ad (d : ℕ) : Mathoverflow495331.rightGlobalDim.{u} (Ad.{u} d) = 1 := by
  refine rightGlobalDim_eq_one_of_countably_gen (isVNR_Ad d)
    (allRightIdealsCountablyGen_algR (le_refl (d + 1))) ?_
  let J : Submodule (Ad.{u} d)ᵐᵒᵖ (Ad.{u} d)ᵐᵒᵖ :=
    { carrier := { x | inFiltration 1 x.unop }
      add_mem' := fun ha hb => inFiltration_add ha hb
      zero_mem' := fun _ h => (Finset.notMem_empty _ h).elim
      smul_mem' := fun r {x} hx => inFiltration_mul_right hx r.unop }
  refine ⟨J, ?_⟩
  rintro ⟨a, haJ, ha⟩
  classical
  let Kset : Finset ℕ := a.unop.val.support.biUnion fun b =>
    match b 0 with
    | none => ∅
    | some (k, _) => {k}
  let N : ℕ := Kset.sup id + 1
  let bN : TupleBasis.{u} (d + 1) := fun j =>
    if j = 0 then some (N, Sum.inl 0) else none
  let xN : Ad.{u} d := AlgR.single bN 1
  have hxNJ : MulOpposite.op xN ∈ J := by
    intro b hb
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
    have h0 : (0 : Fin (d + 1)) ∈ tupleStratum bN := by
      simp [tupleStratum, bN]
    exact Finset.card_pos.mpr ⟨0, h0⟩
  obtain ⟨r, hr⟩ := ha (MulOpposite.op xN) hxNJ
  have hmul : a.unop * r.unop = xN := by
    have h := congr_arg MulOpposite.unop hr
    exact h
  have hmem : bN ∈ (a.unop * r.unop).val.support := by
    rw [hmul]
    exact Finsupp.mem_support_iff.mpr (by
      change Finsupp.single bN (1 : BaseField.{u} d) bN ≠ 0
      simp)
  obtain ⟨b₁, hb₁, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hmem)
  obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
  have h0eq : (factorMul.{u} (Nat.zero_le d) (b₁ 0) (b₂ 0)).2 = some (N, Sum.inl 0) := by
    have := congr_fun heq 0
    simpa [tupleMulBasis, bN] using this.symm
  cases hb10 : b₁ 0 with
  | none =>
    have hb1_all : b₁ = tupleOne (d + 1) := by
      funext j
      by_cases hj : j = 0
      · subst hj; exact hb10
      · have hjeq : (factorMul.{u} (Nat.le_of_lt_succ j.2) (b₁ j) (b₂ j)).2 = none := by
          have := congr_fun heq j
          simpa [tupleMulBasis, bN, hj] using this.symm
        cases hbj : b₁ j with
        | none => rfl
        | some p =>
          rw [hbj] at hjeq
          rcases p with ⟨_, _⟩
          cases hb2j : b₂ j with
          | none => rw [hb2j] at hjeq; simp [factorMul] at hjeq
          | some q => rcases q with ⟨_, _⟩; rw [hb2j] at hjeq; simp [factorMul] at hjeq
    have hcard : 1 ≤ (tupleStratum (tupleOne.{u} (d + 1))).card := haJ _ (hb1_all ▸ hb₁)
    rw [tupleStratum_one, Finset.card_empty] at hcard
    omega
  | some p =>
    rcases p with ⟨k₁, w₁⟩
    rw [hb10] at h0eq
    have hkN : k₁ = N := by
      cases hb20 : b₂ 0 with
      | none => rw [hb20] at h0eq; exact (Prod.mk.inj (Option.some.inj h0eq)).1
      | some q =>
        rcases q with ⟨_, _⟩; rw [hb20] at h0eq
        exact (Prod.mk.inj (Option.some.inj h0eq)).1
    have hkK : k₁ ∈ Kset := by
      refine Finset.mem_biUnion.mpr ⟨b₁, hb₁, ?_⟩
      rw [hb10]; exact Finset.mem_singleton_self k₁
    have hlt : k₁ < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hkK)
    omega

end StrataAndRightDim

/-! ### Section 5. Inductive upper bound `leftGlobalDim (Ad d) ≤ d + 1` -/

section LeftUpperBound

/-- For `r = 0`, `AlgR 0 d hr` is isomorphic to the base field `BaseField d`. -/
noncomputable def algRZeroEquiv (d : ℕ) (hr : 0 ≤ d + 1) :
    AlgR.{u} 0 d hr ≃+* BaseField.{u} d where
  toFun x := x.val (tupleOne 0)
  invFun c := AlgR.single (tupleOne 0) c
  left_inv x := by
    apply AlgR.ext; refine Finsupp.ext fun b => ?_
    have hb : b = tupleOne 0 := funext fun j => Fin.elim0 j
    subst hb
    change Finsupp.single (tupleOne 0) (x.val (tupleOne 0)) (tupleOne 0) = x.val (tupleOne 0)
    exact Finsupp.single_eq_same
  right_inv c := Finsupp.single_eq_same
  map_add' _ _ := rfl
  map_mul' x y := by
    have hx : x = AlgR.single (tupleOne 0) (x.val (tupleOne 0)) := by
      apply AlgR.ext; refine Finsupp.ext fun b => ?_
      have hb : b = tupleOne 0 := funext fun j => Fin.elim0 j
      subst hb; exact Finsupp.single_eq_same.symm
    have hy : y = AlgR.single (tupleOne 0) (y.val (tupleOne 0)) := by
      apply AlgR.ext; refine Finsupp.ext fun b => ?_
      have hb : b = tupleOne 0 := funext fun j => Fin.elim0 j
      subst hb; exact Finsupp.single_eq_same.symm
    conv_lhs => rw [hx, hy, AlgR.single_mul_single']
    obtain ⟨hc, hb⟩ := tupleMul_one_left (d := d) hr (tupleOne 0)
    rw [hc, hb, mul_one]
    exact Finsupp.single_eq_same

/-- Append a last factor `bf : FactorBasis r` to a tuple `b₀ : TupleBasis r`. -/
def snocTuple {r : ℕ} (b₀ : TupleBasis.{u} r) (bf : FactorBasis.{u} r) :
    TupleBasis.{u} (r + 1) :=
  Fin.lastCases (motive := fun j : Fin (r + 1) => FactorBasis.{u} j.val) bf b₀

/-- Take the first `r` factors of `b : TupleBasis (r + 1)`. -/
def initTuple {r : ℕ} (b : TupleBasis.{u} (r + 1)) : TupleBasis.{u} r :=
  fun j => b j.castSucc

lemma snocTuple_init_last {r : ℕ} (b : TupleBasis.{u} (r + 1)) :
    snocTuple (initTuple b) (b (Fin.last r)) = b :=
  funext fun j => Fin.lastCases Fin.lastCases_last
    (fun i => Fin.lastCases_castSucc i) j

@[simp]
lemma initTuple_snoc {r : ℕ} (b₀ : TupleBasis.{u} r) (bf : FactorBasis.{u} r) :
    initTuple (snocTuple b₀ bf) = b₀ :=
  funext fun j =>
    Fin.lastCases_castSucc (motive := fun i : Fin (r + 1) => FactorBasis.{u} i.val) j

@[simp]
lemma last_snoc {r : ℕ} (b₀ : TupleBasis.{u} r) (bf : FactorBasis.{u} r) :
    snocTuple b₀ bf (Fin.last r) = bf :=
  Fin.lastCases_last

lemma snocTuple_mul_basis {r d : ℕ} (hr' : r + 1 ≤ d + 1)
    (b₁ b₂ : TupleBasis.{u} r) (f₁ f₂ : FactorBasis.{u} r) :
    tupleMulBasis.{u} hr' (snocTuple b₁ f₁) (snocTuple b₂ f₂) =
      snocTuple (tupleMulBasis.{u} (by omega : r ≤ d + 1) b₁ b₂)
        (factorMul.{u} (by omega : r ≤ d) f₁ f₂).2 := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [tupleMulBasis, snocTuple]
  · intro j'; simp [tupleMulBasis, snocTuple]

lemma snocTuple_mul_coeff {r d : ℕ} (hr' : r + 1 ≤ d + 1)
    (b₁ b₂ : TupleBasis.{u} r) (f₁ f₂ : FactorBasis.{u} r) :
    tupleMulCoeff.{u} hr' (snocTuple b₁ f₁) (snocTuple b₂ f₂) =
      tupleMulCoeff.{u} (by omega : r ≤ d + 1) b₁ b₂ *
        (factorMul.{u} (by omega : r ≤ d) f₁ f₂).1 := by
  dsimp only [tupleMulCoeff]
  rw [Fin.prod_univ_castSucc]
  simp [snocTuple]

/-- Unital algebra inclusion `AlgR r d ↪ AlgR (r + 1) d`. -/
noncomputable def inclAlg {r d : ℕ} (hr' : r + 1 ≤ d + 1) :
    AlgR.{u} r d (Nat.le_of_succ_le hr') →+* AlgR.{u} (r + 1) d hr' where
  toFun x := ⟨x.val.sum fun b₀ c => Finsupp.single (snocTuple b₀ none) c⟩
  map_zero' := AlgR.ext <| by
    change (0 : TupleBasis.{u} r →₀ BaseField.{u} d).sum
      (fun b₀ c => Finsupp.single (snocTuple b₀ none) c) = 0
    exact Finsupp.sum_zero_index
  map_one' := by
    apply AlgR.ext
    change (Finsupp.single (tupleOne r) 1).sum _ = Finsupp.single (tupleOne (r + 1)) 1
    rw [Finsupp.sum_single_index (by simp)]
    congr 1; funext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocTuple, tupleOne]
  map_add' x y := AlgR.ext <|
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _)
  map_mul' x y := by
    have h1 : ∀ b₁ c₁ b₂ c₂,
        (⟨Finsupp.single (snocTuple b₁ none) c₁⟩ : AlgR.{u} (r + 1) d hr') *
          ⟨Finsupp.single (snocTuple b₂ none) c₂⟩ =
        ⟨Finsupp.single (snocTuple (tupleMulBasis.{u} (Nat.le_of_succ_le hr') b₁ b₂) none)
          (c₁ * c₂ * tupleMulCoeff.{u} (Nat.le_of_succ_le hr') b₁ b₂)⟩ := by
      intro b₁ c₁ b₂ c₂
      change AlgR.single _ _ * AlgR.single _ _ = AlgR.single _ _
      rw [AlgR.single_mul_single', snocTuple_mul_basis, snocTuple_mul_coeff]
      simp [factorMul]
    apply AlgR.ext
    change (x * y).val.sum _ =
      ((⟨x.val.sum _⟩ : AlgR.{u} (r + 1) d hr') * ⟨y.val.sum _⟩).val
    have hsum_single : ∀ z : AlgR.{u} r d (Nat.le_of_succ_le hr'),
        (z.val.sum fun b₀ c => Finsupp.single (snocTuple b₀ none) c) =
        (z.val.sum fun b₀ c => AlgR.single (hr := hr') (snocTuple b₀ none) c).val := by
      intro z
      rw [Finsupp.sum, Finsupp.sum]
      classical
      refine Finset.induction_on z.val.support rfl fun b₀ t hbt ih => ?_
      rw [Finset.sum_insert hbt, Finset.sum_insert hbt, AlgR.add_val, ih]; rfl
    change (x.val.sum fun b₁ c₁ => y.val.sum fun b₂ c₂ =>
        Finsupp.single (tupleMulBasis.{u} (Nat.le_of_succ_le hr') b₁ b₂)
          (c₁ * c₂ * tupleMulCoeff.{u} (Nat.le_of_succ_le hr') b₁ b₂)).sum _ = _
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _)]
    conv_rhs => rw [hsum_single x, hsum_single y]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    have hval_sum : ∀ {α : Type _} (s : Finset α) (g : α → AlgR.{u} (r + 1) d hr'),
        (∑ a ∈ s, g a).val = ∑ a ∈ s, (g a).val := by
      classical
      intro α s g
      refine Finset.induction_on s rfl fun a t hat ih => by
        rw [Finset.sum_insert hat, AlgR.add_val, ih, Finset.sum_insert hat]
    rw [hval_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finsupp.sum_sum_index (fun _ => by simp)
      (fun _ _ _ => Finsupp.single_add _ _ _), Finsupp.sum]
    refine (Finset.sum_congr rfl fun b₂ _ => ?_).trans
      (by rw [Finset.mul_sum, hval_sum] :
        (AlgR.single (hr := hr') (snocTuple b₁ none) (x.val b₁) *
          ∑ b₂ ∈ y.val.support, AlgR.single (hr := hr') (snocTuple b₂ none) (y.val b₂)).val =
        ∑ b₂ ∈ y.val.support, (AlgR.single (hr := hr') (snocTuple b₁ none) (x.val b₁) *
          AlgR.single (hr := hr') (snocTuple b₂ none) (y.val b₂)).val).symm
    rw [Finsupp.sum_single_index (by simp)]
    exact congr_arg AlgR.val (h1 b₁ (x.val b₁) b₂ (y.val b₂)).symm

lemma inclAlg_single {r d : ℕ} (hr' : r + 1 ≤ d + 1)
    (b₀ : TupleBasis.{u} r) (c : BaseField.{u} d) :
    inclAlg.{u} hr' (AlgR.single b₀ c) = AlgR.single (snocTuple b₀ none) c :=
  AlgR.ext <| by
    unfold inclAlg AlgR.single
    exact @Finsupp.sum_single_index _ _ _ _ _ b₀ c
      (fun b' c' => Finsupp.single (snocTuple b' none) c') (Finsupp.single_zero _)

/-- Augmentation homomorphism `AlgR (r + 1) d ↠ AlgR r d` killing the last factor `F_r`. -/
noncomputable def projAlg {r d : ℕ} (hr' : r + 1 ≤ d + 1) :
    AlgR.{u} (r + 1) d hr' →+* AlgR.{u} r d (Nat.le_of_succ_le hr') where
  toFun x := ⟨x.val.sum fun b c =>
    if b (Fin.last r) = none then Finsupp.single (initTuple b) c else 0⟩
  map_zero' := AlgR.ext <| by
    change (0 : TupleBasis.{u} (r + 1) →₀ BaseField.{u} d).sum
      (fun b c => if b (Fin.last r) = none then Finsupp.single (initTuple b) c else 0) = 0
    exact Finsupp.sum_zero_index
  map_one' := by
    apply AlgR.ext
    dsimp only [One.one, AlgR.one_def, AlgR.single]
    rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
    have hl : tupleOne.{u} (r + 1) (Fin.last r) = none := rfl
    rw [if_pos hl]; rfl
  map_add' x y := AlgR.ext <| by
    dsimp only [AlgR.add_val]
    exact Finsupp.sum_add_index' (fun b => by split_ifs <;> simp)
      (fun b _ _ => by by_cases h0 : b (Fin.last r) = none <;> simp [h0, Finsupp.single_add])
  map_mul' x y := by
    have hnone_iff : ∀ f₁ f₂ : FactorBasis.{u} r,
        (factorMul.{u} (by omega : r ≤ d) f₁ f₂).2 = none ↔ f₁ = none ∧ f₂ = none := by
      intro f₁ f₂; cases f₁ <;> cases f₂ <;> simp [factorMul]
    classical
    apply AlgR.ext
    let pr : TupleBasis.{u} (r + 1) → BaseField.{u} d →
        (TupleBasis.{u} r →₀ BaseField.{u} d) :=
      fun b c => if b (Fin.last r) = none then Finsupp.single (initTuple b) c else 0
    have hprz : ∀ b, pr b 0 = 0 := fun b => by dsimp only [pr]; split_ifs <;> simp
    have hpra : ∀ b c₁ c₂, pr b (c₁ + c₂) = pr b c₁ + pr b c₂ := fun b c₁ c₂ => by
      dsimp only [pr]; by_cases h0 : b (Fin.last r) = none <;> simp [h0, Finsupp.single_add]
    let hr0 : r ≤ d + 1 := Nat.le_of_succ_le hr'
    change (x.val.sum fun b₁ c₁ => y.val.sum fun b₂ c₂ =>
        Finsupp.single (tupleMulBasis.{u} hr' b₁ b₂)
          (c₁ * c₂ * tupleMulCoeff.{u} hr' b₁ b₂)).sum pr =
      (x.val.sum pr).sum fun a₁ d₁ => (y.val.sum pr).sum fun a₂ d₂ =>
        Finsupp.single (tupleMulBasis.{u} hr0 a₁ a₂)
          (d₁ * d₂ * tupleMulCoeff.{u} hr0 a₁ a₂)
    rw [Finsupp.sum_sum_index hprz hpra]
    have hfz0 : ∀ a₁ : TupleBasis.{u} r,
        ((y.val.sum pr).sum fun a₂ d₂ =>
          Finsupp.single (tupleMulBasis.{u} hr0 a₁ a₂)
            ((0 : BaseField.{u} d) * d₂ * tupleMulCoeff.{u} hr0 a₁ a₂)) = 0 := fun _ => by
      rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by
        rw [zero_mul, zero_mul, Finsupp.single_zero]
    symm; rw [Finsupp.sum_sum_index hfz0
      (fun a₁ d₁ d₂ => by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun a₂ _ => by
          rw [add_mul, add_mul, Finsupp.single_add])]; symm
    refine Finsupp.sum_congr fun b₁ c₁ => ?_
    rw [Finsupp.sum_sum_index hprz hpra]
    dsimp only [pr]
    by_cases h1 : b₁ (Fin.last r) = none
    · rw [if_pos h1]
      symm; rw [Finsupp.sum_single_index (hfz0 _),
        Finsupp.sum_sum_index
          (fun _ => by simp only [mul_zero, zero_mul, Finsupp.single_zero])
          (fun _ _ _ => by rw [mul_add, add_mul, Finsupp.single_add])]; symm
      refine Finsupp.sum_congr fun b₂ c₂ => ?_
      rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
      by_cases h2 : b₂ (Fin.last r) = none
      · have h12 : tupleMulBasis.{u} hr' b₁ b₂ (Fin.last r) = none := by
          dsimp only [tupleMulBasis]; rw [h1, h2]; rfl
        rw [if_pos h12, if_pos h2,
          Finsupp.sum_single_index (by rw [mul_zero, zero_mul, Finsupp.single_zero])]
        have hinit : initTuple (tupleMulBasis.{u} hr' b₁ b₂) =
            tupleMulBasis.{u} (Nat.le_of_succ_le hr') (initTuple b₁) (initTuple b₂) := rfl
        have hco : tupleMulCoeff.{u} hr' b₁ b₂ =
            tupleMulCoeff.{u} (Nat.le_of_succ_le hr') (initTuple b₁) (initTuple b₂) := by
          dsimp only [tupleMulCoeff]
          rw [Fin.prod_univ_castSucc, h1, h2]
          simp [factorMul, initTuple]
        rw [hinit, hco]
      · have h12 : tupleMulBasis.{u} hr' b₁ b₂ (Fin.last r) ≠ none := by
          dsimp only [tupleMulBasis]; intro he; exact h2 ((hnone_iff _ _).mp he).2
        rw [if_neg h12, if_neg h2, Finsupp.sum_zero_index]
    · rw [if_neg h1, Finsupp.sum_zero_index, Finsupp.sum]
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
      have h12 : tupleMulBasis.{u} hr' b₁ b₂ (Fin.last r) ≠ none := by
        dsimp only [tupleMulBasis]; intro he; exact h1 ((hnone_iff _ _).mp he).1
      exact if_neg h12

lemma projAlg_inclAlg {r d : ℕ} (hr' : r + 1 ≤ d + 1) (x : AlgR.{u} r d (Nat.le_of_succ_le hr')) :
    projAlg.{u} hr' (inclAlg.{u} hr' x) = x := by
  apply AlgR.ext
  dsimp only [projAlg, inclAlg, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finsupp.sum_sum_index (fun b => by split_ifs <;> simp)
    (fun b _ _ => by by_cases h0 : b (Fin.last r) = none <;> simp [h0, Finsupp.single_add])]
  conv_rhs => rw [← Finsupp.sum_single x.val]
  refine Finsupp.sum_congr fun b₀ c => ?_
  rw [Finsupp.sum_single_index (by split_ifs <;> simp),
    if_pos (last_snoc b₀ none), initTuple_snoc]

lemma mem_ker_projAlg_iff {r d : ℕ} (hr' : r + 1 ≤ d + 1) (x : AlgR.{u} (r + 1) d hr') :
    projAlg.{u} hr' x = 0 ↔ ∀ b ∈ x.val.support, b (Fin.last r) ≠ none := by
  constructor
  · intro hx b hb hnone
    have hval : (projAlg.{u} hr' x).val (initTuple b) = x.val b := by
      have hpr : (projAlg.{u} hr' x).val = x.val.sum fun b' c =>
          if b' (Fin.last r) = none then Finsupp.single (initTuple b') c else 0 := by
        unfold projAlg; rfl
      classical
      rw [Finsupp.sum] at hpr
      rw [hpr, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
      · rw [if_pos hnone, Finsupp.single_eq_same]
      · intro b' _ hne
        split_ifs with h'
        · refine Finsupp.single_eq_of_ne fun hi => hne ?_
          rw [← snocTuple_init_last b', ← snocTuple_init_last b, h', hnone, hi]
        · rfl
      · intro hnot; exact (hnot hb).elim
    rw [hx] at hval
    exact Finsupp.mem_support_iff.mp hb hval.symm
  · intro hall
    apply AlgR.ext
    have hpr : (projAlg.{u} hr' x).val = x.val.sum fun b' c =>
        if b' (Fin.last r) = none then Finsupp.single (initTuple b') c else 0 := by
      unfold projAlg; rfl
    rw [hpr, Finsupp.sum]; exact Finset.sum_eq_zero fun b hb => if_neg (hall b hb)

/-- The augmentation ideal `ker (projAlg hr')` as a projective left ideal of `AlgR (r + 1) d`. -/
def augIdeal {r d : ℕ} (hr' : r + 1 ≤ d + 1) :
    Submodule (AlgR.{u} (r + 1) d hr') (AlgR.{u} (r + 1) d hr') where
  carrier := { x | projAlg.{u} hr' x = 0 }
  add_mem' {a b} ha hb := by change projAlg hr' (a + b) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' s {a} ha := by change projAlg hr' (s * a) = 0; rw [map_mul, ha, mul_zero]

lemma projective_augIdeal {r d : ℕ} (hr' : r + 1 ≤ d + 1) :
    Module.Projective (AlgR.{u} (r + 1) d hr') (augIdeal.{u} hr') := by
  classical
  let S := AlgR.{u} (r + 1) d hr'
  let anchor : FuncBasis.{u} r → ℕ := fun w =>
    match w with
    | Sum.inl m => m
    | Sum.inr _ => 0
  have hanchor : ∀ w : FuncBasis.{u} r, evalFunc.{u} (by omega : r ≤ d) w (anchor w) = 1 := by
    intro w; cases w with
    | inl m => simp [evalFunc, anchor]
    | inr a => simp [evalFunc, anchor]
  let fw : FuncBasis.{u} r → S := fun w =>
    AlgR.single (snocTuple (tupleOne r) (some (anchor w, w))) 1
  have hfw_idem : ∀ w, fw w * fw w = fw w := fun w => by
    dsimp only [fw]
    rw [AlgR.single_mul_single', snocTuple_mul_basis, snocTuple_mul_coeff,
      (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (tupleOne r)).1,
      (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (tupleOne r)).2]
    simp [factorMul, hanchor w]
  have hfw_mem : ∀ w, fw w ∈ augIdeal.{u} hr' := fun w => by
    exact (mem_ker_projAlg_iff hr' (fw w)).mpr fun b hb => by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), last_snoc]; simp
  have _ : ∀ w : FuncBasis.{u} r, Module.Projective S (leftIdealOf S (fw w)) :=
    fun w => projective_leftIdealOf_idempotent (fw w) (hfw_idem w)
  let ιw : ∀ w : FuncBasis.{u} r, leftIdealOf S (fw w) →ₗ[S] augIdeal.{u} hr' := fun w =>
    { toFun := fun x =>
        ⟨x.1, by obtain ⟨s, hs⟩ := x.2; exact hs ▸ (augIdeal hr').smul_mem s (hfw_mem w)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : (Π₀ w : FuncBasis.{u} r, leftIdealOf S (fw w)) →ₗ[S] augIdeal.{u} hr' :=
    DFinsupp.lsum ℕ ιw
  have hmem_fw : ∀ (w : FuncBasis.{u} r) (x : S),
      x ∈ leftIdealOf S (fw w) ↔ ∀ b ∈ x.val.support, ∃ k : ℕ, b (Fin.last r) = some (k, w) := by
    intro w x
    rw [mem_leftIdealOf_iff_mul_eq (hfw_idem w)]
    constructor
    · intro h b hb
      rw [← h] at hb
      obtain ⟨b₁, _, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
      obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2),
        Finset.mem_singleton.mp (Finsupp.support_single_subset hb₂)]
      dsimp only [tupleMulBasis]
      rw [last_snoc]
      cases b₁ (Fin.last r) with
      | none => exact ⟨anchor w, rfl⟩
      | some p => exact ⟨p.1, rfl⟩
    · intro hall
      have hsingle : ∀ b c, (∃ k : ℕ, b (Fin.last r) = some (k, w)) →
          AlgR.single (hr := hr') b c * fw w = AlgR.single b c := by
        rintro b c ⟨k, hk⟩
        have hbeq : b = snocTuple (initTuple b) (some (k, w)) := by
          rw [← hk, snocTuple_init_last]
        rw [hbeq]
        dsimp only [fw]
        rw [AlgR.single_mul_single', snocTuple_mul_basis, snocTuple_mul_coeff,
          (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') (initTuple b)).1,
          (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') (initTuple b)).2]
        simp [factorMul, hanchor w]
      refine AlgR.induction_on (motive := fun x : S =>
        (∀ b ∈ x.val.support, ∃ k : ℕ, b (Fin.last r) = some (k, w)) → x * fw w = x)
        x (fun _ => zero_mul _) (fun b c y hb hc ih hall => ?_) hall
      have hsupp : b ∈ (AlgR.single (hr := hr') b c + y).val.support :=
        Finsupp.mem_support_iff.mpr (by
          change Finsupp.single b c b + y.val b ≠ 0
          rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb, add_zero]; exact hc)
      have hy : ∀ b' ∈ y.val.support, ∃ k, b' (Fin.last r) = some (k, w) := fun b' hb' =>
        hall b' (Finsupp.mem_support_iff.mpr (by
          change Finsupp.single b c b' + y.val b' ≠ 0
          rw [Finsupp.single_apply, if_neg (fun he : b = b' => hb (he.symm ▸ hb')), zero_add]
          exact Finsupp.mem_support_iff.mp hb'))
      rw [add_mul, hsingle b c (hall b hsupp), ih hy]
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    refine DFinsupp.ext fun w => Subtype.ext (AlgR.ext (Finsupp.ext fun b => ?_))
    by_cases hbw : b ∈ (g w).1.val.support
    · obtain ⟨k, hk⟩ := (hmem_fw w (g w).1).mp (g w).2 b hbw
      have h0 : (Φ g).1.val b = 0 := by rw [LinearMap.mem_ker.mp hg]; rfl
      have hsum : (Φ g).1.val b = ∑ w' ∈ g.support, (g w').1.val b := by
        have hΦg : Φ g = g.sum (fun w' x => ιw w' x) := by
          dsimp [Φ]; exact DFinsupp.sumAddHom_apply _ _
        rw [hΦg]
        rw [DFinsupp.sum]
        have hv : ∀ s : Finset (FuncBasis.{u} r),
            (∑ w' ∈ s, ιw w' (g w')).1.val b = ∑ w' ∈ s, (g w').1.val b :=
          fun s_ind => Finset.induction_on s_ind rfl fun w' t hwt ih => by
            rw [Finset.sum_insert hwt, Finset.sum_insert hwt]
            change (g w').1.val b + (∑ u ∈ t, ιw u (g u)).1.val b = _
            rw [ih]
        exact hv g.support
      rw [hsum, Finset.sum_eq_single w] at h0
      · exact h0
      · intro w' _ hne
        by_contra hnz
        obtain ⟨k', hk'⟩ := (hmem_fw w' (g w').1).mp (g w').2 b (Finsupp.mem_support_iff.mpr hnz)
        rw [hk] at hk'
        exact hne (Prod.mk.inj (Option.some.inj hk')).2.symm
      · intro hnot
        have hgw : g w = 0 := by
          by_contra hnz; exact hnot ((DFinsupp.mem_support_toFun g w).mpr hnz)
        rw [hgw] at hbw; exact (Finset.notMem_empty _ hbw).elim
    · exact Finsupp.notMem_support_iff.mp hbw
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    have hx := (mem_ker_projAlg_iff hr' x.1).mp x.2
    have hsingle_mem : ∀ b c, b (Fin.last r) ≠ none →
        ∀ (hmem : AlgR.single (hr := hr') b c ∈ augIdeal.{u} hr'),
          (⟨AlgR.single b c, hmem⟩ : augIdeal.{u} hr') ∈ LinearMap.range Φ := by
      intro b c hne _
      cases hbl : b (Fin.last r) with
      | none => exact (hne hbl).elim
      | some p =>
        rcases p with ⟨k, w⟩
        have hfw : AlgR.single (hr := hr') b c ∈ leftIdealOf S (fw w) :=
          (hmem_fw w _).mpr fun b' hb' => ⟨k,
            (Finset.mem_singleton.mp (Finsupp.support_single_subset hb')) ▸ hbl⟩
        exact ⟨DFinsupp.single w ⟨AlgR.single b c, hfw⟩, by ext; simp [Φ, ιw]⟩
    obtain ⟨xval, hxmem⟩ := x
    refine AlgR.induction_on (motive := fun xval : S =>
      ∀ (hxmem : xval ∈ augIdeal.{u} hr'),
        (∀ b ∈ xval.val.support, b (Fin.last r) ≠ none) →
        (⟨xval, hxmem⟩ : augIdeal.{u} hr') ∈ LinearMap.range Φ)
      xval (fun _ _ => ⟨0, map_zero Φ⟩)
      (fun b c y hb hc ih hxmem hx => ?_) hxmem hx
    have hsupp : b ∈ (AlgR.single (hr := hr') b c + y).val.support :=
      Finsupp.mem_support_iff.mpr (by
        change Finsupp.single b c b + y.val b ≠ 0
        rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb, add_zero]; exact hc)
    have hbn : b (Fin.last r) ≠ none := hx b hsupp
    have hyn : ∀ b' ∈ y.val.support, b' (Fin.last r) ≠ none := fun b' hb' =>
      hx b' (Finsupp.mem_support_iff.mpr (by
        change Finsupp.single b c b' + y.val b' ≠ 0
        rw [Finsupp.single_apply, if_neg (fun he : b = b' => hb (he.symm ▸ hb')), zero_add]
        exact Finsupp.mem_support_iff.mp hb'))
    have hym : y ∈ augIdeal.{u} hr' := (mem_ker_projAlg_iff hr' y).mpr hyn
    obtain ⟨g₁, hg₁⟩ := hsingle_mem b c hbn ((mem_ker_projAlg_iff hr' _).mpr fun b' hb' =>
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hb')) ▸ hbn)
    obtain ⟨g₂, hg₂⟩ := ih hym hyn
    refine ⟨g₁ + g₂, Subtype.ext ?_⟩
    rw [map_add]
    exact congr_arg₂ (· + ·) (congr_arg Subtype.val hg₁) (congr_arg Subtype.val hg₂)
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

lemma hasPDLE_restrict_projAlg {r d : ℕ} (hr' : r + 1 ≤ d + 1) :
    ∀ (m : ℕ) (U : Type u) [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U],
      HasPDLE (ModuleCat.of (AlgR.{u} r d (Nat.le_of_succ_le hr')) U) m →
      HasPDLE (ModuleCat.of (AlgR.{u} (r + 1) d hr')
        (RestrictMod (projAlg.{u} hr') U)) (m + 1) := by
  let R := AlgR.{u} r d (Nat.le_of_succ_le hr')
  let S := AlgR.{u} (r + 1) d hr'
  let π := projAlg.{u} hr'
  let I := augIdeal.{u} hr'
  have _ : Module.Projective S I := projective_augIdeal hr'
  have hproj1 : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      HasPDLE (ModuleCat.of S (RestrictMod π P)) 1 := by
    intro P _ _ hP
    let qR : S →ₗ[S] RestrictMod π R :=
      { toFun := fun s => ⟨π s⟩
        map_add' := fun a b => congr_arg RestrictMod.mk (map_add π a b)
        map_smul' := fun s a => congr_arg RestrictMod.mk (map_mul π s a) }
    have hqR_surj : Function.Surjective qR := fun x =>
      ⟨inclAlg hr' x.val, congr_arg RestrictMod.mk (projAlg_inclAlg hr' x.val)⟩
    let iF : (P →₀ I) →ₗ[S] (P →₀ S) := Finsupp.mapRange.linearMap I.subtype
    let qF : (P →₀ S) →ₗ[S] (P →₀ RestrictMod π R) := Finsupp.mapRange.linearMap qR
    classical
    have _ : Module.Projective S (P →₀ I) :=
      Module.Projective.of_equiv' (finsuppLequivDFinsupp S).symm
    have _ : Module.Projective S (P →₀ S) := inferInstance
    have hF1 : HasPDLE (ModuleCat.of S (P →₀ RestrictMod π R)) 1 :=
      hasPDLE_ext_right iF qF
        (fun a b hab => Finsupp.ext fun p => Subtype.ext (by
          have := DFunLike.congr_fun hab p; exact this))
        (fun g => by
          classical
          refine ⟨{ support := g.support
                    toFun := fun p => if g p = 0 then (0 : S) else inclAlg hr' (g p).val
                    mem_support_toFun := fun p => by
                      constructor
                      · intro hp h0
                        have hgp : g p ≠ 0 := Finsupp.mem_support_iff.mp hp
                        rw [if_neg hgp] at h0
                        apply hgp
                        have := congr_arg (projAlg hr') h0
                        rw [projAlg_inclAlg, map_zero] at this
                        exact match g p, this with | ⟨_⟩, h => congr_arg RestrictMod.mk h
                      · intro hnz; refine Finsupp.mem_support_iff.mpr fun h0 => hnz (if_pos h0) },
                  Finsupp.ext fun p => ?_⟩
          change qR (if g p = 0 then (0 : S) else inclAlg hr' (g p).val) = g p
          split_ifs with h0
          · rw [h0, map_zero]
          · exact congr_arg RestrictMod.mk (projAlg_inclAlg hr' (g p).val))
        (by
          ext f
          simp only [LinearMap.mem_range, LinearMap.mem_ker]
          constructor
          · rintro ⟨a, rfl⟩
            ext p
            exact congr_arg RestrictMod.mk (a p).2
          · intro hf
            have hfp : ∀ p, f p ∈ I := fun p =>
              congr_arg RestrictMod.val (DFunLike.congr_fun hf p)
            refine ⟨{ support := f.support
                      toFun := fun p => ⟨f p, hfp p⟩
                      mem_support_toFun := fun p => by simp [Subtype.ext_iff] }, ?_⟩
            ext p; rfl)
        (hasPDLE_zero_of_projective (P →₀ I))
        (hasPDLE_mono (hasPDLE_zero_of_projective (P →₀ S)) (Nat.zero_le 1))
    have hF1' : HasPDLE (ModuleCat.of S (RestrictMod π (P →₀ R))) 1 :=
      hasPDLE_of_linearEquiv (restrictMod_finsupp π P) hF1
    obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
    exact hasPDLE_of_retract (restrictMap π s)
      (restrictMap π (Finsupp.linearCombination R id))
      (by rw [restrictMap_comp, hs, restrictMap_id]) hF1'
  intro m
  induction m with
  | zero =>
    intro U _ _ hU
    have _ : Module.Projective R U := projective_of_hasPDLE_zero U hU
    exact hproj1 U
  | succ m ih =>
    intro U _ _ hU
    let p : (U →₀ R) →ₗ[R] U := Finsupp.linearCombination R id
    have hp : Function.Surjective p :=
      Finsupp.linearCombination_surjective R Function.surjective_id
    let K := LinearMap.ker p
    have hK : HasPDLE (ModuleCat.of R K) m :=
      hasPDLE_ext_left K.subtype p Subtype.val_injective hp (Submodule.range_subtype K)
        (hasPDLE_mono (hasPDLE_zero_of_projective (U →₀ R)) (Nat.zero_le m)) hU
    have hKS : HasPDLE (ModuleCat.of S (RestrictMod π K)) (m + 1) := ih K hK
    have hFS : HasPDLE (ModuleCat.of S (RestrictMod π (U →₀ R))) (m + 2) :=
      hasPDLE_mono (hproj1 (U →₀ R)) (by omega)
    exact hasPDLE_ext_right (A := RestrictMod π K) (B := RestrictMod π (U →₀ R))
      (C := RestrictMod π U) (restrictMap π K.subtype) (restrictMap π p)
      (fun ⟨_⟩ ⟨_⟩ hab => congr_arg RestrictMod.mk
            (Subtype.ext (congr_arg RestrictMod.val hab)))
      (fun u => let ⟨x, hx⟩ := hp u.val; ⟨⟨x⟩, congr_arg RestrictMod.mk hx⟩)
      (by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ congr_arg RestrictMod.mk a.val.2,
          fun hx => ⟨⟨⟨x.val, congr_arg RestrictMod.val hx⟩⟩, rfl⟩⟩)
      hKS hFS

/-- Induced left `AlgR (r + 1) d`-module `ℕ →₀ U` from a left `AlgR r d`-module `U`. -/
structure IndMod (r d : ℕ) (hr' : r + 1 ≤ d + 1) (U : Type u)
    [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U] : Type u where
  val : ℕ →₀ U

section IndModAPI

variable {r d : ℕ} (hr' : r + 1 ≤ d + 1)

noncomputable instance {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U] :
    AddCommGroup (IndMod.{u} r d hr' U) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc _ _ _ := congr_arg IndMod.mk (add_assoc _ _ _)
  zero_add _ := congr_arg IndMod.mk (zero_add _)
  add_zero _ := congr_arg IndMod.mk (add_zero _)
  neg_add_cancel _ := congr_arg IndMod.mk (neg_add_cancel _)
  add_comm _ _ := congr_arg IndMod.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congr_arg IndMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congr_arg IndMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congr_arg IndMod.mk (succ_nsmul _ _)
  zsmul_zero' _ := congr_arg IndMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congr_arg IndMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congr_arg IndMod.mk (SubNegMonoid.zsmul_neg' _ _)

/-- Action of a basis tuple `b : TupleBasis (r + 1)` with coefficient `c` on `(k, u)`. -/
noncomputable def indBasisAct {U : Type u} [AddCommGroup U]
   
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    (b : TupleBasis.{u} (r + 1)) (c : BaseField.{u} d) (k : ℕ) (u : U) : ℕ →₀ U :=
  match b (Fin.last r) with
  | none => Finsupp.single k (AlgR.single (hr := Nat.le_of_succ_le hr') (initTuple b) c • u)
  | some (k', w) =>
    Finsupp.single k'
      (AlgR.single (hr := Nat.le_of_succ_le hr') (initTuple b)
        (c * evalFunc.{u} (Nat.le_of_lt_succ hr') w k) • u)

lemma indBasisAct_zero_c {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    (b : TupleBasis.{u} (r + 1)) (k : ℕ) (u : U) :
    indBasisAct.{u} hr' b 0 k u = 0 := by
  dsimp only [indBasisAct]
  cases b (Fin.last r) with
  | none => rw [AlgR.single_zero, zero_smul, Finsupp.single_zero]
  | some p =>
    rcases p with ⟨_, _⟩; dsimp only
    rw [zero_mul, AlgR.single_zero, zero_smul, Finsupp.single_zero]

lemma indBasisAct_add_c {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    (b : TupleBasis.{u} (r + 1)) (c₁ c₂ : BaseField.{u} d) (k : ℕ) (u : U) :
    indBasisAct.{u} hr' b (c₁ + c₂) k u =
      indBasisAct.{u} hr' b c₁ k u + indBasisAct.{u} hr' b c₂ k u := by
  dsimp only [indBasisAct]
  cases b (Fin.last r) with
  | none => rw [AlgR.single_add, add_smul, Finsupp.single_add]
  | some p =>
    rcases p with ⟨_, _⟩; dsimp only
    rw [add_mul, AlgR.single_add, add_smul, Finsupp.single_add]

lemma indBasisAct_zero_u {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    (b : TupleBasis.{u} (r + 1)) (c : BaseField.{u} d) (k : ℕ) :
    indBasisAct.{u} hr' b c k (0 : U) = 0 := by
  dsimp only [indBasisAct]
  cases b (Fin.last r) <;> simp

lemma indBasisAct_add_u {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    (b : TupleBasis.{u} (r + 1)) (c : BaseField.{u} d) (k : ℕ) (u₁ u₂ : U) :
    indBasisAct.{u} hr' b c k (u₁ + u₂) =
      indBasisAct.{u} hr' b c k u₁ + indBasisAct.{u} hr' b c k u₂ := by
  dsimp only [indBasisAct]
  rcases b (Fin.last r) with _ | ⟨_, _⟩ <;> dsimp only <;> rw [smul_add, Finsupp.single_add]

lemma indBasisAct_mul {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    (b₁ b₂ : TupleBasis.{u} (r + 1)) (c₁ c₂ : BaseField.{u} d) (k : ℕ) (u : U) :
    (indBasisAct.{u} hr' b₂ c₂ k u).sum (fun k' u' => indBasisAct.{u} hr' b₁ c₁ k' u') =
      indBasisAct.{u} hr' (tupleMulBasis.{u} hr' b₁ b₂)
        (c₁ * c₂ * tupleMulCoeff.{u} hr' b₁ b₂) k u := by
  have hco : tupleMulCoeff.{u} hr' b₁ b₂ =
      tupleMulCoeff.{u} (Nat.le_of_succ_le hr') (initTuple b₁) (initTuple b₂) *
        (factorMul.{u} (Nat.le_of_lt_succ hr') (b₁ (Fin.last r)) (b₂ (Fin.last r))).1 := by
    dsimp only [tupleMulCoeff]; rw [Fin.prod_univ_castSucc]; rfl
  have hbi : initTuple (tupleMulBasis.{u} hr' b₁ b₂) =
      tupleMulBasis.{u} (Nat.le_of_succ_le hr') (initTuple b₁) (initTuple b₂) := rfl
  have hbl : tupleMulBasis.{u} hr' b₁ b₂ (Fin.last r) =
      (factorMul.{u} (Nat.le_of_lt_succ hr') (b₁ (Fin.last r)) (b₂ (Fin.last r))).2 := rfl
  dsimp only [indBasisAct]
  rw [hbl, hbi, hco]
  cases hb2 : b₂ (Fin.last r) with
  | none =>
    rw [Finsupp.sum_single_index (by cases b₁ (Fin.last r) <;> simp)]
    cases hb1 : b₁ (Fin.last r) with
    | none =>
      simp only [factorMul, mul_one, ← mul_smul, AlgR.single_mul_single']
    | some p₁ =>
      rcases p₁ with ⟨k₁, w₁⟩
      simp only [factorMul, mul_one, ← mul_smul, AlgR.single_mul_single']
      congr 3; ring
  | some p₂ =>
    rcases p₂ with ⟨k₂, w₂⟩
    rw [Finsupp.sum_single_index (by cases b₁ (Fin.last r) <;> simp)]
    cases hb1 : b₁ (Fin.last r) with
    | none =>
      simp only [factorMul, mul_one, ← mul_smul, AlgR.single_mul_single']
      congr 3; ring
    | some p₁ =>
      rcases p₁ with ⟨k₁, w₁⟩
      simp only [factorMul, ← mul_smul, AlgR.single_mul_single']
      congr 3; ring

noncomputable instance {U : Type u} [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U] :
    Module (AlgR.{u} (r + 1) d hr') (IndMod.{u} r d hr' U) where
  smul s a := ⟨s.val.sum fun b c => a.val.sum fun k u => indBasisAct.{u} hr' b c k u⟩
  one_smul a := congr_arg IndMod.mk <| by
    change (Finsupp.single (tupleOne (r + 1)) 1).sum _ = a.val
    rw [Finsupp.sum_single_index (by simp [indBasisAct_zero_c])]
    conv_rhs => rw [← Finsupp.sum_single a.val]
    refine Finsupp.sum_congr fun k _ => ?_
    change indBasisAct hr' (tupleOne (r + 1)) 1 k (a.val k) = Finsupp.single k (a.val k)
    dsimp only [indBasisAct]
    change Finsupp.single k ((1 : AlgR.{u} r d (Nat.le_of_succ_le hr')) • a.val k) =
      Finsupp.single k (a.val k)
    rw [one_smul]
  zero_smul _ := congr_arg IndMod.mk Finsupp.sum_zero_index
  smul_zero s := congr_arg IndMod.mk <| Finset.sum_eq_zero fun _ _ => Finsupp.sum_zero_index
  add_smul s₁ s₂ a := congr_arg IndMod.mk <| by
    dsimp only [AlgR.add_val]
    exact Finsupp.sum_add_index'
      (fun _ => Finset.sum_eq_zero fun _ _ => indBasisAct_zero_c hr' _ _ _)
      (fun b c₁ c₂ => by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun k _ => indBasisAct_add_c hr' b c₁ c₂ k (a.val k))
  smul_add s a₁ a₂ := congr_arg IndMod.mk <| by
    change (s.val.sum fun b c => (a₁.val + a₂.val).sum fun k u => indBasisAct hr' b c k u) =
      (s.val.sum fun b c => a₁.val.sum fun k u => indBasisAct hr' b c k u) +
      (s.val.sum fun b c => a₂.val.sum fun k u => indBasisAct hr' b c k u)
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun b _ =>
      Finsupp.sum_add_index' (fun k => indBasisAct_zero_u hr' b (s.val b) k)
        (fun k u₁ u₂ => indBasisAct_add_u hr' b (s.val b) k u₁ u₂)
  mul_smul s₁ s₂ a := congr_arg IndMod.mk <| by
    symm
    have hinner : ∀ b₁ c₁,
        (s₂.val.sum fun b₂ c₂ => a.val.sum fun k u => indBasisAct.{u} hr' b₂ c₂ k u).sum
          (fun k' u' => indBasisAct.{u} hr' b₁ c₁ k' u') =
        s₂.val.sum fun b₂ c₂ => a.val.sum fun k u =>
          indBasisAct.{u} hr' (tupleMulBasis.{u} hr' b₁ b₂)
            (c₁ * c₂ * tupleMulCoeff.{u} hr' b₁ b₂) k u := by
      intro b₁ c₁
      rw [Finsupp.sum_sum_index (fun k => indBasisAct_zero_u hr' b₁ c₁ k)
        (fun k u₁ u₂ => indBasisAct_add_u hr' b₁ c₁ k u₁ u₂)]
      refine Finsupp.sum_congr fun b₂ c₂ => ?_
      rw [Finsupp.sum_sum_index (fun k => indBasisAct_zero_u hr' b₁ c₁ k)
        (fun k u₁ u₂ => indBasisAct_add_u hr' b₁ c₁ k u₁ u₂)]
      exact Finsupp.sum_congr fun k _ =>
        indBasisAct_mul hr' b₁ b₂ _ _ k _
    have hrhs : (s₁ * s₂).val.sum (fun b c => a.val.sum fun k u => indBasisAct.{u} hr' b c k u) =
        s₁.val.sum fun b₁ c₁ => s₂.val.sum fun b₂ c₂ => a.val.sum fun k u =>
          indBasisAct.{u} hr' (tupleMulBasis.{u} hr' b₁ b₂)
            (c₁ * c₂ * tupleMulCoeff.{u} hr' b₁ b₂) k u := by
      dsimp only [HMul.hMul, Mul.mul, AlgR.mul]
      rw [Finsupp.sum_sum_index
        (fun _ => Finset.sum_eq_zero fun _ _ => indBasisAct_zero_c hr' _ _ _)
        (fun b d₁ d₂ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr fun k _ => indBasisAct_add_c hr' b d₁ d₂ k (a.val k))]
      refine Finsupp.sum_congr fun b₁ c₁ => ?_
      rw [Finsupp.sum_sum_index
        (fun _ => Finset.sum_eq_zero fun _ _ => indBasisAct_zero_c hr' _ _ _)
        (fun b d₁ d₂ => by
          rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr fun k _ => indBasisAct_add_c hr' b d₁ d₂ k (a.val k))]
      refine Finsupp.sum_congr fun b₂ c₂ => ?_
      exact Finsupp.sum_single_index (Finset.sum_eq_zero fun _ _ => indBasisAct_zero_c hr' _ _ _)
    rw [hrhs]
    exact Finsupp.sum_congr fun b₁ _ => hinner b₁ (s₁.val b₁)

/-- Functoriality of `IndMod` on `AlgR r d`-linear maps. -/
noncomputable def indMap {U₁ U₂ : Type u}
    [AddCommGroup U₁] [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U₁]
    [AddCommGroup U₂] [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U₂]
    (f : U₁ →ₗ[AlgR.{u} r d (Nat.le_of_succ_le hr')] U₂) :
    IndMod.{u} r d hr' U₁ →ₗ[AlgR.{u} (r + 1) d hr'] IndMod.{u} r d hr' U₂ where
  toFun a := ⟨Finsupp.mapRange.linearMap f a.val⟩
  map_add' a b := congr_arg IndMod.mk (map_add (Finsupp.mapRange.linearMap f) a.val b.val)
  map_smul' s a := congr_arg IndMod.mk <| by
    let F : (ℕ →₀ U₁) →ₗ[AlgR.{u} r d (Nat.le_of_succ_le hr')] (ℕ →₀ U₂) :=
      Finsupp.mapRange.linearMap f
    change F (s.val.sum fun b c => a.val.sum fun k u => indBasisAct hr' b c k u) =
      s.val.sum fun b c => (F a.val).sum fun k u₂ => indBasisAct hr' b c k u₂
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun b c => ?_
    change F (a.val.sum _) = (a.val.mapRange f (map_zero f)).sum _
    rw [map_finsuppSum, Finsupp.sum_mapRange_index (fun k => indBasisAct_zero_u hr' b (s.val b) k)]
    refine Finsupp.sum_congr fun k _ => ?_
    dsimp only [indBasisAct, F]
    rcases b (Fin.last r) with _ | ⟨_, _⟩ <;> simp [map_smul]

/-- Matrix unit `1 ⊗ (v_k ⊗ v_m*)` in the last tensor factor of `AlgR (r + 1) d`. -/
noncomputable def ekm (k m : ℕ) : AlgR.{u} (r + 1) d hr' :=
  AlgR.single (snocTuple (tupleOne r) (some (k, Sum.inl m))) 1

lemma ekm_mul_ekm (k₁ m₁ k₂ m₂ : ℕ) :
    ekm.{u} hr' k₁ m₁ * ekm.{u} hr' k₂ m₂ =
      if m₁ = k₂ then ekm.{u} hr' k₁ m₂ else 0 := by
  dsimp only [ekm]
  rw [AlgR.single_mul_single', snocTuple_mul_basis, snocTuple_mul_coeff,
    (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (tupleOne r)).1,
    (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (tupleOne r)).2]
  simp only [factorMul, evalFunc, one_mul]
  split_ifs
  · rfl
  · exact AlgR.single_zero _

lemma ekm_comm_incl (k m : ℕ) (x : AlgR.{u} r d (Nat.le_of_succ_le hr')) :
    ekm.{u} hr' k m * inclAlg.{u} hr' x = inclAlg.{u} hr' x * ekm.{u} hr' k m := by
  refine AlgR.induction_on (motive := fun z =>
    ekm.{u} hr' k m * inclAlg.{u} hr' z = inclAlg.{u} hr' z * ekm.{u} hr' k m) x
    (by rw [map_zero, mul_zero, zero_mul])
    fun b₀ c y _ _ ih => ?_
  rw [map_add, mul_add, add_mul, ih]
  congr 1
  have hs := inclAlg_single.{u} hr' b₀ c
  rw [hs]
  dsimp only [ekm]
  rw [AlgR.single_mul_single', AlgR.single_mul_single',
    snocTuple_mul_basis, snocTuple_mul_basis, snocTuple_mul_coeff, snocTuple_mul_coeff,
    (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') b₀).1,
    (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') b₀).2,
    (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') b₀).1,
    (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') b₀).2]
  simp [factorMul, mul_comm]

lemma projective_indMod_self :
    Module.Projective (AlgR.{u} (r + 1) d hr')
      (IndMod.{u} r d hr' (AlgR.{u} r d (Nat.le_of_succ_le hr'))) := by
  let R := AlgR.{u} r d (Nat.le_of_succ_le hr')
  let S := AlgR.{u} (r + 1) d hr'
  let e0 := ekm.{u} hr' 0 0
  have he0 : e0 * e0 = e0 := by simp [e0, ekm_mul_ekm]
  classical
  have _ : Module.Projective S (leftIdealOf S e0) := projective_leftIdealOf_idempotent e0 he0
  let toL : IndMod.{u} r d hr' R →ₗ[S] leftIdealOf S e0 :=
    { toFun := fun a => ⟨a.val.sum fun k x => inclAlg hr' x * ekm hr' k 0, by
        rw [mem_leftIdealOf_iff_mul_eq he0, Finsupp.sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ekm_mul_ekm, if_pos rfl]⟩
      map_add' := fun a b => Subtype.ext <| by
        change (a.val + b.val).sum (fun k x => inclAlg hr' x * ekm hr' k 0) = _
        exact Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_mul])
          (fun _ _ _ => by rw [map_add, add_mul])
      map_smul' := fun s a => Subtype.ext <| by
        have hact : ∀ (b : TupleBasis.{u} (r + 1)) (c : BaseField.{u} d) (k : ℕ) (x : R),
            (indBasisAct.{u} hr' b c k x).sum (fun k' x' => inclAlg hr' x' * ekm hr' k' 0) =
            AlgR.single b c * (inclAlg hr' x * ekm hr' k 0) := by
          intro b c k x
          have hsingle_inc := inclAlg_single.{u} hr'
          have hbc : AlgR.single (hr := hr') b c =
              AlgR.single (snocTuple (initTuple b) (b (Fin.last r))) c := by
            rw [snocTuple_init_last]
          dsimp only [indBasisAct]
          cases hbl : b (Fin.last r) with
          | none =>
            rw [Finsupp.sum_single_index (by simp), smul_eq_mul, map_mul, hsingle_inc,
              mul_assoc, hbc, hbl]
          | some p =>
            rcases p with ⟨k', w⟩
            rw [Finsupp.sum_single_index (by simp), smul_eq_mul, map_mul, hsingle_inc,
              mul_assoc, ← ekm_comm_incl hr' k' 0 x, ← mul_assoc, hbc, hbl]
            conv_rhs => rw [← mul_assoc, mul_assoc (AlgR.single _ c),
              ← ekm_comm_incl hr' k 0 x, ← mul_assoc]
            congr 1
            dsimp only [ekm]
            rw [AlgR.single_mul_single', AlgR.single_mul_single',
              snocTuple_mul_basis, snocTuple_mul_basis, snocTuple_mul_coeff, snocTuple_mul_coeff,
              (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') (initTuple b)).1,
              (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') (initTuple b)).2]
            simp [factorMul, mul_comm]
        dsimp only [HSMul.hSMul, SMul.smul]
        rw [Finsupp.sum_sum_index (fun _ => by rw [map_zero, zero_mul])
          (fun _ _ _ => by rw [map_add, add_mul])]
        have hs_eq : s = s.val.sum fun b c => AlgR.single (hr := hr') b c := by
          apply AlgR.ext
          conv_lhs => rw [← Finsupp.sum_single s.val]
          rw [Finsupp.sum, Finsupp.sum]
          classical
          refine Finset.induction_on s.val.support rfl fun b t hbt ih => by
            rw [Finset.sum_insert hbt, Finset.sum_insert hbt, AlgR.add_val, ← ih]; rfl
        have hsr : s * (a.val.sum fun k x => inclAlg hr' x * ekm hr' k 0) =
            ∑ b ∈ s.val.support, AlgR.single b (s.val b) *
              (a.val.sum fun k x => inclAlg hr' x * ekm hr' k 0) := by
          conv_lhs => rw [hs_eq]
          rw [Finsupp.sum, Finset.sum_mul]
        rw [Finsupp.sum]
        refine (Finset.sum_congr rfl fun b _ => ?_).trans hsr.symm
        rw [Finsupp.sum_sum_index (fun _ => by rw [map_zero, zero_mul])
          (fun _ _ _ => by rw [map_add, add_mul]), Finsupp.sum]
        refine (Finset.sum_congr rfl fun k _ => hact b (s.val b) k (a.val k)).trans ?_
        rw [← Finset.mul_sum]; rfl }
  have hsingle_prod : ∀ b₀ c k,
      inclAlg.{u} hr' (AlgR.single b₀ c) * ekm.{u} hr' k 0 =
        AlgR.single (snocTuple b₀ (some (k, Sum.inl 0))) c := by
    intro b₀ c k
    have hs := inclAlg_single.{u} hr' b₀ c
    rw [hs]; dsimp only [ekm]
    rw [AlgR.single_mul_single', snocTuple_mul_basis, snocTuple_mul_coeff,
      (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') b₀).1,
      (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') b₀).2]
    simp [factorMul]
  have hval_toL : ∀ (a : IndMod.{u} r d hr' R) (b₀ : TupleBasis.{u} r) (k : ℕ),
      (toL a).1.val (snocTuple b₀ (some (k, Sum.inl 0))) = (a.val k).val b₀ := by
    intro a b₀ k
    have hkx : ∀ k' (x : R),
        (inclAlg.{u} hr' x * ekm.{u} hr' k' 0).val (snocTuple b₀ (some (k, Sum.inl 0))) =
        if k' = k then x.val b₀ else 0 := by
      intro k' x
      refine AlgR.induction_on (motive := fun z : R =>
        (inclAlg.{u} hr' z * ekm.{u} hr' k' 0).val (snocTuple b₀ (some (k, Sum.inl 0))) =
          if k' = k then z.val b₀ else 0) x
        (by rw [map_zero, zero_mul]; simp [AlgR.zero_val])
        fun b' c y _ _ ih => ?_
      rw [map_add, add_mul, AlgR.add_val, Finsupp.add_apply, ih, hsingle_prod]
      change Finsupp.single (snocTuple b' (some (k', Sum.inl 0))) c
          (snocTuple b₀ (some (k, Sum.inl 0))) + _ =
        if k' = k then Finsupp.single b' c b₀ + y.val b₀ else 0
      by_cases hk : k' = k
      · subst hk; rw [if_pos rfl, if_pos rfl]
        congr 1
        by_cases hb : b' = b₀
        · subst hb; simp
        · rw [Finsupp.single_eq_of_ne (fun he => hb (by
            have := congr_arg initTuple he; simpa [initTuple_snoc] using this.symm)),
            Finsupp.single_eq_of_ne (Ne.symm hb)]
      · rw [if_neg hk, if_neg hk, add_zero]
        exact Finsupp.single_eq_of_ne fun he => hk (by
          have := congr_fun he (Fin.last r); simp [last_snoc] at this; exact this.symm)
    change (a.val.sum fun k' x => inclAlg hr' x * ekm hr' k' 0).val _ = _
    rw [Finsupp.sum]
    have hvs : ∀ s : Finset ℕ,
        (∑ k' ∈ s, inclAlg hr' (a.val k') * ekm hr' k' 0).val
          (snocTuple b₀ (some (k, Sum.inl 0))) =
        ∑ k' ∈ s, if k' = k then (a.val k').val b₀ else 0 :=
      fun s_ind => Finset.induction_on s_ind rfl fun k' t hkt ih => by
        rw [Finset.sum_insert hkt, AlgR.add_val, Finsupp.add_apply, hkx, ih,
          Finset.sum_insert hkt]
    rw [hvs a.val.support]
    by_cases hk : k ∈ a.val.support
    · rw [Finset.sum_eq_single k]
      · exact if_pos rfl
      · intro k' _ hne; exact if_neg hne
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero (fun k' hk' => if_neg (fun he : k' = k => hk (he ▸ hk'))),
        Finsupp.notMem_support_iff.mp hk]; rfl
  have htoL_inj : Function.Injective toL := by
    intro a₁ a₂ hab
    cases a₁; cases a₂; apply congr_arg IndMod.mk
    ext k; apply AlgR.ext; ext b₀
    rw [← hval_toL ⟨_⟩ b₀ k, ← hval_toL ⟨_⟩ b₀ k, hab]
  have htoL_surj : Function.Surjective toL := by
    intro y
    have hy : y.1 * e0 = y.1 := (mem_leftIdealOf_iff_mul_eq he0).mp y.2
    have hform : ∀ b ∈ y.1.val.support, ∃ k : ℕ, b (Fin.last r) = some (k, Sum.inl 0) := by
      intro b hb
      rw [← hy] at hb
      obtain ⟨b₁, _, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
      obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2),
        Finset.mem_singleton.mp (Finsupp.support_single_subset hb₂)]
      dsimp only [tupleMulBasis]; rw [last_snoc]
      cases b₁ (Fin.last r) with
      | none => exact ⟨0, rfl⟩
      | some p => exact ⟨p.1, rfl⟩
    obtain ⟨yv, hym⟩ := y
    refine AlgR.induction_on (motive := fun yv : S =>
      yv * e0 = yv → ∀ (hym : yv ∈ leftIdealOf S e0),
        (∀ b ∈ yv.val.support, ∃ k : ℕ, b (Fin.last r) = some (k, Sum.inl 0)) →
        (⟨yv, hym⟩ : leftIdealOf S e0) ∈ LinearMap.range toL)
      yv (fun _ _ _ => ⟨0, map_zero toL⟩)
      (fun b c z hb hc ih hy hym hform => ?_) hy hym hform
    have hsupp : b ∈ (AlgR.single (hr := hr') b c + z).val.support :=
      Finsupp.mem_support_iff.mpr (by
        change Finsupp.single b c b + z.val b ≠ 0
        rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb, add_zero]; exact hc)
    obtain ⟨k, hk⟩ := hform b hsupp
    have hbeq : b = snocTuple (initTuple b) (some (k, Sum.inl 0)) := by
      rw [← hk, snocTuple_init_last]
    have hzform : ∀ b' ∈ z.val.support, ∃ k', b' (Fin.last r) = some (k', Sum.inl 0) :=
      fun b' hb' => hform b' (Finsupp.mem_support_iff.mpr (by
        change Finsupp.single b c b' + z.val b' ≠ 0
        rw [Finsupp.single_apply, if_neg (fun he : b = b' => hb (he.symm ▸ hb')), zero_add]
        exact Finsupp.mem_support_iff.mp hb'))
    have hbe0 : AlgR.single (hr := hr') b c * e0 = AlgR.single b c := by
      rw [hbeq, ← hsingle_prod, mul_assoc, ekm_mul_ekm, if_pos rfl]
    have hze0 : z * e0 = z := by
      rw [add_mul, hbe0] at hy; exact add_left_cancel hy
    obtain ⟨az, haz⟩ := ih hze0 ⟨z, hze0⟩ hzform
    let ab : IndMod.{u} r d hr' R := ⟨Finsupp.single k (AlgR.single (initTuple b) c)⟩
    have hab : (toL ab).1 = AlgR.single b c := by
      refine (@Finsupp.sum_single_index _ _ _ _ _ k
        (AlgR.single (hr := Nat.le_of_succ_le hr') (initTuple b) c)
        (fun k' x => inclAlg.{u} hr' x * ekm.{u} hr' k' 0)
        (by rw [map_zero, zero_mul])).trans ?_
      rw [hsingle_prod, ← hbeq]
    exact ⟨ab + az, Subtype.ext (by
      rw [map_add]; exact congr_arg₂ (· + ·) hab
        (congr_arg Subtype.val haz))⟩
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective toL ⟨htoL_inj, htoL_surj⟩).symm

lemma projective_indMod {U : Type u} [AddCommGroup U]
   
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U]
    [hU : Module.Projective (AlgR.{u} r d (Nat.le_of_succ_le hr')) U] :
    Module.Projective (AlgR.{u} (r + 1) d hr') (IndMod.{u} r d hr' U) := by
  classical
  let R := AlgR.{u} r d (Nat.le_of_succ_le hr')
  let S := AlgR.{u} (r + 1) d hr'
  have _ : Module.Projective S (IndMod.{u} r d hr' R) := projective_indMod_self hr'
  let toDF : IndMod.{u} r d hr' (U →₀ R) →ₗ[S] (Π₀ _ : U, IndMod.{u} r d hr' R) :=
    { toFun := fun a => a.val.sum fun k f =>
        f.sum fun u x => DFinsupp.single u ⟨Finsupp.single k x⟩
      map_add' := fun a b =>
        Finsupp.sum_add_index' (fun _ => Finsupp.sum_zero_index) (fun k f₁ f₂ =>
          Finsupp.sum_add_index' (fun u => by
            ext u'; by_cases h : u = u'
            · subst h; simp; rfl
            · rw [DFinsupp.single_eq_of_ne (Ne.symm h)]; rfl)
            (fun u x₁ x₂ => by
              have hs : (⟨Finsupp.single k (x₁ + x₂)⟩ : IndMod.{u} r d hr' R) =
                  ⟨Finsupp.single k x₁⟩ + ⟨Finsupp.single k x₂⟩ :=
                congr_arg IndMod.mk (Finsupp.single_add k x₁ x₂)
              rw [hs, DFinsupp.single_add]))
      map_smul' := fun s a => by
        have hact : ∀ b c k (f : U →₀ R),
            (indBasisAct.{u} hr' b c k f).sum (fun k' f' =>
              f'.sum fun u x => DFinsupp.single u (⟨Finsupp.single k' x⟩ : IndMod.{u} r d hr' R)) =
            f.sum fun u x => AlgR.single (hr := hr') b c •
              DFinsupp.single u (⟨Finsupp.single k x⟩ : IndMod.{u} r d hr' R) := by
          intro b c k f
          have hone : ∀ u (r₀ : R) (k' : ℕ) (x : R),
              (r₀ • Finsupp.single u x : U →₀ R) = Finsupp.single u (r₀ * x) := by
            intro u r₀ k' x; rw [Finsupp.smul_single']
          dsimp only [indBasisAct]
          cases hbl : b (Fin.last r) with
          | none =>
            rw [Finsupp.sum_single_index (by simp)]
            have hsm : AlgR.single (hr := Nat.le_of_succ_le hr') (initTuple b) c • f =
                f.mapRange (fun x => AlgR.single (initTuple b) c * x) (mul_zero _) := by
              ext u; rfl
            rw [hsm, Finsupp.sum_mapRange_index (fun u => by
              have hz : (⟨(0 : ℕ →₀ R)⟩ : IndMod.{u} r d hr' R) = 0 := rfl
              simp [hz])]
            refine Finsupp.sum_congr fun u _ => ?_
            refine DFinsupp.ext fun u' => ?_
            by_cases hu : u = u'
            · subst hu; simp only [DFinsupp.smul_apply, DFinsupp.single_eq_same]
              refine congr_arg IndMod.mk ?_
              symm
              refine (@Finsupp.sum_single_index _ _ _ _ _ b c
                (fun b' c' => (Finsupp.single k (f u)).sum
                  fun k₀ u₀ => indBasisAct hr' b' c' k₀ u₀)
                (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ =>
                  indBasisAct_zero_c hr' _ _ _)).trans ?_
              rw [Finsupp.sum_single_index (indBasisAct_zero_u hr' b c k)]
              dsimp only [indBasisAct]; rw [hbl]; rfl
            · simp [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne (Ne.symm hu)]
          | some p =>
            rcases p with ⟨k', w⟩
            rw [Finsupp.sum_single_index (by simp)]
            have hsm : AlgR.single (hr := Nat.le_of_succ_le hr') (initTuple b)
                (c * evalFunc.{u} (Nat.le_of_lt_succ hr') w k) • f =
                f.mapRange (fun x => AlgR.single (initTuple b)
                  (c * evalFunc.{u} (Nat.le_of_lt_succ hr') w k) * x) (mul_zero _) := by ext u; rfl
            rw [hsm, Finsupp.sum_mapRange_index (fun u => by
              have hz : (⟨(0 : ℕ →₀ R)⟩ : IndMod.{u} r d hr' R) = 0 := rfl
              simp [hz])]
            refine Finsupp.sum_congr fun u _ => ?_
            refine DFinsupp.ext fun u' => ?_
            by_cases hu : u = u'
            · subst hu; simp only [DFinsupp.smul_apply, DFinsupp.single_eq_same]
              refine congr_arg IndMod.mk ?_
              symm
              refine (@Finsupp.sum_single_index _ _ _ _ _ b c
                (fun b' c' => (Finsupp.single k (f u)).sum
                  fun k₀ u₀ => indBasisAct hr' b' c' k₀ u₀)
                (by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ =>
                  indBasisAct_zero_c hr' _ _ _)).trans ?_
              rw [Finsupp.sum_single_index (indBasisAct_zero_u hr' b c k)]
              dsimp only [indBasisAct]; rw [hbl]; rfl
            · simp [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne (Ne.symm hu)]
        have hz0 : ∀ u : U,
            @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u ⟨(0 : ℕ →₀ R)⟩ = 0 :=
          fun u => @DFinsupp.single_zero U (fun _ => IndMod.{u} r d hr' R) _ _ u
        have hadd0 : ∀ (k : ℕ) (u : U) (x₁ x₂ : R),
            @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u
              ⟨Finsupp.single k (x₁ + x₂)⟩ =
            @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u ⟨Finsupp.single k x₁⟩ +
            @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u ⟨Finsupp.single k x₂⟩ :=
          fun k u x₁ x₂ => by
            rw [← DFinsupp.single_add]; congr 1
            exact congr_arg IndMod.mk (Finsupp.single_add k x₁ x₂)
        let td : ℕ → (U →₀ R) → (Π₀ _ : U, IndMod.{u} r d hr' R) :=
          fun k f => f.sum fun u x =>
            @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u ⟨Finsupp.single k x⟩
        have htdz : ∀ k, td k 0 = 0 := fun _ => Finsupp.sum_zero_index
        have htda : ∀ k f₁ f₂, td k (f₁ + f₂) = td k f₁ + td k f₂ := fun k _ _ =>
          Finsupp.sum_add_index' (fun u => by rw [Finsupp.single_zero]; exact hz0 u) (hadd0 k)
        change (s.val.sum fun b c => a.val.sum fun k f => indBasisAct hr' b c k f).sum td = _
        rw [Finsupp.sum_sum_index htdz htda]
        have hs_eq : s = s.val.sum fun b c => AlgR.single (hr := hr') b c := by
          apply AlgR.ext
          conv_lhs => rw [← Finsupp.sum_single s.val]
          rw [Finsupp.sum, Finsupp.sum]
          classical
          refine Finset.induction_on s.val.support rfl fun b t hbt ih => by
            rw [Finset.sum_insert hbt, Finset.sum_insert hbt, AlgR.add_val, ← ih]; rfl
        have hr_eq : s • a.val.sum td =
            ∑ b ∈ s.val.support, AlgR.single (hr := hr') b (s.val b) • a.val.sum td := by
          conv_lhs => rw [hs_eq]
          rw [Finsupp.sum, Finset.sum_smul]
        rw [Finsupp.sum]
        refine (Finset.sum_congr rfl fun b _ => ?_).trans hr_eq.symm
        rw [Finsupp.sum_sum_index htdz htda, Finsupp.sum]
        refine (Finset.sum_congr rfl fun k _ => ?_).trans Finset.smul_sum.symm
        rw [hact, Finsupp.sum]
        exact Finset.smul_sum.symm }
  let invDF : (Π₀ _ : U, IndMod.{u} r d hr' R) → IndMod.{u} r d hr' (U →₀ R) := fun g =>
    ⟨g.sum fun u b => b.val.sum fun k x => Finsupp.single k (Finsupp.single u x)⟩
  have hleft : Function.LeftInverse invDF toDF := by
    intro a
    cases a with | mk av =>
    apply congr_arg IndMod.mk
    let gfn : U → IndMod.{u} r d hr' R → (ℕ →₀ (U →₀ R)) :=
      fun u b => b.val.sum fun k x => Finsupp.single k (Finsupp.single u x)
    have hz : ∀ u : U, gfn u 0 = 0 := fun _ => Finsupp.sum_zero_index
    have hadd : ∀ u (b₁ b₂ : IndMod.{u} r d hr' R),
        gfn u (b₁ + b₂) = gfn u b₁ + gfn u b₂ := fun u b₁ b₂ =>
      Finsupp.sum_add_index'
        (fun k => by rw [Finsupp.single_zero, Finsupp.single_zero])
        (fun k x₁ x₂ => by rw [Finsupp.single_add, Finsupp.single_add])
    change (av.sum fun k f => f.sum fun u x =>
        @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u
          ⟨Finsupp.single k x⟩).sum gfn = av
    have hdf_add : ∀ (d₁ d₂ : Π₀ _ : U, IndMod.{u} r d hr' R),
        (d₁ + d₂).sum gfn = d₁.sum gfn + d₂.sum gfn :=
      fun d₁ d₂ => DFinsupp.sum_add_index hz hadd
    have hdf_zero : (0 : Π₀ _ : U, IndMod.{u} r d hr' R).sum gfn = 0 :=
      DFinsupp.sum_zero_index
    have hmap_sum : ∀ {α : Type _} (s : Finset α) (h : α → Π₀ _ : U, IndMod.{u} r d hr' R),
        (∑ x ∈ s, h x).sum gfn = ∑ x ∈ s, (h x).sum gfn := by
      classical
      intro α s_ind h
      refine Finset.induction_on s_ind hdf_zero fun x t hxt ih => by
        rw [Finset.sum_insert hxt, hdf_add, ih, Finset.sum_insert hxt]
    rw [Finsupp.sum, hmap_sum]
    change (av.sum fun k f => (f.sum fun u x =>
      @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u
        ⟨Finsupp.single k x⟩).sum gfn) = av
    conv_rhs => rw [← Finsupp.sum_single av]
    refine Finsupp.sum_congr fun k _ => ?_
    let f : U →₀ R := av k
    rw [Finsupp.sum]
    have hfs : ∀ s : Finset U,
        (∑ u ∈ s, @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u
          ⟨Finsupp.single k (f u)⟩).sum gfn =
        ∑ u ∈ s, (@DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u
          ⟨Finsupp.single k (f u)⟩).sum gfn := by
      classical
      intro s_ind
      refine Finset.induction_on s_ind hdf_zero fun u t hut ih => by
        rw [Finset.sum_insert hut, hdf_add, ih, Finset.sum_insert hut]
    rw [hfs]
    have hrhs_f : Finsupp.single k f =
        ∑ u ∈ f.support, Finsupp.single k (Finsupp.single u (f u)) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum, Finsupp.single_finsetSum]
    rw [hrhs_f]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [DFinsupp.sum_single_index (hz u)]
    exact Finsupp.sum_single_index (by rw [Finsupp.single_zero, Finsupp.single_zero])
  have hright : Function.RightInverse invDF toDF := by
    intro g
    have hadd_toDF : ∀ p q : ℕ →₀ U →₀ R, toDF ⟨p + q⟩ = toDF ⟨p⟩ + toDF ⟨q⟩ :=
      fun p q => toDF.map_add ⟨p⟩ ⟨q⟩
    have hinv_eq : invDF g =
        ⟨∑ u ∈ g.support, (g u).val.sum fun k x => Finsupp.single k (Finsupp.single u x)⟩ :=
      congr_arg IndMod.mk rfl
    rw [hinv_eq]
    have hsum : ∀ s : Finset U,
        toDF ⟨∑ u ∈ s, (g u).val.sum fun k x => Finsupp.single k (Finsupp.single u x)⟩ =
        ∑ u ∈ s, DFinsupp.single u (g u) :=
      fun s_ind => Finset.induction_on s_ind (map_zero toDF) fun u t hut ih => by
        rw [Finset.sum_insert hut, hadd_toDF, ih, Finset.sum_insert hut]
        congr 1
        let td : ℕ → (U →₀ R) → (Π₀ _ : U, IndMod.{u} r d hr' R) :=
          fun k f => f.sum fun u' x =>
            @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u' ⟨Finsupp.single k x⟩
        have htdz : ∀ k, td k 0 = 0 := fun _ => Finsupp.sum_zero_index
        have htda : ∀ k f₁ f₂, td k (f₁ + f₂) = td k f₁ + td k f₂ := fun k _ _ =>
          Finsupp.sum_add_index'
            (fun u' => by rw [Finsupp.single_zero]; exact
              @DFinsupp.single_zero U (fun _ => IndMod.{u} r d hr' R) _ _ u')
            (fun u' x₁ x₂ => by
              rw [← DFinsupp.single_add]; congr 1
              exact congr_arg IndMod.mk (Finsupp.single_add k x₁ x₂))
        change ((g u).val.sum fun k x => Finsupp.single k (Finsupp.single u x)).sum td = _
        rw [Finsupp.sum_sum_index htdz htda]
        have hgu : g u = ⟨(g u).val.sum fun k x => Finsupp.single k x⟩ :=
          congr_arg IndMod.mk (Finsupp.sum_single (g u).val).symm
        conv_rhs => rw [hgu]
        rw [Finsupp.sum]
        have hks : ∀ sk : Finset ℕ,
            ∑ k ∈ sk, (Finsupp.single k (Finsupp.single u ((g u).val k))).sum
              (fun k' f => f.sum fun u' x =>
                DFinsupp.single u' (⟨Finsupp.single k' x⟩ : IndMod.{u} r d hr' R)) =
            DFinsupp.single u ⟨∑ k ∈ sk, Finsupp.single k ((g u).val k)⟩ :=
          fun s_ind => Finset.induction_on s_ind
            (by have hz : (⟨(0 : ℕ →₀ R)⟩ : IndMod.{u} r d hr' R) = 0 := rfl; simp [hz])
            fun k sk hksk ihk => by
              rw [Finset.sum_insert hksk, ihk, Finset.sum_insert hksk]
              have h1 : td k (Finsupp.single u ((g u).val k)) =
                  @DFinsupp.single U (fun _ => IndMod.{u} r d hr' R) _ _ u
                    ⟨Finsupp.single k ((g u).val k)⟩ :=
                Finsupp.sum_single_index (by
                  rw [Finsupp.single_zero]
                  exact @DFinsupp.single_zero U (fun _ => IndMod.{u} r d hr' R) _ _ u)
              have h0 : (Finsupp.single k (Finsupp.single u ((g u).val k))).sum td =
                  td k (Finsupp.single u ((g u).val k)) :=
                Finsupp.sum_single_index (htdz k)
              change (Finsupp.single k (Finsupp.single u ((g u).val k))).sum td + _ = _
              rw [h0, h1, ← DFinsupp.single_add]; rfl
        exact hks (g u).val.support
    rw [hsum g.support]
    exact DFinsupp.sum_single (f := g)
  have _ : Module.Projective S (IndMod.{u} r d hr' (U →₀ R)) :=
    Module.Projective.of_equiv' (LinearEquiv.ofBijective toDF
      ⟨hleft.injective, hright.surjective⟩).symm
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hU
  exact Module.Projective.of_split (indMap hr' s)
    (indMap hr' (Finsupp.linearCombination R id))
    (by
      ext a : 1
      apply congr_arg IndMod.mk
      change Finsupp.mapRange.linearMap (Finsupp.linearCombination R id)
        (Finsupp.mapRange.linearMap s a.val) = a.val
      rw [← LinearMap.comp_apply, ← Finsupp.mapRange.linearMap_comp, hs,
        Finsupp.mapRange.linearMap_id, LinearMap.id_apply])

lemma hasPDLE_indMod :
    ∀ (m : ℕ) (U : Type u) [AddCommGroup U]
    [Module (AlgR.{u} r d (Nat.le_of_succ_le hr')) U],
      HasPDLE (ModuleCat.of (AlgR.{u} r d (Nat.le_of_succ_le hr')) U) m →
      HasPDLE (ModuleCat.of (AlgR.{u} (r + 1) d hr') (IndMod.{u} r d hr' U)) m := by
  let R := AlgR.{u} r d (Nat.le_of_succ_le hr')
  let S := AlgR.{u} (r + 1) d hr'
  intro m
  induction m with
  | zero =>
    intro U _ _ hU
    have _ : Module.Projective R U := projective_of_hasPDLE_zero U hU
    have _ : Module.Projective S (IndMod.{u} r d hr' U) := projective_indMod hr'
    exact hasPDLE_zero_of_projective (IndMod.{u} r d hr' U)
  | succ m ih =>
    intro U _ _ hU
    let p : (U →₀ R) →ₗ[R] U := Finsupp.linearCombination R id
    have hp : Function.Surjective p :=
      Finsupp.linearCombination_surjective R Function.surjective_id
    let K := LinearMap.ker p
    have hK : HasPDLE (ModuleCat.of R K) m :=
      hasPDLE_ext_left K.subtype p Subtype.val_injective hp (Submodule.range_subtype K)
        (hasPDLE_mono (hasPDLE_zero_of_projective (U →₀ R)) (Nat.zero_le m)) hU
    have hKS : HasPDLE (ModuleCat.of S (IndMod.{u} r d hr' K)) m := ih K hK
    have _ : Module.Projective S (IndMod.{u} r d hr' (U →₀ R)) := projective_indMod hr'
    exact hasPDLE_ext_right (indMap hr' K.subtype) (indMap hr' p)
      (fun a b hab => by
        cases a; cases b; apply congr_arg IndMod.mk
        refine Finsupp.ext fun k => Subtype.ext ?_
        exact DFunLike.congr_fun (congr_arg IndMod.val hab) k)
      (fun b => by
        classical
        refine ⟨⟨b.val.mapRange (fun u => if u = 0 then 0 else Function.surjInv hp u)
          (if_pos rfl)⟩, congr_arg IndMod.mk ?_⟩
        ext k
        change p (if b.val k = 0 then 0 else Function.surjInv hp (b.val k)) = b.val k
        split_ifs with h0
        · rw [h0, map_zero]
        · exact Function.surjInv_eq hp (b.val k))
      (by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨a, rfl⟩
          apply congr_arg IndMod.mk; ext k
          exact (a.val k).2
        · intro hx
          have hxk : ∀ k, p (x.val k) = 0 := fun k =>
            DFunLike.congr_fun (congr_arg IndMod.val hx) k
          refine ⟨⟨{ support := x.val.support
                     toFun := fun k => ⟨x.val k, hxk k⟩
                     mem_support_toFun := fun k => by
                       simp [Subtype.ext_iff] }⟩, ?_⟩
          apply congr_arg IndMod.mk; ext k; rfl)
      hKS (hasPDLE_mono (hasPDLE_zero_of_projective _) (Nat.zero_le (m + 1)))

/-- Morita equivalence `IndMod (e_0 M) ≃ₗ[S] (augIdeal • ⊤)` for every left `S`-module `M`. -/
lemma hasPDLE_augSubmod {M : Type u} [AddCommGroup M] [Module (AlgR.{u} (r + 1) d hr') M]
    {m : ℕ}
    (hallR : ∀ N : ModuleCat.{u} (AlgR.{u} r d (Nat.le_of_succ_le hr')), HasPDLE N m) :
    HasPDLE (ModuleCat.of (AlgR.{u} (r + 1) d hr')
      (Submodule.span (AlgR.{u} (r + 1) d hr')
        { x : M | ∃ s ∈ augIdeal.{u} hr', ∃ y : M, s • y = x })) m := by
  let R := AlgR.{u} r d (Nat.le_of_succ_le hr')
  let S := AlgR.{u} (r + 1) d hr'
  let IM : Submodule S M :=
    Submodule.span S { x : M | ∃ s ∈ augIdeal.{u} hr', ∃ y : M, s • y = x }
  let e0 : S := ekm.{u} hr' 0 0
  have he0 : e0 * e0 = e0 := by rw [ekm_mul_ekm, if_pos rfl]
  have hekm_mem : ∀ k m', ekm.{u} hr' k m' ∈ augIdeal.{u} hr' := fun k m' => by
    classical
    refine (mem_ker_projAlg_iff hr' _).mpr fun b hb => ?_
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), last_snoc]; simp
  let E0 : AddSubgroup M :=
    { carrier := { y : M | e0 • y = y }
      zero_mem' := smul_zero e0
      add_mem' := fun {a b} ha hb => by change e0 • (a + b) = a + b; rw [smul_add, ha, hb]
      neg_mem' := fun {a} ha => by change e0 • (-a) = -a; rw [smul_neg, ha] }
  let instModR : Module R E0 :=
    { smul := fun x y => ⟨inclAlg hr' x • y.1, by
        change e0 • (inclAlg hr' x • y.1) = inclAlg hr' x • y.1
        rw [← mul_smul, ekm_comm_incl, mul_smul, y.2]⟩
      one_smul := fun y => Subtype.ext (by
        change inclAlg hr' 1 • y.1 = y.1; rw [map_one, one_smul])
      mul_smul := fun x₁ x₂ y => Subtype.ext (by
        change inclAlg hr' (x₁ * x₂) • y.1 = inclAlg hr' x₁ • (inclAlg hr' x₂ • y.1)
        rw [map_mul, mul_smul])
      smul_zero := fun x => Subtype.ext (smul_zero _)
      smul_add := fun x y₁ y₂ => Subtype.ext (smul_add _ y₁.1 y₂.1)
      add_smul := fun x₁ x₂ y => Subtype.ext (by
        change inclAlg hr' (x₁ + x₂) • y.1 = inclAlg hr' x₁ • y.1 + inclAlg hr' x₂ • y.1
        rw [map_add, add_smul])
      zero_smul := fun y => Subtype.ext (by
        change inclAlg hr' 0 • y.1 = 0; rw [map_zero, zero_smul]) }
  let _ : Module R E0 := instModR
  let Ψ : IndMod.{u} r d hr' E0 →ₗ[S] IM :=
    { toFun := fun a => ⟨a.val.sum fun k y => ekm hr' k 0 • y.1, by
        rw [Finsupp.sum]
        exact Submodule.sum_mem IM fun k _ =>
          Submodule.subset_span ⟨ekm hr' k 0, hekm_mem k 0, (a.val k).1, rfl⟩⟩
      map_add' := fun a b => Subtype.ext <| by
        change (a.val + b.val).sum (fun k y => ekm hr' k 0 • y.1) = _
        exact Finsupp.sum_add_index' (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)
      map_smul' := fun s a => Subtype.ext <| by
        have hact : ∀ b c k (y : E0),
            (indBasisAct.{u} hr' b c k y).sum (fun k' y' => ekm hr' k' 0 • y'.1) =
            AlgR.single (hr := hr') b c • (ekm hr' k 0 • y.1) := by
          intro b c k y
          have hinc : ∀ b₀ c₀,
              inclAlg.{u} hr' (AlgR.single b₀ c₀) = AlgR.single (snocTuple b₀ none) c₀ :=
            fun b₀ c₀ => inclAlg_single.{u} hr' b₀ c₀
          have hbc : AlgR.single (hr := hr') b c =
              AlgR.single (snocTuple (initTuple b) (b (Fin.last r))) c := by
            rw [snocTuple_init_last]
          dsimp only [indBasisAct]
          cases hbl : b (Fin.last r) with
          | none =>
            exact (@Finsupp.sum_single_index _ _ _ _ _ k _
              (fun k' (y' : E0) => ekm hr' k' 0 • y'.1) (smul_zero _)).trans (by
            change ekm hr' k 0 • (inclAlg hr' (AlgR.single (initTuple b) c) • y.1) = _
            rw [← mul_smul, ekm_comm_incl, hinc, hbc, hbl, mul_smul])
          | some p =>
            rcases p with ⟨k', w⟩
            exact (@Finsupp.sum_single_index _ _ _ _ _ k' _
              (fun k'' (y' : E0) => ekm hr' k'' 0 • y'.1) (smul_zero _)).trans (by
            change ekm hr' k' 0 • (inclAlg hr' (AlgR.single (initTuple b)
              (c * evalFunc.{u} (Nat.le_of_lt_succ hr') w k)) • y.1) = _
            rw [← mul_smul, ← mul_smul, hinc, hbc, hbl]
            congr 1
            dsimp only [ekm]
            rw [AlgR.single_mul_single', AlgR.single_mul_single',
              snocTuple_mul_basis, snocTuple_mul_basis, snocTuple_mul_coeff, snocTuple_mul_coeff,
              (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (initTuple b)).1,
              (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (initTuple b)).2,
              (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') (initTuple b)).1,
              (tupleMul_one_right (d := d) (Nat.le_of_succ_le hr') (initTuple b)).2]
            simp [factorMul, mul_comm])
        let ps : ℕ → E0 → M := fun k y => ekm.{u} hr' k 0 • y.1
        have hpsz : ∀ k, ps k 0 = 0 := fun k => smul_zero (ekm.{u} hr' k 0)
        have hpsa : ∀ k (y₁ y₂ : E0), ps k (y₁ + y₂) = ps k y₁ + ps k y₂ :=
          fun k y₁ y₂ => smul_add (ekm.{u} hr' k 0) y₁.1 y₂.1
        change (s.val.sum fun b c => a.val.sum fun k y => indBasisAct.{u} hr' b c k y).sum ps = _
        rw [Finsupp.sum_sum_index hpsz hpsa]
        have hs_eq : s = s.val.sum fun b c => AlgR.single (hr := hr') b c := by
          apply AlgR.ext
          conv_lhs => rw [← Finsupp.sum_single s.val]
          rw [Finsupp.sum, Finsupp.sum]
          classical
          refine Finset.induction_on s.val.support rfl fun b t hbt ih => by
            rw [Finset.sum_insert hbt, Finset.sum_insert hbt, AlgR.add_val, ← ih]; rfl
        have hr_eq : s • a.val.sum ps =
            ∑ b ∈ s.val.support, AlgR.single (hr := hr') b (s.val b) • a.val.sum ps := by
          conv_lhs => rw [hs_eq]
          rw [Finsupp.sum, Finset.sum_smul]
        rw [Finsupp.sum]
        refine (Finset.sum_congr rfl fun b _ => ?_).trans hr_eq.symm
        rw [Finsupp.sum_sum_index hpsz hpsa, Finsupp.sum]
        exact (Finset.sum_congr rfl fun k _ =>
          hact b (s.val b) k (a.val k)).trans Finset.smul_sum.symm }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    cases a with | mk av =>
    apply congr_arg IndMod.mk
    refine Finsupp.ext fun j => Subtype.ext ?_
    have h0 : ekm.{u} hr' 0 j • (Ψ ⟨av⟩).1 = 0 := by
      rw [LinearMap.mem_ker.mp ha]; exact smul_zero _
    change ekm hr' 0 j • (av.sum fun k y => ekm hr' k 0 • y.1) = 0 at h0
    rw [Finsupp.sum, Finset.smul_sum] at h0
    by_cases hj : j ∈ av.support
    · rw [Finset.sum_eq_single j] at h0
      · rw [← mul_smul, ekm_mul_ekm, if_pos rfl] at h0
        exact (av j).2.symm.trans h0
      · intro k _ hne
        rw [← mul_smul, ekm_mul_ekm, if_neg (Ne.symm hne), zero_smul]
      · intro hnot; exact (hnot hj).elim
    · rw [Finsupp.notMem_support_iff.mp hj]; rfl
  have hΨ_surj : Function.Surjective Ψ := by
    have hrange : ∀ x ∈ IM, x ∈ Submodule.map IM.subtype (LinearMap.range Ψ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, hs, y, rfl⟩
      have hs' := (mem_ker_projAlg_iff hr' s).mp hs
      have hsingle : ∀ b c, b (Fin.last r) ≠ none →
          AlgR.single (hr := hr') b c • y ∈ Submodule.map IM.subtype (LinearMap.range Ψ) := by
        intro b c hne
        cases hbl : b (Fin.last r) with
        | none => exact (hne hbl).elim
        | some p =>
          rcases p with ⟨k, w⟩
          let s0 : S := AlgR.single (snocTuple (initTuple b) (some (0, w))) c
          have hfac : AlgR.single (hr := hr') b c = ekm hr' k 0 * (e0 * s0) := by
            dsimp only [e0, ekm, s0]
            rw [AlgR.single_mul_single', AlgR.single_mul_single',
              snocTuple_mul_basis, snocTuple_mul_basis, snocTuple_mul_coeff, snocTuple_mul_coeff,
              (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (initTuple b)).1,
              (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (initTuple b)).2,
              (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (initTuple b)).1,
              (tupleMul_one_left (d := d) (Nat.le_of_succ_le hr') (initTuple b)).2]
            simp only [factorMul, evalFunc, ↓reduceIte, one_mul, mul_one]
            rw [← hbl, snocTuple_init_last]
          let y0 : E0 := ⟨(e0 * s0) • y, by
            change e0 • ((e0 * s0) • y) = _; rw [← mul_smul, ← mul_assoc, he0]⟩
          let a : IndMod.{u} r d hr' E0 := ⟨Finsupp.single k y0⟩
          refine ⟨Ψ a, ⟨a, rfl⟩, ?_⟩
          refine (@Finsupp.sum_single_index _ _ _ _ _ k y0
            (fun k' (y' : E0) => ekm hr' k' 0 • y'.1) (smul_zero _)).trans ?_
          rw [hfac, mul_smul]
      refine AlgR.induction_on (motive := fun s : S =>
        (∀ b ∈ s.val.support, b (Fin.last r) ≠ none) →
          s • y ∈ Submodule.map IM.subtype (LinearMap.range Ψ))
        s (fun _ => by rw [zero_smul]; exact Submodule.zero_mem _)
        (fun b c t hb hc ih hst => ?_) hs'
      have hsupp : b ∈ (AlgR.single (hr := hr') b c + t).val.support :=
        Finsupp.mem_support_iff.mpr (by
          change Finsupp.single b c b + t.val b ≠ 0
          rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hb, add_zero]; exact hc)
      classical
      have ht' : ∀ b' ∈ t.val.support, b' (Fin.last r) ≠ none := fun b' hb' =>
        hst b' (Finsupp.mem_support_iff.mpr (by
          change Finsupp.single b c b' + t.val b' ≠ 0
          rw [Finsupp.single_apply, if_neg (fun he : b = b' => hb (he.symm ▸ hb')), zero_add]
          exact Finsupp.mem_support_iff.mp hb'))
      rw [add_smul]
      exact Submodule.add_mem _ (hsingle b c (hst b hsupp)) (ih ht')
    intro x
    obtain ⟨_, ⟨a, rfl⟩, hax⟩ := hrange x.1 x.2
    exact ⟨a, Subtype.ext hax⟩
  have hInd := hasPDLE_indMod hr' m E0 (hallR (ModuleCat.of R E0))
  exact hasPDLE_of_linearEquiv (LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm hInd

end IndModAPI

/-- Every left module over `AlgR r d hr` has projective dimension at most `r`. -/
lemma hasPDLE_algR (d : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ d + 1) (M : ModuleCat.{u} (AlgR.{u} r d hr)), HasPDLE M r := by
  intro r
  induction r with
  | zero =>
    intro hr M
    let eqv := algRZeroEquiv.{u} d hr
    let _ : Module (BaseField.{u} d) (RestrictMod eqv.symm.toRingHom M) := inferInstance
    have _ : Module.Free (BaseField.{u} d) (RestrictMod eqv.symm.toRingHom M) :=
      Module.Free.of_divisionRing (BaseField.{u} d) _
    have hK : HasPDLE (ModuleCat.of (BaseField.{u} d) (RestrictMod eqv.symm.toRingHom M)) 0 :=
      hasPDLE_zero_of_projective _
    have hR := hasPDLE_restrict_of_central_idem eqv.toRingHom eqv.surjective
      1 (mul_one 1) (map_one _)
      (fun x hx => by rw [mul_one]; exact eqv.injective (hx.trans (map_zero _).symm))
      0 (RestrictMod eqv.symm.toRingHom M) hK
    let lin : (M : Type u) ≃ₗ[AlgR.{u} 0 d hr]
        RestrictMod eqv.toRingHom (RestrictMod eqv.symm.toRingHom M) :=
      { toFun := fun m => ⟨⟨m⟩⟩
        invFun := fun m => m.val.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun x m => congr_arg RestrictMod.mk (congr_arg RestrictMod.mk
          (by change x • m = eqv.symm (eqv x) • m; rw [eqv.symm_apply_apply])) }
    exact hasPDLE_of_linearEquiv lin hR
  | succ r ih =>
    intro hr' M
    let R := AlgR.{u} r d (Nat.le_of_succ_le hr')
    let S := AlgR.{u} (r + 1) d hr'
    let IM : Submodule S M :=
      Submodule.span S { x : M | ∃ s ∈ augIdeal.{u} hr', ∃ y : M, s • y = x }
    have hIM : HasPDLE (ModuleCat.of S IM) (r + 1) :=
      hasPDLE_mono (hasPDLE_augSubmod hr' (ih (by omega))) (Nat.le_succ r)
    let Q := M ⧸ IM
    have hann : ∀ s ∈ augIdeal.{u} hr', ∀ q : Q, s • q = 0 := by
      intro s hs q
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective IM q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨s, hs, y, rfl⟩
    let instQR : Module R Q :=
      { smul := fun x q => inclAlg hr' x • q
        one_smul := fun q => by change inclAlg hr' 1 • q = q; rw [map_one, one_smul]
        mul_smul := fun x₁ x₂ q => by
          change inclAlg hr' (x₁ * x₂) • q = inclAlg hr' x₁ • (inclAlg hr' x₂ • q)
          rw [map_mul, mul_smul]
        smul_zero := fun x => smul_zero (inclAlg hr' x)
        smul_add := fun x q₁ q₂ => smul_add (inclAlg hr' x) q₁ q₂
        add_smul := fun x₁ x₂ q => by
          change inclAlg hr' (x₁ + x₂) • q = inclAlg hr' x₁ • q + inclAlg hr' x₂ • q
          rw [map_add, add_smul]
        zero_smul := fun q => by change inclAlg hr' 0 • q = 0; rw [map_zero, zero_smul] }
    have hQS : HasPDLE (ModuleCat.of S Q) (r + 1) := by
      have h1 := @hasPDLE_restrict_projAlg.{u} r d hr' r Q _ instQR
        (ih (by omega) (@ModuleCat.of R _ Q _ instQR))
      let eqQ : Q ≃ₗ[S] @RestrictMod S R _ _ (projAlg hr') Q :=
        { toFun := fun q => ⟨q⟩
          invFun := fun q => q.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun s q => congr_arg RestrictMod.mk (by
            change s • q = inclAlg hr' (projAlg hr' s) • q
            have hmem : s - inclAlg hr' (projAlg hr' s) ∈ augIdeal.{u} hr' := by
              change projAlg hr' (s - inclAlg hr' (projAlg hr' s)) = 0
              rw [map_sub, projAlg_inclAlg, sub_self]
            have h0 := hann _ hmem q
            rw [sub_smul, sub_eq_zero] at h0
            exact h0) }
      exact @hasPDLE_of_linearEquiv S _ Q _ _ _
        (@instAddCommGroupRestrictMod S R _ _ (projAlg hr') Q _)
        (@instModuleRestrictMod S R _ _ (projAlg hr') Q _ instQR) eqQ (r + 1) h1
    exact hasPDLE_ext_mid IM.subtype IM.mkQ Subtype.val_injective (Submodule.mkQ_surjective IM)
      ((Submodule.range_subtype IM).trans (Submodule.ker_mkQ IM).symm) hIM hQS

lemma leftGlobalDim_Ad_le (d : ℕ) :
    Mathoverflow495331.leftGlobalDim.{u} (Ad.{u} d) ≤ ((d + 1 : ℕ) : ℕ∞) :=
  leftGlobalDim_le_of_forall_hasPDLE (d + 1) (hasPDLE_algR d (d + 1) (le_refl (d + 1)))

end LeftUpperBound

/-! ### Section 6. Characteristic-2 Koszul resolution and `leftGlobalDim (Ad d) = d + 1` -/

section KoszulLowerBound

/-- Test whether a factor basis element lies in the Vandermonde sector `v_k ⊗ φ_{j, a}`. -/
def isPhiFactor {j : ℕ} : FactorBasis.{u} j → Bool
  | some (_, Sum.inr _) => true
  | _ => false

lemma isPhiFactor_mul {j d : ℕ} (h : j ≤ d) (b₁ b₂ : FactorBasis.{u} j)
    (hb₂ : isPhiFactor b₂ = true) :
    isPhiFactor (factorMul.{u} h b₁ b₂).2 = true := by
  cases b₂ with
  | none => simp [isPhiFactor] at hb₂
  | some p₂ =>
    rcases p₂ with ⟨k₂, _ | a₂⟩
    · simp [isPhiFactor] at hb₂
    · cases b₁ <;> rfl

/-- Extract the Vandermonde index `a : AlephSet j` when `isPhiFactor b = true`. -/
def getPhiIdx {j : ℕ} : (b : FactorBasis.{u} j) → isPhiFactor b = true → AlephSet.{u} j
  | some (_, Sum.inr a), _ => a
  | none, h => by simp [isPhiFactor] at h
  | some (_, Sum.inl _), h => by simp [isPhiFactor] at h

lemma getPhiIdx_mul {j d : ℕ} (h : j ≤ d) (b₁ b₂ : FactorBasis.{u} j)
    (hb₂ : isPhiFactor b₂ = true) :
    getPhiIdx (factorMul.{u} h b₁ b₂).2 (isPhiFactor_mul h b₁ b₂ hb₂) =
      getPhiIdx b₂ hb₂ := by
  cases b₂ with
  | none => simp [isPhiFactor] at hb₂
  | some p₂ =>
    rcases p₂ with ⟨k₂, _ | a₂⟩
    · simp [isPhiFactor] at hb₂
    · cases b₁ <;> rfl

/-- Set of coordinates of `b : TupleBasis (d + 1)` lying in the Vandermonde sector. -/
def phiCoords {d : ℕ} (b : TupleBasis.{u} (d + 1)) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun j => isPhiFactor (b j) = true

/-- Basis of the `q`-th Koszul module `Q_q` over `Ad d`. -/
def KoszulBasis (d q : ℕ) : Type u :=
  { p : TupleBasis.{u} (d + 1) × Finset (Fin (d + 1)) //
      p.2.card = q ∧ p.2 ⊆ phiCoords p.1 }

/-- The `q`-th Koszul module `Q_q` over `Ad d`. -/
structure KoszulMod (d q : ℕ) : Type u where
  val : KoszulBasis.{u} d q →₀ BaseField.{u} d

namespace KoszulMod

variable {d q : ℕ}

noncomputable instance : AddCommGroup (KoszulMod.{u} d q) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc _ _ _ := congr_arg KoszulMod.mk (add_assoc _ _ _)
  zero_add _ := congr_arg KoszulMod.mk (zero_add _)
  add_zero _ := congr_arg KoszulMod.mk (add_zero _)
  neg_add_cancel _ := congr_arg KoszulMod.mk (neg_add_cancel _)
  add_comm _ _ := congr_arg KoszulMod.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congr_arg KoszulMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congr_arg KoszulMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congr_arg KoszulMod.mk (succ_nsmul _ _)
  zsmul_zero' _ := congr_arg KoszulMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congr_arg KoszulMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congr_arg KoszulMod.mk (SubNegMonoid.zsmul_neg' _ _)

/-- Action of a basis tuple `b' : TupleBasis (d + 1)` on a Koszul basis element `p`. -/
noncomputable def mulKB (b' : TupleBasis.{u} (d + 1)) (p : KoszulBasis.{u} d q) :
    KoszulBasis.{u} d q :=
  ⟨(tupleMulBasis.{u} (le_refl (d + 1)) b' p.1.1, p.1.2), p.2.1, fun j hj => by
    have hjp := (Finset.mem_filter.mp (p.2.2 hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, isPhiFactor_mul _ (b' j) (p.1.1 j) hjp⟩⟩

noncomputable instance : Module (Ad.{u} d) (KoszulMod.{u} d q) where
  smul s x := ⟨s.val.sum fun b' c' => x.val.sum fun p c =>
    Finsupp.single (mulKB b' p) (c' * c * tupleMulCoeff.{u} (le_refl (d + 1)) b' p.1.1)⟩
  one_smul x := congr_arg KoszulMod.mk <| by
    change (Finsupp.single (tupleOne (d + 1)) 1).sum _ = x.val
    rw [Finsupp.sum_single_index (by simp)]
    conv_rhs => rw [← Finsupp.sum_single x.val]
    refine Finsupp.sum_congr fun p c => ?_
    obtain ⟨hc, hb⟩ := tupleMul_one_left (d := d) (le_refl (d + 1)) p.1.1
    have hp : mulKB (tupleOne (d + 1)) p = p := Subtype.ext (Prod.ext hb rfl)
    rw [hp, hc, one_mul, mul_one]
  zero_smul _ := congr_arg KoszulMod.mk Finsupp.sum_zero_index
  smul_zero _ := congr_arg KoszulMod.mk <| Finset.sum_eq_zero fun _ _ => Finsupp.sum_zero_index
  add_smul s₁ s₂ x := congr_arg KoszulMod.mk <|
    Finsupp.sum_add_index' (fun _ => by simp) (fun b' c₁ c₂ => by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun p c => by rw [add_mul, add_mul, Finsupp.single_add])
  smul_add s x₁ x₂ := congr_arg KoszulMod.mk <|
    (Finsupp.sum_congr fun b' c' =>
      Finsupp.sum_add_index' (fun _ => by rw [mul_zero, zero_mul, Finsupp.single_zero])
        (fun p c₁ c₂ => by rw [mul_add, add_mul, Finsupp.single_add])).trans Finsupp.sum_add
  mul_smul s₁ s₂ x := congr_arg KoszulMod.mk <| by
    let act1 : TupleBasis.{u} (d + 1) → BaseField.{u} d →
        (KoszulBasis.{u} d q →₀ BaseField.{u} d) :=
      fun b' c' => x.val.sum fun p c =>
        Finsupp.single (mulKB b' p) (c' * c * tupleMulCoeff.{u} (le_refl (d + 1)) b' p.1.1)
    have hzK : ∀ b', act1 b' 0 = 0 := fun _ => by
      dsimp only [act1]; rw [Finsupp.sum]; exact Finset.sum_eq_zero fun _ _ => by
        rw [zero_mul, zero_mul, Finsupp.single_zero]
    have haK : ∀ b' d₁ d₂, act1 b' (d₁ + d₂) = act1 b' d₁ + act1 b' d₂ := fun _ _ _ => by
      dsimp only [act1]; rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ => by rw [add_mul, add_mul, Finsupp.single_add]
    change (s₁.val.sum fun b₁ c₁ => s₂.val.sum fun b₂ c₂ =>
        Finsupp.single (tupleMulBasis.{u} (le_refl (d + 1)) b₁ b₂)
          (c₁ * c₂ * tupleMulCoeff.{u} (le_refl (d + 1)) b₁ b₂)).sum act1 =
      s₁.val.sum fun b₁ c₁ => (s₂.val.sum act1).sum fun p c =>
        Finsupp.single (mulKB b₁ p) (c₁ * c * tupleMulCoeff.{u} (le_refl (d + 1)) b₁ p.1.1)
    rw [Finsupp.sum_sum_index hzK haK]
    refine Finsupp.sum_congr fun b₁ c₁ => ?_
    rw [Finsupp.sum_sum_index hzK haK,
      Finsupp.sum_sum_index (fun _ => by rw [mul_zero, zero_mul, Finsupp.single_zero])
        (fun _ _ _ => by rw [mul_add, add_mul, Finsupp.single_add])]
    dsimp only [act1]
    refine Finsupp.sum_congr fun b₂ c₂ => ?_
    rw [Finsupp.sum_single_index (by simp),
      Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by
        rw [mul_add, add_mul, Finsupp.single_add])]
    refine Finsupp.sum_congr fun p c => ?_
    rw [Finsupp.sum_single_index (by simp)]
    have hmb : mulKB (tupleMulBasis (le_refl (d + 1)) b₁ b₂) p = mulKB b₁ (mulKB b₂ p) :=
      Subtype.ext (Prod.ext (tupleMulBasis_assoc (le_refl (d + 1)) b₁ b₂ p.1.1) rfl)
    rw [hmb]
    congr 1
    have ha := tupleMulCoeff_assoc (le_refl (d + 1)) b₁ b₂ p.1.1
    have hring : ∀ (u₁ u₂ u₃ t₁₂ t₁₂₃ t₁ t₂₃ : BaseField.{u} d),
        t₁₂ * t₁₂₃ = t₁ * t₂₃ →
        u₁ * u₂ * t₁₂ * u₃ * t₁₂₃ = u₁ * (u₂ * u₃ * t₂₃) * t₁ := by
      intro u₁ u₂ u₃ t₁₂ t₁₂₃ t₁ t₂₃ h
      calc u₁ * u₂ * t₁₂ * u₃ * t₁₂₃ = u₁ * u₂ * u₃ * (t₁₂ * t₁₂₃) := by ring
        _ = u₁ * u₂ * u₃ * (t₁ * t₂₃) := by rw [h]
        _ = u₁ * (u₂ * u₃ * t₂₃) * t₁ := by ring
    exact hring _ _ _ _ _ _ _ ha

/-- Summand index for the decomposition `Q_q ≃ ⨁_{idx} (Ad d) · P_{idx}`. -/
def SummandIdx (d q : ℕ) : Type u :=
  Σ S : {S : Finset (Fin (d + 1)) // S.card = q}, ∀ j : S.1, AlephSet.{u} j.1.val

/-- Commuting idempotent `P_{S, α} = ∏_{j ∈ S} (1 ⊗ ⋯ ⊗ (v_0 ⊗ φ_{j, α j}) ⊗ ⋯ ⊗ 1)`. -/
def idemTuple {d q : ℕ} (idx : SummandIdx.{u} d q) : TupleBasis.{u} (d + 1) :=
  fun j => if h : j ∈ idx.1.1 then some (0, Sum.inr (idx.2 ⟨j, h⟩)) else none

noncomputable def idemElem {d q : ℕ} (idx : SummandIdx.{u} d q) : Ad.{u} d :=
  AlgR.single (idemTuple idx) 1

lemma idemElem_mul_self {d q : ℕ} (idx : SummandIdx.{u} d q) :
    idemElem idx * idemElem idx = idemElem idx := by
  dsimp only [idemElem]
  rw [AlgR.single_mul_single', one_mul, one_mul]
  congr 1
  · funext j; dsimp only [tupleMulBasis, idemTuple]
    by_cases h : j ∈ idx.1.1 <;> simp [h, factorMul]
  · refine Finset.prod_eq_one fun j _ => ?_
    dsimp only [idemTuple]
    by_cases h : j ∈ idx.1.1 <;> simp [h, factorMul, evalFunc]

/-- Extract the summand index of a Koszul basis element. -/
noncomputable def kbIdx (p : KoszulBasis.{u} d q) : SummandIdx.{u} d q :=
  ⟨⟨p.1.2, p.2.1⟩, fun j => getPhiIdx (p.1.1 j.1) (Finset.mem_filter.mp (p.2.2 j.2)).2⟩

lemma kbIdx_mulKB (b' : TupleBasis.{u} (d + 1)) (p : KoszulBasis.{u} d q) :
    kbIdx (mulKB b' p) = kbIdx p := by
  dsimp only [kbIdx, mulKB]
  congr 1; funext j
  exact getPhiIdx_mul _ (b' j.1) (p.1.1 j.1) _

/-- Every Koszul module `KoszulMod d q` is a projective left `Ad d`-module. -/
lemma projective (d q : ℕ) : Module.Projective (Ad.{u} d) (KoszulMod.{u} d q) := by
  classical
  let A := Ad.{u} d
  have _ : ∀ idx : SummandIdx.{u} d q, Module.Projective A (leftIdealOf A (idemElem idx)) :=
    fun idx => projective_leftIdealOf_idempotent (idemElem idx) (idemElem_mul_self idx)
  have hmem_idem : ∀ (idx : SummandIdx.{u} d q) (b : TupleBasis.{u} (d + 1)),
      (∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j))) →
      AlgR.single (hr := le_refl (d + 1)) b 1 * idemElem idx = AlgR.single b 1 := by
    intro idx b hb
    dsimp only [idemElem]
    rw [AlgR.single_mul_single', one_mul, one_mul]
    congr 1
    · funext j; dsimp only [tupleMulBasis, idemTuple]
      by_cases h : j ∈ idx.1.1
      · obtain ⟨k, hk⟩ := hb ⟨j, h⟩; simp [h, hk, factorMul]
      · simp [h, factorMul_none_right]
    · refine Finset.prod_eq_one fun j _ => ?_
      dsimp only [idemTuple]
      by_cases h : j ∈ idx.1.1
      · obtain ⟨k, hk⟩ := hb ⟨j, h⟩; simp [h, hk, factorMul, evalFunc]
      · simp [h, factorMul_none_right]
  let mkKB : ∀ (idx : SummandIdx.{u} d q) (b : TupleBasis.{u} (d + 1)),
      (∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j))) → KoszulBasis.{u} d q :=
    fun idx b hb => ⟨(b, idx.1.1), idx.1.2, fun j hj => by
      obtain ⟨k, hk⟩ := hb ⟨j, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by dsimp only; rw [hk]; rfl⟩⟩
  let Φ : (Π₀ idx : SummandIdx.{u} d q, leftIdealOf A (idemElem idx)) →ₗ[A] KoszulMod.{u} d q :=
    DFinsupp.lsum ℕ fun idx =>
      { toFun := fun x => ⟨x.1.val.sum fun b c =>
          if hb : ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j)) then
            Finsupp.single (mkKB idx b hb) c
          else 0⟩
        map_add' := fun x y => congr_arg KoszulMod.mk <|
          Finsupp.sum_add_index' (fun b => by split_ifs <;> simp)
            (fun b _ _ => by
              by_cases h0 : ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j))
              · rw [dif_pos h0, dif_pos h0, dif_pos h0, Finsupp.single_add]
              · rw [dif_neg h0, dif_neg h0, dif_neg h0, add_zero])
        map_smul' := fun s x => congr_arg KoszulMod.mk <| by
          have hx_all : ∀ b ∈ x.1.val.support,
              ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j)) := by
            intro b hb j
            have hxe := (mem_leftIdealOf_iff_mul_eq (idemElem_mul_self idx)).mp x.2
            rw [← hxe] at hb
            obtain ⟨b₁, _, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
            obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2),
              Finset.mem_singleton.mp (Finsupp.support_single_subset hb₂)]
            dsimp only [tupleMulBasis, idemTuple]
            rw [dif_pos j.2]
            cases b₁ j.1 with
            | none => exact ⟨0, rfl⟩
            | some p => exact ⟨p.1, rfl⟩
          dsimp only [HSMul.hSMul, SMul.smul, HMul.hMul, Mul.mul, AlgR.mul]
          rw [Finsupp.sum_sum_index (fun b => by split_ifs <;> simp)
            (fun b _ _ => by
              by_cases h0 : ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j))
              · rw [dif_pos h0, dif_pos h0, dif_pos h0, Finsupp.single_add]
              · rw [dif_neg h0, dif_neg h0, dif_neg h0, add_zero])]
          refine Finsupp.sum_congr fun b' c' => ?_
          rw [Finsupp.sum_sum_index (fun b => by split_ifs <;> simp)
            (fun b _ _ => by
              by_cases h0 : ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j))
              · rw [dif_pos h0, dif_pos h0, dif_pos h0, Finsupp.single_add]
              · rw [dif_neg h0, dif_neg h0, dif_neg h0, add_zero]),
            Finsupp.sum_sum_index
              (fun p₀ => by
                change Finsupp.single (mulKB b' p₀) (s.val b' * 0 * _) = 0
                rw [mul_zero, zero_mul]; exact Finsupp.single_zero _)
              (fun p₀ d₁ d₂ => by
                change Finsupp.single (mulKB b' p₀) (s.val b' * (d₁ + d₂) * _) =
                  Finsupp.single (mulKB b' p₀) (s.val b' * d₁ * _) +
                  Finsupp.single (mulKB b' p₀) (s.val b' * d₂ * _)
                rw [mul_add, add_mul]; exact Finsupp.single_add _ _ _)]
          rw [Finsupp.sum, Finsupp.sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbx := hx_all b hb
          have hmb : ∀ j : idx.1.1, ∃ k,
              tupleMulBasis (le_refl (d + 1)) b' b j.1 = some (k, Sum.inr (idx.2 j)) := by
            intro j; obtain ⟨k, hk⟩ := hbx j
            dsimp only [tupleMulBasis]; rw [hk]
            cases b' j.1 with
            | none => exact ⟨k, rfl⟩
            | some p => exact ⟨p.1, rfl⟩
          rw [dif_pos hbx, Finsupp.sum_single_index (by split_ifs <;> simp),
            dif_pos hmb, Finsupp.sum_single_index
              (by change Finsupp.single _ (s.val b' * 0 * _) = 0
                  rw [mul_zero, zero_mul]; exact Finsupp.single_zero _)]
          rfl }
  let invΦ : KoszulMod.{u} d q → (Π₀ idx : SummandIdx.{u} d q, leftIdealOf A (idemElem idx)) :=
    fun y => y.val.sum fun p c =>
      DFinsupp.single (kbIdx p) ⟨AlgR.single p.1.1 c, by
        rw [mem_leftIdealOf_iff_mul_eq (idemElem_mul_self (kbIdx p))]
        have hc : AlgR.single (hr := le_refl (d + 1)) p.1.1 c = c • AlgR.single p.1.1 1 := by
          rw [AlgR.smul_single, mul_one]
        rw [hc, AlgR.smul_mul_assoc', hmem_idem (kbIdx p) p.1.1]
        intro j
        have hjp := (Finset.mem_filter.mp (p.2.2 j.2)).2
        cases hbj : p.1.1 j.1 with
        | none => rw [hbj] at hjp; simp [isPhiFactor] at hjp
        | some pr =>
          rcases pr with ⟨k, _ | a⟩
          · rw [hbj] at hjp; simp [isPhiFactor] at hjp
          · refine ⟨k, ?_⟩
            have hget : (kbIdx p).2 j = a := by
              change getPhiIdx (p.1.1 j.1) _ = a
              have hg : ∀ hpf : isPhiFactor (p.1.1 j.1) = true,
                  getPhiIdx (p.1.1 j.1) hpf = a := by rw [hbj]; intro _; rfl
              exact hg _
            rw [hget]⟩
  have hright : Function.RightInverse invΦ Φ := by
    intro y
    cases y with | mk yv =>
    have hv_sum : ∀ {α : Type _} (s : Finset α) (h : α → KoszulMod.{u} d q),
        (∑ a ∈ s, h a).val = ∑ a ∈ s, (h a).val := by
      classical
      intro α s_ind h
      refine Finset.induction_on s_ind rfl fun a t hat ih => by
        rw [Finset.sum_insert hat, Finset.sum_insert hat]; exact congr_arg (_ + ·) ih
    have hbp_all : ∀ (p : KoszulBasis.{u} d q) (j : (kbIdx p).1.1),
        ∃ k : ℕ, p.1.1 j.1 = some (k, Sum.inr ((kbIdx p).2 j)) := by
      intro p j
      have hjp := (Finset.mem_filter.mp (p.2.2 j.2)).2
      cases hbj : p.1.1 j.1 with
      | none => rw [hbj] at hjp; simp [isPhiFactor] at hjp
      | some pr =>
        rcases pr with ⟨k, _ | a⟩
        · rw [hbj] at hjp; simp [isPhiFactor] at hjp
        · refine ⟨k, ?_⟩
          have hg : ∀ hpf : isPhiFactor (p.1.1 j.1) = true,
              getPhiIdx (p.1.1 j.1) hpf = a := by rw [hbj]; intro _; rfl
          exact congr_arg (fun z => some (k, Sum.inr z)) (hg _).symm
    have hterm : ∀ (p : KoszulBasis.{u} d q) (c : BaseField.{u} d)
        (hm : AlgR.single (hr := le_refl (d + 1)) p.1.1 c ∈ leftIdealOf A (idemElem (kbIdx p))),
        (Φ (DFinsupp.single (kbIdx p) ⟨AlgR.single p.1.1 c, hm⟩)).val = Finsupp.single p c := by
      intro p c hm
      have hΦ1 : (Φ (DFinsupp.single (kbIdx p) ⟨AlgR.single p.1.1 c, hm⟩)).val =
          (Finsupp.single p.1.1 c).sum (fun b c' =>
            if hb : ∀ j : (kbIdx p).1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr ((kbIdx p).2 j)) then
              Finsupp.single (mkKB (kbIdx p) b hb) c'
            else 0) := by
        simp only [Φ, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]; rfl
      rw [hΦ1, Finsupp.sum_single_index (by
        by_cases h0 : ∀ j : (kbIdx p).1.1,
            ∃ k : ℕ, p.1.1 j.1 = some (k, Sum.inr ((kbIdx p).2 j))
        · rw [dif_pos h0, Finsupp.single_zero]
        · rw [dif_neg h0]), dif_pos (hbp_all p)]
      rfl
    have hΦy : (Φ (invΦ ⟨yv⟩)).val = ∑ p ∈ yv.support, Finsupp.single p (yv p) := by
      dsimp only [invΦ]
      rw [map_finsuppSum, Finsupp.sum, hv_sum]
      exact Finset.sum_congr rfl fun p _ => hterm p (yv p) _
    exact congr_arg KoszulMod.mk (hΦy.trans (Finsupp.sum_single yv))
  have hleft : Function.LeftInverse invΦ Φ := by
    intro g
    have hz : ∀ (p : KoszulBasis.{u} d q)
        (hm : AlgR.single (hr := le_refl (d + 1)) p.1.1 0 ∈ leftIdealOf A (idemElem (kbIdx p))),
        @DFinsupp.single (SummandIdx.{u} d q) (fun i => leftIdealOf A (idemElem i)) _ _
          (kbIdx p) ⟨AlgR.single p.1.1 0, hm⟩ = 0 := fun p hm => by
      have h0 : (⟨AlgR.single p.1.1 0, hm⟩ :
          leftIdealOf A (idemElem (kbIdx p))) = 0 := Subtype.ext (AlgR.single_zero _)
      rw [h0]; exact DFinsupp.single_zero (kbIdx p)
    have hinv_add : ∀ y₁ y₂ : KoszulMod.{u} d q, invΦ (y₁ + y₂) = invΦ y₁ + invΦ y₂ :=
      fun y₁ y₂ => Finsupp.sum_add_index' (fun p => hz p _) (fun p c₁ c₂ => by
        rw [← DFinsupp.single_add]; congr 1; exact Subtype.ext (AlgR.single_add _ c₁ c₂))
    have hΦg : Φ g = g.sum (fun idx x => Φ (DFinsupp.single idx x)) := by
      conv_lhs => rw [← DFinsupp.sum_single (f := g), map_dfinsuppSum]
    rw [hΦg, DFinsupp.sum]
    have hs : ∀ s : Finset (SummandIdx.{u} d q),
        invΦ (∑ idx ∈ s, Φ (DFinsupp.single idx (g idx))) =
        ∑ idx ∈ s, DFinsupp.single idx (g idx) :=
      fun s_ind => Finset.induction_on s_ind
        (@Finsupp.sum_zero_index (KoszulBasis.{u} d q) (BaseField.{u} d)
          (Π₀ i : SummandIdx.{u} d q, leftIdealOf A (idemElem i)) _ _ _)
        fun idx t hit ih => by
        rw [Finset.sum_insert hit, hinv_add, ih, Finset.sum_insert hit]
        refine congr_arg (· + ∑ j ∈ t, DFinsupp.single j (g j)) ?_
        have hx_all : ∀ b ∈ (g idx).1.val.support,
            ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j)) := by
          intro b hb j
          have hxe := (mem_leftIdealOf_iff_mul_eq (idemElem_mul_self idx)).mp (g idx).2
          rw [← hxe] at hb
          obtain ⟨b₁, _, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hb)
          obtain ⟨b₂, hb₂, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2),
            Finset.mem_singleton.mp (Finsupp.support_single_subset hb₂)]
          dsimp only [tupleMulBasis, idemTuple]; rw [dif_pos j.2]
          cases b₁ j.1 with | none => exact ⟨0, rfl⟩ | some p => exact ⟨p.1, rfl⟩
        have hΦi : (Φ (DFinsupp.single idx (g idx))).val =
            (g idx).1.val.sum fun b c =>
              if hb : ∀ j : idx.1.1, ∃ k : ℕ, b j.1 = some (k, Sum.inr (idx.2 j)) then
                Finsupp.single (mkKB idx b hb) c
              else 0 := by
          simp only [Φ, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]; rfl
        dsimp only [invΦ]
        rw [hΦi, Finsupp.sum_sum_index (fun p => hz p _) (fun p c₁ c₂ => by
          rw [← DFinsupp.single_add]; congr 1; exact Subtype.ext (AlgR.single_add _ c₁ c₂))]
        rw [Finsupp.sum]
        have hbs : ∀ (sb : Finset (TupleBasis.{u} (d + 1)))
            (hsub : sb ⊆ (g idx).1.val.support),
            (∀ b ∈ sb, ∀ j : idx.1.1, ∃ k, b j.1 = some (k, Sum.inr (idx.2 j))) →
            ∑ b ∈ sb, ((if hb : ∀ j : idx.1.1, ∃ k, b j.1 = some (k, Sum.inr (idx.2 j)) then
              Finsupp.single (mkKB idx b hb) ((g idx).1.val b) else 0).sum fun p c =>
              DFinsupp.single (kbIdx p) (⟨AlgR.single p.1.1 c, by
                rw [mem_leftIdealOf_iff_mul_eq (idemElem_mul_self (kbIdx p))]
                have hc : AlgR.single (hr := le_refl (d + 1)) p.1.1 c =
                    c • AlgR.single p.1.1 1 := by rw [AlgR.smul_single, mul_one]
                rw [hc, AlgR.smul_mul_assoc', hmem_idem (kbIdx p) p.1.1]
                intro j
                have hjp := (Finset.mem_filter.mp (p.2.2 j.2)).2
                cases hbj : p.1.1 j.1 with
                | none => rw [hbj] at hjp; simp [isPhiFactor] at hjp
                | some pr =>
                  rcases pr with ⟨k, _ | a⟩
                  · rw [hbj] at hjp; simp [isPhiFactor] at hjp
                  · refine ⟨k, ?_⟩
                    have hg : ∀ hpf : isPhiFactor (p.1.1 j.1) = true,
                        getPhiIdx (p.1.1 j.1) hpf = a := by rw [hbj]; intro _; rfl
                    exact congr_arg (fun z => some (k, Sum.inr z)) (hg _).symm⟩ :
                leftIdealOf A (idemElem (kbIdx p)))) =
            @DFinsupp.single (SummandIdx.{u} d q) (fun i => leftIdealOf A (idemElem i)) _ _
              idx ⟨∑ b ∈ sb, AlgR.single b ((g idx).1.val b), by
                rw [mem_leftIdealOf_iff_mul_eq (idemElem_mul_self idx), Finset.sum_mul]
                refine Finset.sum_congr rfl fun b hb => ?_
                have hc : AlgR.single (hr := le_refl (d + 1)) b ((g idx).1.val b) =
                    ((g idx).1.val b) • AlgR.single b 1 := by rw [AlgR.smul_single, mul_one]
                rw [hc, AlgR.smul_mul_assoc', hmem_idem idx b (hx_all b (hsub hb))]⟩ := by
          intro sb
          refine Finset.induction_on sb (fun _ _ => by
            have h0 : (⟨(0 : A), Submodule.zero_mem _⟩ : leftIdealOf A (idemElem idx)) = 0 := rfl
            simp [h0]) fun b sb hbsb ihb hsub hball => ?_
          have hbb := hball b (Finset.mem_insert_self b sb)
          have hsub' := Finset.Subset.trans (Finset.subset_insert b sb) hsub
          have hball' : ∀ b' ∈ sb, ∀ j : idx.1.1, ∃ k, b' j.1 = some (k, Sum.inr (idx.2 j)) :=
            fun b' hb' => hball b' (Finset.mem_insert_of_mem hb')
          rw [Finset.sum_insert hbsb, ihb hsub' hball', dif_pos hbb,
            Finsupp.sum_single_index (hz _ _)]
          have hidx_eq : kbIdx (mkKB idx b hbb) = idx := by
            rcases idx with ⟨⟨S, hSc⟩, α⟩
            dsimp only [kbIdx, mkKB]
            congr 1; funext j
            obtain ⟨k, hk⟩ := hbb j
            have hg : ∀ hpf : isPhiFactor (b j.1) = true, getPhiIdx (b j.1) hpf = α j := by
              rw [hk]; intro _; rfl
            exact hg _
          have hsing : ∀ (idx' : SummandIdx.{u} d q) (heq : idx' = idx)
              (hm' : AlgR.single (hr := le_refl (d + 1)) b ((g idx).1.val b) ∈
                leftIdealOf A (idemElem idx'))
              (hm0 : AlgR.single (hr := le_refl (d + 1)) b ((g idx).1.val b) ∈
                leftIdealOf A (idemElem idx)),
              @DFinsupp.single (SummandIdx.{u} d q) (fun i => leftIdealOf A (idemElem i)) _ _
                idx' ⟨AlgR.single b ((g idx).1.val b), hm'⟩ =
              @DFinsupp.single (SummandIdx.{u} d q) (fun i => leftIdealOf A (idemElem i)) _ _
                idx ⟨AlgR.single b ((g idx).1.val b), hm0⟩ := by
            intro idx' heq; subst heq; intro _ _; rfl
          rw [hsing (kbIdx (mkKB idx b hbb)) hidx_eq _ (by
            rw [mem_leftIdealOf_iff_mul_eq (idemElem_mul_self idx)]
            have hc : AlgR.single (hr := le_refl (d + 1)) b ((g idx).1.val b) =
                ((g idx).1.val b) • AlgR.single b 1 := by rw [AlgR.smul_single, mul_one]
            rw [hc, AlgR.smul_mul_assoc', hmem_idem idx b hbb]), ← DFinsupp.single_add]
          congr 1; exact Subtype.ext (Finset.sum_insert hbsb).symm
        rw [hbs (g idx).1.val.support Finset.Subset.rfl hx_all]
        congr 1; apply Subtype.ext; apply AlgR.ext
        have hvs : ∀ sb : Finset (TupleBasis.{u} (d + 1)),
            (∑ b ∈ sb, AlgR.single (hr := le_refl (d + 1)) b ((g idx).1.val b)).val =
            ∑ b ∈ sb, Finsupp.single b ((g idx).1.val b) :=
          fun s_b => Finset.induction_on s_b rfl fun b sb hbsb ihb => by
            rw [Finset.sum_insert hbsb, AlgR.add_val, ihb, Finset.sum_insert hbsb]; rfl
        exact (hvs (g idx).1.val.support).trans (Finsupp.sum_single (g idx).1.val)
    rw [hs g.support]
    exact DFinsupp.sum_single (f := g)
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective Φ ⟨hleft.injective, hright.surjective⟩)

/-- Characteristic-2 Koszul differential `∂_{q+1} : KoszulMod d (q + 1) →ₗ[Ad d] KoszulMod d q`. -/
noncomputable def diff (d q : ℕ) :
    KoszulMod.{u} d (q + 1) →ₗ[Ad.{u} d] KoszulMod.{u} d q where
  toFun x := by
    classical
    exact ⟨x.val.sum fun p c => ∑ j ∈ p.1.2.attach,
      Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
        by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
        Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ c⟩
  map_add' x y := by
    classical
    refine congr_arg KoszulMod.mk ?_
    let df : KoszulBasis.{u} d (q + 1) → BaseField.{u} d →
        (KoszulBasis.{u} d q →₀ BaseField.{u} d) := fun p c =>
      ∑ j ∈ p.1.2.attach, Finsupp.single (⟨(p.1.1, p.1.2.erase j.1),
        by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
        Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ : KoszulBasis d q) c
    change (x.val + y.val).sum df = x.val.sum df + y.val.sum df
    exact Finsupp.sum_add_index'
      (fun _ => Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)
      (fun _ _ _ => (Finset.sum_congr rfl fun _ _ =>
        Finsupp.single_add _ _ _).trans Finset.sum_add_distrib)
  map_smul' s x := by
    classical
    refine congr_arg KoszulMod.mk ?_
    have hzD : ∀ p : KoszulBasis.{u} d (q + 1),
        ∑ j ∈ p.1.2.attach, Finsupp.single (⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ : KoszulBasis d q)
          (0 : BaseField.{u} d) = 0 :=
      fun _ => Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _
    have haD : ∀ (p : KoszulBasis.{u} d (q + 1)) (c₁ c₂ : BaseField.{u} d),
        (∑ j ∈ p.1.2.attach, Finsupp.single (⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ : KoszulBasis d q) (c₁ + c₂)) =
        (∑ j ∈ p.1.2.attach, Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ c₁) +
        (∑ j ∈ p.1.2.attach, Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ c₂) := fun _ _ _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finsupp.single_add _ _ _
    let df : KoszulBasis.{u} d (q + 1) → BaseField.{u} d →
        (KoszulBasis.{u} d q →₀ BaseField.{u} d) := fun p c =>
      ∑ j ∈ p.1.2.attach, Finsupp.single (⟨(p.1.1, p.1.2.erase j.1),
        by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
        Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩ : KoszulBasis d q) c
    change (s.val.sum fun b' c' => x.val.sum fun p c =>
        Finsupp.single (mulKB b' p)
          (c' * c * tupleMulCoeff.{u} (le_refl (d + 1)) b' p.1.1)).sum df =
      s.val.sum fun b' c' => (x.val.sum df).sum fun p' c₀ =>
        Finsupp.single (mulKB b' p')
          (c' * c₀ * tupleMulCoeff.{u} (le_refl (d + 1)) b' p'.1.1)
    rw [Finsupp.sum_sum_index hzD haD]
    refine Finsupp.sum_congr fun b' c' => ?_
    rw [Finsupp.sum_sum_index hzD haD,
      Finsupp.sum_sum_index (fun _ => by rw [mul_zero, zero_mul, Finsupp.single_zero])
        (fun _ _ _ => by rw [mul_add, add_mul, Finsupp.single_add])]
    refine Finsupp.sum_congr fun p c => ?_
    rw [Finsupp.sum_single_index (hzD _)]
    have hsum_fn : ∀ {α : Type _} (t : Finset α) (g : α → KoszulBasis.{u} d q),
        (∑ a ∈ t, Finsupp.single (g a) (x.val p)).sum (fun p' c₀ =>
          Finsupp.single (mulKB b' p')
            (s.val b' * c₀ * tupleMulCoeff.{u} (le_refl (d + 1)) b' p'.1.1)) =
        ∑ a ∈ t, Finsupp.single (mulKB b' (g a))
          (s.val b' * x.val p * tupleMulCoeff.{u} (le_refl (d + 1)) b' (g a).1.1) :=
      fun t g => Finset.induction_on t (by
        rw [Finset.sum_empty, Finset.sum_empty]; exact Finsupp.sum_zero_index) fun a t hat ih => by
        rw [Finset.sum_insert hat, Finsupp.sum_add_index'
          (fun _ => by rw [mul_zero, zero_mul, Finsupp.single_zero])
          (fun _ _ _ => by rw [mul_add, add_mul, Finsupp.single_add]),
          ih, Finset.sum_insert hat, Finsupp.sum_single_index
            (by rw [mul_zero, zero_mul, Finsupp.single_zero])]
    exact (hsum_fn p.1.2.attach fun j => ⟨(p.1.1, p.1.2.erase j.1),
      by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
      Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩).symm

/-- `diff d q ∘ diff d (q + 1) = 0` (using `c + c = 0` in `BaseField d`). -/
lemma diff_comp_diff (d q : ℕ) (x : KoszulMod.{u} d (q + 2)) :
    diff d q (diff d (q + 1) x) = 0 := by
  classical
  apply congr_arg KoszulMod.mk
  have hsingle : ∀ (p : KoszulBasis.{u} d (q + 2)) (c : BaseField.{u} d),
      (diff d q (diff d (q + 1) ⟨Finsupp.single p c⟩)).val = 0 := by
    intro p c
    ext r
    have h1 : (diff d (q + 1) ⟨Finsupp.single p c⟩).val =
        ∑ j ∈ p.1.2.attach, Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset _ _) p.2.2⟩ c :=
      by dsimp only [diff, LinearMap.coe_mk, AddHom.coe_mk]
         exact Finsupp.sum_single_index (Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)
    have hlin : ∀ {α : Type _} (t : Finset α) (g : α → KoszulMod.{u} d (q + 1)),
        (diff d q (∑ a ∈ t, g a)).val = ∑ a ∈ t, (diff d q (g a)).val :=
      fun t g => Finset.induction_on t rfl fun a t hat ih => by
        rw [Finset.sum_insert hat, map_add, Finset.sum_insert hat]
        exact congr_arg (_ + ·) ih
    have hmk : (⟨(diff d (q + 1) ⟨Finsupp.single p c⟩).val⟩ : KoszulMod.{u} d (q + 1)) =
        ∑ j ∈ p.1.2.attach, ⟨Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset _ _) p.2.2⟩ c⟩ := by
      apply congr_arg KoszulMod.mk
      rw [h1]
      have hvs : ∀ {α : Type _} (t : Finset α) (g : α → KoszulMod.{u} d (q + 1)),
          ∑ a ∈ t, (g a).val = (∑ a ∈ t, g a).val := fun t g =>
        Finset.induction_on t rfl fun a t hat ih => by
          rw [Finset.sum_insert hat, Finset.sum_insert hat]; exact congr_arg (_ + ·) ih
      exact hvs _ _
    change (diff d q ⟨(diff d (q + 1) ⟨Finsupp.single p c⟩).val⟩).val r = 0
    rw [hmk, hlin, Finsupp.finsetSum_apply]
    have hpair : ∑ j ∈ p.1.2.attach,
        (diff d q ⟨Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset _ _) p.2.2⟩ c⟩).val r =
        ∑ uv ∈ (p.1.2 ×ˢ p.1.2).filter (fun uv => uv.1 ≠ uv.2),
          if p.1.1 = r.1.1 ∧ (p.1.2.erase uv.1).erase uv.2 = r.1.2 then c else 0 := by
      have hrow : ∀ j ∈ p.1.2.attach,
          (diff d q ⟨Finsupp.single ⟨(p.1.1, p.1.2.erase j.1),
            by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
            Finset.Subset.trans (Finset.erase_subset _ _) p.2.2⟩ c⟩).val r =
          ∑ k ∈ p.1.2.erase j.1,
            if p.1.1 = r.1.1 ∧ (p.1.2.erase j.1).erase k = r.1.2 then c else 0 := by
        intro j _
        let pj : KoszulBasis.{u} d (q + 1) := ⟨(p.1.1, p.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩
        have hds : (diff d q ⟨Finsupp.single pj c⟩).val =
            ∑ k ∈ pj.1.2.attach, Finsupp.single (⟨(pj.1.1, pj.1.2.erase k.1),
              by rw [Finset.card_erase_of_mem k.2, pj.2.1]; rfl,
              Finset.Subset.trans (Finset.erase_subset k.1 pj.1.2) pj.2.2⟩ : KoszulBasis d q) c :=
          @Finsupp.sum_single_index _ _ _ _ _ pj c
            (fun (p' : KoszulBasis.{u} d (q + 1)) (c' : BaseField.{u} d) =>
              ∑ k ∈ p'.1.2.attach,
                Finsupp.single (⟨(p'.1.1, p'.1.2.erase k.1),
                  by rw [Finset.card_erase_of_mem k.2, p'.2.1]; rfl,
                  Finset.Subset.trans (Finset.erase_subset k.1 p'.1.2) p'.2.2⟩ :
                    KoszulBasis d q) c')
            (Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)
        refine (congr_arg (fun z : KoszulBasis.{u} d q →₀ BaseField.{u} d => z r) hds).trans ?_
        have hfa : ∀ {α : Type _} (t : Finset α)
            (h : α → KoszulBasis.{u} d q →₀ BaseField.{u} d),
            (∑ a ∈ t, h a) r = ∑ a ∈ t, h a r :=
          fun t_ind h => Finset.induction_on t_ind rfl fun a t hat ih => by
            rw [Finset.sum_insert hat, Finsupp.add_apply, ih, Finset.sum_insert hat]
        refine (hfa pj.1.2.attach fun k =>
          Finsupp.single (⟨(pj.1.1, pj.1.2.erase k.1),
            by rw [Finset.card_erase_of_mem k.2, pj.2.1]; rfl,
            Finset.Subset.trans (Finset.erase_subset k.1 pj.1.2) pj.2.2⟩ :
              KoszulBasis d q) c).trans ?_
        refine (Finset.sum_congr rfl fun k _ => ?_).trans
          (Finset.sum_attach pj.1.2 fun k =>
            if p.1.1 = r.1.1 ∧ pj.1.2.erase k = r.1.2 then c else 0)
        let pk : KoszulBasis.{u} d q := ⟨(pj.1.1, pj.1.2.erase k.1),
          by rw [Finset.card_erase_of_mem k.2, pj.2.1]; rfl,
          Finset.Subset.trans (Finset.erase_subset k.1 pj.1.2) pj.2.2⟩
        by_cases hpr : pk = r
        · have hcond : p.1.1 = r.1.1 ∧ pj.1.2.erase k.1 = r.1.2 :=
            ⟨congr_arg (fun z : KoszulBasis d q => z.1.1) hpr,
              congr_arg (fun z : KoszulBasis d q => z.1.2) hpr⟩
          rw [if_pos hcond, ← hpr]; exact Finsupp.single_eq_same
        · have hcond : ¬ (p.1.1 = r.1.1 ∧ pj.1.2.erase k.1 = r.1.2) :=
            fun ⟨h1, h2⟩ => hpr (Subtype.ext (Prod.ext h1 h2))
          rw [if_neg hcond]; exact Finsupp.single_eq_of_ne (Ne.symm hpr)
      rw [Finset.sum_congr rfl hrow, Finset.sum_attach p.1.2
        (fun j => ∑ k ∈ p.1.2.erase j,
          if p.1.1 = r.1.1 ∧ (p.1.2.erase j).erase k = r.1.2 then c else 0)]
      refine (Finset.sum_sigma' p.1.2 (fun j => p.1.2.erase j)
        (fun j k => if p.1.1 = r.1.1 ∧ (p.1.2.erase j).erase k = r.1.2 then c else 0)).trans ?_
      refine Finset.sum_bij (fun (jk : Σ _ : Fin (d + 1), Fin (d + 1)) _ => (jk.1, jk.2))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro jk hjk
        obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hjk
        obtain ⟨hne, h2'⟩ := Finset.mem_erase.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2'⟩, hne.symm⟩
      · intro a _ b _ h
        have h1 : a.1 = b.1 := (Prod.mk.inj h).1
        have h2 : a.2 = b.2 := (Prod.mk.inj h).2
        cases a; cases b; dsimp only at h1 h2; subst h1; subst h2; rfl
      · intro uv huv
        obtain ⟨hp', hne⟩ := Finset.mem_filter.mp huv
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp'
        exact ⟨⟨uv.1, uv.2⟩, Finset.mem_sigma.mpr ⟨h1,
          Finset.mem_erase.mpr ⟨hne.symm, h2⟩⟩, rfl⟩
    rw [hpair]
    let Pset := (p.1.2 ×ˢ p.1.2).filter (fun uv => uv.1 ≠ uv.2)
    let part1 := Pset.filter (fun uv => uv.1 < uv.2)
    let part2 := Pset.filter (fun uv => uv.2 < uv.1)
    have hunion : Pset = part1 ∪ part2 := by
      ext uv; simp only [Pset, part1, part2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hp', hne⟩
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨⟨hp', hne⟩, h1⟩
        · exact Or.inr ⟨⟨hp', hne⟩, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint part1 part2 := Finset.disjoint_left.mpr fun uv h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    change ∑ uv ∈ Pset, _ = 0
    rw [hunion, Finset.sum_union hdisj]
    have hswap : ∑ uv ∈ part2,
          (if p.1.1 = r.1.1 ∧ (p.1.2.erase uv.1).erase uv.2 = r.1.2 then c else 0) =
        ∑ uv ∈ part1,
          (if p.1.1 = r.1.1 ∧ (p.1.2.erase uv.1).erase uv.2 = r.1.2 then c else 0) :=
      Finset.sum_bij (fun uv _ => (uv.2, uv.1))
        (fun uv huv => by
          obtain ⟨hP, hlt⟩ := Finset.mem_filter.mp huv
          obtain ⟨hp', hne⟩ := Finset.mem_filter.mp hP
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp'
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm⟩, hlt⟩)
        (fun a _ b _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun uv huv => by
          obtain ⟨hP, hlt⟩ := Finset.mem_filter.mp huv
          obtain ⟨hp', hne⟩ := Finset.mem_filter.mp hP
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp'
          exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm⟩, hlt⟩, rfl⟩)
        (fun uv _ => by rw [Finset.erase_right_comm])
    rw [hswap]
    exact baseField_add_self _
  rcases x with ⟨xv⟩
  have hind : ∀ v : KoszulBasis.{u} d (q + 2) →₀ BaseField.{u} d,
      diff d q (diff d (q + 1) ⟨v⟩) = 0 := fun v =>
    Finsupp.induction v
      (by change diff d q (diff d (q + 1) 0) = 0; rw [map_zero, map_zero])
      (fun p c f _ _ ih => by
        change diff d q (diff d (q + 1) (⟨Finsupp.single p c⟩ + ⟨f⟩)) = 0
        have hs0 : diff d q (diff d (q + 1) ⟨Finsupp.single p c⟩) = 0 :=
          congr_arg KoszulMod.mk (hsingle p c)
        rw [map_add, map_add, hs0, ih, add_zero])
  exact congr_arg KoszulMod.val (hind xv)

/-- Explicit `K_d`-linear contracting homotopy `htpy d q : KoszulMod d q → KoszulMod d (q + 1)`. -/
noncomputable def htpy (d q : ℕ) (x : KoszulMod.{u} d q) : KoszulMod.{u} d (q + 1) := by
  classical
  exact ⟨x.val.sum fun p c =>
    if hne : (phiCoords p.1.1).Nonempty then
      let j₀ := (phiCoords p.1.1).min' hne
      if hj : j₀ ∈ p.1.2 then 0
      else Finsupp.single ⟨(p.1.1, insert j₀ p.1.2),
        by rw [Finset.card_insert_of_notMem hj, p.2.1],
        Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne, p.2.2⟩⟩ c
    else 0⟩

lemma htpy_add (d q : ℕ) (x y : KoszulMod.{u} d q) :
    htpy d q (x + y) = htpy d q x + htpy d q y := by
  classical
  refine congr_arg KoszulMod.mk <|
    Finsupp.sum_add_index' (fun p => by
      by_cases h1 : (phiCoords p.1.1).Nonempty
      · rw [dif_pos h1]
        by_cases h2 : (phiCoords p.1.1).min' h1 ∈ p.1.2
        · rw [dif_pos h2]
        · rw [dif_neg h2]; exact Finsupp.single_zero _
      · rw [dif_neg h1])
    (fun p _ _ => ?_)
  by_cases hne : (phiCoords p.1.1).Nonempty
  · rw [dif_pos hne, dif_pos hne, dif_pos hne]
    by_cases hj : (phiCoords p.1.1).min' hne ∈ p.1.2
    · rw [dif_pos hj, dif_pos hj, dif_pos hj, add_zero]
    · rw [dif_neg hj, dif_neg hj, dif_neg hj]; exact Finsupp.single_add _ _ _
  · rw [dif_neg hne, dif_neg hne, dif_neg hne, add_zero]

/-- Contracting homotopy identity `diff (htpy x) + htpy (diff x) = x` for every `q ≥ 1`. -/
lemma diff_htpy_add_htpy_diff (d q : ℕ) (x : KoszulMod.{u} d (q + 1)) :
    diff d (q + 1) (htpy d (q + 1) x) + htpy d q (diff d q x) = x := by
  classical
  have hsingle : ∀ (p : KoszulBasis.{u} d (q + 1)) (c : BaseField.{u} d),
      diff d (q + 1) (htpy d (q + 1) ⟨Finsupp.single p c⟩) +
        htpy d q (diff d q ⟨Finsupp.single p c⟩) = ⟨Finsupp.single p c⟩ := by
    intro p c
    have hne : (phiCoords p.1.1).Nonempty := by
      have hpos : 0 < p.1.2.card := by rw [p.2.1]; omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, p.2.2 hj⟩
    let j₀ := (phiCoords p.1.1).min' hne
    have hhtpy_sum : ∀ {α : Type _} (t : Finset α) (g : α → KoszulBasis.{u} d q),
        (htpy d q ⟨∑ a ∈ t, Finsupp.single (g a) c⟩).val =
          ∑ a ∈ t, (htpy d q ⟨Finsupp.single (g a) c⟩).val :=
      fun t g => Finset.induction_on t (by
        rw [Finset.sum_empty, Finset.sum_empty]
        change (htpy d q ⟨0⟩).val = 0
        dsimp only [htpy]
        exact Finsupp.sum_zero_index) fun a t hat ih => by
        rw [Finset.sum_insert hat]
        change (htpy d q (⟨Finsupp.single (g a) c⟩ + ⟨∑ b ∈ t, Finsupp.single (g b) c⟩)).val = _
        rw [htpy_add, Finset.sum_insert hat]
        exact congr_arg (_ + ·) ih
    have hdiff_s : ∀ {m : ℕ} (p₀ : KoszulBasis.{u} d (m + 1)) (c₀ : BaseField.{u} d),
        (diff d m ⟨Finsupp.single p₀ c₀⟩).val =
          ∑ j ∈ p₀.1.2.attach, Finsupp.single (⟨(p₀.1.1, p₀.1.2.erase j.1),
            by rw [Finset.card_erase_of_mem j.2, p₀.2.1]; rfl,
            Finset.Subset.trans (Finset.erase_subset j.1 p₀.1.2) p₀.2.2⟩ : KoszulBasis d m) c₀ :=
      fun {m} p₀ c₀ => @Finsupp.sum_single_index _ _ _ _ _ p₀ c₀
        (fun p' (c' : BaseField.{u} d) => ∑ j ∈ p'.1.2.attach,
          Finsupp.single (⟨(p'.1.1, p'.1.2.erase j.1),
            by rw [Finset.card_erase_of_mem j.2, p'.2.1]; rfl,
            Finset.Subset.trans (Finset.erase_subset j.1 p'.1.2) p'.2.2⟩ : KoszulBasis d m) c')
        (Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)
    have hhtpy_s : ∀ {m : ℕ} (p₀ : KoszulBasis.{u} d m) (c₀ : BaseField.{u} d)
        (h0 : (phiCoords p₀.1.1).Nonempty),
        (htpy d m ⟨Finsupp.single p₀ c₀⟩).val =
          if hm : (phiCoords p₀.1.1).min' h0 ∈ p₀.1.2 then 0
          else Finsupp.single ⟨(p₀.1.1, insert ((phiCoords p₀.1.1).min' h0) p₀.1.2),
            by rw [Finset.card_insert_of_notMem hm, p₀.2.1],
            Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ h0, p₀.2.2⟩⟩ c₀ := by
      intro m p₀ c₀ h0
      dsimp only [htpy]
      rw [Finsupp.sum_single_index (by
        by_cases h1 : (phiCoords p₀.1.1).Nonempty
        · rw [dif_pos h1]
          by_cases h2 : (phiCoords p₀.1.1).min' h1 ∈ p₀.1.2
          · rw [dif_pos h2]
          · rw [dif_neg h2]; exact Finsupp.single_zero _
        · rw [dif_neg h1]), dif_pos h0]
    let gErase : { j // j ∈ p.1.2 } → KoszulBasis.{u} d q := fun j =>
      ⟨(p.1.1, p.1.2.erase j.1),
        by rw [Finset.card_erase_of_mem j.2, p.2.1]; rfl,
        Finset.Subset.trans (Finset.erase_subset j.1 p.1.2) p.2.2⟩
    have hdiff1 : (diff d q ⟨Finsupp.single p c⟩).val =
        ∑ j ∈ p.1.2.attach, Finsupp.single (gErase j) c := hdiff_s p c
    apply congr_arg KoszulMod.mk
    change (diff d (q + 1) (htpy d (q + 1) ⟨Finsupp.single p c⟩)).val +
      (htpy d q ⟨(diff d q ⟨Finsupp.single p c⟩).val⟩).val = Finsupp.single p c
    by_cases hj : j₀ ∈ p.1.2
    · have hh1 : htpy d (q + 1) ⟨Finsupp.single p c⟩ = 0 := congr_arg KoszulMod.mk <|
        (hhtpy_s p c hne).trans (dif_pos hj)
      rw [hh1, map_zero]
      change 0 + (htpy d q ⟨(diff d q ⟨Finsupp.single p c⟩).val⟩).val = _
      rw [zero_add, hdiff1, hhtpy_sum p.1.2.attach gErase, Finset.sum_eq_single ⟨j₀, hj⟩]
      · rw [hhtpy_s (gErase ⟨j₀, hj⟩) c hne, dif_neg (Finset.notMem_erase j₀ p.1.2)]
        congr 1; exact Subtype.ext (Prod.ext rfl (Finset.insert_erase hj))
      · intro j _ hne_j
        have hmem : j₀ ∈ p.1.2.erase j.1 :=
          Finset.mem_erase.mpr ⟨fun he => hne_j (Subtype.ext he.symm), hj⟩
        rw [hhtpy_s (gErase j) c hne, dif_pos hmem]
      · intro hnot; exact (hnot (Finset.mem_attach _ ⟨j₀, hj⟩)).elim
    · have hh1 : htpy d (q + 1) ⟨Finsupp.single p c⟩ =
          ⟨Finsupp.single ⟨(p.1.1, insert j₀ p.1.2),
            by rw [Finset.card_insert_of_notMem hj, p.2.1],
            Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne, p.2.2⟩⟩ c⟩ :=
        congr_arg KoszulMod.mk <| (hhtpy_s p c hne).trans (dif_neg hj)
      rw [hh1]
      have hd1' : (diff d (q + 1) ⟨Finsupp.single ⟨(p.1.1, insert j₀ p.1.2),
            by rw [Finset.card_insert_of_notMem hj, p.2.1],
            Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne, p.2.2⟩⟩ c⟩).val =
          Finsupp.single p c + ∑ j ∈ p.1.2.attach,
            Finsupp.single ⟨(p.1.1, insert j₀ (p.1.2.erase j.1)),
              by rw [Finset.card_insert_of_notMem (fun hm => hj (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem j.2, p.2.1]; omega,
              Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne,
                Finset.Subset.trans (Finset.erase_subset _ _) p.2.2⟩⟩ c := by
        refine (hdiff_s _ c).trans ?_
        let f : Fin (d + 1) → (KoszulBasis.{u} d (q + 1) →₀ BaseField.{u} d) := fun k =>
          if hk : k ∈ insert j₀ p.1.2 then
            Finsupp.single ⟨(p.1.1, (insert j₀ p.1.2).erase k),
              by rw [Finset.card_erase_of_mem hk, Finset.card_insert_of_notMem hj, p.2.1]; rfl,
              Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne, p.2.2⟩)⟩ c
          else 0
        have heq_f : ∑ k ∈ (insert j₀ p.1.2).attach,
            Finsupp.single (⟨(p.1.1, (insert j₀ p.1.2).erase k.1),
              by rw [Finset.card_erase_of_mem k.2, Finset.card_insert_of_notMem hj, p.2.1]; rfl,
              Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne, p.2.2⟩)⟩ :
              KoszulBasis d (q + 1)) c = ∑ k ∈ insert j₀ p.1.2, f k := by
          rw [← Finset.sum_attach (insert j₀ p.1.2)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfk : f k.1 = Finsupp.single (⟨(p.1.1, (insert j₀ p.1.2).erase k.1),
              by rw [Finset.card_erase_of_mem k.2, Finset.card_insert_of_notMem hj, p.2.1]; rfl,
              Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne, p.2.2⟩)⟩ :
              KoszulBasis d (q + 1)) c := dif_pos k.2
          exact hfk.symm
        rw [heq_f, Finset.sum_insert hj]
        congr 1
        · dsimp only [f]; rw [dif_pos (Finset.mem_insert_self j₀ p.1.2)]
          congr 1; apply Subtype.ext; exact Prod.ext rfl (Finset.erase_insert hj)
        · rw [← Finset.sum_attach p.1.2]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [f]; rw [dif_pos (Finset.mem_insert_of_mem j.2)]
          congr 1; apply Subtype.ext
          exact Prod.ext rfl (Finset.erase_insert_of_ne (fun he => hj (he ▸ j.2)))
      have hh2 : (htpy d q ⟨(diff d q ⟨Finsupp.single p c⟩).val⟩).val =
          ∑ j ∈ p.1.2.attach,
            Finsupp.single ⟨(p.1.1, insert j₀ (p.1.2.erase j.1)),
              by rw [Finset.card_insert_of_notMem (fun hm => hj (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem j.2, p.2.1]; omega,
              Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ hne,
                Finset.Subset.trans (Finset.erase_subset _ _) p.2.2⟩⟩ c := by
        rw [hdiff1, hhtpy_sum p.1.2.attach gErase]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hhtpy_s (gErase j) c hne, dif_neg (fun hm => hj (Finset.mem_of_mem_erase hm))]
      rw [hd1', hh2, add_assoc]
      have hself : ∀ v : KoszulBasis.{u} d (q + 1) →₀ BaseField.{u} d, v + v = 0 := fun v => by
        ext k; exact baseField_add_self (v k)
      rw [hself, add_zero]
  rcases x with ⟨xv⟩
  refine Finsupp.induction xv (by
    have h0 : htpy d (q + 1) 0 = 0 := congr_arg KoszulMod.mk Finsupp.sum_zero_index
    have h0' : htpy d q 0 = 0 := congr_arg KoszulMod.mk Finsupp.sum_zero_index
    change diff d (q + 1) (htpy d (q + 1) 0) + htpy d q (diff d q 0) = 0
    rw [h0, map_zero, map_zero, h0', add_zero]) fun p c f _ _ ih => ?_
  change diff d (q + 1) (htpy d (q + 1) (⟨Finsupp.single p c⟩ + ⟨f⟩)) +
    htpy d q (diff d q (⟨Finsupp.single p c⟩ + ⟨f⟩)) = ⟨Finsupp.single p c⟩ + ⟨f⟩
  rw [htpy_add, map_add, map_add, htpy_add]
  calc diff d (q + 1) (htpy d (q + 1) ⟨Finsupp.single p c⟩) +
        diff d (q + 1) (htpy d (q + 1) ⟨f⟩) +
        (htpy d q (diff d q ⟨Finsupp.single p c⟩) + htpy d q (diff d q ⟨f⟩))
      = (diff d (q + 1) (htpy d (q + 1) ⟨Finsupp.single p c⟩) +
          htpy d q (diff d q ⟨Finsupp.single p c⟩)) +
        (diff d (q + 1) (htpy d (q + 1) ⟨f⟩) + htpy d q (diff d q ⟨f⟩)) := by abel
    _ = ⟨Finsupp.single p c⟩ + ⟨f⟩ := by rw [hsingle, ih]

lemma exact_diff (d q : ℕ) :
    LinearMap.range (diff.{u} d (q + 1)) = LinearMap.ker (diff.{u} d q) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨fun ⟨y, hy⟩ => hy ▸ diff_comp_diff d q y, fun hx => ⟨htpy d (q + 1) x, ?_⟩⟩
  have h := diff_htpy_add_htpy_diff d q x
  have hh0 : htpy d q (0 : KoszulMod.{u} d q) = 0 :=
    congr_arg KoszulMod.mk Finsupp.sum_zero_index
  rwa [hx, hh0, add_zero] at h

lemma diff_top_injective (d : ℕ) : Function.Injective (diff.{u} d d) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : htpy d (d + 1) x = 0 := by
    apply congr_arg KoszulMod.mk
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p.1.2 = Finset.univ := Finset.eq_univ_of_card p.1.2 (p.2.1.trans (by simp))
    dsimp only
    split_ifs with hne hj
    · rfl
    · exact (hj (hp ▸ Finset.mem_univ _)).elim
    · rfl
  have h := diff_htpy_add_htpy_diff d d x
  have hh0 : htpy d d (0 : KoszulMod.{u} d d) = 0 :=
    congr_arg KoszulMod.mk Finsupp.sum_zero_index
  rw [h0, map_zero, zero_add, hx, hh0] at h
  exact h.symm

lemma range_diff_zero (d : ℕ) (x : KoszulMod.{u} d 0) :
    x ∈ LinearMap.range (diff.{u} d 0) ↔
      ∀ p ∈ x.val.support, (phiCoords p.1.1).Nonempty := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ p hp
    obtain ⟨p', _, hp'⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hp)
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hp'
    obtain ⟨j, _, hne_j⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    have hj := Finsupp.mem_support_iff.mpr hne_j
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    have h1 : p'.1.1 = p.1.1 := (congr_arg (fun z : KoszulBasis d 0 => z.1.1) heq).symm
    exact ⟨j.1, h1 ▸ p'.2.2 j.2⟩
  · intro hall
    refine ⟨htpy d 0 x, ?_⟩
    apply congr_arg KoszulMod.mk
    change (htpy d 0 x).val.sum (fun p' (c' : BaseField.{u} d) =>
      ∑ j ∈ p'.1.2.attach, Finsupp.single (⟨(p'.1.1, p'.1.2.erase j.1),
        by rw [Finset.card_erase_of_mem j.2, p'.2.1],
        Finset.Subset.trans (Finset.erase_subset j.1 p'.1.2) p'.2.2⟩ : KoszulBasis d 0) c') =
      x.val
    dsimp only [htpy]
    rw [Finsupp.sum_sum_index
      (fun _ => Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)
      (fun _ _ _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finsupp.single_add _ _ _)]
    conv_rhs => rw [← Finsupp.sum_single x.val]
    refine Finsupp.sum_congr fun p hp => ?_
    have hne := hall p hp
    have hemp : p.1.2 = ∅ := Finset.card_eq_zero.mp p.2.1
    rw [dif_pos hne]
    have hnot : (phiCoords p.1.1).min' hne ∉ p.1.2 := by rw [hemp]; exact Finset.notMem_empty _
    rw [dif_neg hnot]
    refine (@Finsupp.sum_single_index _ _ _ _ _ _ (x.val p)
      (fun (p' : KoszulBasis.{u} d 1) (c' : BaseField.{u} d) =>
        ∑ j ∈ p'.1.2.attach, Finsupp.single (⟨(p'.1.1, p'.1.2.erase j.1),
          by rw [Finset.card_erase_of_mem j.2, p'.2.1],
          Finset.Subset.trans (Finset.erase_subset j.1 p'.1.2) p'.2.2⟩ : KoszulBasis d 0) c')
      (Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)).trans ?_
    let j₀ := (phiCoords p.1.1).min' hne
    have hsing : insert j₀ p.1.2 = {j₀} := by rw [hemp]; rfl
    have hatt : (insert j₀ p.1.2).attach =
        {⟨j₀, Finset.mem_insert_self j₀ p.1.2⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (hsing ▸ hk)
    rw [hatt, Finset.sum_singleton]
    congr 1; exact Subtype.ext (Prod.ext rfl (Finset.erase_insert hnot))

/-- By Kuratowski's free-set theorem, `diff d d : Q_{d+1} →ₗ[Ad d] Q_d` has no `Ad d`-linear
retraction. -/
lemma diff_top_not_split (d : ℕ) :
    ¬ ∃ s : KoszulMod.{u} d d →ₗ[Ad.{u} d] KoszulMod.{u} d (d + 1),
        s.comp (diff.{u} d d) = LinearMap.id := by
  classical
  rintro ⟨s, hs⟩
  let Ω : Fin (d + 1) → Type u := fun j => AlephSet.{u} j.val
  let topTuple : (∀ j : Fin (d + 1), Ω j) → TupleBasis.{u} (d + 1) :=
    fun α j => some (0, Sum.inr (α j))
  let topKB : (∀ j : Fin (d + 1), Ω j) → KoszulBasis.{u} d (d + 1) :=
    fun α => ⟨(topTuple α, Finset.univ), by simp, fun j _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  let topElem : (∀ j : Fin (d + 1), Ω j) → KoszulMod.{u} d (d + 1) :=
    fun α => ⟨Finsupp.single (topKB α) 1⟩
  let faceTuple : ∀ (j : Fin (d + 1)),
      (∀ i : {i : Fin (d + 1) // i ≠ j}, Ω i.val) → TupleBasis.{u} (d + 1) :=
    fun j β i => if h : i = j then none else some (0, Sum.inr (β ⟨i, h⟩))
  let faceKB : ∀ (j : Fin (d + 1)),
      (∀ i : {i : Fin (d + 1) // i ≠ j}, Ω i.val) → KoszulBasis.{u} d d :=
    fun j β => ⟨(faceTuple j β, Finset.univ.erase j),
      by rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp,
      fun i hi => by
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [faceTuple, hne, isPhiFactor]⟩⟩
  let faceElem : ∀ (j : Fin (d + 1)),
      (∀ i : {i : Fin (d + 1) // i ≠ j}, Ω i.val) → KoszulMod.{u} d d :=
    fun j β => ⟨Finsupp.single (faceKB j β) 1⟩
  let Pj : ∀ (j : Fin (d + 1)), Ω j → Ad.{u} d := fun j a =>
    AlgR.single (fun i => if h : i = j then some (0, Sum.inr (h ▸ a)) else none) 1
  have hPj_face : ∀ (α : ∀ i : Fin (d + 1), Ω i) (j : Fin (d + 1)),
      Pj j (α j) • faceElem j (fun i => α i.val) =
        ⟨Finsupp.single ⟨(topTuple α, Finset.univ.erase j),
          by rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp,
          fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ 1⟩ := by
    intro α j
    apply congr_arg KoszulMod.mk
    change (Finsupp.single _ 1).sum _ = _
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_mul]
    congr 1
    · apply Subtype.ext; refine Prod.ext ?_ rfl
      funext i
      change (factorMul.{u} (Nat.le_of_lt_succ i.2)
        (if h : i = j then some (0, Sum.inr (h ▸ α j)) else none)
        (faceTuple j (fun k => α k.val) i)).2 = topTuple α i
      by_cases h : i = j
      · subst h; simp [faceTuple, topTuple, factorMul]
      · simp [h, faceTuple, topTuple, factorMul]
    · refine Finset.prod_eq_one fun i _ => ?_
      change (factorMul.{u} (Nat.le_of_lt_succ i.2)
        (if h : i = j then some (0, Sum.inr (h ▸ α j)) else none)
        (faceTuple j (fun k => α k.val) i)).1 = 1
      by_cases h : i = j
      · subst h; simp [faceTuple, factorMul]
      · simp [h, faceTuple, factorMul]
  have hdiff_top : ∀ α : ∀ i : Fin (d + 1), Ω i,
      diff d d (topElem α) = ∑ j : Fin (d + 1), Pj j (α j) • faceElem j (fun i => α i.val) := by
    intro α
    apply congr_arg KoszulMod.mk
    have hd : (diff d d (topElem α)).val =
        ∑ j : Fin (d + 1), Finsupp.single (⟨(topTuple α, Finset.univ.erase j),
          by rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp,
          fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ : KoszulBasis d d) 1 := by
      dsimp only [diff, topElem, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (Finset.sum_eq_zero fun _ _ => Finsupp.single_zero _)]
      exact Finset.sum_attach Finset.univ fun j => Finsupp.single
        (⟨(topTuple α, Finset.univ.erase j),
          by rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp,
          fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ : KoszulBasis d d) 1
    refine hd.trans ?_
    have hv : ∀ t : Finset (Fin (d + 1)),
        (∑ j ∈ t, Pj j (α j) • faceElem j (fun i => α i.val)).val =
        ∑ j ∈ t, (Pj j (α j) • faceElem j (fun i => α i.val)).val :=
      fun s_ind => Finset.induction_on s_ind rfl fun j t hjt ih => by
        rw [Finset.sum_insert hjt, Finset.sum_insert hjt]; exact congr_arg (_ + ·) ih
    exact (Finset.sum_congr rfl fun j _ =>
      (congr_arg KoszulMod.val (hPj_face α j)).symm).trans (hv Finset.univ).symm
  let getIdxJ : KoszulBasis.{u} d (d + 1) → ∀ j : Fin (d + 1), Ω j :=
    fun p j => getPhiIdx (p.1.1 j) (by
      have hp : p.1.2 = Finset.univ := Finset.eq_univ_of_card p.1.2 (p.2.1.trans (by simp))
      exact (Finset.mem_filter.mp (p.2.2 (hp ▸ Finset.mem_univ j))).2)
  let F : ∀ j : Fin (d + 1),
      (∀ i : {i : Fin (d + 1) // i ≠ j}, Ω i.val) → Finset (Ω j) :=
    fun j β => (s (faceElem j β)).val.support.image (fun p => getIdxJ p j)
  obtain ⟨α, hα⟩ := kuratowski_free_tuple d Ω (fun j => (mk_alephSet j.val).ge) F
  have hlhs : (s (diff d d (topElem α))).val (topKB α) = 1 := by
    have h1 : s (diff d d (topElem α)) = topElem α := LinearMap.congr_fun hs (topElem α)
    rw [h1]; exact Finsupp.single_eq_same
  have hrhs : (s (diff d d (topElem α))).val (topKB α) = 0 := by
    rw [hdiff_top α, map_sum]
    have hv : ∀ t : Finset (Fin (d + 1)),
        (∑ j ∈ t, s (Pj j (α j) • faceElem j (fun i => α i.val))).val (topKB α) =
        ∑ j ∈ t, (s (Pj j (α j) • faceElem j (fun i => α i.val))).val (topKB α) :=
      fun s_ind => Finset.induction_on s_ind rfl fun j t hjt ih => by
        rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
        change (s _).val (topKB α) + (∑ k ∈ t, s _).val (topKB α) = _
        rw [ih]
    rw [hv Finset.univ]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    let y := s (faceElem j (fun i => α i.val))
    by_contra hnz
    have hmem : topKB α ∈ (Pj j (α j) • y).val.support := Finsupp.mem_support_iff.mpr hnz
    obtain ⟨b', _, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hmem)
    obtain ⟨p, hp, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h1)
    have heq : mulKB b' p = topKB α :=
      (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)).symm
    have hidx : getIdxJ p j = α j := by
      have hgm := getPhiIdx_mul (by omega : j.val ≤ d) (b' j) (p.1.1 j) (by
        have hp' : p.1.2 = Finset.univ := Finset.eq_univ_of_card p.1.2 (p.2.1.trans (by simp))
        exact (Finset.mem_filter.mp (p.2.2 (hp' ▸ Finset.mem_univ j))).2)
      have htop_j : tupleMulBasis (le_refl (d + 1)) b' p.1.1 j = some (0, Sum.inr (α j)) :=
        congr_fun (congr_arg (fun z => z.1.1) heq) j
      change getPhiIdx (p.1.1 j) _ = α j
      rw [← hgm]
      have hget : ∀ hpf : isPhiFactor (tupleMulBasis (le_refl (d + 1)) b' p.1.1 j) = true,
          getPhiIdx (tupleMulBasis (le_refl (d + 1)) b' p.1.1 j) hpf = α j := by
        rw [htop_j]; intro _; rfl
      exact hget _
    exact hα j (Finset.mem_image.mpr ⟨p, hp, hidx⟩)
  exact one_ne_zero (hlhs.symm.trans hrhs)

end KoszulMod

/-- Exact equality `leftGlobalDim (Ad d) = d + 1` in pure ZFC for every `d : ℕ`. -/
lemma leftGlobalDim_Ad (d : ℕ) :
    Mathoverflow495331.leftGlobalDim.{u} (Ad.{u} d) = ((d + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (leftGlobalDim_Ad_le d) ?_
  let A := Ad.{u} d
  have _ : ∀ q : ℕ, Module.Projective A (KoszulMod.{u} d q) := KoszulMod.projective d
  let C : ℕ → Type u := fun q => KoszulMod.{u} d q ⧸ LinearMap.range (KoszulMod.diff.{u} d q)
  have hstep : ∀ (t : ℕ), t ≤ d →
      @Nontrivial (@Ext.{u} (ModuleCat.{u} A) _ _ (modHasExt A)
        (ModuleCat.of A (KoszulMod.{u} d (d - t) ⧸
          LinearMap.range (KoszulMod.diff.{u} d (d - t))))
        (ModuleCat.of A (KoszulMod.{u} d (d + 1))) (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_add]
      let R := LinearMap.range (KoszulMod.diff.{u} d d)
      exact nontrivial_ext_one_of_nonsplit (KoszulMod.diff.{u} d d) R.mkQ
        (KoszulMod.diff_top_injective d) (Submodule.mkQ_surjective R)
        (Submodule.ker_mkQ R).symm (KoszulMod.diff_top_not_split d)
    | succ t ih =>
      intro htd
      have hnt_prev := ih (by omega)
      let q := d - (t + 1)
      have hq_succ : d - t = q + 1 := by omega
      rw [hq_succ] at hnt_prev
      let Rq := LinearMap.range (KoszulMod.diff.{u} d q)
      let Rq1 := LinearMap.range (KoszulMod.diff.{u} d (q + 1))
      let f : (KoszulMod.{u} d (q + 1) ⧸ Rq1) →ₗ[A] KoszulMod.{u} d q :=
        Submodule.liftQ Rq1 (KoszulMod.diff.{u} d q) (KoszulMod.exact_diff d q).le
      have hf_inj : Function.Injective f :=
        LinearMap.ker_eq_bot.mp
          (by rw [Submodule.ker_liftQ, ← KoszulMod.exact_diff d q, Submodule.mkQ_map_self])
      have hf_range : LinearMap.range f = Rq := Submodule.range_liftQ _ _ _
      have hres := nontrivial_ext_succ_of_ses_proj f Rq.mkQ hf_inj (Submodule.mkQ_surjective Rq)
        (hf_range.trans (Submodule.ker_mkQ Rq).symm) (Nat.succ_pos t) hnt_prev
      rwa [Nat.add_comm 1 (t + 1)] at hres
  have htop := hstep d (le_refl d)
  exact le_leftGlobalDim_of_nontrivial _ _ (d + 1) htop

/-! #### Sharp ZFC cardinality `#(Ad d) = ℵ_d` -/

lemma mk_Ad (d : ℕ) : #(Ad.{u} d) = Cardinal.aleph.{u} (d : Ordinal) := by
  have hinf : Cardinal.aleph0.{u} ≤ Cardinal.aleph.{u} (d : Ordinal) := aleph0_le_aleph_nat d
  have hne0 : Cardinal.aleph.{u} (d : Ordinal) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hinf)
  have hge : Cardinal.aleph.{u} (d : Ordinal) ≤ #(Ad.{u} d) := by
    let emb : AlephSet.{u} d ↪ Ad.{u} d :=
      { toFun := fun a => AlgR.single
          (fun j => if h : j = Fin.last d then some (0, Sum.inr (cast (by rw [h]; rfl) a))
            else none) 1
        inj' := fun a₁ a₂ heq => by
          have hsupp : ∀ a : AlephSet.{u} d,
              (AlgR.single (hr := le_refl (d + 1))
                (fun j : Fin (d + 1) => if h : j = Fin.last d then
                  some (0, Sum.inr (cast (by rw [h]; rfl) a)) else none) 1).val
                (fun j : Fin (d + 1) => if h : j = Fin.last d then
                  some (0, Sum.inr (cast (by rw [h]; rfl) a)) else none) = 1 :=
            fun _ => Finsupp.single_eq_same
          have h1 : (AlgR.single (hr := le_refl (d + 1))
              (fun j : Fin (d + 1) => if h : j = Fin.last d then
                some (0, Sum.inr (cast (by rw [h]; rfl) a₂)) else none) 1).val
              (fun j : Fin (d + 1) => if h : j = Fin.last d then
                some (0, Sum.inr (cast (by rw [h]; rfl) a₁)) else none) = 1 :=
            (congr_arg (fun z : Ad.{u} d => z.val _) heq.symm).trans (hsupp a₁)
          by_cases ha : a₁ = a₂
          · exact ha
          · have hfn : (fun j : Fin (d + 1) => if h : j = Fin.last d then
                some (0, Sum.inr (cast (by rw [h]; rfl) a₂)) else (none : FactorBasis j.val)) ≠
              (fun j : Fin (d + 1) => if h : j = Fin.last d then
                some (0, Sum.inr (cast (by rw [h]; rfl) a₁)) else none) := by
              intro hf
              have hl := congr_fun hf (Fin.last d)
              simp only [↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq,
                true_and] at hl
              exact ha hl.symm
            rw [show (AlgR.single (hr := le_refl (d + 1))
              (fun j : Fin (d + 1) => if h : j = Fin.last d then
                some (0, Sum.inr (cast (by rw [h]; rfl) a₂)) else none) 1).val
              (fun j : Fin (d + 1) => if h : j = Fin.last d then
                some (0, Sum.inr (cast (by rw [h]; rfl) a₁)) else none) = 0 from
              Finsupp.single_eq_of_ne (Ne.symm hfn)] at h1
            exact (one_ne_zero h1.symm).elim }
    rw [← mk_alephSet d]
    exact Cardinal.mk_le_of_injective emb.injective
  have hfin_le : ∀ {α : Type u}, #α ≤ Cardinal.aleph.{u} (d : Ordinal) →
      ∀ {β : Type u} [Zero β], #β ≤ Cardinal.aleph.{u} (d : Ordinal) →
        #(α →₀ β) ≤ Cardinal.aleph.{u} (d : Ordinal) := by
    classical
    intro α hα β _ hβ
    let κ := Cardinal.aleph.{u} (d : Ordinal)
    have hpair : #(α × β) ≤ κ := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      calc #α * #β ≤ κ * κ := mul_le_mul' hα hβ
        _ = κ := Cardinal.mul_eq_self hinf
    let toList : (α →₀ β) → { s : Finset (α × β) // True } :=
      fun f => ⟨f.support.image fun a => (a, f a), trivial⟩
    have hinj : Function.Injective toList := by
      intro f₁ f₂ h
      have hs : f₁.support.image (fun a => (a, f₁ a)) =
          f₂.support.image (fun a => (a, f₂ a)) := congr_arg Subtype.val h
      ext a
      by_cases h1 : a ∈ f₁.support
      · have hm : (a, f₁ a) ∈ f₂.support.image (fun x => (x, f₂ x)) :=
          hs ▸ Finset.mem_image_of_mem _ h1
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        have hxa : x = a := (Prod.mk.inj hx).1
        subst hxa
        exact (Prod.mk.inj hx).2.symm
      · by_cases h2 : a ∈ f₂.support
        · have hm : (a, f₂ a) ∈ f₁.support.image (fun x => (x, f₁ x)) :=
            hs.symm ▸ Finset.mem_image_of_mem _ h2
          obtain ⟨x, hx1, hx⟩ := Finset.mem_image.mp hm
          exact (h1 ((Prod.mk.inj hx).1 ▸ hx1)).elim
        · rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    have hfinset : ∀ {γ : Type u}, #γ ≤ κ → #(Finset γ) ≤ κ := by
      intro γ hγ
      let byCard : Finset γ → Σ n : ℕ, (Fin n → γ) := fun s =>
        ⟨Fintype.card s, fun i => ((Fintype.equivFin s).symm i).1⟩
      have hbc_inj : Function.Injective byCard := by
        have hsig : ∀ {p₁ p₂ : Σ n : ℕ, (Fin n → γ)} (hp : p₁ = p₂) (k : Fin p₁.1),
            p₁.2 k = p₂.2 (Fin.cast (congr_arg Sigma.fst hp) k) := by
          rintro _ _ rfl _; rfl
        intro s₁ s₂ h
        ext x
        constructor
        · intro hx
          let i := Fintype.equivFin s₁ ⟨x, hx⟩
          have hi : (byCard s₁).2 i = x :=
            congr_arg Subtype.val ((Fintype.equivFin s₁).symm_apply_apply ⟨x, hx⟩)
          rw [← hi, hsig h i]; exact ((Fintype.equivFin s₂).symm _).2
        · intro hx
          let i := Fintype.equivFin s₂ ⟨x, hx⟩
          have hi : (byCard s₂).2 i = x :=
            congr_arg Subtype.val ((Fintype.equivFin s₂).symm_apply_apply ⟨x, hx⟩)
          rw [← hi, hsig h.symm i]; exact ((Fintype.equivFin s₁).symm _).2
      have hpow : ∀ n : ℕ, #(Fin n → γ) ≤ κ := by
        intro n
        induction n with
        | zero =>
          rw [Cardinal.mk_eq_one (Fin 0 → γ)]
          exact le_trans (by norm_num) hinf
        | succ n ihn =>
          let eqp : (Fin (n + 1) → γ) ≃ γ × (Fin n → γ) :=
            (Fin.snocEquiv fun _ : Fin (n + 1) => γ).symm
          rw [Cardinal.mk_congr eqp, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          exact le_trans (mul_le_mul' hγ ihn) (Cardinal.mul_eq_self hinf).le
      refine le_trans (Cardinal.mk_le_of_injective hbc_inj) ?_
      rw [Cardinal.mk_sigma]
      refine le_trans (Cardinal.sum_le_sum _ (fun _ : ℕ => κ) hpow) ?_
      rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      exact le_trans (mul_le_mul_left hinf _) (Cardinal.mul_eq_self hinf).le
    refine le_trans (Cardinal.mk_le_of_injective hinj) ?_
    have heqv : { _s : Finset (α × β) // True } ≃ Finset (α × β) :=
      Equiv.subtypeUnivEquiv fun _ => trivial
    rw [Cardinal.mk_congr heqv]
    exact hfinset hpair
  let κ := Cardinal.aleph.{u} (d : Ordinal)
  have hnat_u : #(ULift.{u} ℕ) ≤ κ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]; exact hinf
  have hexp : #(AlephSet.{u} d →₀ ℕ) ≤ κ := by
    let up : (AlephSet.{u} d →₀ ℕ) → (AlephSet.{u} d →₀ ULift.{u} ℕ) :=
      fun f => { support := f.support
                 toFun := fun a => ULift.up (f a)
                 mem_support_toFun := fun a => by
                   simp only [Finsupp.mem_support_iff, ne_eq]
                   exact ⟨fun h hz => h (congr_arg ULift.down hz),
                     fun h hz => h (congr_arg ULift.up hz)⟩ }
    have hup_inj : Function.Injective up := fun f₁ f₂ h =>
      Finsupp.ext fun a => congr_arg ULift.down (DFunLike.congr_fun h a)
    exact le_trans (Cardinal.mk_le_of_injective hup_inj)
      (hfin_le (mk_alephSet d).le hnat_u)
  have hz2 : #(ULift.{u} (ZMod 2)) ≤ κ := by
    rw [Cardinal.mk_uLift]
    refine le_trans ?_ hinf
    rw [← Cardinal.lift_aleph0.{u, 0}, Cardinal.lift_le]
    exact le_of_lt (Cardinal.lt_aleph0_of_finite (ZMod 2))
  have hmv : #(MvPolynomial (AlephSet.{u} d) (ZMod 2)) ≤ κ := by
    let up : MvPolynomial (AlephSet.{u} d) (ZMod 2) →
        ((AlephSet.{u} d →₀ ℕ) →₀ ULift.{u} (ZMod 2)) :=
      fun p => { support := p.support
                 toFun := fun m => ULift.up (MvPolynomial.coeff m p)
                 mem_support_toFun := fun m => by
                   rw [MvPolynomial.mem_support_iff, ne_eq]
                   exact ⟨fun h hz => h (congr_arg ULift.down hz),
                     fun h hz => h (congr_arg ULift.up hz)⟩ }
    have hup_mv : Function.Injective up := fun p₁ p₂ h =>
      MvPolynomial.ext p₁ p₂ fun m => congr_arg ULift.down (Finsupp.ext_iff.mp h m)
    exact le_trans (Cardinal.mk_le_of_injective hup_mv) (hfin_le hexp hz2)
  have hK : #(BaseField.{u} d) ≤ κ := by
    let P := MvPolynomial (AlephSet.{u} d) (ZMod 2)
    let S := nonZeroDivisors P
    have hsurj : Function.Surjective (fun ps : P × S =>
        IsLocalization.mk' (BaseField.{u} d) ps.1 ps.2) :=
      fun z => let ⟨ps, hps⟩ := IsLocalization.surj S z
        ⟨ps, (IsLocalization.eq_mk'_iff_mul_eq.mpr hps).symm⟩
    refine le_trans (Cardinal.mk_le_of_surjective hsurj) ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hS : #S ≤ κ := le_trans (Cardinal.mk_subtype_le _) hmv
    exact le_trans (mul_le_mul' hmv hS) (Cardinal.mul_eq_self hinf).le
  have hFB : ∀ j : Fin (d + 1), #(FactorBasis.{u} j.val) ≤ κ := by
    intro j
    have hAj : #(AlephSet.{u} j.val) ≤ κ := by
      rw [mk_alephSet]
      exact Cardinal.aleph_le_aleph.mpr (Nat.cast_le.mpr (by omega))
    have hFunc : #(FuncBasis.{u} j.val) ≤ κ := by
      rw [Cardinal.mk_sum, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      exact Cardinal.add_le_of_le hinf hinf hAj
    have hProd : #(ℕ × FuncBasis.{u} j.val) ≤ κ := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      exact le_trans (mul_le_mul' hinf hFunc) (Cardinal.mul_eq_self hinf).le
    rw [Cardinal.mk_option]
    exact Cardinal.add_le_of_le hinf hProd (le_trans (by norm_num) hinf)
  have hTB : #(TupleBasis.{u} (d + 1)) ≤ κ := by
    have hpart : ∀ m : ℕ, (hm : m ≤ d + 1) → #(TupleBasis.{u} m) ≤ κ := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [Cardinal.mk_eq_one (TupleBasis.{u} 0)]
        exact le_trans (by norm_num) hinf
      | succ m ihm =>
        intro hm
        let eqv : TupleBasis.{u} (m + 1) ≃ TupleBasis.{u} m × FactorBasis.{u} m :=
          { toFun := fun b => (initTuple b, b (Fin.last m))
            invFun := fun p => snocTuple p.1 p.2
            left_inv := snocTuple_init_last
            right_inv := fun p => Prod.ext (initTuple_snoc p.1 p.2) (last_snoc p.1 p.2) }
        rw [Cardinal.mk_congr eqv, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact le_trans (mul_le_mul' (ihm (by omega)) (hFB ⟨m, hm⟩))
          (Cardinal.mul_eq_self hinf).le
    exact hpart (d + 1) (le_refl (d + 1))
  have hle : #(Ad.{u} d) ≤ κ := by
    have heqv : Ad.{u} d ≃ (TupleBasis.{u} (d + 1) →₀ BaseField.{u} d) :=
      { toFun := AlgR.val, invFun := AlgR.mk, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr heqv]
    exact hfin_le hTB hK
  exact le_antisymm hle hge

end KoszulLowerBound

/-! ### Section 7. The `m = ⊤` ring `Ainf` and product-opposite assembly for all `1 ≤ n ≤ m` -/

section InfiniteAndAssembly

/-- The subdirect product `𝔽_2 · 1 + ⨁_{d : ℕ} Ad d ⊆ ∏_{d : ℕ} Ad d` in `Type u`, a von Neumann
regular ring with `rightGlobalDim = 1` and `leftGlobalDim = ⊤`. -/
def Ainf : Type u :=
  { f : ∀ d : ℕ, Ad.{u} d //
      ∃ c : ZMod 2, { d : ℕ | f d ≠ AlgR.zmodHom c }.Finite }

namespace Ainf

lemma ext {x y : Ainf.{u}} (h : ∀ d, x.1 d = y.1 d) : x = y :=
  Subtype.ext (funext h)

noncomputable instance : Ring Ainf.{u} where
  zero := ⟨fun _ => 0, 0, by simp⟩
  one := ⟨fun _ => 1, 1, by simp⟩
  add x y := ⟨fun d => x.1 d + y.1 d, by
    obtain ⟨cx, hcx⟩ := x.2
    obtain ⟨cy, hcy⟩ := y.2
    refine ⟨cx + cy, (hcx.union hcy).subset fun d hd => ?_⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred, not_or, Classical.not_not] at hnot
    exact hd (by change x.1 d + y.1 d = _; rw [hnot.1, hnot.2, map_add])⟩
  neg x := ⟨fun d => -x.1 d, by
    obtain ⟨cx, hcx⟩ := x.2
    refine ⟨-cx, hcx.subset fun d hd h => hd ?_⟩
    change -x.1 d = _
    rw [h, map_neg]⟩
  sub x y := ⟨fun d => x.1 d - y.1 d, by
    obtain ⟨cx, hcx⟩ := x.2
    obtain ⟨cy, hcy⟩ := y.2
    refine ⟨cx - cy, (hcx.union hcy).subset fun d hd => ?_⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred, not_or, Classical.not_not] at hnot
    exact hd (by change x.1 d - y.1 d = _; rw [hnot.1, hnot.2, map_sub])⟩
  mul x y := ⟨fun d => x.1 d * y.1 d, by
    obtain ⟨cx, hcx⟩ := x.2
    obtain ⟨cy, hcy⟩ := y.2
    refine ⟨cx * cy, (hcx.union hcy).subset fun d hd => ?_⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred, not_or, Classical.not_not] at hnot
    exact hd (by change x.1 d * y.1 d = _; rw [hnot.1, hnot.2, map_mul])⟩
  nsmul n x := ⟨fun d => n • x.1 d, by
    obtain ⟨cx, hcx⟩ := x.2
    exact ⟨n • cx, hcx.subset fun d hd h => hd (by
      change n • x.1 d = _; rw [h, map_nsmul])⟩⟩
  zsmul z x := ⟨fun d => z • x.1 d, by
    obtain ⟨cx, hcx⟩ := x.2
    exact ⟨z • cx, hcx.subset fun d hd h => hd (by
      change z • x.1 d = _; rw [h, map_zsmul])⟩⟩
  add_assoc _ _ _ := ext fun d => add_assoc _ _ _
  zero_add _ := ext fun d => zero_add _
  add_zero _ := ext fun d => add_zero _
  neg_add_cancel _ := ext fun d => neg_add_cancel _
  add_comm _ _ := ext fun d => add_comm _ _
  sub_eq_add_neg _ _ := ext fun d => sub_eq_add_neg _ _
  one_mul _ := ext fun d => one_mul _
  mul_one _ := ext fun d => mul_one _
  zero_mul _ := ext fun d => zero_mul _
  mul_zero _ := ext fun d => mul_zero _
  mul_assoc _ _ _ := ext fun d => mul_assoc _ _ _
  left_distrib _ _ _ := ext fun d => mul_add _ _ _
  right_distrib _ _ _ := ext fun d => add_mul _ _ _
  nsmul_zero _ := ext fun d => zero_nsmul _
  nsmul_succ _ _ := ext fun d => succ_nsmul _ _
  zsmul_zero' _ := ext fun d => zero_zsmul _
  zsmul_succ' _ _ := ext fun d => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun d => SubNegMonoid.zsmul_neg' _ _

/-- Single-coordinate embedding `Ad d → Ainf`. -/
noncomputable def singleCoord (d₀ : ℕ) (a : Ad.{u} d₀) : Ainf.{u} :=
  ⟨fun d => if h : d = d₀ then h ▸ a else 0, 0,
    (Set.finite_singleton d₀).subset fun d hd =>
      Set.mem_singleton_iff.mpr (Classical.byContradiction fun hne =>
        hd (by change (if h : d = d₀ then h ▸ a else 0) = 0; rw [dif_neg hne]))⟩

/-- Central coordinate idempotent `e_{d₀} ∈ Ainf`. -/
noncomputable def coordIdem (d₀ : ℕ) : Ainf.{u} := singleCoord d₀ 1

/-- Coordinate projection `Ainf ↠ Ad d₀`. -/
noncomputable def coordProj (d₀ : ℕ) : Ainf.{u} →+* Ad.{u} d₀ where
  toFun x := x.1 d₀
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma isVNR : Mathoverflow495331.IsVonNeumannRegular Ainf.{u} := by
  classical
  intro x
  obtain ⟨c, hc⟩ := x.2
  have hv : ∀ d : ℕ, ∃ y : Ad.{u} d, x.1 d * y * x.1 d = x.1 d := fun d => isVNR_Ad d (x.1 d)
  choose y hy using hv
  refine ⟨⟨fun d => if x.1 d = AlgR.zmodHom c then AlgR.zmodHom c else y d, c,
    hc.subset fun d hd h => hd (if_pos h)⟩, ext fun d => ?_⟩
  change x.1 d * (if x.1 d = AlgR.zmodHom c then AlgR.zmodHom c else y d) * x.1 d = x.1 d
  split_ifs with h
  · rw [h, ← map_mul, ← map_mul]
    congr 1
    fin_cases c <;> rfl
  · exact hy d

lemma allRightIdealsCountablyGen : AllRightIdealsCountablyGen Ainf.{u} := by
  classical
  intro I
  let Id : ∀ d : ℕ, Submodule (Ad.{u} d)ᵐᵒᵖ (Ad.{u} d)ᵐᵒᵖ := fun d =>
    { carrier := { a | MulOpposite.op (singleCoord d a.unop) ∈ I }
      add_mem' := fun {a b} ha hb => by
        have h : singleCoord d (a + b).unop = singleCoord d a.unop + singleCoord d b.unop :=
          ext fun k => by
            change (if h : k = d then h ▸ (a.unop + b.unop) else 0) =
              (if h : k = d then h ▸ a.unop else 0) + (if h : k = d then h ▸ b.unop else 0)
            by_cases hk : k = d
            · subst hk; simp
            · rw [dif_neg hk, dif_neg hk, dif_neg hk, add_zero]
        change MulOpposite.op (singleCoord d (a + b).unop) ∈ I
        rw [h, MulOpposite.op_add]; exact I.add_mem ha hb
      zero_mem' := by
        have h : singleCoord.{u} d 0 = 0 := ext fun k => by
          change (if h : k = d then h ▸ (0 : Ad.{u} d) else 0) = 0
          by_cases hk : k = d
          · subst hk; simp
          · rw [dif_neg hk]
        change MulOpposite.op (singleCoord.{u} d 0) ∈ I
        rw [h]; exact I.zero_mem
      smul_mem' := fun r {a} ha => by
        have h : singleCoord d (a.unop * r.unop) =
            singleCoord d a.unop * singleCoord d r.unop := ext fun k => by
          change (if h : k = d then h ▸ (a.unop * r.unop) else 0) =
            (if h : k = d then h ▸ a.unop else 0) * (if h : k = d then h ▸ r.unop else 0)
          by_cases hk : k = d
          · subst hk; simp
          · rw [dif_neg hk, dif_neg hk, dif_neg hk, zero_mul]
        change MulOpposite.op (singleCoord d (a.unop * r.unop)) ∈ I
        exact h.symm ▸ I.smul_mem (MulOpposite.op (singleCoord d r.unop)) ha }
  have hcg_d : ∀ d : ℕ, ∃ a : ℕ → (Ad.{u} d)ᵐᵒᵖ,
      (∀ m, a m ∈ Id d) ∧
      ∀ x ∈ Id d, x ∈ Submodule.span (Ad.{u} d)ᵐᵒᵖ (Set.range a) :=
    fun d => allRightIdealsCountablyGen_algR (le_refl (d + 1)) (Id d)
  choose ad had_mem had_span using hcg_d
  have hnonfin_check : (∃ u : Ainf.{u}, MulOpposite.op u ∈ I ∧
      { d : ℕ | u.1 d ≠ 1 }.Finite) ∨
      (∀ u : Ainf.{u}, MulOpposite.op u ∈ I → { d : ℕ | u.1 d ≠ 0 }.Finite) := by
    by_cases hex : ∃ u : Ainf.{u}, MulOpposite.op u ∈ I ∧ { d : ℕ | u.1 d ≠ 1 }.Finite
    · exact Or.inl hex
    · refine Or.inr fun u hu => ?_
      obtain ⟨c, hc⟩ := u.2
      fin_cases c
      · exact hc
      · exfalso; exact hex ⟨u, hu, hc⟩
  let u0 : Ainf.{u} :=
    if hex : ∃ u : Ainf.{u}, MulOpposite.op u ∈ I ∧ { d : ℕ | u.1 d ≠ 1 }.Finite then
      let u := hex.choose
      let S : Finset ℕ := hex.choose_spec.2.toFinset
      u * (1 - ∑ d ∈ S, coordIdem d)
    else 0
  have hop_mem : ∀ (a b : Ainf.{u}), MulOpposite.op a ∈ I → MulOpposite.op (a * b) ∈ I :=
    fun a b ha => I.smul_mem (MulOpposite.op b) ha
  have hu0_mem : MulOpposite.op u0 ∈ I := by
    by_cases hex : ∃ u : Ainf.{u}, MulOpposite.op u ∈ I ∧ { d : ℕ | u.1 d ≠ 1 }.Finite
    · have hu0_eq : u0 =
          hex.choose * (1 - ∑ d ∈ hex.choose_spec.2.toFinset, coordIdem d) := dif_pos hex
      rw [hu0_eq]
      exact hop_mem _ _ hex.choose_spec.1
    · have hu0_eq : u0 = 0 := dif_neg hex
      rw [hu0_eq]
      exact I.zero_mem
  let pair : ℕ → ℕ × ℕ := Nat.unpair
  let gen : ℕ → (Ainf.{u})ᵐᵒᵖ := fun n =>
    match n with
    | 0 => MulOpposite.op u0
    | k + 1 => MulOpposite.op (singleCoord (pair k).1 (ad (pair k).1 (pair k).2).unop)
  refine ⟨gen, fun n => ?_, ?_⟩
  · cases n with
    | zero => exact hu0_mem
    | succ k => exact had_mem (pair k).1 (pair k).2
  · let sp := Submodule.span (Ainf.{u})ᵐᵒᵖ (Set.range gen)
    have hsingle_sp : ∀ (d : ℕ) (y : Ad.{u} d),
        MulOpposite.op (singleCoord d y) ∈ I →
        MulOpposite.op (singleCoord d y) ∈ sp := by
      intro d y hy
      have hmem : MulOpposite.op y ∈ Id d := hy
      have hsp_d := had_span d (MulOpposite.op y) hmem
      let liftHom : (Ad.{u} d)ᵐᵒᵖ →ₗ[ℤ] (Ainf.{u})ᵐᵒᵖ :=
        { toFun := fun z => MulOpposite.op (singleCoord d z.unop)
          map_add' := fun z₁ z₂ => by
            have h : singleCoord d (z₁.unop + z₂.unop) =
                singleCoord d z₁.unop + singleCoord d z₂.unop := ext fun k => by
              change (if h : k = d then h ▸ (z₁.unop + z₂.unop) else 0) =
                (if h : k = d then h ▸ z₁.unop else 0) +
                (if h : k = d then h ▸ z₂.unop else 0)
              by_cases hk : k = d
              · subst hk; simp
              · rw [dif_neg hk, dif_neg hk, dif_neg hk, add_zero]
            change MulOpposite.op (singleCoord d (z₁.unop + z₂.unop)) = _
            rw [h, MulOpposite.op_add]
          map_smul' := fun z x => by
            have h : singleCoord d (z • x.unop) = z • singleCoord d x.unop := ext fun k => by
              change (if h : k = d then h ▸ (z • x.unop) else 0) =
                z • (if h : k = d then h ▸ x.unop else 0)
              by_cases hk : k = d
              · subst hk; simp
              · rw [dif_neg hk, dif_neg hk, smul_zero]
            change MulOpposite.op (singleCoord d (z • x.unop)) = _
            rw [h]; rfl }
      refine Submodule.span_induction (p := fun z _ => liftHom z ∈ sp) ?_ ?_ ?_ ?_ hsp_d
      · rintro _ ⟨m, rfl⟩
        refine Submodule.subset_span ⟨Nat.pair d m + 1, ?_⟩
        have hup : pair (Nat.pair d m) = (d, m) := Nat.unpair_pair d m
        change MulOpposite.op (singleCoord (pair (Nat.pair d m)).1
          (ad (pair (Nat.pair d m)).1 (pair (Nat.pair d m)).2).unop) =
          MulOpposite.op (singleCoord d (ad d m).unop)
        rw [hup]
      · have h0 : singleCoord.{u} d 0 = 0 := ext fun k => by
          change (if h : k = d then h ▸ (0 : Ad.{u} d) else 0) = 0
          by_cases hk : k = d
          · subst hk; simp
          · rw [dif_neg hk]
        change MulOpposite.op (singleCoord.{u} d 0) ∈ sp
        rw [h0]; exact sp.zero_mem
      · intro z₁ z₂ _ _ h1 h2; rw [map_add]; exact sp.add_mem h1 h2
      · intro r z _ hz
        have h : singleCoord d (z.unop * r.unop) =
            singleCoord d z.unop * singleCoord d r.unop := ext fun k => by
          change (if h : k = d then h ▸ (z.unop * r.unop) else 0) =
            (if h : k = d then h ▸ z.unop else 0) * (if h : k = d then h ▸ r.unop else 0)
          by_cases hk : k = d
          · subst hk; simp
          · rw [dif_neg hk, dif_neg hk, dif_neg hk, zero_mul]
        change MulOpposite.op (singleCoord d (z.unop * r.unop)) ∈ sp
        exact h.symm ▸ sp.smul_mem (MulOpposite.op (singleCoord d r.unop)) hz
    have hfin_sp : ∀ v : Ainf.{u}, MulOpposite.op v ∈ I →
        { d : ℕ | v.1 d ≠ 0 }.Finite → MulOpposite.op v ∈ sp := by
      intro v hv hfin
      let T := hfin.toFinset
      have hveq : v = ∑ d ∈ T, singleCoord d (v.1 d) := by
        apply ext; intro k
        have hsum : ∀ s : Finset ℕ, (∑ d ∈ s, singleCoord d (v.1 d)).1 k =
            ∑ d ∈ s, (singleCoord d (v.1 d)).1 k :=
          fun s_ind => Finset.induction_on s_ind rfl fun d s hds ih => by
            rw [Finset.sum_insert hds, Finset.sum_insert hds]; exact congr_arg (_ + ·) ih
        rw [hsum T]
        by_cases hk : k ∈ T
        · rw [Finset.sum_eq_single k]
          · simp [singleCoord]
          · intro d _ hne; simp [singleCoord, Ne.symm hne]
          · intro hnot; exact (hnot hk).elim
        · rw [Finset.sum_eq_zero (fun d hd => by
            have hne : k ≠ d := fun he => hk (he ▸ hd); simp [singleCoord, hne])]
          by_contra hnz
          exact hk (hfin.mem_toFinset.mpr hnz)
      have hop_s : ∀ t : Finset ℕ,
          MulOpposite.op (∑ d ∈ t, singleCoord d (v.1 d)) =
          ∑ d ∈ t, MulOpposite.op (singleCoord d (v.1 d)) :=
        fun t_ind => Finset.induction_on t_ind rfl fun d t hdt ih => by
          rw [Finset.sum_insert hdt, MulOpposite.op_add, ih, Finset.sum_insert hdt]
      rw [hveq, hop_s]
      refine Submodule.sum_mem sp fun d _ => hsingle_sp d (v.1 d) ?_
      have hmul : singleCoord d (v.1 d) = v * coordIdem d := ext fun k => by
        change (if h : k = d then h ▸ v.1 d else 0) =
          v.1 k * (if h : k = d then h ▸ (1 : Ad.{u} d) else 0)
        by_cases hk : k = d
        · subst hk; simp
        · rw [dif_neg hk, dif_neg hk, mul_zero]
      rw [hmul]; exact I.smul_mem (MulOpposite.op (coordIdem d)) hv
    intro x hx
    obtain ⟨c, hc⟩ := x.unop.2
    fin_cases c
    · simpa only [MulOpposite.op_unop] using hfin_sp x.unop (by simpa using hx) hc
    · have hex : ∃ u : Ainf.{u}, MulOpposite.op u ∈ I ∧ { d : ℕ | u.1 d ≠ 1 }.Finite :=
        ⟨x.unop, by simpa using hx, hc⟩
      have hu0_fin : { d : ℕ | u0.1 d ≠ 1 }.Finite := by
        dsimp only [u0]; rw [dif_pos hex]
        let S := hex.choose_spec.2.toFinset
        refine (S.finite_toSet).subset fun d hd => ?_
        by_contra hnot
        apply hd
        have h1 : hex.choose.1 d = 1 := by
          by_contra hne; exact hnot (hex.choose_spec.2.mem_toFinset.mpr hne)
        have hsum : ∀ s : Finset ℕ, d ∉ s → (∑ k ∈ s, coordIdem.{u} k).1 d = 0 :=
          fun s => Finset.induction_on s (fun _ => rfl) fun k s hks ih hdn => by
            rw [Finset.sum_insert hks]
            have hdk : d ≠ k := fun he => hdn (he ▸ Finset.mem_insert_self k s)
            have hds : d ∉ s := fun hm => hdn (Finset.mem_insert_of_mem hm)
            change (coordIdem k).1 d + (∑ m ∈ s, coordIdem m).1 d = 0
            rw [ih hds, add_zero]; simp [coordIdem, singleCoord, hdk]
        change hex.choose.1 d * (1 - (∑ k ∈ S, coordIdem k).1 d) = 1
        rw [h1, hsum S hnot, sub_zero, mul_one]
      have hdiff_fin : { d : ℕ | (x.unop - u0).1 d ≠ 0 }.Finite :=
        (hc.union hu0_fin).subset fun d hd => by
          by_contra hnot
          have h1 : x.unop.1 d = AlgR.zmodHom (1 : ZMod 2) :=
            Classical.byContradiction fun h => hnot (Or.inl h)
          have h2 : u0.1 d = 1 := Classical.byContradiction fun h => hnot (Or.inr h)
          exact hd (by
            change x.unop.1 d - u0.1 d = 0
            rw [h1, map_one, h2, sub_self])
      have hdiff_sp := hfin_sp (x.unop - u0)
        (I.sub_mem (by simpa using hx) hu0_mem) hdiff_fin
      have hu0_sp : MulOpposite.op u0 ∈ sp := Submodule.subset_span ⟨0, rfl⟩
      have hxeq : x = MulOpposite.op (x.unop - u0) + MulOpposite.op u0 := by
        rw [← MulOpposite.op_add, sub_add_cancel, MulOpposite.op_unop]
      rw [hxeq]
      exact sp.add_mem hdiff_sp hu0_sp

lemma rightGlobalDim_eq_one : Mathoverflow495331.rightGlobalDim.{u} Ainf.{u} = 1 := by
  have hle : Mathoverflow495331.rightGlobalDim.{u} Ainf.{u} ≤ 1 :=
    leftGlobalDim_le_one_of_hereditary fun I =>
      projective_of_countably_gen_leftIdeal (isVNR_mulOpposite isVNR) I
        (allRightIdealsCountablyGen I)
  let I : Submodule (Ainf.{u})ᵐᵒᵖ (Ainf.{u})ᵐᵒᵖ :=
    { carrier := { x | { d : ℕ | x.unop.1 d ≠ 0 }.Finite }
      add_mem' := fun {a b} ha hb => (ha.union hb).subset fun d hd => by
        by_contra hnot
        have h1 : a.unop.1 d = 0 := Classical.byContradiction fun h => hnot (Or.inl h)
        have h2 : b.unop.1 d = 0 := Classical.byContradiction fun h => hnot (Or.inr h)
        exact hd (by change a.unop.1 d + b.unop.1 d = 0; rw [h1, h2, add_zero])
      zero_mem' := Set.finite_empty.subset fun d hd => (hd rfl).elim
      smul_mem' := fun r {a} ha => ha.subset fun d hd h => hd (by
        change a.unop.1 d * r.unop.1 d = 0; rw [h, zero_mul]) }
  have hnt := nontrivial_ext_one_of_nonsplit I.subtype I.mkQ
    Subtype.val_injective (Submodule.mkQ_surjective I)
    ((Submodule.range_subtype I).trans (Submodule.ker_mkQ I).symm)
    (by
      classical
      rintro ⟨s, hs⟩
      let a := (s 1).1.unop
      have hafin : { d : ℕ | a.1 d ≠ 0 }.Finite := (s 1).2
      let d₀ : ℕ := hafin.toFinset.sup id + 1
      have had0 : a.1 d₀ = 0 := by
        by_contra hnz
        have hle' : d₀ ≤ hafin.toFinset.sup id :=
          Finset.le_sup (f := id) (hafin.mem_toFinset.mpr hnz)
        exact Nat.not_succ_le_self _ hle'
      let e := MulOpposite.op (coordIdem.{u} d₀)
      have heI : e ∈ I := (Set.finite_singleton d₀).subset fun d hd =>
        Set.mem_singleton_iff.mpr (Classical.byContradiction fun hne =>
          hd (by change (if h : d = d₀ then h ▸ (1 : Ad.{u} d₀) else 0) = 0; rw [dif_neg hne]))
      have h1 : s e = e • s 1 := by
        conv_lhs => rw [← mul_one e, ← smul_eq_mul, map_smul]
      have h2 : (s e).1 = e := congr_arg Subtype.val (LinearMap.congr_fun hs ⟨e, heI⟩)
      rw [h1] at h2
      have h3 : a.1 d₀ * (coordIdem.{u} d₀).1 d₀ = (coordIdem.{u} d₀).1 d₀ :=
        congr_fun (congr_arg Subtype.val (congr_arg MulOpposite.unop h2)) d₀
      have hed0 : (coordIdem.{u} d₀).1 d₀ = 1 := by simp [coordIdem, singleCoord]
      rw [had0, hed0, zero_mul] at h3
      have h4 : (0 : BaseField.{u} d₀) = 1 :=
        (congr_arg (fun z : Ad.{u} d₀ => z.val (tupleOne (d₀ + 1))) h3).trans
          Finsupp.single_eq_same
      exact zero_ne_one h4)
  exact le_antisymm hle (le_leftGlobalDim_of_nontrivial _ _ 1 hnt)

lemma leftGlobalDim_eq_top : Mathoverflow495331.leftGlobalDim.{u} Ainf.{u} = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  refine not_lt_of_ge (le_of_eq hk.symm) ?_
  have hle : Mathoverflow495331.leftGlobalDim.{u} (Ad.{u} k) ≤
      Mathoverflow495331.leftGlobalDim.{u} Ainf.{u} :=
    leftGlobalDim_le_of_central_idem (coordProj k)
      (fun a => ⟨singleCoord k a, by simp [coordProj, singleCoord]⟩)
      (coordIdem k)
      (ext fun d => by
        change (if h : d = k then h ▸ (1 : Ad.{u} k) else 0) *
          (if h : d = k then h ▸ (1 : Ad.{u} k) else 0) =
          if h : d = k then h ▸ (1 : Ad.{u} k) else 0
        by_cases h : d = k
        · subst h; simp
        · rw [dif_neg h, zero_mul])
      (by simp [coordProj, coordIdem, singleCoord])
      (fun r hr => ext fun d => by
        change r.1 d * (coordIdem k).1 d = 0
        dsimp only [coordIdem, singleCoord]
        by_cases h : d = k
        · subst h; simp only [↓reduceDIte, mul_one]; exact hr
        · simp [h])
  rw [leftGlobalDim_Ad k] at hle
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hle

end Ainf

/-- For every `m : ℕ∞` with `1 ≤ m`, there is a von Neumann regular ring `R : Type u` with
`rightGlobalDim R = 1` and `leftGlobalDim R = m`. -/
lemma exists_one_left (m : ℕ∞) (hm : 1 ≤ m) :
    ∃ (R : Type u) (_ : Ring R),
      Mathoverflow495331.IsVonNeumannRegular R ∧
      Mathoverflow495331.rightGlobalDim.{u} R = 1 ∧
      Mathoverflow495331.leftGlobalDim.{u} R = m := by
  cases m with
  | top =>
    exact ⟨Ainf.{u}, inferInstance, Ainf.isVNR, Ainf.rightGlobalDim_eq_one,
      Ainf.leftGlobalDim_eq_top⟩
  | coe k =>
    have hk : 1 ≤ k := by exact_mod_cast hm
    refine ⟨Ad.{u} (k - 1), inferInstance, isVNR_Ad (k - 1), rightGlobalDim_Ad (k - 1), ?_⟩
    rw [leftGlobalDim_Ad (k - 1)]
    exact_mod_cast (show k - 1 + 1 = k by omega)

/-- Full universe-polymorphic theorem: for all `1 ≤ n ≤ m ≤ ∞`, `R = A_m × (A_n)ᵐᵒᵖ` is a
von Neumann regular ring in `Type u` with `rightGlobalDim R = n` and `leftGlobalDim R = m`. -/
lemma exists_vnr_globalDim (n m : ℕ∞) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∃ (R : Type u) (_ : Ring R),
      Mathoverflow495331.IsVonNeumannRegular R ∧
      Mathoverflow495331.rightGlobalDim.{u} R = n ∧
      Mathoverflow495331.leftGlobalDim.{u} R = m := by
  have hm : 1 ≤ m := le_trans hn hnm
  obtain ⟨Am, rAm, hvnrM, hrM, hlM⟩ := exists_one_left.{u} m hm
  obtain ⟨An, rAn, hvnrN, hrN, hlN⟩ := exists_one_left.{u} n hn
  refine ⟨Am × Anᵐᵒᵖ, inferInstance, isVNR_prod hvnrM (isVNR_mulOpposite hvnrN), ?_, ?_⟩
  · rw [rightGlobalDim_prod, rightGlobalDim_mulOpposite, hrM, hlN]
    exact max_eq_right hn
  · rw [leftGlobalDim_prod]
    change max (Mathoverflow495331.leftGlobalDim.{u} Am)
      (Mathoverflow495331.rightGlobalDim.{u} An) = m
    rw [hlM, hrN]
    exact max_eq_left hm

end InfiniteAndAssembly

end Mathoverflow495331.Proof

/-- Unconditional ZFC affirmative solution to MathOverflow 495331. -/
theorem OMA.solution : type_of% @OMA.S_mo_495331.main :=
  Mathoverflow495331.Proof.exists_vnr_globalDim.{0}

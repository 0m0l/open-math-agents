import OMAStatements.S_mo_21544
import Mathlib

open Polynomial

namespace MO21544

section Defs
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

def Good (B : LinearMap.BilinForm F V) : Prop :=
  ∃ P : V ≃ₗ[F] V, ∀ x y, B (P x) (P y) = B y x

def OrthSummand (B : LinearMap.BilinForm F V) (W W' : Submodule F V) : Prop :=
  IsCompl W W' ∧ (∀ w ∈ W, ∀ w' ∈ W', B w w' = 0) ∧ (∀ w ∈ W, ∀ w' ∈ W', B w' w = 0)

def IsCosq (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) : Prop :=
  ∀ u v, B v u = B u (σ v)

def orbitSpan (σ : V ≃ₗ[F] V) (S : Set V) : Submodule F V :=
  Submodule.span F {w | ∃ m : ℤ, ∃ s ∈ S, w = (σ ^ m) s}

noncomputable def pev (σ : V ≃ₗ[F] V) (f : F[X]) : V →ₗ[F] V :=
  Polynomial.aeval (σ : Module.End F V) f

end Defs
-- END COMMON

-- ===== part inf =====
section InfHelpers
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem inf_ext {ι : Type} (B : LinearMap.BilinForm F V) (b : Module.Basis ι F V)
    (P : V →ₗ[F] V) (h : ∀ i j, B (P (b i)) (P (b j)) = B (b j) (b i)) (x y : V) :
    B (P x) (P y) = B y x := by
  have key : B.compl₁₂ P P = B.flip :=
    LinearMap.BilinForm.ext_basis b (fun i j => by simpa using h i j)
  have := congrArg (fun C : LinearMap.BilinForm F V => C x y) key
  simpa using this

theorem inf_isometry (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (u v : V) : B (σ u) (σ v) = B u v := by
  rw [← hσ (σ u) v, ← hσ v u]

end InfHelpers

section Infra
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

/-- I1 -/
theorem good_of_basis_equiv {ι : Type} (B : LinearMap.BilinForm F V) (b : Module.Basis ι F V)
    (P : V ≃ₗ[F] V) (h : ∀ i j, B (P (b i)) (P (b j)) = B (b j) (b i)) : Good B :=
  ⟨P, fun x y => inf_ext B b (P : V →ₗ[F] V) h x y⟩

/-- I2 -/
theorem good_of_basis_nondeg [FiniteDimensional F V] {ι : Type} (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) (b : Module.Basis ι F V)
    (P : V →ₗ[F] V) (h : ∀ i j, B (P (b i)) (P (b j)) = B (b j) (b i)) : Good B := by
  have hall := inf_ext B b P h
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    refine hB.1 u (fun v => ?_)
    rw [← hall v u, hu, map_zero]
  refine ⟨LinearEquiv.ofInjectiveEndo P hinj, fun x y => ?_⟩
  rw [LinearEquiv.coe_ofInjectiveEndo]
  exact hall x y

/-- I4 -/
theorem good_of_orthSummand (B : LinearMap.BilinForm F V) (W W' : Submodule F V)
    (h : OrthSummand B W W') (h1 : Good (B.restrict W)) (h2 : Good (B.restrict W')) :
    Good B := by
  obtain ⟨hc, ho1, ho2⟩ := h
  obtain ⟨P1, hP1⟩ := h1
  obtain ⟨P2, hP2⟩ := h2
  refine ⟨(Submodule.prodEquivOfIsCompl W W' hc).symm.trans
    ((P1.prodCongr P2).trans (Submodule.prodEquivOfIsCompl W W' hc)), ?_⟩
  intro x y
  obtain ⟨⟨a, a'⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl W W' hc).surjective x
  obtain ⟨⟨c, c'⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl W W' hc).surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.prodCongr_apply, Submodule.coe_prodEquivOfIsCompl', map_add,
    LinearMap.add_apply]
  have e1 : B (P1 a) (P1 c) = B c a := hP1 a c
  have e2 : B (P2 a') (P2 c') = B c' a' := hP2 a' c'
  rw [e1, e2, ho1 _ (P1 a).2 _ (P2 c').2, ho2 _ (P1 c).2 _ (P2 a').2, ho1 _ c.2 _ a'.2,
    ho2 _ a.2 _ c'.2]

/-- I6 -/
theorem matrix_of_good {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (h : Good (Matrix.toBilin' A)) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ P.transpose * A * P = A.transpose := by
  obtain ⟨P, hP⟩ := h
  set M := LinearMap.toMatrix' (P : (Fin n → F) →ₗ[F] (Fin n → F)) with hM
  set M' := LinearMap.toMatrix' (P.symm : (Fin n → F) →ₗ[F] (Fin n → F)) with hM'
  have hMM' : M * M' = 1 := by
    rw [hM, hM', ← LinearMap.toMatrix'_mul]
    have : (P : (Fin n → F) →ₗ[F] (Fin n → F)) * (P.symm : (Fin n → F) →ₗ[F] (Fin n → F)) = 1 := by
      apply LinearMap.ext
      intro x
      rw [Module.End.mul_apply]
      simp
    rw [this, LinearMap.toMatrix'_one]
  have hM'M : M' * M = 1 := by
    rw [hM, hM', ← LinearMap.toMatrix'_mul]
    have : (P.symm : (Fin n → F) →ₗ[F] (Fin n → F)) * (P : (Fin n → F) →ₗ[F] (Fin n → F)) = 1 := by
      apply LinearMap.ext
      intro x
      rw [Module.End.mul_apply]
      simp
    rw [this, LinearMap.toMatrix'_one]
  refine ⟨M, ⟨⟨M, M', hMM', hM'M⟩, rfl⟩, ?_⟩
  have hcomp := Matrix.toBilin'_comp A M M
  rw [hM, Matrix.toLin'_toMatrix'] at hcomp
  ext i j
  rw [← Matrix.toBilin'_single (M.transpose * A * M) i j, ← hcomp, Matrix.transpose_apply,
    ← Matrix.toBilin'_single A j i, LinearMap.BilinForm.comp_apply]
  exact hP _ _

/-- I7: a `σ`-stable subspace on which `B` is nondegenerate is a two-sided orthogonal summand. -/
theorem orthSummand_of_invariant [FiniteDimensional F V] (B : LinearMap.BilinForm F V)
    (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (W : Submodule F V)
    (hW1 : ∀ w ∈ W, σ w ∈ W) (hW2 : ∀ w ∈ W, σ.symm w ∈ W)
    (hnd : (B.restrict W).Nondegenerate) : ∃ W', OrthSummand B W W' := by
  set f : V →ₗ[F] W →ₗ[F] F := B.flip.compl₂ W.subtype with hf
  have hmem : ∀ v, v ∈ LinearMap.ker f ↔ ∀ w ∈ W, B w v = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv w hw
      have := LinearMap.congr_fun hv ⟨w, hw⟩
      simpa [hf] using this
    · intro hv
      ext ⟨w, hw⟩
      simpa [hf] using hv w hw
  refine ⟨LinearMap.ker f, ?_, ?_, ?_⟩
  · have hdisj : W ⊓ LinearMap.ker f = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨hvW, hvK⟩ := Submodule.mem_inf.mp hv
      rw [hmem] at hvK
      have : (⟨v, hvW⟩ : W) = 0 := by
        refine hnd.2 ⟨v, hvW⟩ (fun w => ?_)
        exact hvK w w.2
      simpa using congrArg Subtype.val this
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hrange : Module.finrank F (LinearMap.range f) ≤ Module.finrank F W := by
      calc Module.finrank F (LinearMap.range f) ≤ Module.finrank F (W →ₗ[F] F) :=
            Submodule.finrank_le _
        _ = Module.finrank F W := Subspace.dual_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
    rw [hdisj, finrank_bot] at hsup
    have hcod : W ⊔ LinearMap.ker f = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      omega
    exact ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hcod⟩
  · intro w hw w' hw'
    exact (hmem w').mp hw' w hw
  · intro w hw w' hw'
    have hsw : σ w' ∈ LinearMap.ker f := by
      rw [hmem]
      intro u hu
      have := inf_isometry B σ hσ (σ.symm u) w'
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this]
      exact (hmem w').mp hw' _ (hW2 u hu)
    rw [hσ w w']
    exact (hmem _).mp hsw w hw

/-- I8: existence of the cosquare. -/
theorem exists_cosq [FiniteDimensional F V] (B : LinearMap.BilinForm F V)
    (hB : B.Nondegenerate) : ∃ σ : V ≃ₗ[F] V, IsCosq B σ := by
  refine ⟨(B.toDual hB).trans (B.flip.toDual hB.flip).symm, fun u v => ?_⟩
  rw [LinearEquiv.trans_apply]
  have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB.flip) (B.toDual hB v) u
  rw [LinearMap.BilinForm.toDual_def] at this
  exact this.symm

end Infra

/-- I5: the main induction. -/
theorem good_induction {F : Type} [Field F]
    (hex : ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F V), Nontrivial V →
      ∃ W W' : Submodule F V, W ≠ ⊥ ∧ OrthSummand B W W' ∧ Good (B.restrict W))
    (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) : Good B := by
  suffices H : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F V), Module.finrank F V = n → Good B from H _ V B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn
    by_cases hV : Nontrivial V
    · obtain ⟨W, W', hW, hO, hG⟩ := hex V B hV
      have hfin := Submodule.finrank_add_eq_of_isCompl hO.1
      have hpos : Module.finrank F W ≠ 0 := fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
      exact good_of_orthSummand B W W' hO hG
        (ih (Module.finrank F W') (by omega) W' (B.restrict W') rfl)
    · rw [not_nontrivial_iff_subsingleton] at hV
      refine ⟨LinearEquiv.refl F V, fun x y => ?_⟩
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      simp

section NondegParts
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- P0: `σ` is an isometry. -/
theorem cosq_isometry (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (u v : V) : B (σ u) (σ v) = B u v :=
  inf_isometry B σ hσ u v

end NondegParts

-- ===== part cyc =====
section cycInfra
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem cyc_good_of_basis_equiv {ι : Type} (B : LinearMap.BilinForm F V)
    (b : Module.Basis ι F V) (P : V ≃ₗ[F] V)
    (h : ∀ i j, B (P (b i)) (P (b j)) = B (b j) (b i)) : Good B := by
  refine ⟨P, ?_⟩
  have key : (B.compl₁₂ (P : V →ₗ[F] V) (P : V →ₗ[F] V)) = B.flip := by
    refine LinearMap.BilinForm.ext_basis b ?_
    intro i j
    simpa using h i j
  intro x y
  have := congrArg (fun f => f x y) key
  simpa using this

theorem cyc_shift {n : ℕ} (B : LinearMap.BilinForm F V) (b : Module.Basis (Fin n) F V)
    (h : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
      B (b ⟨i, by omega⟩) (b ⟨j, by omega⟩) = B (b ⟨i + 1, hi⟩) (b ⟨j + 1, hj⟩)) :
    ∀ (k i j : ℕ) (hi : i + k < n) (hj : j + k < n),
      B (b ⟨i, by omega⟩) (b ⟨j, by omega⟩) = B (b ⟨i + k, hi⟩) (b ⟨j + k, hj⟩) := by
  intro k
  induction k with
  | zero => intro i j hi hj; rfl
  | succ k ih =>
    intro i j hi hj
    rw [ih i j (by omega) (by omega), h (i + k) (j + k) (by omega) (by omega)]
    rfl

theorem cyc_gram {n : ℕ} (B : LinearMap.BilinForm F V) (b : Module.Basis (Fin n) F V)
    (h : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
      B (b ⟨i, by omega⟩) (b ⟨j, by omega⟩) = B (b ⟨i + 1, hi⟩) (b ⟨j + 1, hj⟩))
    (a a' c c' : Fin n) (hac : (a : ℕ) + c' = c + a') :
    B (b a) (b a') = B (b c) (b c') := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨a', ha'⟩ := a'
  obtain ⟨c, hc⟩ := c
  obtain ⟨c', hc'⟩ := c'
  simp only at hac
  rcases le_total a c with hle | hle
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hk' : c' = a' + k := by omega
    subst hk hk'
    exact cyc_shift B b h k a a' hc hc'
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hk' : a' = c' + k := by omega
    subst hk hk'
    exact (cyc_shift B b h k c c' ha ha').symm

end cycInfra

section Infra
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

/-- I3 Toeplitz Gram matrix ⇒ Good (reversal of the basis). -/
theorem good_of_toeplitz {n : ℕ} (B : LinearMap.BilinForm F V) (b : Module.Basis (Fin n) F V)
    (h : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
      B (b ⟨i, by omega⟩) (b ⟨j, by omega⟩) = B (b ⟨i + 1, hi⟩) (b ⟨j + 1, hj⟩)) :
    Good B := by
  apply cyc_good_of_basis_equiv B b (b.equiv b Fin.revPerm)
  intro i j
  rw [Module.Basis.equiv_apply, Module.Basis.equiv_apply]
  apply cyc_gram B b h
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

end Infra

section cycMech
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem cyc_isometry (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (u v : V) : B (σ u) (σ v) = B u v := by
  rw [← hσ (σ u) v, ← hσ v u]

end cycMech

section Mech
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- M1: cyclic subspaces are Good (Krylov basis has Toeplitz Gram matrix). -/
theorem good_cyclic (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (z : V) :
    Good (B.restrict (orbitSpan σ {z})) := by
  classical
  set v : ℕ → V := fun i => (σ ^ i) z with hv
  let P : ℕ → Prop := fun k => LinearIndependent F (fun i : Fin k => v i)
  have hex : ∃ k, ¬ P (k + 1) := by
    refine ⟨Module.finrank F V, fun hli => ?_⟩
    have := hli.fintype_card_le_finrank
    simp at this
  let k := Nat.find hex
  have hk1 : ¬ P (k + 1) := Nat.find_spec hex
  have hk0 : P k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; exact linearIndependent_empty_type
    · obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := Nat.find_min hex (show m < k by omega)
      rw [hm]; exact not_not.mp this
  set S := Submodule.span F (Set.range (fun i : Fin k => v i)) with hS
  have hvk : v k ∈ S := by
    by_contra hne
    apply hk1
    have : (fun i : Fin (k + 1) => v i) = Fin.snoc (fun i : Fin k => v i) (v k) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    show LinearIndependent F (fun i : Fin (k + 1) => v i)
    rw [this]
    exact linearIndependent_finSnoc.mpr ⟨hk0, hne⟩
  have hvS : ∀ i, i ≤ k → v i ∈ S := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact Submodule.subset_span ⟨⟨i, hlt⟩, rfl⟩
    · rw [heq]; exact hvk
  have hσS : ∀ s ∈ S, σ s ∈ S := by
    intro s hs
    have : S ≤ S.comap (σ : V →ₗ[F] V) := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show σ (v i) ∈ S
      have : σ (v i) = v (i + 1) := by simp [hv, pow_succ']
      rw [this]; exact hvS _ (by omega)
    exact this hs
  have hσsymmS : ∀ s ∈ S, σ.symm s ∈ S := by
    have hle : S.map (σ : V →ₗ[F] V) ≤ S := by
      rintro _ ⟨t, ht, rfl⟩; exact hσS t ht
    have heq : S.map (σ : V →ₗ[F] V) = S :=
      Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq σ S)
    intro s hs
    rw [← heq] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simpa using ht
  have hzpow : ∀ m : ℤ, ∀ s ∈ S, (σ ^ m) s ∈ S := by
    intro m
    induction m using Int.induction_on with
    | zero => intro s hs; simpa using hs
    | succ m ih =>
      intro s hs
      rw [zpow_add_one, LinearEquiv.mul_apply]
      exact ih _ (hσS s hs)
    | pred m ih =>
      intro s hs
      rw [zpow_sub_one, LinearEquiv.mul_apply, LinearEquiv.coe_inv]
      exact ih _ (hσsymmS s hs)
  have hzS : z ∈ S := by simpa [hv] using hvS 0 (Nat.zero_le _)
  have hW : orbitSpan σ {z} = S := by
    apply le_antisymm
    · unfold orbitSpan
      rw [Submodule.span_le]
      rintro _ ⟨m, s, hs, rfl⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hzpow m _ hzS
    · rw [hS, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      unfold orbitSpan
      exact Submodule.subset_span ⟨((i : ℕ) : ℤ), z, rfl, by simp [hv]⟩
  let b0 := Module.Basis.span hk0
  let b : Module.Basis (Fin k) F (orbitSpan σ {z}) := b0.map (LinearEquiv.ofEq _ _ hW.symm)
  have hb : ∀ i, (b i : V) = v i := by intro i; simp [b, b0]
  apply good_of_toeplitz (B.restrict (orbitSpan σ {z})) b
  intro i j hi hj
  change B (b ⟨i, by omega⟩ : V) (b ⟨j, by omega⟩ : V) = B (b ⟨i + 1, hi⟩ : V) (b ⟨j + 1, hj⟩ : V)
  rw [hb, hb, hb, hb]
  show B (v i) (v j) = B (v (i + 1)) (v (j + 1))
  simp only [hv, pow_succ', LinearEquiv.mul_apply]
  rw [cyc_isometry B σ hσ]

end Mech

-- ===== part tw =====
section TwHelpers
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem tw_one_apply (v : V) : (1 : V ≃ₗ[F] V) v = v := rfl

theorem tw_iso (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (u v : V) :
    B (σ u) (σ v) = B u v := by
  rw [← hσ (σ u) v, hσ v u]

theorem tw_iso_nat (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (n : ℕ)
    (u v : V) : B ((σ ^ n) u) ((σ ^ n) v) = B u v := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, tw_iso B σ hσ]

theorem tw_iso_zpow (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (m : ℤ)
    (u v : V) : B ((σ ^ m) u) ((σ ^ m) v) = B u v := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, tw_iso_nat B σ hσ]
  · rw [← tw_iso_nat B σ hσ n, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply,
      ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, tw_one_apply, tw_one_apply]

theorem tw_apply_zpow (σ : V ≃ₗ[F] V) (r s : ℤ) (v : V) :
    (σ ^ r) ((σ ^ s) v) = (σ ^ (r + s)) v := by
  rw [← LinearEquiv.mul_apply, ← zpow_add]

theorem tw_gram (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (r s : ℤ)
    (u v : V) : B ((σ ^ r) u) ((σ ^ s) v) = B u ((σ ^ (s - r)) v) := by
  rw [← tw_iso_zpow B σ hσ (-r), tw_apply_zpow, tw_apply_zpow, neg_add_cancel, zpow_zero,
    tw_one_apply]
  congr 3
  ring

theorem tw_gram_left (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (r : ℤ)
    (u v : V) : B ((σ ^ r) u) v = B u ((σ ^ (-r)) v) := by
  have := tw_gram B σ hσ r 0 u v
  rw [zpow_zero, tw_one_apply] at this
  rw [this, zero_sub]

theorem tw_flip (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (k : ℤ)
    (u v : V) : B u ((σ ^ k) v) = B v ((σ ^ (1 - k)) u) := by
  rw [hσ ((σ ^ k) v) u]
  have h1 : σ u = (σ ^ (1 : ℤ)) u := by rw [zpow_one]
  rw [h1, tw_gram B σ hσ k 1]

theorem tw_orbit_stable (σ : V ≃ₗ[F] V) (S : Set V) (m : ℤ) (w : V)
    (hw : w ∈ orbitSpan σ S) : (σ ^ m) w ∈ orbitSpan σ S := by
  have hle : (orbitSpan σ S).map ((σ ^ m : V ≃ₗ[F] V) : V →ₗ[F] V) ≤ orbitSpan σ S := by
    unfold orbitSpan
    rw [Submodule.map_span_le]
    rintro _ ⟨k, s, hs, rfl⟩
    apply Submodule.subset_span
    exact ⟨m + k, s, hs, by rw [LinearEquiv.coe_coe, tw_apply_zpow]⟩
  exact hle ⟨w, hw, rfl⟩

theorem tw_orbit_mem (σ : V ≃ₗ[F] V) (S : Set V) (m : ℤ) (s : V) (hs : s ∈ S) :
    (σ ^ m) s ∈ orbitSpan σ S :=
  Submodule.subset_span ⟨m, s, hs, rfl⟩

theorem tw_pev_mem (σ : V ≃ₗ[F] V) (S : Set V) (f : F[X]) (w : V)
    (hw : w ∈ orbitSpan σ S) : pev σ f w ∈ orbitSpan σ S := by
  have hpow : ∀ n : ℕ, ∀ w ∈ orbitSpan σ S, ((σ : Module.End F V) ^ n) w ∈ orbitSpan σ S := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      rw [pow_succ', Module.End.mul_apply]
      have := tw_orbit_stable σ S 1 _ (ih w hw)
      rwa [zpow_one] at this
  unfold pev
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ (hpow n w hw)

theorem tw_core [FiniteDimensional F V] (B : LinearMap.BilinForm F V) (W : Submodule F V)
    {ι : Type} (c d : ι → V) (hc : ∀ i, c i ∈ W) (hd : ∀ i, d i ∈ W)
    (hli : LinearIndependent F c) (hsp : W ≤ Submodule.span F (Set.range c))
    (hnd : (B.restrict W).Nondegenerate)
    (h : ∀ u v, B (d u) (d v) = B (c v) (c u)) : Good (B.restrict W) := by
  classical
  let cW : ι → W := fun i => ⟨c i, hc i⟩
  have hli' : LinearIndependent F cW := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  have hsp' : ⊤ ≤ Submodule.span F (Set.range cW) := by
    rintro ⟨w, hw⟩ -
    have hw2 := hsp hw
    have hmap : Submodule.span F (Set.range c) =
        (Submodule.span F (Set.range cW)).map W.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hmap] at hw2
    obtain ⟨w', hw', hw'eq⟩ := hw2
    have : w' = ⟨w, hw⟩ := Subtype.ext hw'eq
    rw [← this]
    exact hw'
  let bW := Module.Basis.mk hli' hsp'
  let P : W →ₗ[F] W := bW.constr F (fun i => ⟨d i, hd i⟩)
  have hPb : ∀ i, P (bW i) = ⟨d i, hd i⟩ := fun i => bW.constr_basis F _ i
  have hbW : ∀ i, bW i = cW i := fun i => Module.Basis.mk_apply hli' hsp' i
  have hP : ∀ u v : W, B.restrict W (P u) (P v) = B.restrict W v u := by
    have key : (B.restrict W).compl₁₂ P P = (B.restrict W).flip := by
      apply LinearMap.ext_basis bW bW
      intro i j
      rw [LinearMap.compl₁₂_apply]
      show B.restrict W (P (bW i)) (P (bW j)) = B.restrict W (bW j) (bW i)
      rw [hPb, hPb, hbW, hbW]
      exact h i j
    intro u v
    have := LinearMap.congr_fun₂ key u v
    rw [LinearMap.compl₁₂_apply] at this
    exact this
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply hnd.2 u
    intro v
    rw [← hP, hu, map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofInjectiveEndo P hinj, fun u v => hP u v⟩

end TwHelpers

section Mech
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- M2: twisted two-generator mechanism. -/
theorem good_twisted (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (x y : V)
    (a b : ℕ)
    (hli : LinearIndependent F
      (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y)))
    (hsp : orbitSpan σ {x, y} ≤ Submodule.span F (Set.range
      (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y))))
    (hnd : (B.restrict (orbitSpan σ {x, y})).Nondegenerate)
    (e : F[X])
    (h1 : ∀ m : ℤ, B x ((σ ^ m) (pev σ e y)) = B y ((σ ^ m) x))
    (h2 : ∀ m : ℤ, B (pev σ e y) ((σ ^ m) (pev σ e y)) = B y ((σ ^ m) y)) :
    Good (B.restrict (orbitSpan σ {x, y})) := by
  have hxS : x ∈ ({x, y} : Set V) := Set.mem_insert _ _
  have hyS : y ∈ ({x, y} : Set V) := Set.mem_insert_of_mem _ rfl
  have heW : pev σ e y ∈ orbitSpan σ {x, y} := by
    apply tw_pev_mem
    have := tw_orbit_mem σ {x, y} 0 y hyS
    rwa [zpow_zero, tw_one_apply] at this
  apply tw_core B _ _
    (Sum.elim (fun i : Fin a => (σ ^ (-(i : ℤ))) x)
      (fun j : Fin b => (σ ^ (-(j : ℤ))) (pev σ e y))) _ _ hli hsp hnd
  · rintro (i | j) (i' | j')
    · simp only [Sum.elim_inl]
      rw [tw_gram B σ hσ, tw_gram B σ hσ]
      congr 3
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [tw_gram B σ hσ, tw_gram B σ hσ, h1]
      congr 3
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [tw_gram B σ hσ, tw_gram B σ hσ, tw_flip B σ hσ _ (pev σ e y), h1,
        tw_flip B σ hσ _ y]
      congr 3
      ring
    · simp only [Sum.elim_inr]
      rw [tw_gram B σ hσ, tw_gram B σ hσ, h2]
      congr 3
      ring
  · rintro (i | j)
    · exact tw_orbit_mem σ _ _ _ hxS
    · exact tw_orbit_mem σ _ _ _ hyS
  · rintro (i | j)
    · exact tw_orbit_mem σ _ _ _ hxS
    · exact tw_orbit_stable σ _ _ _ heW

/-- M3: swap mechanism for two isotropic cyclic pieces. -/
theorem good_swap (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (x y : V)
    (a b : ℕ)
    (hli : LinearIndependent F
      (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y)))
    (hsp : orbitSpan σ {x, y} ≤ Submodule.span F (Set.range
      (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y))))
    (hnd : (B.restrict (orbitSpan σ {x, y})).Nondegenerate)
    (hx : ∀ m : ℤ, B x ((σ ^ m) x) = 0) (hy : ∀ m : ℤ, B y ((σ ^ m) y) = 0) :
    Good (B.restrict (orbitSpan σ {x, y})) := by
  have hxS : x ∈ ({x, y} : Set V) := Set.mem_insert _ _
  have hyS : y ∈ ({x, y} : Set V) := Set.mem_insert_of_mem _ rfl
  apply tw_core B _ _
    (Sum.elim (fun i : Fin a => (σ ^ (-(i : ℤ))) y)
      (fun j : Fin b => (σ ^ (-(j : ℤ))) x)) _ _ hli hsp hnd
  · rintro (i | j) (i' | j')
    · simp only [Sum.elim_inl]
      rw [tw_gram B σ hσ, tw_gram B σ hσ, hx, hy]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [tw_gram B σ hσ, tw_gram B σ hσ]
      congr 3
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [tw_gram B σ hσ, tw_gram B σ hσ]
      congr 3
      ring
    · simp only [Sum.elim_inr]
      rw [tw_gram B σ hσ, tw_gram B σ hσ, hx, hy]
  · rintro (i | j)
    · exact tw_orbit_mem σ _ _ _ hxS
    · exact tw_orbit_mem σ _ _ _ hyS
  · rintro (i | j)
    · exact tw_orbit_mem σ _ _ _ hyS
    · exact tw_orbit_mem σ _ _ _ hxS

end Mech

-- ===== part sng =====
section SngCS
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The two-sided orthogonal complement of a chain. -/
def sng_chainCompl (B : LinearMap.BilinForm F V) (r : ℕ) (v : Fin (r + 2) → V) :
    Submodule F V where
  carrier := {u | (∀ i : Fin (r + 2), (i : ℕ) < r + 1 → B (v i) u = 0) ∧
    (∀ j : Fin (r + 2), 1 ≤ (j : ℕ) → B u (v j) = 0)}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [map_add, ha.1 i hi, hb.1 i hi, add_zero]
    · rw [map_add, LinearMap.add_apply, ha.2 j hj, hb.2 j hj, add_zero]
  zero_mem' := by
    refine ⟨fun i _ => by simp, fun j _ => by simp⟩
  smul_mem' := by
    intro c a ha
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [map_smul, ha.1 i hi, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, ha.2 j hj, smul_zero]

omit [FiniteDimensional F V] in
theorem sng_coeffs_zero (B : LinearMap.BilinForm F V) (r : ℕ) (v : Fin (r + 2) → V)
    (hgram : ∀ i j : Fin (r + 2), B (v i) (v j) = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    (c : Fin (r + 2) → F)
    (h1 : ∀ i : Fin (r + 2), (i : ℕ) < r + 1 → B (v i) (∑ k, c k • v k) = 0)
    (h2 : B (∑ k, c k • v k) (v 1) = 0) : ∀ k, c k = 0 := by
  intro k
  by_cases hk : (k : ℕ) = 0
  · have : B (∑ k, c k • v k) (v 1) = c 0 := by
      rw [map_sum, LinearMap.sum_apply]
      simp_rw [map_smul, LinearMap.smul_apply, hgram]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : ¬ ((1 : Fin (r + 2)) : ℕ) = (b : ℕ) + 1 := by
          intro h
          apply hb
          ext
          simp at h
          omega
        rw [if_neg this, smul_zero]
      · simp
    have hk0 : k = 0 := Fin.ext hk
    rw [hk0, ← this, h2]
  · obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
    have hmlt : m < r + 2 := by have := k.isLt; omega
    have := h1 ⟨m, hmlt⟩ (by have := k.isLt; simp; omega)
    rw [map_sum] at this
    simp_rw [map_smul, hgram] at this
    rw [Finset.sum_eq_single k] at this
    · simpa [hm] using this
    · intro b _ hb
      have : ¬ (b : ℕ) = m + 1 := by
        intro h; apply hb; ext; omega
      simp [this]
    · simp

theorem sng_chain_summand (B : LinearMap.BilinForm F V) (r : ℕ) (v : Fin (r + 2) → V)
    (hgram : ∀ i j : Fin (r + 2), B (v i) (v j) = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    (ha : ∀ u, B u (v 0) = 0) (hb : ∀ u, B (v (Fin.last (r + 1))) u = 0)
    (hc : ∀ (i : Fin (r + 2)) (h : (i : ℕ) + 2 < r + 2) (u : V),
      B (v i) u = B u (v ⟨i + 2, h⟩)) :
    LinearIndependent F v ∧
      OrthSummand B (Submodule.span F (Set.range v)) (sng_chainCompl B r v) := by
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    apply sng_coeffs_zero B r v hgram c
    · intro i _; rw [hc0]; simp
    · rw [hc0]; simp
  refine ⟨hli, ?_, ?_, ?_⟩
  · have hdis : Submodule.span F (Set.range v) ⊓ sng_chainCompl B r v = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu1
      have hc0 := sng_coeffs_zero B r v hgram c hu2.1 (hu2.2 1 (by simp))
      simp [hc0]
    let φ : V →ₗ[F] (Fin (r + 2) → F) := LinearMap.pi (fun k : Fin (r + 2) =>
      if (k : ℕ) = 0 then B (v ⟨r, by omega⟩) else B.flip (v k))
    have hker : LinearMap.ker φ ≤ sng_chainCompl B r v := by
      intro u hu
      rw [LinearMap.mem_ker] at hu
      have hcomp : ∀ k : Fin (r + 2), φ u k = 0 := fun k => by rw [hu]; rfl
      have hj : ∀ j : Fin (r + 2), 1 ≤ (j : ℕ) → B u (v j) = 0 := by
        intro j hj
        have := hcomp j
        simp only [φ, LinearMap.pi_apply] at this
        rw [if_neg (by omega)] at this
        simpa using this
      refine ⟨fun i hi => ?_, hj⟩
      by_cases hir : (i : ℕ) = r
      · have := hcomp 0
        simp only [φ, LinearMap.pi_apply] at this
        rw [if_pos (by simp)] at this
        have hi' : i = ⟨r, by omega⟩ := Fin.ext hir
        rw [hi']; exact this
      · rw [hc i (by omega) u]
        exact hj _ (by simp)
    have hrank : Module.finrank F V ≤ Module.finrank F (LinearMap.ker φ) + (r + 2) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : Module.finrank F (LinearMap.range φ) ≤ r + 2 := by
        have := Submodule.finrank_le (LinearMap.range φ)
        simpa using this
      omega
    have hspan : Module.finrank F (Submodule.span F (Set.range v)) = r + 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hle := Submodule.finrank_mono hker
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range v))
      (sng_chainCompl B r v)
    rw [hdis, finrank_bot] at hsum
    have htop : Submodule.span F (Set.range v) ⊔ sng_chainCompl B r v = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have := Submodule.finrank_le (Submodule.span F (Set.range v) ⊔ sng_chainCompl B r v)
      omega
    exact ⟨disjoint_iff.mpr hdis, codisjoint_iff.mpr htop⟩
  · intro w hw w' hw'
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hi : (i : ℕ) < r + 1
      · exact hw'.1 i hi
      · have : i = Fin.last (r + 1) := Fin.ext (by simp; omega)
        rw [this]; exact hb w'
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  · intro w hw w' hw'
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hi : 1 ≤ (i : ℕ)
      · exact hw'.2 i hi
      · have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [this]; exact ha w'
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]

end SngCS

section SngA
variable {F : Type} [Field F]

theorem sng_rep0 {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (Ψ : Y →ₗ[F] Module.Dual F X) (φ : Module.Dual F Y)
    (h : ∀ y, Ψ y = 0 → φ y = 0) : ∃ u : X, ∀ y, Ψ y u = φ y := by
  have hmem : φ ∈ LinearMap.range Ψ.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    exact h w (LinearMap.mem_ker.mp hw)
  obtain ⟨ξ, hξ⟩ := hmem
  refine ⟨(Module.evalEquiv F X).symm ξ, fun y => ?_⟩
  rw [← hξ, LinearMap.dualMap_apply]
  have h2 : Module.evalEquiv F X ((Module.evalEquiv F X).symm ξ) = ξ :=
    LinearEquiv.apply_symm_apply _ _
  conv_rhs => rw [← h2]
  rfl

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def sng_W0 (B : LinearMap.BilinForm F V) : Submodule F V where
  carrier := {w | ∀ a, (∀ y, B a y = 0) → B w a = 0}
  add_mem' := by
    intro x y hx hy a ha
    simp [hx a ha, hy a ha]
  zero_mem' := by
    intro a _
    simp
  smul_mem' := by
    intro c x hx a ha
    simp [hx a ha]

theorem sng_E (B : LinearMap.BilinForm F V) (W1 : Submodule F V)
    (hdec : ∀ w, (∀ a, (∀ y, B a y = 0) → B w a = 0) →
      ∃ w1 ∈ W1, ∃ l, (∀ y, B l y = 0) ∧ w = w1 + l)
    (p q : V) (hp : ∀ a, (∀ y, B a y = 0) → B p a = 0) (hq : ∀ w ∈ W1, B p w = B w q) :
    ∃ ε, (∀ y, B ε y = 0) ∧ ∀ x, B p x = B x (q + ε) := by
  let L := LinearMap.ker B
  let Ψ : V →ₗ[F] Module.Dual F L := L.subtype.dualMap ∘ₗ B
  obtain ⟨u, hu⟩ := sng_rep0 Ψ (B p - B.flip q) (by
    intro w hw
    have hw' : ∀ a, (∀ y, B a y = 0) → B w a = 0 := by
      intro a ha
      have ha' : a ∈ L := LinearMap.mem_ker.mpr (LinearMap.ext ha)
      have := LinearMap.congr_fun hw ⟨a, ha'⟩
      simpa [Ψ] using this
    obtain ⟨w1, hw1, l, hl, rfl⟩ := hdec w hw'
    have h1 := hq w1 hw1
    have h2 := hp l hl
    simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, map_add, h1, h2, hl]
    ring)
  have huL : B (u : V) = 0 := LinearMap.mem_ker.mp u.2
  refine ⟨u, fun y => by rw [huL]; rfl, fun x => ?_⟩
  have := hu x
  simp only [Ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.dualMap_apply,
    Submodule.subtype_apply, LinearMap.sub_apply, LinearMap.BilinForm.flip_apply] at this
  rw [map_add, this]
  ring

/-- Chain with the global criterion (indices `0..m`). -/
def sng_Chain (B : LinearMap.BilinForm F V) (m : ℕ) (v : ℕ → V) : Prop :=
  v 0 ≠ 0 ∧ (∀ i j, i ≤ m → j ≤ m → B (v i) (v j) = if j = i + 1 then 1 else 0) ∧
  (∀ x, B x (v 0) = 0) ∧ (∀ x, B (v m) x = 0) ∧
  (∀ i, i + 2 ≤ m → ∀ x, B (v i) x = B x (v (i + 2)))

theorem sng_final (B : LinearMap.BilinForm F V) (m : ℕ) (v : ℕ → V) (h : sng_Chain B m v) :
    ∃ (r : ℕ) (v : Fin (r + 1) → V) (W' : Submodule F V), LinearIndependent F v ∧
      (∀ i j : Fin (r + 1), B (v i) (v j) = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) ∧
      OrthSummand B (Submodule.span F (Set.range v)) W' := by
  obtain ⟨h0, hG, hR, hL, hS⟩ := h
  rcases m with _ | r
  · obtain ⟨W', hW'⟩ :=
      Submodule.exists_isCompl (Submodule.span F (Set.range (fun _ : Fin 1 => v 0)))
    have hspan : ∀ w ∈ Submodule.span F (Set.range (fun _ : Fin 1 => v 0)),
        ∃ c : F, w = c • v 0 := by
      intro w hw
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
      exact ⟨c 0, by rw [← hc]; simp⟩
    refine ⟨0, fun _ => v 0, W', ?_, ?_, hW', ?_, ?_⟩
    · have : LinearIndependent F (fun _ : Fin 1 => v 0) := by
        rw [linearIndependent_unique_iff]; exact h0
      exact this
    · intro i j
      simp [hL]
    · intro w hw w' _
      obtain ⟨c, rfl⟩ := hspan w hw
      simp [hL]
    · intro w hw w' _
      obtain ⟨c, rfl⟩ := hspan w hw
      simp [hR]
  · have hgram : ∀ i j : Fin (r + 2),
        B (v i) (v j) = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 :=
      fun i j => hG i j (by have := i.isLt; omega) (by have := j.isLt; omega)
    have hb : ∀ u, B (v ((Fin.last (r + 1) : Fin (r + 2)) : ℕ)) u = 0 := by
      intro u; rw [Fin.val_last]; exact hL u
    have hc : ∀ (i : Fin (r + 2)) (h : (i : ℕ) + 2 < r + 2) (u : V),
        B (v i) u = B u (v ((⟨i + 2, h⟩ : Fin (r + 2)) : ℕ)) :=
      fun i h u => hS i (by omega) u
    obtain ⟨hli, hos⟩ := sng_chain_summand B r (fun i => v i) hgram hR hb hc
    exact ⟨r + 1, fun i => v i, sng_chainCompl B r (fun i => v i), hli, hgram, hos⟩

theorem sng_step (B : LinearMap.BilinForm F V)
    (IH : ∀ W : Submodule F V, W ≠ ⊤ → ¬ (B.restrict W).Nondegenerate →
      ∃ (m : ℕ) (t : ℕ → W), sng_Chain (B.restrict W) m t)
    (hB : ¬ B.Nondegenerate) : ∃ (m : ℕ) (v : ℕ → V), sng_Chain B m v := by
  obtain ⟨e0, he0L, he0⟩ : ∃ e0 : V, (∀ y, B e0 y = 0) ∧ e0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hB (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hcon)
  by_cases hA : ∃ x : V, x ≠ 0 ∧ (∀ y, B x y = 0) ∧ (∀ y, B y x = 0)
  · obtain ⟨x, hx0, hxL, hxR⟩ := hA
    refine ⟨0, fun _ => x, hx0, ?_, hxR, hxL, ?_⟩
    · intro i j hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0
      simp [hxL]
    · intro i hi; omega
  have hLR : ∀ x : V, (∀ y, B x y = 0) → (∀ y, B y x = 0) → x = 0 := by
    intro x h1 h2
    by_contra hx
    exact hA ⟨x, hx, h1, h2⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  set W1 : Submodule F V := C ⊓ sng_W0 B with hW1def
  have hW1a : ∀ w ∈ W1, ∀ a, (∀ y, B a y = 0) → B w a = 0 :=
    fun w hw => (Submodule.mem_inf.mp hw).2
  have hW1b : ∀ w ∈ W1, (∀ y, B w y = 0) → w = 0 := by
    intro w hw hwL
    have h1 : w ∈ C := (Submodule.mem_inf.mp hw).1
    have h2 : w ∈ LinearMap.ker B := LinearMap.mem_ker.mpr (LinearMap.ext hwL)
    exact (Submodule.disjoint_def.mp hC.disjoint) w h2 h1
  have hdec : ∀ w, (∀ a, (∀ y, B a y = 0) → B w a = 0) →
      ∃ w1 ∈ W1, ∃ l, (∀ y, B l y = 0) ∧ w = w1 + l := by
    intro w hw
    have hw' : w ∈ LinearMap.ker B ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.mp hw'
    have hlL : ∀ y, B l y = 0 := fun y => by rw [LinearMap.mem_ker.mp hl]; rfl
    have hcw : c = w - l := by rw [← hlc]; abel
    refine ⟨c, Submodule.mem_inf.mpr ⟨hc, ?_⟩, l, hlL, by rw [hcw]; abel⟩
    intro a ha
    show B c a = 0
    rw [hcw, map_sub, LinearMap.sub_apply, hw a ha, hlL a, sub_zero]
  have hW1top : W1 ≠ ⊤ := by
    intro htop
    exact he0 (hW1b e0 (by rw [htop]; exact Submodule.mem_top) he0L)
  by_cases hnd : (B.restrict W1).Nondegenerate
  · -- the restriction to W1 is nondegenerate: a chain of length two
    obtain ⟨x0, hx0⟩ : ∃ x0, B x0 e0 ≠ 0 := by
      by_contra hcon; push Not at hcon; exact he0 (hLR e0 he0L hcon)
    set x := (B x0 e0)⁻¹ • x0 with hx
    have hxe : B x e0 = 1 := by
      rw [hx, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx0]
    obtain ⟨w, hw⟩ := sng_rep0 (X := W1) (B.restrict W1) ((B.flip x).comp W1.subtype) (by
      intro y hy
      have := hnd.1 y (fun z => by rw [hy]; rfl)
      simp [this])
    obtain ⟨ε, hεL, hε⟩ := sng_E B W1 hdec 0 (x - (w : V)) (fun a _ => by simp) (by
      intro w' hw'
      have := hw ⟨w', hw'⟩
      change B w' w = B w' x at this
      rw [map_sub, this]
      simp)
    set g := x - (w : V) + ε with hg
    have hgR : ∀ y, B y g = 0 := fun y => by rw [hg, ← hε y]; simp
    have hge : B g e0 = 1 := by
      rw [hg, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hxe,
        hW1a w w.2 e0 he0L, hεL e0]
      ring
    refine ⟨1, fun i => if i = 0 then g else e0, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [if_pos rfl]; intro hg0; rw [hg0] at hge; simp at hge
    · intro i j hi hj
      interval_cases i <;> interval_cases j <;> simp [hgR, hge, he0L]
    · intro y; simp [hgR]
    · intro y; simp [he0L]
    · intro i hi; omega
  · -- the restriction to W1 is degenerate: extend a chain of W1
    obtain ⟨s, t, ht⟩ := IH W1 hW1top hnd
    obtain ⟨ht0, htG, htR, htL, htS⟩ := ht
    let T : ℕ → V := fun i => (t i : V)
    have hTW : ∀ i, T i ∈ W1 := fun i => (t i).2
    have hT0 : T 0 ≠ 0 := fun h => ht0 (Subtype.ext h)
    have hTG : ∀ i j, i ≤ s → j ≤ s → B (T i) (T j) = if j = i + 1 then 1 else 0 := htG
    have hTR : ∀ w ∈ W1, B w (T 0) = 0 := fun w hw => htR ⟨w, hw⟩
    have hTL : ∀ w ∈ W1, B (T s) w = 0 := fun w hw => htL ⟨w, hw⟩
    have hTS : ∀ i, i + 2 ≤ s → ∀ w ∈ W1, B (T i) w = B w (T (i + 2)) :=
      fun i hi w hw => htS i hi ⟨w, hw⟩
    have hTW0 : ∀ i a, (∀ y, B a y = 0) → B (T i) a = 0 :=
      fun i a ha => hW1a _ (hTW i) a ha
    obtain ⟨e', he'L, he'⟩ := sng_E B W1 hdec (T s) 0 (hTW0 s)
      (fun w hw => by rw [hTL w hw]; simp)
    have he'2 : ∀ x, B x e' = B (T s) x := fun x => by rw [he' x, zero_add]
    have hε : ∀ j : ℕ, ∃ ε : V, (∀ y, B ε y = 0) ∧ (j = 0 → ∀ x, B x (T 0 + ε) = 0) ∧
        (2 ≤ j → j ≤ s → ∀ x, B x (T j + ε) = B (T (j - 2)) x) := by
      intro j
      by_cases hj0 : j = 0
      · obtain ⟨ε, hεL, hε⟩ := sng_E B W1 hdec 0 (T 0) (fun a _ => by simp)
          (fun w hw => by rw [hTR w hw]; simp)
        refine ⟨ε, hεL, fun _ x => by rw [← hε x]; simp, fun h => by omega⟩
      · by_cases hj2 : 2 ≤ j ∧ j ≤ s
        · obtain ⟨ε, hεL, hε⟩ := sng_E B W1 hdec (T (j - 2)) (T j) (hTW0 _) (fun w hw => by
            have := hTS (j - 2) (by omega) w hw
            rwa [show j - 2 + 2 = j by omega] at this)
          exact ⟨ε, hεL, fun h => absurd h hj0, fun _ _ x => (hε x).symm⟩
        · exact ⟨0, fun y => by simp, fun h => absurd h hj0, fun h1 h2 => absurd ⟨h1, h2⟩ hj2⟩
    choose ε hεL hε0 hε2 using hε
    rcases Nat.eq_zero_or_pos s with hs | hs
    · -- s = 0
      subst hs
      obtain ⟨t0, ht0def⟩ : ∃ t0, t0 = T 0 + ε 0 := ⟨_, rfl⟩
      have ht0R : ∀ x, B x t0 = 0 := by rw [ht0def]; exact hε0 0 rfl
      have ht0L : ∀ x, B t0 x = B (T 0) x := fun x => by
        rw [ht0def, map_add, LinearMap.add_apply, hεL 0 x, add_zero]
      obtain ⟨g, hg⟩ : ∃ g, B (T 0) g ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have h1 : t0 = 0 := hLR t0 (fun y => by rw [ht0L, hcon]) ht0R
        have h2 : T 0 = -ε 0 := by rw [ht0def] at h1; exact eq_neg_of_add_eq_zero_left h1
        apply hT0
        apply hW1b _ (hTW 0)
        intro y
        rw [h2, map_neg, LinearMap.neg_apply, hεL 0 y, neg_zero]
      obtain ⟨g', hg'1⟩ : ∃ g', B (T 0) g' = 1 :=
        ⟨(B (T 0) g)⁻¹ • g, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hg]⟩
      obtain ⟨f', hf'⟩ : ∃ f', f' = g' - B g' g' • t0 := ⟨_, rfl⟩
      have ht0t0 : B t0 t0 = 0 := ht0R t0
      have h0s : B t0 (B g' g' • t0) = 0 := by rw [map_smul, ht0t0, smul_zero]
      have htf : B t0 f' = 1 := by
        rw [hf', map_sub, h0s, sub_zero, ht0L, hg'1]
      have hff : B f' f' = 0 := by
        rw [hf']
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ht0R,
          smul_eq_mul]
        rw [ht0L, hg'1]
        ring
      have hfe : B f' e' = 1 := by rw [he'2, ← ht0L, htf]
      have ht0e : B t0 e' = 0 := by rw [ht0L]; exact hTW0 0 e' he'L
      refine ⟨2, fun i => if i = 0 then t0 else if i = 1 then f' else e', ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [if_pos rfl]; intro h; rw [h] at htf; simp at htf
      · intro i j hi hj
        interval_cases i <;> interval_cases j <;>
          simp [ht0t0, htf, ht0e, ht0R, hff, hfe, he'L]
      · intro x; simp [ht0R]
      · intro x; simp [he'L]
      · intro i hi
        have : i = 0 := by omega
        subst this
        intro x
        simp [ht0L, he'2]
    · -- s ≥ 1
      obtain ⟨f', hf'⟩ := sng_rep0 (X := V) B (B (T (s - 1)))
        (fun y hy => hTW0 _ y (fun z => by rw [hy]; rfl))
      have hfe : B f' e' = 1 := by
        rw [he'2, hf' (T s), hTG (s - 1) s (by omega) le_rfl, if_pos (by omega)]
      let tt : ℕ → V := fun i => if i = 1 then T 1 - B f' (T 1) • e' else T i + ε i
      have httL : ∀ i x, B (tt i) x = B (T i) x := by
        intro i x
        simp only [tt]
        split_ifs with h
        · subst h
          rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he'L, smul_zero,
            sub_zero]
        · rw [map_add, LinearMap.add_apply, hεL, add_zero]
      have httW : ∀ i j, B (T i) (tt j) = B (T i) (T j) := by
        intro i j
        simp only [tt]
        split_ifs with h
        · subst h
          rw [map_sub, map_smul, hTW0 i e' he'L, smul_zero, sub_zero]
        · rw [map_add, hTW0 i _ (hεL j), add_zero]
      have htt0 : ∀ x, B x (tt 0) = 0 := by
        intro x
        simp only [tt, if_neg (by omega : (0:ℕ) ≠ 1)]
        exact hε0 0 rfl x
      have htt2 : ∀ j, 2 ≤ j → j ≤ s → ∀ x, B x (tt j) = B (T (j - 2)) x := by
        intro j hj1 hj2 x
        simp only [tt, if_neg (by omega : j ≠ 1)]
        exact hε2 j hj1 hj2 x
      have hftt : ∀ j, j ≤ s → B f' (tt j) = 0 := by
        intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with h | h | h
        · subst h; exact htt0 f'
        · subst h
          simp only [tt, if_pos rfl]
          rw [map_sub, map_smul, smul_eq_mul, hfe, mul_one, sub_self]
        · rw [htt2 j h hj f', hf', hTG (s - 1) (j - 2) (by omega) (by omega), if_neg (by omega)]
      have hff : B f' f' = 0 := by
        rw [hf' f', hf' (T (s - 1)), hTG (s - 1) (s - 1) (by omega) (by omega),
          if_neg (by omega)]
      refine ⟨s + 2, fun i => if i ≤ s then tt i else if i = s + 1 then f' else e',
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [if_pos (Nat.zero_le s)]
        intro h
        have := httL 0 (tt 1)
        rw [h, httW, hTG 0 1 (by omega) hs, if_pos rfl] at this
        simp at this
      · intro i j hi hj
        by_cases hi1 : i ≤ s
        · by_cases hj1 : j ≤ s
          · simp only [if_pos hi1, if_pos hj1]
            rw [httL, httW, hTG i j hi1 hj1]
          · by_cases hj2 : j = s + 1
            · simp only [if_pos hi1, if_neg hj1, if_pos hj2]
              rw [httL, hf', hTG (s - 1) i (by omega) hi1]
              by_cases his : i = s
              · rw [if_pos (by omega), if_pos (by omega)]
              · rw [if_neg (by omega), if_neg (by omega)]
            · simp only [if_pos hi1, if_neg hj1, if_neg hj2]
              rw [httL, hTW0 i e' he'L, if_neg (by omega)]
        · by_cases hi2 : i = s + 1
          · by_cases hj1 : j ≤ s
            · simp only [if_neg hi1, if_pos hi2, if_pos hj1]
              rw [hftt j hj1, if_neg (by omega)]
            · by_cases hj2 : j = s + 1
              · simp only [if_neg hi1, if_pos hi2, if_neg hj1, if_pos hj2]
                rw [hff, if_neg (by omega)]
              · simp only [if_neg hi1, if_pos hi2, if_neg hj1, if_neg hj2]
                rw [hfe, if_pos (by omega)]
          · simp only [if_neg hi1, if_neg hi2]
            rw [he'L, if_neg (by omega)]
      · intro x
        simp only [if_pos (Nat.zero_le s)]
        exact htt0 x
      · intro x
        simp only [if_neg (by omega : ¬ s + 2 ≤ s), if_neg (by omega : s + 2 ≠ s + 1)]
        exact he'L x
      · intro i hi x
        simp only [if_pos (by omega : i ≤ s)]
        rw [httL]
        by_cases h1 : i + 2 ≤ s
        · simp only [if_pos h1]
          rw [htt2 (i + 2) (by omega) h1, show i + 2 - 2 = i by omega]
        · by_cases h2 : i + 2 = s + 1
          · simp only [if_neg h1, if_pos h2]
            rw [hf' x, show s - 1 = i by omega]
          · simp only [if_neg h1, if_neg h2]
            rw [he'2 x, show s = i by omega]

end SngA

section Sing
variable {F : Type} [Field F]

theorem sng_exists (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V), Module.finrank F V = n → ¬ B.Nondegenerate →
    ∃ (m : ℕ) (v : ℕ → V), sng_Chain B m v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn hB
    apply sng_step B _ hB
    intro W hW hWnd
    exact ih (Module.finrank F W)
      (by rw [← hn]; exact Submodule.finrank_lt hW) W (B.restrict W)
      rfl hWnd

/-- S: a degenerate form has a two-sided orthogonal summand with a nilpotent Jordan Gram matrix. -/
theorem exists_jchain (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V), Module.finrank F V = n → ¬ B.Nondegenerate →
    ∃ (r : ℕ) (v : Fin (r + 1) → V) (W' : Submodule F V), LinearIndependent F v ∧
      (∀ i j : Fin (r + 1), B (v i) (v j) = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) ∧
      OrthSummand B (Submodule.span F (Set.range v)) W' := by
  intro V _ _ _ B hn hB
  obtain ⟨m, v, hv⟩ := sng_exists n V B hn hB
  exact sng_final B m v hv

end Sing

-- ===== part nda =====
section NdaBasic
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem nda_iso (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (u v : V) :
    B (σ u) (σ v) = B u v :=
  ((hσ v u).trans (hσ (σ u) v)).symm

theorem nda_iso_symm (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (u v : V) : B (σ.symm u) (σ.symm v) = B u v := by
  rw [← nda_iso B σ hσ (σ.symm u) (σ.symm v)]
  simp

theorem nda_end_pow (τ : V ≃ₗ[F] V) (n : ℕ) (v : V) :
    ((τ : Module.End F V) ^ n) v = (τ ^ n) v := by
  rw [Module.End.pow_apply, LinearEquiv.coe_pow]
  rfl

theorem nda_symm_pow_pow (σ : V ≃ₗ[F] V) (n : ℕ) (v : V) : (σ.symm ^ n) ((σ ^ n) v) = v := by
  show ((σ⁻¹ ^ n) * σ ^ n) v = v
  rw [inv_pow, inv_mul_cancel]
  rfl

theorem nda_pow_adj (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (n : ℕ) :
    ∀ u v : V, B (((σ : Module.End F V) ^ n) u) v = B u (((σ.symm : Module.End F V) ^ n) v) := by
  induction n with
  | zero => intro u v; simp
  | succ n ih =>
    intro u v
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    rw [← nda_iso B σ hσ u]
    simp

theorem nda_pev_adjoint (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (f : F[X]) (u v : V) :
    B (pev σ f u) v = B u (Polynomial.aeval (σ.symm : Module.End F V) f v) := by
  unfold pev
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.smul_apply, nda_pow_adj B σ hσ n]

theorem nda_aeval_symm_reverse (σ : V ≃ₗ[F] V) (f : F[X]) (v : V) :
    Polynomial.aeval (σ.symm : Module.End F V) f v =
      (σ.symm ^ f.natDegree) (pev σ f.reverse v) := by
  unfold pev
  rw [aeval_eq_sum_range,
    aeval_eq_sum_range' (n := f.natDegree + 1) (Nat.lt_succ_of_le (reverse_natDegree_le f))]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < f.natDegree + 1 := Finset.mem_range.mp hi
  rw [coeff_reverse, revAt_le (by omega)]
  have h1 : f.natDegree + 1 - 1 - i = f.natDegree - i := by omega
  rw [h1]
  congr 1
  have h2 : f.natDegree = (f.natDegree - i) + i := by omega
  conv_rhs => rw [h2, pow_add]
  rw [nda_end_pow, nda_end_pow, LinearEquiv.mul_apply, nda_symm_pow_pow]

theorem nda_pow_adj2 (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (n : ℕ) :
    ∀ u v : V, B u (((σ : Module.End F V) ^ n) v) = B (((σ.symm : Module.End F V) ^ n) u) v := by
  induction n with
  | zero => intro u v; simp
  | succ n ih =>
    intro u v
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    rw [← nda_iso B σ hσ _ v]
    simp

theorem nda_adj2 (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (f : F[X]) (u v : V) :
    B u (pev σ f v) = B (Polynomial.aeval (σ.symm : Module.End F V) f u) v := by
  unfold pev
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.smul_apply, nda_pow_adj2 B σ hσ n]

theorem nda_iso_symm_pow (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (n : ℕ) : ∀ u v : V, B ((σ.symm ^ n) u) ((σ.symm ^ n) v) = B u v := by
  induction n with
  | zero => intro u v; rfl
  | succ n ih =>
    intro u v
    rw [pow_succ, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, nda_iso_symm B σ hσ]

theorem nda_pev_pev (σ : V ≃ₗ[F] V) (f g : F[X]) (v : V) :
    pev σ f (pev σ g v) = pev σ (f * g) v := by
  simp [pev, map_mul, Module.End.mul_apply]

theorem nda_pev_add (σ : V ≃ₗ[F] V) (f g : F[X]) (v : V) :
    pev σ (f + g) v = pev σ f v + pev σ g v := by
  simp [pev]

theorem nda_pev_sub (σ : V ≃ₗ[F] V) (f g : F[X]) (v : V) :
    pev σ (f - g) v = pev σ f v - pev σ g v := by
  simp [pev]

theorem nda_pev_zero (σ : V ≃ₗ[F] V) (v : V) : pev σ 0 v = 0 := by
  simp [pev]

theorem nda_pev_one (σ : V ≃ₗ[F] V) (v : V) : pev σ 1 v = v := by
  simp [pev]

theorem nda_pev_C_mul (σ : V ≃ₗ[F] V) (a : F) (f : F[X]) (v : V) :
    pev σ (Polynomial.C a * f) v = a • pev σ f v := by
  simp [pev, Module.End.mul_apply]

theorem nda_pev_smul (σ : V ≃ₗ[F] V) (a : F) (f : F[X]) (v : V) :
    pev σ (a • f) v = a • pev σ f v := by
  simp [pev]

theorem nda_pev_C (σ : V ≃ₗ[F] V) (a : F) (v : V) :
    pev σ (Polynomial.C a) v = a • v := by
  simp [pev]

theorem nda_pev_comm (σ : V ≃ₗ[F] V) (f g : F[X]) (v : V) :
    pev σ f (pev σ g v) = pev σ g (pev σ f v) := by
  rw [nda_pev_pev, nda_pev_pev, mul_comm]

theorem nda_pev_X (σ : V ≃ₗ[F] V) (v : V) : pev σ X v = σ v := by
  simp [pev]

theorem nda_pow_eq_pev (σ : V ≃ₗ[F] V) (n : ℕ) (v : V) : (σ ^ n) v = pev σ (X ^ n) v := by
  rw [← nda_end_pow]
  simp [pev]

theorem nda_symm_pev_pow (σ : V ≃ₗ[F] V) (n : ℕ) (f : F[X]) (v : V) :
    (σ.symm ^ n) (pev σ f ((σ ^ n) v)) = pev σ f v := by
  rw [nda_pow_eq_pev σ n v, nda_pev_comm, ← nda_pow_eq_pev, nda_symm_pow_pow]

theorem nda_rev_pow (p : F[X]) (c : F) (hrev : p.reverse = Polynomial.C c * p) (j : ℕ) :
    (p ^ j).reverse = Polynomial.C (c ^ j) * p ^ j := by
  induction j with
  | zero => simpa using reverse_C (1 : F)
  | succ j ih =>
    rw [pow_succ, reverse_mul_of_domain, ih, hrev, pow_succ, C_mul]
    ring

theorem nda_adjP (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (P : F[X]) (c : F) (hP : P.reverse = Polynomial.C c * P) (u v : V) :
    B (pev σ P u) v = c * B u ((σ.symm ^ P.natDegree) (pev σ P v)) := by
  rw [nda_pev_adjoint B σ hσ, nda_aeval_symm_reverse, hP]
  have : pev σ (Polynomial.C c * P) v = c • pev σ P v := by
    simp [pev, Module.End.mul_apply]
  rw [this, map_smul, map_smul, smul_eq_mul]

theorem nda_RL0 (σ : V ≃ₗ[F] V) (p : F[X]) (hp : Irreducible p) (k : ℕ) (hk : 1 ≤ k)
    (v : V) (hv : pev σ (p ^ k) v = 0) (h : F[X]) (hh : ¬ p ∣ h) :
    ∃ s : F[X], pev σ (s * h * p ^ (k - 1)) v = pev σ (p ^ (k - 1)) v := by
  have hc : IsCoprime p h := (Irreducible.coprime_iff_not_dvd hp).mpr hh
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨b, ?_⟩
  have e : b * h * p ^ (k - 1) = p ^ (k - 1) - a * p ^ k := by
    have : p ^ k = p * p ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this]
    linear_combination (p ^ (k - 1)) * hab
  rw [e, nda_pev_sub, ← nda_pev_pev σ a (p ^ k) v, hv, map_zero, sub_zero]

theorem nda_RL (σ : V ≃ₗ[F] V) (p : F[X]) (hp : Irreducible p) (k : ℕ) (hk : 1 ≤ k)
    (v : V) (hv : pev σ (p ^ k) v = 0) (w : F[X]) (hw : ¬ p ^ k ∣ w) :
    ∃ g : F[X], pev σ (g * w) v = pev σ (p ^ (k - 1)) v := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (dvd_zero _)
  obtain ⟨j, w1, hw1, rfl⟩ := WfDvdMonoid.max_power_factor hw0 hp
  have hj : j < k := by
    by_contra hcon
    push Not at hcon
    exact hw (Dvd.dvd.mul_right (pow_dvd_pow p hcon) w1)
  obtain ⟨s, hs⟩ := nda_RL0 σ p hp k hk v hv w1 hw1
  refine ⟨s * p ^ (k - 1 - j), ?_⟩
  have e : s * p ^ (k - 1 - j) * (p ^ j * w1) = s * w1 * p ^ (k - 1) := by
    have : p ^ (k - 1) = p ^ (k - 1 - j) * p ^ j := by
      rw [← pow_add]
      congr 1
      omega
    rw [this]
    ring
  rw [e, hs]

theorem nda_pev_dvd (σ : V ≃ₗ[F] V) (P f : F[X]) (v : V) (hv : pev σ P v = 0) (hf : P ∣ f) :
    pev σ f v = 0 := by
  obtain ⟨t, rfl⟩ := hf
  rw [mul_comm, ← nda_pev_pev, hv, map_zero]

theorem nda_pev_mod (σ : V ≃ₗ[F] V) (P f : F[X]) (v : V) (hv : pev σ P v = 0) :
    pev σ f v = pev σ (f % P) v := by
  conv_lhs => rw [← EuclideanDomain.mod_add_div f P]
  rw [nda_pev_add, nda_pev_dvd σ P (P * (f / P)) v hv (dvd_mul_right _ _), add_zero]

theorem nda_aeval_mem (T : Module.End F V) (W : Submodule F V) (hT : ∀ w ∈ W, T w ∈ W)
    (f : F[X]) : ∀ w ∈ W, Polynomial.aeval T f w ∈ W := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    intro w hw
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (hp w hw) (hq w hw)
  | monomial n a =>
    intro w hw
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact W.smul_mem a (Module.End.pow_apply_mem_of_forall_mem n hT w hw)

theorem nda_orbit_zpow (σ : V ≃ₗ[F] V) (S : Set V) (j : ℤ) :
    ∀ w ∈ orbitSpan σ S, (σ ^ j) w ∈ orbitSpan σ S := by
  intro w hw
  have hle : orbitSpan σ S ≤
      (orbitSpan σ S).comap ((σ ^ j : V ≃ₗ[F] V) : V →ₗ[F] V) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, s, hs, rfl⟩
    show (σ ^ j) ((σ ^ m) s) ∈ orbitSpan σ S
    rw [← LinearEquiv.mul_apply, ← zpow_add]
    exact Submodule.subset_span ⟨j + m, s, hs, rfl⟩
  exact hle hw

theorem nda_orbit_pev (σ : V ≃ₗ[F] V) (S : Set V) (f : F[X]) :
    ∀ w ∈ orbitSpan σ S, pev σ f w ∈ orbitSpan σ S := by
  refine nda_aeval_mem _ _ (fun w hw => ?_) f
  have := nda_orbit_zpow σ S 1 w hw
  rwa [zpow_one] at this

theorem nda_orbit_symm (σ : V ≃ₗ[F] V) (S : Set V) (f : F[X]) :
    ∀ w ∈ orbitSpan σ S, Polynomial.aeval (σ.symm : Module.End F V) f w ∈ orbitSpan σ S := by
  refine nda_aeval_mem _ _ (fun w hw => ?_) f
  have := nda_orbit_zpow σ S (-1) w hw
  rwa [zpow_neg_one] at this

theorem nda_orbit_self (σ : V ≃ₗ[F] V) (S : Set V) (s : V) (hs : s ∈ S) :
    s ∈ orbitSpan σ S :=
  Submodule.subset_span ⟨0, s, hs, by simp⟩

theorem nda_rad_pev (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (S : Set V) (u : V) (hu : ∀ w ∈ orbitSpan σ S, B u w = 0) (s : F[X]) :
    ∀ w ∈ orbitSpan σ S, B (pev σ s u) w = 0 := by
  intro w hw
  rw [nda_pev_adjoint B σ hσ]
  exact hu _ (nda_orbit_symm σ S s w hw)

theorem nda_zpow_poly (σ : V ≃ₗ[F] V) (q : F[X]) (hq : ∀ v, σ.symm v = pev σ q v) (m : ℤ) :
    ∃ r : F[X], ∀ v, (σ ^ m) v = pev σ r v := by
  induction m using Int.induction_on with
  | zero => exact ⟨1, fun v => by simp [pev]⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * X, fun v => ?_⟩
    rw [zpow_add_one, LinearEquiv.mul_apply, hr, ← nda_pev_X σ v, nda_pev_pev]
  | pred n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * q, fun v => ?_⟩
    rw [zpow_sub_one, LinearEquiv.mul_apply, hr]
    show pev σ r (σ.symm v) = _
    rw [hq, nda_pev_pev]

theorem nda_symm_pow_poly (σ : V ≃ₗ[F] V) (q : F[X]) (hq : ∀ v, σ.symm v = pev σ q v)
    (n : ℕ) (v : V) : (σ.symm ^ n) v = pev σ (q ^ n) v := by
  induction n generalizing v with
  | zero => simp [pev]
  | succ n ih =>
    rw [pow_succ, LinearEquiv.mul_apply, hq, ih, nda_pev_pev, pow_succ, mul_comm]

theorem nda_aeval_symm_poly (σ : V ≃ₗ[F] V) (q : F[X]) (hq : ∀ v, σ.symm v = pev σ q v)
    (f : F[X]) (v : V) :
    Polynomial.aeval (σ.symm : Module.End F V) f v = pev σ (f.comp q) v := by
  have hE : (σ.symm : Module.End F V) = Polynomial.aeval (σ : Module.End F V) q :=
    LinearMap.ext (fun w => hq w)
  rw [hE]
  unfold pev
  rw [aeval_comp]

theorem nda_mem_orbit1 (σ : V ≃ₗ[F] V) (q : F[X]) (hq : ∀ v, σ.symm v = pev σ q v)
    (z u : V) (hu : u ∈ orbitSpan σ {z}) : ∃ f : F[X], u = pev σ f z := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m, s, hs, rfl⟩ := hw
    rw [Set.mem_singleton_iff] at hs
    subst hs
    obtain ⟨r, hr⟩ := nda_zpow_poly σ q hq m
    exact ⟨r, hr s⟩
  | zero => exact ⟨0, (nda_pev_zero σ z).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    exact ⟨f + g, by simp [pev]⟩
  | smul c a _ ha =>
    obtain ⟨f, rfl⟩ := ha
    exact ⟨Polynomial.C c * f, by simp [pev, Module.End.mul_apply]⟩

theorem nda_mem_orbit2 (σ : V ≃ₗ[F] V) (q : F[X]) (hq : ∀ v, σ.symm v = pev σ q v)
    (x y u : V) (hu : u ∈ orbitSpan σ {x, y}) :
    ∃ f g : F[X], u = pev σ f x + pev σ g y := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m, s, hs, rfl⟩ := hw
    obtain ⟨r, hr⟩ := nda_zpow_poly σ q hq m
    rcases hs with rfl | hs
    · exact ⟨r, 0, by rw [nda_pev_zero, add_zero, hr]⟩
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨0, r, by rw [nda_pev_zero, zero_add, hr]⟩
  | zero => exact ⟨0, 0, by rw [nda_pev_zero, nda_pev_zero, add_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, g, rfl⟩ := ha
    obtain ⟨f', g', rfl⟩ := hb
    exact ⟨f + f', g + g', by simp [pev]; abel⟩
  | smul c a _ ha =>
    obtain ⟨f, g, rfl⟩ := ha
    exact ⟨Polynomial.C c * f, Polynomial.C c * g, by simp [pev, Module.End.mul_apply]⟩

theorem nda_inv_poly [FiniteDimensional F V] (σ : V ≃ₗ[F] V) :
    ∃ q : F[X], ∀ v, σ.symm v = pev σ q v := by
  set μ := minpoly F (σ : Module.End F V) with hμdef
  have h0 : μ.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective σ.injective
  have hμ : Polynomial.aeval (σ : Module.End F V) μ = 0 := minpoly.aeval F _
  have key : ∀ w, pev σ (-Polynomial.C (μ.coeff 0)⁻¹ * μ.divX) (σ w) = w := by
    intro w
    have e1 : pev σ μ w = 0 := by simp [pev, hμ]
    rw [← divX_mul_X_add μ, nda_pev_add] at e1
    have e2 : pev σ (Polynomial.C (μ.coeff 0)) w = (μ.coeff 0) • w := by simp [pev]
    rw [e2] at e1
    have e3 : pev σ (μ.divX * X) w = -((μ.coeff 0) • w) := eq_neg_of_add_eq_zero_left e1
    rw [← nda_pev_X σ w, nda_pev_pev]
    have e4 : -Polynomial.C (μ.coeff 0)⁻¹ * μ.divX * X =
        Polynomial.C (-(μ.coeff 0)⁻¹) * (μ.divX * X) := by
      simp only [map_neg]
      ring
    rw [e4]
    have e5 : pev σ (Polynomial.C (-(μ.coeff 0)⁻¹) * (μ.divX * X)) w =
        (-(μ.coeff 0)⁻¹) • pev σ (μ.divX * X) w := by
      simp [pev, Module.End.mul_apply]
    rw [e5, e3, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
  refine ⟨-Polynomial.C (μ.coeff 0)⁻¹ * μ.divX, fun v => ?_⟩
  have := key (σ.symm v)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

theorem nda_pev_mem_span (σ : V ≃ₗ[F] V) (v : V) (N : ℕ) (f : F[X]) (hf : f.degree < N) :
    pev σ f v ∈ Submodule.span F (Set.range (fun i : Fin N => (σ ^ (i : ℤ)) v)) := by
  by_cases h0 : f = 0
  · subst h0
    rw [nda_pev_zero]
    exact Submodule.zero_mem _
  have hn : f.natDegree < N := (natDegree_lt_iff_degree_lt h0).mpr hf
  unfold pev
  rw [aeval_eq_sum_range' hn, LinearMap.sum_apply]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩)
  simp only [zpow_natCast]
  rw [nda_end_pow]

theorem nda_pev_sum_fin (σ : V ≃ₗ[F] V) (N : ℕ) (b : Fin N → F) (v : V) :
    pev σ (∑ i : Fin N, Polynomial.C (b i) * X ^ (i : ℕ)) v = ∑ i : Fin N, b i • (σ ^ (i : ℤ)) v := by
  unfold pev
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, aeval_C, aeval_X_pow, Module.End.mul_apply, Module.algebraMap_end_apply,
    nda_end_pow, zpow_natCast]

theorem nda_nondeg_of_left (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (S : Set V) (h : ∀ u ∈ orbitSpan σ S, (∀ w ∈ orbitSpan σ S, B u w = 0) → u = 0) :
    (B.restrict (orbitSpan σ S)).Nondegenerate := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩ hrad
    exact Subtype.ext (h u hu (fun w hw => hrad ⟨w, hw⟩))
  · rintro ⟨u, hu⟩ hrad
    apply Subtype.ext
    refine h u hu (fun w hw => ?_)
    have hmem : σ.symm w ∈ orbitSpan σ S := by
      have := nda_orbit_zpow σ S (-1) w hw
      rwa [zpow_neg_one] at this
    have h1 : B (σ.symm w) u = 0 := hrad ⟨σ.symm w, hmem⟩
    rwa [hσ u (σ.symm w), LinearEquiv.apply_symm_apply] at h1

end NdaBasic

section NdaMain
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- P1: adjoint of a polynomial in `σ`. -/
theorem pev_adjoint (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ)
    (f : F[X]) (u v : V) :
    B (pev σ f u) v = B u (Polynomial.aeval (σ.symm : Module.End F V) f v) :=
  nda_pev_adjoint B σ hσ f u v

/-- P2: `f(σ⁻¹) = σ^{-deg f} ∘ (reverse f)(σ)`. -/
theorem aeval_symm_reverse (σ : V ≃ₗ[F] V) (f : F[X]) (v : V) :
    Polynomial.aeval (σ.symm : Module.End F V) f v =
      (σ.symm ^ f.natDegree) (pev σ f.reverse v) :=
  nda_aeval_symm_reverse σ f v

/-- A1: self-reciprocal irreducible `p`, cyclic nondegenerate piece. -/
theorem caseA1 (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (σ : V ≃ₗ[F] V)
    (hσ : IsCosq B σ) (p : F[X]) (hp : Irreducible p) (c : F) (hc : c ≠ 0)
    (hrev : p.reverse = Polynomial.C c * p)
    (k : ℕ) (hk : 1 ≤ k) (z : V) (hz : pev σ (p ^ k) z = 0) (g : F[X])
    (hg : B z (pev σ (g * p ^ (k - 1)) z) ≠ 0) :
    (B.restrict (orbitSpan σ {z})).Nondegenerate := by
  obtain ⟨q, hq⟩ := nda_inv_poly σ
  have hPrev := nda_rev_pow p c hrev (k - 1)
  have hc' : c ^ (k - 1) ≠ 0 := pow_ne_zero _ hc
  have hzW : z ∈ orbitSpan σ {z} := nda_orbit_self σ {z} z rfl
  refine nda_nondeg_of_left B σ hσ {z} (fun u hu hrad' => ?_)
  obtain ⟨f, rfl⟩ := nda_mem_orbit1 σ q hq z u hu
  by_contra hne
  have hf : ¬ p ^ k ∣ f := fun hdvd => hne (nda_pev_dvd σ (p ^ k) f z hz hdvd)
  obtain ⟨g', hg'⟩ := nda_RL σ p hp k hk z hz f hf
  have h1 : ∀ w ∈ orbitSpan σ {z}, B (pev σ (p ^ (k - 1)) z) w = 0 := by
    intro w hw
    rw [← hg', ← nda_pev_pev]
    exact nda_rad_pev B σ hσ {z} _ hrad' g' w hw
  have hmem : (σ ^ (p ^ (k - 1)).natDegree) (pev σ g z) ∈ orbitSpan σ {z} := by
    have := nda_orbit_zpow σ {z} ((p ^ (k - 1)).natDegree : ℤ) _ (nda_orbit_pev σ {z} g z hzW)
    rwa [zpow_natCast] at this
  have h2 := h1 _ hmem
  rw [nda_adjP B σ hσ _ _ hPrev, nda_symm_pev_pow, nda_pev_pev, mul_comm (p ^ (k - 1)) g] at h2
  exact hg ((mul_eq_zero.mp h2).resolve_left hc')

/-- A2: self-reciprocal irreducible `p`, alternating top layer: two-generator piece. -/
theorem caseA2 (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (σ : V ≃ₗ[F] V)
    (hσ : IsCosq B σ) (p : F[X]) (hp : Irreducible p) (c : F) (hc : c ≠ 0)
    (hrev : p.reverse = Polynomial.C c * p)
    (k : ℕ) (hk : 1 ≤ k) (x y : V) (hx : pev σ (p ^ k) x = 0) (hy : pev σ (p ^ k) y = 0)
    (hxy : B x (pev σ (p ^ (k - 1)) y) ≠ 0)
    (hxx : ∀ g : F[X], B x (pev σ (g * p ^ (k - 1)) x) = 0)
    (hyy : ∀ g : F[X], B y (pev σ (g * p ^ (k - 1)) y) = 0) :
    ∃ (a b : ℕ) (e : F[X]),
      LinearIndependent F
        (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y)) ∧
      orbitSpan σ {x, y} ≤ Submodule.span F (Set.range
        (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y))) ∧
      (B.restrict (orbitSpan σ {x, y})).Nondegenerate ∧
      (∀ m : ℤ, B x ((σ ^ m) (pev σ e y)) = B y ((σ ^ m) x)) ∧
      (∀ m : ℤ, B (pev σ e y) ((σ ^ m) (pev σ e y)) = B y ((σ ^ m) y)) := by
  obtain ⟨q, hq⟩ := nda_inv_poly σ
  have hPrev := nda_rev_pow p c hrev (k - 1)
  have hc' : c ^ (k - 1) ≠ 0 := pow_ne_zero _ hc
  have hxW : x ∈ orbitSpan σ {x, y} := nda_orbit_self σ _ x (Set.mem_insert x {y})
  have hyW : y ∈ orbitSpan σ {x, y} :=
    nda_orbit_self σ _ y (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hσxW : σ x ∈ orbitSpan σ {x, y} := by
    have := nda_orbit_zpow σ {x, y} 1 x hxW
    rwa [zpow_one] at this
  have hPp : p ^ (k - 1) * p = p ^ k := by
    rw [← pow_succ]
    congr 1
    omega
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  -- moving `p^(k-1)` across `B`
  have Lxx : ∀ h : F[X], B (pev σ (p ^ (k - 1) * h) x) (σ x) = 0 := by
    intro h
    rw [← nda_pev_pev, nda_adjP B σ hσ _ _ hPrev, nda_pev_adjoint B σ hσ, nda_aeval_symm_poly σ q hq,
      nda_symm_pow_poly σ q hq, ← nda_pev_X σ x, nda_pev_pev, nda_pev_pev, nda_pev_pev,
      show h.comp q * q ^ (p ^ (k - 1)).natDegree * p ^ (k - 1) * X =
        (h.comp q * q ^ (p ^ (k - 1)).natDegree * X) * p ^ (k - 1) by ring, hxx, mul_zero]
  have Lyx : B (pev σ (p ^ (k - 1)) y) (σ x) =
      c ^ (k - 1) * (c ^ (k - 1) * B x (pev σ (p ^ (k - 1)) y)) := by
    rw [nda_adjP B σ hσ _ _ hPrev, hσ _ y]
    congr 1
    rw [nda_symm_pow_poly σ q hq, nda_pev_comm σ (q ^ _) (p ^ (k - 1)),
      ← nda_symm_pow_poly σ q hq, nda_adjP B σ hσ _ _ hPrev, nda_iso_symm_pow B σ hσ,
      ← nda_pev_X σ y, nda_pev_comm, nda_pev_X, nda_iso B σ hσ]
  have Lxy : B (pev σ (p ^ (k - 1)) x) ((σ ^ (p ^ (k - 1)).natDegree) y) =
      c ^ (k - 1) * B x (pev σ (p ^ (k - 1)) y) := by
    rw [nda_adjP B σ hσ _ _ hPrev, nda_symm_pev_pow]
  -- top layer lemma
  have TL : ∀ f0 g0 : F[X], (∀ w ∈ orbitSpan σ {x, y},
      B (pev σ (p ^ (k - 1) * f0) x + pev σ (p ^ (k - 1) * g0) y) w = 0) → p ∣ f0 ∧ p ∣ g0 := by
    intro f0 g0 hrad
    by_cases hg0 : p ∣ g0
    · refine ⟨?_, hg0⟩
      by_contra hf0
      obtain ⟨g1, rfl⟩ := hg0
      have hy0 : pev σ (p ^ (k - 1) * (p * g1)) y = 0 :=
        nda_pev_dvd σ (p ^ k) _ y hy ⟨g1, by rw [← mul_assoc, hPp]⟩
      rw [hy0, add_zero] at hrad
      obtain ⟨s, hs⟩ := nda_RL0 σ p hp k hk x hx f0 hf0
      have hrad2 : ∀ w ∈ orbitSpan σ {x, y}, B (pev σ (p ^ (k - 1)) x) w = 0 := by
        intro w hw
        rw [← hs, show s * f0 * p ^ (k - 1) = s * (p ^ (k - 1) * f0) by ring, ← nda_pev_pev]
        exact nda_rad_pev B σ hσ _ _ hrad s w hw
      have hmem : (σ ^ (p ^ (k - 1)).natDegree) y ∈ orbitSpan σ {x, y} := by
        have := nda_orbit_zpow σ {x, y} ((p ^ (k - 1)).natDegree : ℤ) y hyW
        rwa [zpow_natCast] at this
      have h3 := hrad2 _ hmem
      rw [Lxy] at h3
      exact hxy ((mul_eq_zero.mp h3).resolve_left hc')
    · exfalso
      obtain ⟨s, hs⟩ := nda_RL0 σ p hp k hk y hy g0 hg0
      have hrad2 := nda_rad_pev B σ hσ _ _ hrad s (σ x) hσxW
      have e1 : pev σ s (pev σ (p ^ (k - 1) * f0) x + pev σ (p ^ (k - 1) * g0) y) =
          pev σ (p ^ (k - 1) * (s * f0)) x + pev σ (p ^ (k - 1)) y := by
        rw [map_add, nda_pev_pev, nda_pev_pev, ← hs,
          show s * (p ^ (k - 1) * f0) = p ^ (k - 1) * (s * f0) by ring,
          show s * (p ^ (k - 1) * g0) = s * g0 * p ^ (k - 1) by ring]
      rw [e1, map_add, LinearMap.add_apply, Lxx, Lyx, zero_add] at hrad2
      rcases mul_eq_zero.mp hrad2 with h4 | h4
      · exact hc' h4
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact hc' h5
      · exact hxy h5
  -- key lemma
  have KL : ∀ i : ℕ, i ≤ k → ∀ f g : F[X], (∀ w ∈ orbitSpan σ {x, y},
      B (pev σ f x + pev σ g y) w = 0) → p ^ i ∣ f ∧ p ^ i ∣ g := by
    intro i
    induction i with
    | zero => intro _ f g _; simp
    | succ i ih =>
      intro hi f g hrad
      obtain ⟨⟨f', rfl⟩, ⟨g', rfl⟩⟩ := ih (by omega) f g hrad
      have hrad' := nda_rad_pev B σ hσ _ _ hrad (p ^ (k - 1 - i))
      have e : pev σ (p ^ (k - 1 - i)) (pev σ (p ^ i * f') x + pev σ (p ^ i * g') y) =
          pev σ (p ^ (k - 1) * f') x + pev σ (p ^ (k - 1) * g') y := by
        have hpow : p ^ (k - 1) = p ^ (k - 1 - i) * p ^ i := by
          rw [← pow_add]
          congr 1
          omega
        rw [map_add, nda_pev_pev, nda_pev_pev, hpow, mul_assoc, mul_assoc]
      rw [e] at hrad'
      obtain ⟨⟨f'', rfl⟩, ⟨g'', rfl⟩⟩ := TL f' g' hrad'
      exact ⟨⟨f'', by ring⟩, ⟨g'', by ring⟩⟩
  have KLk := KL k le_rfl
  set N := (p ^ k).natDegree with hNdef
  have hdeg : (p ^ k).degree = N := degree_eq_natDegree hpk0
  -- spanning
  have hspan : orbitSpan σ {x, y} ≤ Submodule.span F (Set.range
      (Sum.elim (fun i : Fin N => (σ ^ (i : ℤ)) x) (fun j : Fin N => (σ ^ (j : ℤ)) y))) := by
    intro u hu
    obtain ⟨f, g, rfl⟩ := nda_mem_orbit2 σ q hq x y u hu
    rw [nda_pev_mod σ (p ^ k) f x hx, nda_pev_mod σ (p ^ k) g y hy]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_mono ?_
        (nda_pev_mem_span σ x N _ (by rw [← hdeg]; exact degree_mod_lt f hpk0))
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · refine Submodule.span_mono ?_
        (nda_pev_mem_span σ y N _ (by rw [← hdeg]; exact degree_mod_lt g hpk0))
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inr i, rfl⟩
  -- linear independence
  have hli : LinearIndependent F
      (Sum.elim (fun i : Fin N => (σ ^ (i : ℤ)) x) (fun j : Fin N => (σ ^ (j : ℤ)) y)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 : pev σ (∑ i : Fin N, Polynomial.C (a (Sum.inl i)) * X ^ (i : ℕ)) x +
        pev σ (∑ i : Fin N, Polynomial.C (a (Sum.inr i)) * X ^ (i : ℕ)) y = 0 := by
      rw [nda_pev_sum_fin, nda_pev_sum_fin, ← ha, Fintype.sum_sum_type]
      simp
    have hrad0 : ∀ w ∈ orbitSpan σ {x, y},
        B (pev σ (∑ i : Fin N, Polynomial.C (a (Sum.inl i)) * X ^ (i : ℕ)) x +
          pev σ (∑ i : Fin N, Polynomial.C (a (Sum.inr i)) * X ^ (i : ℕ)) y) w = 0 := by
      intro w _
      rw [h0, map_zero, LinearMap.zero_apply]
    obtain ⟨hdx, hdy⟩ := KLk _ _ hrad0
    have hfx0 := eq_zero_of_dvd_of_degree_lt hdx (by rw [hdeg]; exact degree_sum_fin_lt _)
    have hfy0 := eq_zero_of_dvd_of_degree_lt hdy (by rw [hdeg]; exact degree_sum_fin_lt _)
    intro i
    rcases i with i | i
    · have := congrArg (fun f => Polynomial.coeff f i) hfx0
      simpa [Fin.val_inj] using this
    · have := congrArg (fun f => Polynomial.coeff f i) hfy0
      simpa [Fin.val_inj] using this
  -- nondegeneracy
  have hnd : (B.restrict (orbitSpan σ {x, y})).Nondegenerate := by
    refine nda_nondeg_of_left B σ hσ {x, y} (fun u hu hrad' => ?_)
    obtain ⟨f, g, rfl⟩ := nda_mem_orbit2 σ q hq x y u hu
    obtain ⟨hf, hg⟩ := KLk f g hrad'
    rw [nda_pev_dvd σ _ f x hx hf, nda_pev_dvd σ _ g y hy hg, add_zero]
  -- the twist
  have NL : ∀ w : F[X], (∀ a : F[X], B x (pev σ (w * a) y) = 0) → p ^ k ∣ w := by
    intro w hw
    by_contra hcon
    obtain ⟨g, hg⟩ := nda_RL σ p hp k hk y hy w hcon
    apply hxy
    rw [← hg, mul_comm]
    exact hw g
  have hred : ∀ e a : F[X], pev σ (e * a) y = pev σ (e * (a % p ^ k)) y := by
    intro e a
    rw [← nda_pev_pev, ← nda_pev_pev, ← nda_pev_mod σ (p ^ k) a y hy]
  have hmemLT : ∀ a : F[X], a % p ^ k ∈ Polynomial.degreeLT F N := fun a => by
    rw [Polynomial.mem_degreeLT, ← hdeg]
    exact degree_mod_lt a hpk0
  let Φ : Polynomial.degreeLT F N →ₗ[F] Polynomial.degreeLT F N →ₗ[F] F :=
    LinearMap.mk₂ F (fun e g => B x (pev σ ((e : F[X]) * (g : F[X])) y))
      (by intro e1 e2 g; simp [add_mul, nda_pev_add])
      (by intro c e g; simp [nda_pev_smul])
      (by intro e g1 g2; simp [mul_add, nda_pev_add])
      (by intro c e g; simp [nda_pev_smul])
  let ψ : Polynomial.degreeLT F N →ₗ[F] F :=
    { toFun := fun g => B y (pev σ (g : F[X]) x)
      map_add' := by intro g1 g2; simp [nda_pev_add]
      map_smul' := by intro c g; simp [nda_pev_smul] }
  have : FiniteDimensional F (Polynomial.degreeLT F N) :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv F N).symm
  have hfr : Module.finrank F (Polynomial.degreeLT F N) =
      Module.finrank F (Polynomial.degreeLT F N →ₗ[F] F) := Subspace.dual_finrank_eq.symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have h1 : ∀ a : F[X], B x (pev σ ((e : F[X]) * a) y) = 0 := by
      intro a
      rw [hred]
      have := LinearMap.congr_fun he ⟨a % p ^ k, hmemLT a⟩
      rw [LinearMap.zero_apply] at this
      exact this
    have hdvd := NL _ h1
    apply Subtype.ext
    exact eq_zero_of_dvd_of_degree_lt hdvd (by rw [hdeg]; exact Polynomial.mem_degreeLT.mp e.2)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  obtain ⟨e0, he0⟩ := hsurj ψ
  have h1' : ∀ a : F[X], B x (pev σ ((e0 : F[X]) * a) y) = B y (pev σ a x) := by
    intro a
    rw [hred, nda_pev_mod σ (p ^ k) a x hx]
    have := LinearMap.congr_fun he0 ⟨a % p ^ k, hmemLT a⟩
    exact this
  set e : F[X] := (e0 : F[X]) with hedef
  have step : ∀ a : F[X], B x (pev σ (e * (e.comp q * a)) y) = B x (pev σ a y) := by
    intro a
    calc B x (pev σ (e * (e.comp q * a)) y)
        = B y (pev σ (e.comp q * a) x) := h1' _
      _ = B (pev σ (e.comp q * a) x) (σ y) := hσ _ y
      _ = B (pev σ a x) (pev σ e (σ y)) := by
        rw [← nda_pev_pev, ← nda_aeval_symm_poly σ q hq, ← nda_adj2 B σ hσ]
      _ = B x (pev σ (e * (a.comp q * X)) y) := by
        rw [nda_pev_adjoint B σ hσ, nda_aeval_symm_poly σ q hq, ← nda_pev_X σ y, nda_pev_pev,
          nda_pev_pev, show a.comp q * e * X = e * (a.comp q * X) by ring]
      _ = B y (pev σ (a.comp q * X) x) := h1' _
      _ = B (pev σ (a.comp q * X) x) (σ y) := hσ _ y
      _ = B (σ x) (pev σ a (σ y)) := by
        rw [← nda_pev_pev, nda_pev_X, ← nda_aeval_symm_poly σ q hq, ← nda_adj2 B σ hσ]
      _ = B x (pev σ a y) := by
        rw [← nda_pev_X σ y, nda_pev_comm, nda_pev_X, nda_iso B σ hσ]
  have hclaim : ∀ a : F[X], B x (pev σ ((e.comp q * e - 1) * a) y) = 0 := by
    intro a
    rw [show (e.comp q * e - 1) * a = e * (e.comp q * a) - a by ring, nda_pev_sub, map_sub, step,
      sub_self]
  have hinv : pev σ (e.comp q) (pev σ e y) = y := by
    have h5 := nda_pev_dvd σ _ _ y hy (NL _ hclaim)
    rw [nda_pev_sub, nda_pev_one, sub_eq_zero, ← nda_pev_pev] at h5
    exact h5
  refine ⟨N, N, e, hli, hspan, hnd, ?_, ?_⟩
  · intro m
    obtain ⟨r, hr⟩ := nda_zpow_poly σ q hq m
    rw [hr, hr, nda_pev_pev, mul_comm, h1']
  · intro m
    obtain ⟨r, hr⟩ := nda_zpow_poly σ q hq m
    rw [nda_pev_adjoint B σ hσ, nda_aeval_symm_poly σ q hq, hr, hr, nda_pev_comm σ (e.comp q) r, hinv]

end NdaMain

-- ===== part ndb =====
section NdbBasic
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem ndb_pow_apply (σ : V ≃ₗ[F] V) (n : ℕ) (w : V) :
    ((σ : Module.End F V) ^ n) w = (σ ^ n) w := by
  simp [Module.End.pow_apply, LinearEquiv.coe_pow]

theorem ndb_pev_mul (σ : V ≃ₗ[F] V) (f g : F[X]) (w : V) :
    pev σ (f * g) w = pev σ f (pev σ g w) := by
  simp [pev, Module.End.mul_apply]

theorem ndb_pev_add (σ : V ≃ₗ[F] V) (f g : F[X]) (w : V) :
    pev σ (f + g) w = pev σ f w + pev σ g w := by
  simp [pev]

theorem ndb_pev_one (σ : V ≃ₗ[F] V) (w : V) : pev σ 1 w = w := by
  simp [pev]

theorem ndb_pev_X (σ : V ≃ₗ[F] V) (w : V) : pev σ X w = σ w := by
  simp [pev]

theorem ndb_pev_C (σ : V ≃ₗ[F] V) (r : F) (w : V) : pev σ (C r) w = r • w := by
  simp [pev, Module.algebraMap_end_apply]

theorem ndb_pev_X_pow (σ : V ≃ₗ[F] V) (n : ℕ) (w : V) : pev σ (X ^ n) w = (σ ^ n) w := by
  simp [pev, Module.End.pow_apply, LinearEquiv.coe_pow]

theorem ndb_pev_C_mul_X_pow (σ : V ≃ₗ[F] V) (r : F) (n : ℕ) (w : V) :
    pev σ (C r * X ^ n) w = r • (σ ^ n) w := by
  rw [ndb_pev_mul, ndb_pev_C, ndb_pev_X_pow]

theorem ndb_pev_monomial (σ : V ≃ₗ[F] V) (r : F) (n : ℕ) (w : V) :
    pev σ (monomial n r) w = r • (σ ^ n) w := by
  rw [← C_mul_X_pow_eq_monomial, ndb_pev_C_mul_X_pow]

theorem ndb_pev_pev (σ : V ≃ₗ[F] V) (f g : F[X]) (w : V) :
    pev σ f (pev σ g w) = pev σ g (pev σ f w) := by
  rw [← ndb_pev_mul, mul_comm, ndb_pev_mul]

theorem ndb_pev_comm (σ : V ≃ₗ[F] V) (f : F[X]) (w : V) : pev σ f (σ w) = σ (pev σ f w) := by
  rw [← ndb_pev_X σ w, ndb_pev_pev, ndb_pev_X]

theorem ndb_pev_comm_pow (σ : V ≃ₗ[F] V) (f : F[X]) (n : ℕ) (w : V) :
    pev σ f ((σ ^ n) w) = (σ ^ n) (pev σ f w) := by
  rw [← ndb_pev_X_pow σ n w, ndb_pev_pev, ndb_pev_X_pow]

theorem ndb_pev_comm_symm (σ : V ≃ₗ[F] V) (f : F[X]) (n : ℕ) (w : V) :
    pev σ f ((σ ^ n).symm w) = (σ ^ n).symm (pev σ f w) := by
  apply (σ ^ n).injective
  rw [← ndb_pev_comm_pow]
  simp

theorem ndb_pev_comm_zpow (σ : V ≃ₗ[F] V) (f : F[X]) (m : ℤ) (w : V) :
    pev σ f ((σ ^ m) w) = (σ ^ m) (pev σ f w) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact ndb_pev_comm_pow σ f n w
  | negSucc n =>
    rw [zpow_negSucc]
    exact ndb_pev_comm_symm σ f (n + 1) w

theorem ndb_iso (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (u v : V) :
    B (σ u) (σ v) = B u v := by
  rw [← hσ (σ u) v, ← hσ v u]

theorem ndb_iso_pow (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (n : ℕ)
    (u v : V) : B ((σ ^ n) u) ((σ ^ n) v) = B u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ndb_iso B σ hσ, ih]

theorem ndb_adjL (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (N : ℕ)
    (f : F[X]) (hf : f.natDegree ≤ N) (a b : V) :
    B (pev σ f a) ((σ ^ N) b) = B a (pev σ (reflect N f) b) := by
  refine Polynomial.induction_with_natDegree_le
    (fun f => B (pev σ f a) ((σ ^ N) b) = B a (pev σ (reflect N f) b)) N ?_ ?_ ?_ f hf
  · simp [pev]
  · intro n r _ hn
    have hpow : σ ^ N = σ ^ n * σ ^ (N - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
    rw [ndb_pev_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le hn, ndb_pev_C_mul_X_pow, hpow,
      LinearEquiv.mul_apply, map_smul, LinearMap.smul_apply, ndb_iso_pow B σ hσ, map_smul]
  · intro f g _ _ hf hg
    rw [ndb_pev_add, reflect_add, ndb_pev_add, map_add, LinearMap.add_apply, map_add, hf, hg]

theorem ndb_adjR (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (N : ℕ)
    (f : F[X]) (hf : f.natDegree ≤ N) (a b : V) :
    B ((σ ^ N) a) (pev σ f b) = B (pev σ (reflect N f) a) b := by
  refine Polynomial.induction_with_natDegree_le
    (fun f => B ((σ ^ N) a) (pev σ f b) = B (pev σ (reflect N f) a) b) N ?_ ?_ ?_ f hf
  · simp [pev]
  · intro n r _ hn
    have hpow : σ ^ N = σ ^ n * σ ^ (N - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
    rw [ndb_pev_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le hn, ndb_pev_C_mul_X_pow, hpow,
      LinearEquiv.mul_apply, map_smul, ndb_iso_pow B σ hσ, map_smul, LinearMap.smul_apply]
  · intro f g _ _ hf hg
    rw [ndb_pev_add, reflect_add, ndb_pev_add, map_add, map_add, LinearMap.add_apply, hf, hg]

theorem ndb_reflect_reflect (N : ℕ) (f : F[X]) : reflect N (reflect N f) = f := by
  ext i
  simp

theorem ndb_reverse_pow (f : F[X]) (n : ℕ) : reverse (f ^ n) = (reverse f) ^ n := by
  induction n with
  | zero => simpa using reverse_C (1 : F)
  | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

theorem ndb_natDegree_reverse (f : F[X]) (h0 : f.coeff 0 ≠ 0) :
    (reverse f).natDegree = f.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (Or.inr h0), Nat.sub_zero]

theorem ndb_reverse_reverse (f : F[X]) (h0 : f.coeff 0 ≠ 0) : reverse (reverse f) = f := by
  conv_lhs => rw [reverse, ndb_natDegree_reverse f h0]
  exact ndb_reflect_reflect _ _

theorem ndb_selfrec (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (p : F[X])
    (c : F) (hrev : p.reverse = C c * p) (z : V) (hz : pev σ p z = 0) (w : V) :
    B (pev σ p w) z = 0 := by
  have h1 := ndb_adjL B σ hσ p.natDegree p le_rfl w ((σ ^ p.natDegree).symm z)
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [h1]
  have : reflect p.natDegree p = p.reverse := rfl
  rw [this, hrev, ndb_pev_mul, ndb_pev_comm_symm, hz, map_zero, map_zero, map_zero]

theorem ndb_fact (μ p : F[X]) (hμ : μ ≠ 0) (hp : Irreducible p) (hdvd : p ∣ μ) :
    ∃ m r, 1 ≤ m ∧ μ = p ^ m * r ∧ ¬ p ∣ r := by
  obtain ⟨n, a, hna, hμa⟩ := WfDvdMonoid.max_power_factor hμ hp
  refine ⟨n, a, ?_, hμa, hna⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [pow_zero, one_mul] at hμa
    exact absurd (hμa ▸ hdvd) hna
  · exact h

theorem ndb_unit_of_rev (a : F[X]) (ha0 : a.coeff 0 ≠ 0) (hu : IsUnit (reverse a)) :
    IsUnit a := by
  have h1 : (reverse a).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [ndb_natDegree_reverse a ha0] at h1
  rw [eq_C_of_natDegree_eq_zero h1]
  exact isUnit_C.2 (IsUnit.mk0 _ ha0)

theorem ndb_rev_irred (p : F[X]) (hp : Irreducible p) (h0 : p.coeff 0 ≠ 0) :
    Irreducible (reverse p) := by
  have hdeg : (reverse p).natDegree = p.natDegree := ndb_natDegree_reverse p h0
  have hq0 : (reverse p).coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hp.ne_zero
  refine irreducible_iff.2 ⟨?_, ?_⟩
  · intro hu
    have h1 := natDegree_eq_zero_of_isUnit hu
    have h2 := hp.natDegree_pos
    omega
  · intro a b hab
    have hpab : p = reverse a * reverse b := by
      rw [← reverse_mul_of_domain, ← hab, ndb_reverse_reverse p h0]
    have hc : a.coeff 0 * b.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hab]
      exact hq0
    rcases hp.isUnit_or_isUnit hpab with h | h
    · exact Or.inl (ndb_unit_of_rev a (left_ne_zero_of_mul hc) h)
    · exact Or.inr (ndb_unit_of_rev b (right_ne_zero_of_mul hc) h)

theorem ndb_gcd (σ : V ≃ₗ[F] V) (f : F[X]) (hf : Prime f) (j : ℕ) (z : V)
    (hz : pev σ (f ^ (j + 1)) z = 0) (g : F[X]) :
    f ^ (j + 1) ∣ g ∨ ∃ a : F[X], pev σ (a * g) z = pev σ (f ^ j) z := by
  classical
  obtain ⟨i, hi, hassoc⟩ :=
    (dvd_prime_pow hf (j + 1)).1 (EuclideanDomain.gcd_dvd_right g (f ^ (j + 1)))
  rcases Nat.lt_or_ge i (j + 1) with hij | hij
  · right
    obtain ⟨u, hu⟩ := hassoc
    have hD := EuclideanDomain.gcd_eq_gcd_ab g (f ^ (j + 1))
    refine ⟨f ^ (j - i) * ↑u * EuclideanDomain.gcdA g (f ^ (j + 1)), ?_⟩
    have key : f ^ j = f ^ (j - i) * ↑u * EuclideanDomain.gcdA g (f ^ (j + 1)) * g +
        (f ^ (j - i) * ↑u * EuclideanDomain.gcdB g (f ^ (j + 1))) * f ^ (j + 1) := by
      calc f ^ j = f ^ (j - i) * f ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = f ^ (j - i) * (EuclideanDomain.gcd g (f ^ (j + 1)) * ↑u) := by rw [hu]
        _ = _ := by rw [hD]; ring
    rw [key, ndb_pev_add, ndb_pev_mul _ _ (f ^ (j + 1)), hz, map_zero, add_zero]
  · left
    have hi' : i = j + 1 := le_antisymm hi hij
    subst hi'
    exact hassoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_left g _)

theorem ndb_indL (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (u t : V)
    (hu : ∀ m : ℤ, B u ((σ ^ m) t) = 0) (a : F[X]) (m : ℤ) :
    B (pev σ a u) ((σ ^ m) t) = 0 := by
  induction a using Polynomial.induction_on' with
  | add f g hf hg => rw [ndb_pev_add, map_add, LinearMap.add_apply, hf, hg, add_zero]
  | monomial n c =>
    rw [ndb_pev_monomial, map_smul, LinearMap.smul_apply]
    have : σ ^ m = σ ^ n * σ ^ (m - n) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [this, LinearEquiv.mul_apply, ndb_iso_pow B σ hσ, hu, smul_zero]

theorem ndb_genL (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (f : F[X])
    (hf : Prime f) (j : ℕ) (z t : V) (hz : pev σ (f ^ (j + 1)) z = 0)
    (hzt : ∃ m : ℤ, B (pev σ (f ^ j) z) ((σ ^ m) t) ≠ 0)
    (g : F[X]) (hg : ∀ m : ℤ, B (pev σ g z) ((σ ^ m) t) = 0) : pev σ g z = 0 := by
  rcases ndb_gcd σ f hf j z hz g with hdvd | ⟨a, ha⟩
  · obtain ⟨c, rfl⟩ := hdvd
    rw [mul_comm, ndb_pev_mul, hz, map_zero]
  · exfalso
    obtain ⟨m, hm⟩ := hzt
    apply hm
    rw [← ha, ndb_pev_mul]
    exact ndb_indL B σ hσ _ t hg a m

theorem ndb_orb (σ : V ≃ₗ[F] V) (f : F[X]) (hf0 : f.coeff 0 ≠ 0) (z : V)
    (hz : pev σ f z = 0) (m : ℤ) : ∃ g : F[X], (σ ^ m) z = pev σ g z := by
  obtain ⟨h, hh⟩ := X_dvd_sub_C (p := f)
  have hinv : ∀ g : F[X], σ.symm (pev σ g z) = pev σ (C (-(f.coeff 0)⁻¹) * h * g) z := by
    intro g
    set w := pev σ g z with hwdef
    have hw : pev σ f w = 0 := by rw [hwdef, ndb_pev_pev, hz, map_zero]
    have hf : f = X * h + C (f.coeff 0) := by rw [← hh]; ring
    have h2 : σ (pev σ h w) = -((f.coeff 0) • w) := by
      rw [hf, ndb_pev_add, ndb_pev_mul, ndb_pev_X, ndb_pev_C] at hw
      exact eq_neg_of_add_eq_zero_left hw
    apply σ.injective
    rw [LinearEquiv.apply_symm_apply, ndb_pev_mul, ← hwdef, ndb_pev_mul, ndb_pev_C, map_smul, h2,
      smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hf0, one_smul]
  refine Int.induction_on m ?_ ?_ ?_
  · exact ⟨1, by simp [ndb_pev_one]⟩
  · intro i ih
    obtain ⟨g, hg⟩ := ih
    refine ⟨X * g, ?_⟩
    rw [add_comm, zpow_add, zpow_one, LinearEquiv.mul_apply, hg, ndb_pev_mul, ndb_pev_X]
  · intro i ih
    obtain ⟨g, hg⟩ := ih
    refine ⟨C (-(f.coeff 0)⁻¹) * h * g, ?_⟩
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, LinearEquiv.mul_apply, hg, ← hinv g]
    rfl

theorem ndb_wchar (σ : V ≃ₗ[F] V) (f g : F[X]) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0)
    (x y : V) (hx : pev σ f x = 0) (hy : pev σ g y = 0) (w : V)
    (hw : w ∈ orbitSpan σ {x, y}) : ∃ a b : F[X], w = pev σ a x + pev σ b y := by
  unfold orbitSpan at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m, s, hs, rfl⟩ := hw
    rcases hs with hs | hs
    · rw [hs]
      obtain ⟨a, ha⟩ := ndb_orb σ f hf0 x hx m
      exact ⟨a, 0, by rw [ha]; simp [pev]⟩
    · rw [Set.mem_singleton_iff] at hs
      rw [hs]
      obtain ⟨b, hb⟩ := ndb_orb σ g hg0 y hy m
      exact ⟨0, b, by rw [hb]; simp [pev]⟩
  | zero => exact ⟨0, 0, by simp [pev]⟩
  | add u v _ _ hu hv =>
    obtain ⟨a1, b1, rfl⟩ := hu
    obtain ⟨a2, b2, rfl⟩ := hv
    exact ⟨a1 + a2, b1 + b2, by rw [ndb_pev_add, ndb_pev_add]; abel⟩
  | smul c u _ hu =>
    obtain ⟨a, b, rfl⟩ := hu
    exact ⟨C c * a, C c * b, by rw [ndb_pev_mul, ndb_pev_mul, ndb_pev_C, ndb_pev_C, smul_add]⟩

theorem ndb_kry (σ : V ≃ₗ[F] V) (z : V) (n : ℕ)
    (h : ∀ g : F[X], g.natDegree < n → pev σ g z = 0 → g = 0) :
    LinearIndependent F (fun i : Fin n => (σ ^ (i : ℤ)) z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  set g : F[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ) with hgdef
  have hpg : pev σ g z = ∑ j : Fin n, c j • (σ ^ (j : ℤ)) z := by
    rw [hgdef]
    simp only [pev, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := ndb_pev_C_mul_X_pow σ (c j) j z
    rw [zpow_natCast]
    exact this
  have hdeg : g.natDegree < n := by
    by_cases hg : g = 0
    · rw [hg, natDegree_zero]
      exact i.pos
    · exact (natDegree_lt_iff_degree_lt hg).2 (degree_sum_fin_lt _)
  have hg0 := h g hdeg (by rw [hpg, hc])
  have := congrArg (fun p => Polynomial.coeff p i) hg0
  simpa [hgdef, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this

theorem ndb_spanlem (σ : V ≃ₗ[F] V) (f : F[X]) (hf : f ≠ 0) (n : ℕ) (hn : f.natDegree = n)
    (z : V) (hz : pev σ f z = 0) (g : F[X]) :
    pev σ g z ∈ Submodule.span F (Set.range (fun i : Fin n => (σ ^ (i : ℤ)) z)) := by
  subst hn
  have hgm : pev σ g z = pev σ (g % f) z := by
    conv_lhs => rw [← EuclideanDomain.div_add_mod g f]
    rw [ndb_pev_add, mul_comm, ndb_pev_mul, hz, map_zero, zero_add]
  rw [hgm]
  by_cases hr : g % f = 0
  · rw [hr]
    simp [pev]
  have hlt : (g % f).natDegree < f.natDegree :=
    natDegree_lt_natDegree hr (degree_mod_lt g hf)
  have hsum : pev σ (g % f) z =
      ∑ i ∈ Finset.range f.natDegree, (g % f).coeff i • ((σ : Module.End F V) ^ i) z := by
    simp only [pev]
    rw [aeval_eq_sum_range' hlt]
    simp
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, ?_⟩)
  simp [ndb_pow_apply]

theorem ndb_orth (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (f g : F[X])
    (N : ℕ) (hN : g.natDegree ≤ N) (hcop : IsCoprime f (reflect N g)) (a b : V)
    (ha : pev σ f a = 0) (hb : pev σ g b = 0) : B a b = 0 := by
  obtain ⟨α, β, hab⟩ := hcop
  have ha' : a = pev σ (reflect N g) (pev σ β a) := by
    conv_lhs => rw [← ndb_pev_one σ a, ← hab]
    rw [ndb_pev_add, ndb_pev_mul, ha, map_zero, zero_add, mul_comm, ndb_pev_mul]
  rw [ha', ← ndb_adjR B σ hσ N g hN, hb, map_zero]

end NdbBasic

section NdbFin
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem ndb_minpoly_ne_zero (σ : V ≃ₗ[F] V) : minpoly F (σ : Module.End F V) ≠ 0 :=
  minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)

theorem ndb_pev_minpoly (σ : V ≃ₗ[F] V) (w : V) :
    pev σ (minpoly F (σ : Module.End F V)) w = 0 := by
  simp [pev, minpoly.aeval]

theorem ndb_ker_ne (σ : V ≃ₗ[F] V) (p : F[X]) (hp : Irreducible p)
    (hdvd : p ∣ minpoly F (σ : Module.End F V)) : ∃ v : V, v ≠ 0 ∧ pev σ p v = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨r, hr⟩ := hdvd
  have hμ := ndb_minpoly_ne_zero σ
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hμ (by rw [hr, mul_zero])
  have hrz : Polynomial.aeval (σ : Module.End F V) r = 0 := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.zero_apply]
    by_contra hne
    have := ndb_pev_minpoly σ w
    rw [hr, ndb_pev_mul] at this
    exact hcon _ hne this
  have hdv := minpoly.dvd F (σ : Module.End F V) hrz
  have h1 := Polynomial.natDegree_le_of_dvd hdv hr0
  rw [hr, natDegree_mul hp.ne_zero hr0] at h1
  have := hp.natDegree_pos
  omega

theorem ndb_exp (σ : V ≃ₗ[F] V) (p : F[X]) (hp : Irreducible p)
    (hdvd : p ∣ minpoly F (σ : Module.End F V)) :
    ∃ (m : ℕ) (r : F[X]) (j : ℕ) (x : V), 1 ≤ m ∧ minpoly F (σ : Module.End F V) = p ^ m * r ∧
      ¬ p ∣ r ∧ (∀ v, pev σ (p ^ m) v = 0 → pev σ (p ^ (j + 1)) v = 0) ∧
      pev σ (p ^ m) x = 0 ∧ pev σ (p ^ j) x ≠ 0 := by
  classical
  obtain ⟨m, r, hm, hμ, hr⟩ := ndb_fact _ p (ndb_minpoly_ne_zero σ) hp hdvd
  have hex : ∃ i, ∀ v, pev σ (p ^ m) v = 0 → pev σ (p ^ i) v = 0 := ⟨m, fun v hv => hv⟩
  obtain ⟨v0, hv0, hpv0⟩ := ndb_ker_ne σ p hp hdvd
  have hv0m : pev σ (p ^ m) v0 = 0 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ, ndb_pev_mul, hpv0, map_zero]
  have hk1 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex v0 hv0m
    rw [h0, pow_zero, ndb_pev_one] at this
    exact hv0 this
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  push_neg at hmin
  obtain ⟨x, hxm, hxj⟩ := hmin
  refine ⟨m, r, j, x, hm, hμ, hr, fun v hv => ?_, hxm, hxj⟩
  have := Nat.find_spec hex v hv
  rwa [hj] at this

theorem ndb_coeff0 (σ : V ≃ₗ[F] V) (p : F[X]) (hp : Irreducible p)
    (hdvd : p ∣ minpoly F (σ : Module.End F V)) : p.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hpv⟩ := ndb_ker_ne σ p hp hdvd
  obtain ⟨h, hh⟩ := X_dvd_iff.2 h0
  rcases hp.isUnit_or_isUnit hh with hX | hu
  · exact not_isUnit_X hX
  · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hu
    rw [hh, ndb_pev_mul, ndb_pev_C, ndb_pev_X] at hpv
    have : c • v = 0 := by
      apply σ.injective
      rw [hpv, map_zero]
    exact hv ((smul_eq_zero.1 this).resolve_left hc.ne_zero)

theorem ndb_sel (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (σ : V ≃ₗ[F] V)
    (hσ : IsCosq B σ) (p q : F[X]) (hp : Irreducible p) (hq : Irreducible q)
    (hdvd : p ∣ minpoly F (σ : Module.End F V)) (hpq : reverse p = q) (hqp : reverse q = p) :
    ∃ (j : ℕ) (x y : V), pev σ (p ^ (j + 1)) x = 0 ∧ pev σ (q ^ (j + 1)) y = 0 ∧
      B (pev σ (p ^ j) x) y ≠ 0 := by
  obtain ⟨m, r, j, x, hm, hμ, hr, hK, hxm, hxj⟩ := ndb_exp σ p hp hdvd
  have hx : pev σ (p ^ (j + 1)) x = 0 := hK x hxm
  obtain ⟨v, hv⟩ : ∃ v, B (pev σ (p ^ j) x) v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hxj (hB.1 _ hcon)
  have hΦ : ∀ w, B (pev σ (p ^ j) x) (pev σ q w) = 0 := by
    intro w
    have h1 := ndb_adjL B σ hσ p.natDegree p le_rfl (pev σ (p ^ j) x) w
    have h2 : reflect p.natDegree p = q := hpq
    rw [h2, ← ndb_pev_mul, ← pow_succ', hx, map_zero, LinearMap.zero_apply] at h1
    exact h1.symm
  have hqdvd : q ∣ minpoly F (σ : Module.End F V) := by
    by_contra hnd
    obtain ⟨a, b, hab⟩ := hq.coprime_iff_not_dvd.2 hnd
    apply hv
    have : v = pev σ q (pev σ a v) := by
      conv_lhs => rw [← ndb_pev_one σ v, ← hab]
      rw [ndb_pev_add, ndb_pev_mul σ b, ndb_pev_minpoly, map_zero, add_zero, mul_comm,
        ndb_pev_mul]
    rw [this]
    exact hΦ _
  obtain ⟨n, s, hn, hμs, hs⟩ := ndb_fact _ q (ndb_minpoly_ne_zero σ) hq hqdvd
  obtain ⟨u', w', huw'⟩ := (hq.coprime_iff_not_dvd.2 hs).pow_left (m := n)
  have hyn : pev σ (q ^ n) (pev σ (w' * s) v) = 0 := by
    rw [← ndb_pev_mul, ← mul_assoc, mul_comm (q ^ n) w', mul_assoc, ← hμs, ndb_pev_mul,
      ndb_pev_minpoly, map_zero]
  have hvy : B (pev σ (p ^ j) x) (pev σ (w' * s) v) ≠ 0 := by
    have hsplit : v = pev σ (u' * q ^ n) v + pev σ (w' * s) v := by
      rw [← ndb_pev_add, huw', ndb_pev_one]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h0 : B (pev σ (p ^ j) x) (pev σ (u' * q ^ (n' + 1)) v) = 0 := by
      rw [show u' * q ^ (n' + 1) = q * (u' * q ^ n') by ring, ndb_pev_mul]
      exact hΦ _
    rwa [hsplit, map_add, h0, zero_add] at hv
  refine ⟨j, x, pev σ (w' * s) v, hx, ?_, hvy⟩
  set y := pev σ (w' * s) v with hydef
  refine hB.2 _ fun w => ?_
  obtain ⟨α, β, hαβ⟩ := (hp.coprime_iff_not_dvd.2 hr).pow_left (m := m)
  have hsplit : w = pev σ (β * r) w + pev σ (α * p ^ m) w := by
    rw [← ndb_pev_add, add_comm, hαβ, ndb_pev_one]
  rw [hsplit, map_add, LinearMap.add_apply]
  have hw1 : pev σ (p ^ m) (pev σ (β * r) w) = 0 := by
    rw [← ndb_pev_mul, ← mul_assoc, mul_comm (p ^ m) β, mul_assoc, ← hμ, ndb_pev_mul,
      ndb_pev_minpoly, map_zero]
  have hw2 : pev σ r (pev σ (α * p ^ m) w) = 0 := by
    rw [← ndb_pev_mul, ← mul_assoc, mul_comm r α, mul_assoc, mul_comm r, ← hμ, ndb_pev_mul,
      ndb_pev_minpoly, map_zero]
  have hrefl : reflect (p ^ (j + 1)).natDegree (p ^ (j + 1)) = q ^ (j + 1) := by
    show reverse (p ^ (j + 1)) = _
    rw [ndb_reverse_pow, hpq]
  have e1 : B (pev σ (β * r) w) (pev σ (q ^ (j + 1)) y) = 0 := by
    have := ndb_adjL B σ hσ (p ^ (j + 1)).natDegree (p ^ (j + 1)) le_rfl (pev σ (β * r) w) y
    rw [hK _ hw1, map_zero, LinearMap.zero_apply, hrefl] at this
    exact this.symm
  have hreflq : reflect (q ^ n).natDegree (q ^ n) = p ^ n := by
    show reverse (q ^ n) = _
    rw [ndb_reverse_pow, hqp]
  have e2 : B (pev σ (α * p ^ m) w) (pev σ (q ^ (j + 1)) y) = 0 := by
    refine ndb_orth B σ hσ r (q ^ n) (q ^ n).natDegree le_rfl ?_ _ _ hw2 ?_
    · rw [hreflq]
      exact ((hp.coprime_iff_not_dvd.2 hr).symm).pow_right
    · rw [ndb_pev_pev, hyn, map_zero]
  rw [e1, e2, add_zero]

theorem ndb_main (B : LinearMap.BilinForm F V) (σ : V ≃ₗ[F] V) (hσ : IsCosq B σ) (p q : F[X])
    (hp : Prime p) (hq : Prime q) (hcop : IsCoprime p q) (hpq : reverse p = q)
    (hqp : reverse q = p) (hdeg : q.natDegree = p.natDegree) (hp0 : p.coeff 0 ≠ 0)
    (hq0 : q.coeff 0 ≠ 0) (j : ℕ) (x y : V) (hx : pev σ (p ^ (j + 1)) x = 0)
    (hy : pev σ (q ^ (j + 1)) y = 0) (hxy : B (pev σ (p ^ j) x) y ≠ 0) :
    ∃ (x y : V) (a b : ℕ), x ≠ 0 ∧
      LinearIndependent F
        (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y)) ∧
      orbitSpan σ {x, y} ≤ Submodule.span F (Set.range
        (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y))) ∧
      (B.restrict (orbitSpan σ {x, y})).Nondegenerate ∧
      (∀ m : ℤ, B x ((σ ^ m) x) = 0) ∧ (∀ m : ℤ, B y ((σ ^ m) y) = 0) := by
  have hpk0 : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hqk0 : q ^ (j + 1) ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hpk00 : (p ^ (j + 1)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hp0
  have hqk00 : (q ^ (j + 1)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hq0
  have hn0q : (q ^ (j + 1)).natDegree = (p ^ (j + 1)).natDegree := by
    rw [natDegree_pow, natDegree_pow, hdeg]
  have hcopk : IsCoprime (p ^ (j + 1)) (q ^ (j + 1)) := hcop.pow
  have hreflp : reflect (p ^ (j + 1)).natDegree (p ^ (j + 1)) = q ^ (j + 1) := by
    show reverse (p ^ (j + 1)) = _
    rw [ndb_reverse_pow, hpq]
  have hreflq : reflect (p ^ (j + 1)).natDegree (q ^ (j + 1)) = p ^ (j + 1) := by
    rw [← hn0q]
    show reverse (q ^ (j + 1)) = _
    rw [ndb_reverse_pow, hqp]
  have isop : ∀ a b : V, pev σ (p ^ (j + 1)) a = 0 → pev σ (p ^ (j + 1)) b = 0 → B a b = 0 :=
    fun a b ha hb => ndb_orth B σ hσ _ _ _ le_rfl (by rw [hreflp]; exact hcopk) a b ha hb
  have isoq : ∀ a b : V, pev σ (q ^ (j + 1)) a = 0 → pev σ (q ^ (j + 1)) b = 0 → B a b = 0 :=
    fun a b ha hb => ndb_orth B σ hσ _ _ (p ^ (j + 1)).natDegree hn0q.le
      (by rw [hreflq]; exact hcopk.symm) a b ha hb
  have kz : ∀ (f : F[X]) (a : V) (m : ℤ), pev σ f a = 0 → pev σ f ((σ ^ m) a) = 0 :=
    fun f a m ha => by rw [ndb_pev_comm_zpow, ha, map_zero]
  have kp : ∀ (f g : F[X]) (a : V), pev σ f a = 0 → pev σ f (pev σ g a) = 0 :=
    fun f g a ha => by rw [ndb_pev_pev, ha, map_zero]
  have hinter : ∀ v : V, pev σ (p ^ (j + 1)) v = 0 → pev σ (q ^ (j + 1)) v = 0 → v = 0 := by
    intro v h1 h2
    obtain ⟨α, β, hαβ⟩ := hcopk
    rw [← ndb_pev_one σ v, ← hαβ, ndb_pev_add, ndb_pev_mul, ndb_pev_mul, h1, h2, map_zero,
      map_zero, add_zero]
  have hxt : pev σ (p ^ j) x ≠ 0 := by
    intro h
    rw [h, map_zero, LinearMap.zero_apply] at hxy
    exact hxy rfl
  set M := (p ^ j).natDegree with hM
  have hreflj : reflect M (p ^ j) = q ^ j := by
    show reverse (p ^ j) = _
    rw [ndb_reverse_pow, hpq]
  have hadj : B (pev σ (p ^ j) x) y = B x (pev σ (q ^ j) ((σ ^ M).symm y)) := by
    have := ndb_adjL B σ hσ M (p ^ j) le_rfl x ((σ ^ M).symm y)
    rw [LinearEquiv.apply_symm_apply, hreflj] at this
    exact this
  have hyt : pev σ (q ^ j) y ≠ 0 := by
    intro h
    rw [hadj, ndb_pev_comm_symm, h, map_zero, map_zero] at hxy
    exact hxy rfl
  have hzt : ∃ m : ℤ, B (pev σ (q ^ j) y) ((σ ^ m) x) ≠ 0 := by
    refine ⟨((M + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ', LinearEquiv.mul_apply, ← hσ]
    rwa [← LinearEquiv.apply_symm_apply (σ ^ M) (pev σ (q ^ j) y), ndb_iso_pow B σ hσ,
      ← ndb_pev_comm_symm, ← hadj]
  have hgx : ∀ g : F[X], g.natDegree < (p ^ (j + 1)).natDegree → pev σ g x = 0 → g = 0 := by
    intro g hg hgx'
    by_contra hne
    rcases ndb_gcd σ p hp j x hx g with hdvd | ⟨a, ha⟩
    · have := natDegree_le_of_dvd hdvd hne
      omega
    · exact hxt (by rw [← ha, ndb_pev_mul, hgx', map_zero])
  have hgy : ∀ g : F[X], g.natDegree < (p ^ (j + 1)).natDegree → pev σ g y = 0 → g = 0 := by
    intro g hg hgy'
    by_contra hne
    rcases ndb_gcd σ q hq j y hy g with hdvd | ⟨a, ha⟩
    · have := natDegree_le_of_dvd hdvd hne
      rw [hn0q] at this
      omega
    · exact hyt (by rw [← ha, ndb_pev_mul, hgy', map_zero])
  refine ⟨x, y, (p ^ (j + 1)).natDegree, (p ^ (j + 1)).natDegree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hxt (map_zero _)
  · refine LinearIndependent.sum_type (ndb_kry σ x _ hgx) (ndb_kry σ y _ hgy) ?_
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have k1 : Submodule.span F
        (Set.range (fun i : Fin (p ^ (j + 1)).natDegree => (σ ^ (i : ℤ)) x))
        ≤ LinearMap.ker (pev σ (p ^ (j + 1))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact kz _ _ _ hx
    have k2 : Submodule.span F
        (Set.range (fun i : Fin (p ^ (j + 1)).natDegree => (σ ^ (i : ℤ)) y))
        ≤ LinearMap.ker (pev σ (q ^ (j + 1))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact kz _ _ _ hy
    exact hinter v (k1 hv1) (k2 hv2)
  · unfold orbitSpan
    rw [Submodule.span_le]
    rintro w ⟨m, s, hs, rfl⟩
    rcases hs with hs | hs
    · rw [hs]
      obtain ⟨a, ha⟩ := ndb_orb σ (p ^ (j + 1)) hpk00 x hx m
      rw [ha]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
        (ndb_spanlem σ _ hpk0 _ rfl x hx a)
    · rw [Set.mem_singleton_iff] at hs
      rw [hs]
      obtain ⟨b, hb⟩ := ndb_orb σ (q ^ (j + 1)) hqk00 y hy m
      rw [hb]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩)
        (ndb_spanlem σ _ hqk0 _ hn0q y hy b)
  · refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro w hw
    obtain ⟨g, h, hgh⟩ := ndb_wchar σ (p ^ (j + 1)) (q ^ (j + 1)) hpk00 hqk00 x y hx hy w w.2
    have h1 : ∀ m : ℤ, B (pev σ g x) ((σ ^ m) y) = 0 := by
      intro m
      have hmem : (σ ^ m) y ∈ orbitSpan σ {x, y} :=
        Submodule.subset_span ⟨m, y, by simp, rfl⟩
      have := hw ⟨_, hmem⟩
      change B (w : V) ((σ ^ m) y) = 0 at this
      rw [hgh, map_add, LinearMap.add_apply, isoq _ _ (kp _ _ _ hy) (kz _ _ _ hy),
        add_zero] at this
      exact this
    have h2 : ∀ m : ℤ, B (pev σ h y) ((σ ^ m) x) = 0 := by
      intro m
      have hmem : (σ ^ m) x ∈ orbitSpan σ {x, y} :=
        Submodule.subset_span ⟨m, x, by simp, rfl⟩
      have := hw ⟨_, hmem⟩
      change B (w : V) ((σ ^ m) x) = 0 at this
      rw [hgh, map_add, LinearMap.add_apply, isop _ _ (kp _ _ _ hx) (kz _ _ _ hx),
        zero_add] at this
      exact this
    have hg0 := ndb_genL B σ hσ p hp j x y hx ⟨0, by simpa using hxy⟩ g h1
    have hh0 := ndb_genL B σ hσ q hq j y x hy hzt h h2
    apply Subtype.ext
    rw [hgh, hg0, hh0, add_zero]
    rfl
  · intro m
    exact isop _ _ hx (kz _ _ _ hx)
  · intro m
    exact isoq _ _ hy (kz _ _ _ hy)

end NdbFin

section NondegParts
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- FIND: for a self-reciprocal irreducible factor of the minimal polynomial, a top layer pair. -/
theorem find_top (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (σ : V ≃ₗ[F] V)
    (hσ : IsCosq B σ) (p : F[X]) (hp : Irreducible p)
    (hdvd : p ∣ minpoly F (σ : Module.End F V)) (c : F) (hc : c ≠ 0)
    (hrev : p.reverse = Polynomial.C c * p) :
    ∃ (k : ℕ) (x y : V), 1 ≤ k ∧ pev σ (p ^ k) x = 0 ∧ pev σ (p ^ k) y = 0 ∧
      B x (pev σ (p ^ (k - 1)) y) ≠ 0 := by
  obtain ⟨m, r, j, y, hm, hμ, hr, hK, hym, hyj⟩ := ndb_exp σ p hp hdvd
  obtain ⟨x', hx'⟩ : ∃ x', B x' (pev σ (p ^ j) y) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hyj (hB.2 _ hcon)
  obtain ⟨u, w, huw⟩ := (hp.coprime_iff_not_dvd.2 hr).pow_left (m := m)
  refine ⟨j + 1, pev σ (w * r) x', y, by omega, ?_, hK y hym, ?_⟩
  · apply hK
    rw [← ndb_pev_mul, ← mul_assoc, mul_comm (p ^ m) w, mul_assoc, ← hμ, ndb_pev_mul,
      ndb_pev_minpoly, map_zero]
  · rw [Nat.add_sub_cancel]
    have hsplit : x' = pev σ (u * p ^ m) x' + pev σ (w * r) x' := by
      rw [← ndb_pev_add, huw, ndb_pev_one]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hzero : B (pev σ (u * p ^ (m' + 1)) x') (pev σ (p ^ j) y) = 0 := by
      rw [show u * p ^ (m' + 1) = p * (u * p ^ m') by ring, ndb_pev_mul]
      refine ndb_selfrec B σ hσ p c hrev _ ?_ _
      rw [← ndb_pev_mul, ← pow_succ']
      exact hK y hym
    rw [hsplit, map_add, LinearMap.add_apply, hzero, zero_add] at hx'
    exact hx'

/-- B: non-self-reciprocal irreducible factor: swap piece. -/
theorem caseB (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) (σ : V ≃ₗ[F] V)
    (hσ : IsCosq B σ) (p : F[X]) (hp : Irreducible p)
    (hdvd : p ∣ minpoly F (σ : Module.End F V)) (hcop : IsCoprime p p.reverse) :
    ∃ (x y : V) (a b : ℕ), x ≠ 0 ∧
      LinearIndependent F
        (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y)) ∧
      orbitSpan σ {x, y} ≤ Submodule.span F (Set.range
        (Sum.elim (fun i : Fin a => (σ ^ (i : ℤ)) x) (fun j : Fin b => (σ ^ (j : ℤ)) y))) ∧
      (B.restrict (orbitSpan σ {x, y})).Nondegenerate ∧
      (∀ m : ℤ, B x ((σ ^ m) x) = 0) ∧ (∀ m : ℤ, B y ((σ ^ m) y) = 0) := by
  have hp0 := ndb_coeff0 σ p hp hdvd
  have hq0 : p.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hp.ne_zero
  have hqirr : Irreducible p.reverse := ndb_rev_irred p hp hp0
  have hqp : reverse p.reverse = p := ndb_reverse_reverse p hp0
  have hdeg : p.reverse.natDegree = p.natDegree := ndb_natDegree_reverse p hp0
  obtain ⟨j, x, y, hx, hy, hxy⟩ := ndb_sel B hB σ hσ p p.reverse hp hqirr hdvd rfl hqp
  exact ndb_main B σ hσ p p.reverse hp.prime hqirr.prime hcop rfl hqp hdeg hp0 hq0 j x y hx hy
    hxy

end NondegParts

-- ===== assembly =====
section Assembly
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem asm_mem_orbitSpan (σ : V ≃ₗ[F] V) (S : Set V) (m : ℤ) (s : V) (hs : s ∈ S) :
    (σ ^ m) s ∈ orbitSpan σ S :=
  Submodule.subset_span ⟨m, s, hs, rfl⟩

theorem asm_orbitSpan_zpow (σ : V ≃ₗ[F] V) (S : Set V) (k : ℤ) :
    ∀ w ∈ orbitSpan σ S, (σ ^ k) w ∈ orbitSpan σ S := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, s, hs, rfl⟩ := hx
    have : (σ ^ k) ((σ ^ m) s) = (σ ^ (k + m)) s := by
      rw [zpow_add, LinearEquiv.mul_apply]
    rw [this]
    exact asm_mem_orbitSpan σ S _ s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem asm_orbitSpan_σ (σ : V ≃ₗ[F] V) (S : Set V) :
    ∀ w ∈ orbitSpan σ S, σ w ∈ orbitSpan σ S := by
  intro w hw
  have := asm_orbitSpan_zpow σ S 1 w hw
  simpa using this

theorem asm_orbitSpan_symm (σ : V ≃ₗ[F] V) (S : Set V) :
    ∀ w ∈ orbitSpan σ S, σ.symm w ∈ orbitSpan σ S := by
  intro w hw
  have := asm_orbitSpan_zpow σ S (-1) w hw
  have h2 : (σ ^ (-1 : ℤ)) w = σ.symm w := by
    rw [zpow_neg_one]; rfl
  rwa [h2] at this

theorem asm_orbitSpan_ne_bot (σ : V ≃ₗ[F] V) (S : Set V) (x : V) (hx : x ∈ S) (hx0 : x ≠ 0) :
    orbitSpan σ S ≠ ⊥ := by
  intro h
  have := asm_mem_orbitSpan σ S 0 x hx
  rw [h, Submodule.mem_bot] at this
  simp at this
  exact hx0 this

end Assembly

theorem asm_E2 {F : Type} [Field F] {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate) :
    ∃ W W' : Submodule F V, W ≠ ⊥ ∧ OrthSummand B W W' ∧ Good (B.restrict W) := by
  obtain ⟨σ, hσ⟩ := exists_cosq B hB
  set μ := minpoly F (σ : Module.End F V) with hμ
  have hint : IsIntegral F (σ : Module.End F V) := Algebra.IsIntegral.isIntegral _
  have hμ0 : μ ≠ 0 := minpoly.ne_zero hint
  have hμu : ¬ IsUnit μ := by
    intro hu
    have h1 : 0 < μ.natDegree := minpoly.natDegree_pos hint
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at h1
    exact lt_irrefl 0 h1
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hμu hμ0
  by_cases hself : p ∣ p.reverse
  · -- self-reciprocal
    obtain ⟨h, hh⟩ := hself
    have hp0 : p ≠ 0 := hp.ne_zero
    have hrev0 : p.reverse ≠ 0 := by
      intro h0; exact hp0 (Polynomial.reverse_eq_zero.mp h0)
    have hh0 : h ≠ 0 := by
      rintro rfl; rw [mul_zero] at hh; exact hrev0 hh
    have hdeg : h.natDegree = 0 := by
      have h1 : p.reverse.natDegree ≤ p.natDegree := Polynomial.reverse_natDegree_le p
      rw [hh, Polynomial.natDegree_mul hp0 hh0] at h1
      omega
    obtain ⟨c, hc⟩ : ∃ c, h = Polynomial.C c := ⟨h.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [hc, map_zero] at hh0; exact hh0 rfl
    have hrev : p.reverse = Polynomial.C c * p := by rw [hh, hc, mul_comm]
    obtain ⟨k, x, y, hk, hx, hy, hxy⟩ := find_top B hB σ hσ p hp hpd c hc0 hrev
    by_cases hA1 : ∃ z : V, ∃ g : F[X], pev σ (p ^ k) z = 0 ∧ B z (pev σ (g * p ^ (k - 1)) z) ≠ 0
    · obtain ⟨z, g, hz, hg⟩ := hA1
      have hnd := caseA1 B hB σ hσ p hp c hc0 hrev k hk z hz g hg
      obtain ⟨W', hW'⟩ := orthSummand_of_invariant B σ hσ (orbitSpan σ {z})
        (asm_orbitSpan_σ σ _) (asm_orbitSpan_symm σ _) hnd
      have hz0 : z ≠ 0 := by rintro rfl; simp at hg
      exact ⟨_, W', asm_orbitSpan_ne_bot σ _ z (Set.mem_singleton z) hz0, hW',
        good_cyclic B σ hσ z⟩
    · push Not at hA1
      have hxx : ∀ g : F[X], B x (pev σ (g * p ^ (k - 1)) x) = 0 := fun g => hA1 x g hx
      have hyy : ∀ g : F[X], B y (pev σ (g * p ^ (k - 1)) y) = 0 := fun g => hA1 y g hy
      obtain ⟨a, b, e, hli, hsp, hnd, h1, h2⟩ :=
        caseA2 B hB σ hσ p hp c hc0 hrev k hk x y hx hy hxy hxx hyy
      obtain ⟨W', hW'⟩ := orthSummand_of_invariant B σ hσ (orbitSpan σ {x, y})
        (asm_orbitSpan_σ σ _) (asm_orbitSpan_symm σ _) hnd
      have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
      exact ⟨_, W', asm_orbitSpan_ne_bot σ _ x (by simp) hx0, hW',
        good_twisted B σ hσ x y a b hli hsp hnd e h1 h2⟩
  · have hcop : IsCoprime p p.reverse := (Irreducible.coprime_iff_not_dvd hp).mpr hself
    obtain ⟨x, y, a, b, hx0, hli, hsp, hnd, hx, hy⟩ := caseB B hB σ hσ p hp hpd hcop
    obtain ⟨W', hW'⟩ := orthSummand_of_invariant B σ hσ (orbitSpan σ {x, y})
      (asm_orbitSpan_σ σ _) (asm_orbitSpan_symm σ _) hnd
    exact ⟨_, W', asm_orbitSpan_ne_bot σ _ x (by simp) hx0, hW',
      good_swap B σ hσ x y a b hli hsp hnd hx hy⟩

theorem asm_E1 {F : Type} [Field F] {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : ¬ B.Nondegenerate) :
    ∃ W W' : Submodule F V, W ≠ ⊥ ∧ OrthSummand B W W' ∧ Good (B.restrict W) := by
  obtain ⟨r, v, W', hli, hgram, hW'⟩ := exists_jchain (Module.finrank F V) V B rfl hB
  refine ⟨_, W', ?_, hW', ?_⟩
  · intro h
    have h0 : v 0 ∈ Submodule.span F (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
    rw [h, Submodule.mem_bot] at h0
    exact hli.ne_zero 0 h0
  · let bW : Module.Basis (Fin (r + 1)) F (Submodule.span F (Set.range v)) := Module.Basis.span hli
    apply good_of_toeplitz (B.restrict _) bW
    intro i j hi hj
    have e1 : ∀ a b : Fin (r + 1), (B.restrict (Submodule.span F (Set.range v))) (bW a) (bW b)
        = B (v a) (v b) := by
      intro a b
      simp only [bW, Module.Basis.span_apply]
      rfl
    rw [e1, e1, hgram, hgram]
    simp

theorem asm_main {F : Type} [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ P.transpose * A * P = A.transpose := by
  apply matrix_of_good
  apply good_induction
  intro V _ _ _ B hV
  by_cases hB : B.Nondegenerate
  · exact asm_E2 B hB
  · exact asm_E1 B hB

end MO21544

theorem OMA.solution : type_of% @OMA.S_mo_21544.main := by
  intro F _ n A
  exact MO21544.asm_main n A

import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Split the locally finite 3D PL cell-diagram assembly step (`...H1.R1.H2`) into three classical parts:
* `H1`: assembly of a locally finite PL cell diagram, on the union of its source cells (which need not
  cover the manifold), given that the target cells are locally finite too and given the fact that a
  standard simplex is not PL homeomorphic to the boundary of the next one;
* `H2`: that fact: no piecewise-affine bijection from the standard `n`-simplex onto the boundary of the
  standard `(n+1)`-simplex has a piecewise-affine inverse;
* `H3`: invariance of domain for maps between manifolds modelled on `ℝ³`.
The reduction proves local finiteness of the target cells by assembling a finite subdiagram around each
cell and applying invariance of domain, then assembles the whole diagram.

Aligned with `LabelledCellAssembly` and `InvarianceOfDomainManifold` in
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, Apache-2.0,
Copyright (c) 2026 DifferentialGeometry contributors).
-/

open Set Topology
open scoped Manifold Topology

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
 let E := EuclideanSpace ℝ (Fin 3); let V (d : ℕ) := Fin (d + 1) → ℝ
 let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1)); let bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}
 let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
 IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
 let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
 [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
 ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
 (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
 let Emb {M : Type} [TopologicalSpace M] (a : ChartedSpace E M) (d : ℕ) (α : V d → M) :=
 let c := a.chartAt
 ContinuousOn α (Δ d) ∧ (∀ x ∈ Δ d, PA (c (α x) ∘ α) (Δ d) x) ∧
 ∃ α' : M → V d, LeftInvOn α' α (Δ d) ∧
 ∀ y ∈ α '' Δ d, PA (α' ∘ (c y).symm) ((c y).symm ⁻¹' (α '' Δ d)) (c y y)
 (∀ n (g : V n → V (n + 1)), ¬(BijOn g (Δ n) (bd (n + 1)) ∧ (∀ x ∈ Δ n, PA g (Δ n) x) ∧
 ∀ y ∈ bd (n + 1), PA (Function.invFunOn g (Δ n)) (bd (n + 1)) y)) →
 ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂] [T2Space M₂]
 [Nonempty M₂] (a₁ : ChartedSpace E M₁) (a₂ : ChartedSpace E M₂) (Λ : Type) (dim : Λ → ℕ)
 (face : Λ → Set Λ) (α : (l : Λ) → V (dim l) → M₁) (β : (l : Λ) → V (dim l) → M₂),
 let S l := α l '' Δ (dim l); let T l := β l '' Δ (dim l); let K := ⋃ l, S l
 (∀ l, dim l ≤ 3 ∧ Emb a₁ (dim l) (α l) ∧ Emb a₂ (dim l) (β l) ∧
 α l '' bd (dim l) = ⋃ m ∈ face l \ {l}, S m ∧
 β l '' bd (dim l) = ⋃ m ∈ face l \ {l}, T m) →
 (∀ l m, (m ∈ face l → m = l ∨ dim m < dim l) ∧
 S l ∩ S m = ⋃ k ∈ face l ∩ face m, S k ∧ T l ∩ T m = ⋃ k ∈ face l ∩ face m, T k) →
 (∀ x : M₁, ∃ W ∈ 𝓝 x, {l | (S l ∩ W).Nonempty}.Finite) →
 (∀ y ∈ ⋃ l, T l, ∃ W ∈ 𝓝 y, {l | (T l ∩ W).Nonempty}.Finite) →
 ∃ f : M₁ → M₂, InjOn f K ∧ (∀ l, f '' S l = T l) ∧ ∀ x ∈ K, ContinuousWithinAt f K x ∧
 PA (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm) ((a₁.chartAt x).symm ⁻¹' K) (a₁.chartAt x x)

def H2 : Prop :=
  let V (d : ℕ) := Fin (d + 1) → ℝ
  let Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1)); let bd (d : ℕ) := {x ∈ Δ d | ∃ i, x i = 0}
  let HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :=
    IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}
  let PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :=
    ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
      (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
  ∀ n (g : V n → V (n + 1)), ¬(BijOn g (Δ n) (bd (n + 1)) ∧ (∀ x ∈ Δ n, PA g (Δ n) x) ∧
    ∀ y ∈ bd (n + 1), PA (Function.invFunOn g (Δ n)) (bd (n + 1)) y)

def H3 : Prop :=
  ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [TopologicalSpace M₂]
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂)
    (U : Set M₁) (f : M₁ → M₂), IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)


lemma lsub {Λ X : Type} (S B : Λ → Set X) (face : Λ → Set Λ) (hB : ∀ l, B l ⊆ S l)
    (h : ∀ l, B l = ⋃ m ∈ face l \ {l}, S m) (l j : Λ) (hj : j ∈ face l) : S j ⊆ S l := by
  by_cases hjl : j = l
  · rw [hjl]
  · exact fun x hx => hB l ((h l).symm ▸ mem_biUnion (⟨hj, hjl⟩ : j ∈ face l \ {l}) hx)

lemma lmeet {Λ X Y : Type} (S : Λ → Set X) (T : Λ → Set Y) (face : Λ → Set Λ)
    (hne : ∀ l, (S l).Nonempty) (hS : ∀ l m, S l ∩ S m = ⋃ k ∈ face l ∩ face m, S k)
    (hT : ∀ l m, T l ∩ T m = ⋃ k ∈ face l ∩ face m, T k) (l m : Λ) (h : (T l ∩ T m).Nonempty) :
    (S l ∩ S m).Nonempty := by
  rw [hT] at h
  obtain ⟨y, hy⟩ := h
  obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 hy
  obtain ⟨x, hx⟩ := hne k
  exact ⟨x, (hS l m).symm ▸ mem_biUnion hk hx⟩

lemma lre {Λ X : Type} (F A : Set Λ) (hA : A ⊆ F) (g : Λ → Set X) :
    ⋃ m ∈ {j : F | j.1 ∈ A}, g m.1 = ⋃ m ∈ A, g m := by
  ext x
  simp only [mem_iUnion, mem_setOf_eq, exists_prop, Subtype.exists]
  constructor
  · rintro ⟨m, -, hm, hx⟩; exact ⟨m, hm, hx⟩
  · rintro ⟨m, hm, hx⟩; exact ⟨m, hA hm, hm, hx⟩

lemma ltlf {Λ M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₂]
    (S : Λ → Set M₁) (T : Λ → Set M₂) (face : Λ → Set Λ) (hcpt : ∀ l, IsCompact (S l))
    (hne : ∀ l, (S l).Nonempty) (hsub : ∀ l, ∀ j ∈ face l, S j ⊆ S l)
    (hmeet : ∀ l m, (T l ∩ T m).Nonempty → (S l ∩ S m).Nonempty)
    (hLF : ∀ x : M₁, ∃ W ∈ 𝓝 x, {l | (S l ∩ W).Nonempty}.Finite) (hcov : (⋃ l, S l) = univ)
    (hasm : ∀ F : Set Λ, F.Finite → (∀ k ∈ F, ∀ j ∈ face k, j ∈ F) → ∃ f : M₁ → M₂,
      InjOn f (⋃ k : F, S k) ∧ (∀ k : F, f '' S k = T k) ∧ ContinuousOn f (⋃ k : F, S k))
    (hIoD : ∀ (U : Set M₁) (f : M₁ → M₂), IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)) :
    ∀ y ∈ ⋃ l, T l, ∃ W ∈ 𝓝 y, {l | (T l ∩ W).Nonempty}.Finite := by
  intro y hy
  obtain ⟨l₀, hy⟩ := mem_iUnion.1 hy
  have hlf : LocallyFinite S := hLF
  set N := {m | (S m ∩ S l₀).Nonempty}
  have hfin : ∀ l, {m | (S m ∩ S l).Nonempty}.Finite := fun l => hlf.finite_nonempty_inter_compact (hcpt l)
  set F := {k | ∃ m ∈ N, S k ⊆ S m}
  have hF : F.Finite := ((hfin l₀).biUnion fun m _ => hfin m).subset fun k ⟨m, hm, hk⟩ =>
    mem_biUnion hm (by obtain ⟨x, hx⟩ := hne k; exact ⟨x, hx, hk hx⟩)
  have hFc : ∀ k ∈ F, ∀ j ∈ face k, j ∈ F := fun k ⟨m, hm, hk⟩ j hj => ⟨m, hm, (hsub k j hj).trans hk⟩
  obtain ⟨f, hinj, himg, hcont⟩ := hasm F hF hFc
  set U := (⋃ m : ↥Nᶜ, S m)ᶜ
  have hU : IsOpen U := ((hlf.comp_injective Subtype.val_injective).isClosed_iUnion
    fun m => (hcpt m.1).isClosed).isOpen_compl
  have hUN : ∀ x ∈ U, ∃ m ∈ N, x ∈ S m := fun x hx => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ l, S l)
    by_contra h
    exact hx (mem_iUnion.2 ⟨⟨m, fun hmN => h ⟨m, hmN, hm⟩⟩, hm⟩)
  have hUK : U ⊆ ⋃ k : F, S k := fun x hx => by
    obtain ⟨m, hm, hx⟩ := hUN x hx
    exact mem_iUnion.2 ⟨⟨m, m, hm, subset_rfl⟩, hx⟩
  have hl₀ : l₀ ∈ F := ⟨l₀, (hne l₀).mono fun x hx => ⟨hx, hx⟩, subset_rfl⟩
  have hSU : S l₀ ⊆ U := fun x hx h => by
    obtain ⟨⟨m, hm⟩, hxm⟩ := mem_iUnion.1 h
    exact hm ⟨x, hxm, hx⟩
  refine ⟨f '' U, (hIoD U f hU (hcont.mono hUK) (hinj.mono hUK)).mem_nhds ?_, ?_⟩
  · rw [← himg ⟨l₀, hl₀⟩] at hy
    exact image_mono hSU hy
  · refine (hF.biUnion fun m _ => hfin m).subset fun l ⟨z, hzl, x, hx, hxz⟩ => ?_
    obtain ⟨m, hm, hxm⟩ := hUN x hx
    have hmF : m ∈ F := ⟨m, hm, subset_rfl⟩
    have hzm : z ∈ T m := himg ⟨m, hmF⟩ ▸ ⟨x, hxm, hxz⟩
    obtain ⟨w, hw⟩ := hmeet l m ⟨z, hzl, hzm⟩
    exact mem_biUnion hmF ⟨w, hw.1, hw.2⟩

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hA hB hC
  dsimp only [H1, H2, H3, OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2] at hA hB hC ⊢
  intro M₁ M₂ _ _ _ _ a₁ a₂ Λ dim face α β hcell hpair hLF hcov
  rcases isEmpty_or_nonempty M₂ with h2 | h2
  · have hΛ : IsEmpty Λ := ⟨fun l => h2.false (β l 0)⟩
    have h1 : IsEmpty M₁ := ⟨fun x => by
      obtain ⟨l, -⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x :
        x ∈ ⋃ l, α l '' stdSimplex ℝ (Fin (dim l + 1)))
      exact isEmptyElim l⟩
    exact ⟨isEmptyElim, continuous_iff_continuousAt.2 fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun l => isEmptyElim l⟩
  have hne : ∀ l, (α l '' stdSimplex ℝ (Fin (dim l + 1))).Nonempty :=
    fun l => ⟨_, mem_image_of_mem _ (single_mem_stdSimplex ℝ 0)⟩
  have hsub : ∀ l, ∀ j ∈ face l, α j '' stdSimplex ℝ (Fin (dim j + 1)) ⊆
      α l '' stdSimplex ℝ (Fin (dim l + 1)) :=
    lsub (fun l => α l '' stdSimplex ℝ (Fin (dim l + 1)))
      (fun l => α l '' {x ∈ stdSimplex ℝ (Fin (dim l + 1)) | ∃ i, x i = 0}) face
      (fun l => image_mono fun x hx => hx.1) (fun l => (hcell l).2.2.2.1)
  have hasm : ∀ F : Set Λ, F.Finite → (∀ k ∈ F, ∀ j ∈ face k, j ∈ F) → ∃ f : M₁ → M₂,
      InjOn f (⋃ k : F, α k '' stdSimplex ℝ (Fin (dim k + 1))) ∧
      (∀ k : F, f '' (α k '' stdSimplex ℝ (Fin (dim k + 1))) = β k '' stdSimplex ℝ (Fin (dim k + 1))) ∧
      ContinuousOn f (⋃ k : F, α k '' stdSimplex ℝ (Fin (dim k + 1))) := by
    intro F hF hFc
    have _ := hF.to_subtype
    have hd : ∀ k : F, {j : F | j.1 ∈ face k.1} \ {k} = {j : F | j.1 ∈ face k.1 \ {k.1}} :=
      fun k => by ext j; simp [Subtype.ext_iff]
    have hi : ∀ l m : F, {j : F | j.1 ∈ face l.1} ∩ {j : F | j.1 ∈ face m.1} =
        {j : F | j.1 ∈ face l.1 ∩ face m.1} := fun l m => rfl
    obtain ⟨f, hinj, himg, hloc⟩ := hA hB M₁ M₂ a₁ a₂ F (fun k => dim k) (fun k => {j | j.1 ∈ face k})
      (fun k => α k) (fun k => β k)
      (fun k => ⟨(hcell k).1, (hcell k).2.1, (hcell k).2.2.1, by
        rw [hd, lre F _ (fun j hj => hFc k k.2 j hj.1) (fun j => α j '' stdSimplex ℝ (Fin (dim j + 1)))]
        exact (hcell k).2.2.2.1, by
        rw [hd, lre F _ (fun j hj => hFc k k.2 j hj.1) (fun j => β j '' stdSimplex ℝ (Fin (dim j + 1)))]
        exact (hcell k).2.2.2.2⟩)
      (fun l m => ⟨fun hm => ((hpair l m).1 hm).imp_left Subtype.ext, by
        rw [hi, lre F _ (fun j hj => hFc l l.2 j hj.1) (fun j => α j '' stdSimplex ℝ (Fin (dim j + 1)))]
        exact (hpair l m).2.1, by
        rw [hi, lre F _ (fun j hj => hFc l l.2 j hj.1) (fun j => β j '' stdSimplex ℝ (Fin (dim j + 1)))]
        exact (hpair l m).2.2⟩)
      (fun x => ⟨univ, Filter.univ_mem, toFinite _⟩) (fun y _ => ⟨univ, Filter.univ_mem, toFinite _⟩)
    exact ⟨f, hinj, himg, fun x hx => (hloc x hx).1⟩
  have hLFt := ltlf (fun l => α l '' stdSimplex ℝ (Fin (dim l + 1)))
    (fun l => β l '' stdSimplex ℝ (Fin (dim l + 1))) face
    (fun l => (isCompact_stdSimplex ℝ _).image_of_continuousOn (hcell l).2.1.1) hne hsub
    (lmeet _ _ face hne (fun l m => (hpair l m).2.1) (fun l m => (hpair l m).2.2)) hLF hcov hasm
    (fun U f => hC M₁ M₂ a₁ a₂ U f)
  obtain ⟨f, hinj, himg, hloc⟩ := hA hB M₁ M₂ a₁ a₂ Λ dim face α β hcell hpair hLF hLFt
  rw [hcov] at hinj hloc
  exact ⟨f, continuous_iff_continuousAt.2 fun x => (continuousWithinAt_univ _ _).1 (hloc x trivial).1,
    fun x y h => hinj trivial trivial h, fun x => (hloc x trivial).2, himg⟩

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

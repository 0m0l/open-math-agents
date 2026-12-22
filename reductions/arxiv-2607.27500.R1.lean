import OMAStatements.S_arxiv_2607_27500
import Mathlib

-- Credit: @dynamicwebpaige
/- Unconditional reduction for Quillen Conjecture 2.9:
   1. Every vertex of the Brown-Quillen complex is a p-group.
   2. Contractibility of the geometric realization implies the complex is nonempty
      and its underlying poset is order-connected.
   3. This unconditionally discharges all finite nilpotent groups (every Sylow p-subgroup
      is normal and contains any elementary abelian p-subgroup).
   The remaining non-nilpotent finite groups split into H1 (p-rank 1 or T.I. Sylow
   p-subgroups) and H2 (p-rank at least 2 with non-T.I. Sylow p-subgroups). -/

namespace OMA.R_arxiv_2607_27500_R1

theorem vertex_isPGroup {p : ℕ} {G : Type} [Group G]
    (E : OMA.S_arxiv_2607_27500.Vertex p G) : IsPGroup p E.1 := by
  intro x
  exact ⟨1, by rw [pow_one]; exact E.2.2.2 x⟩

theorem nonempty_vertex_of_contractible {p : ℕ} {G : Type} [Group G] [Finite G]
    (hC : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G)) :
    Nonempty (OMA.S_arxiv_2607_27500.Vertex p G) := by
  have : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) := hC
  obtain ⟨⟨w, hw⟩⟩ := PathConnectedSpace.nonempty (X := OMA.S_arxiv_2607_27500.realization p G)
  by_contra hne
  have : IsEmpty (OMA.S_arxiv_2607_27500.Vertex p G) := not_nonempty_iff.mp hne
  let _ : Fintype (OMA.S_arxiv_2607_27500.Vertex p G) := Fintype.ofIsEmpty
  have hsum : (∑ E : OMA.S_arxiv_2607_27500.Vertex p G, w E) = 1 := by
    convert hw.2.1
  simp at hsum

theorem poset_connected_of_contractible {p : ℕ} {G : Type} [Group G] [Finite G]
    (hC : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G))
    (E F : OMA.S_arxiv_2607_27500.Vertex p G) :
    Relation.EqvGen
      (fun A B : OMA.S_arxiv_2607_27500.Vertex p G => A.1 ≤ B.1 ∨ B.1 ≤ A.1) E F := by
  classical
  have : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) := hC
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let _ : Fintype (OMA.S_arxiv_2607_27500.Vertex p G) := Fintype.ofFinite _
  let R : OMA.S_arxiv_2607_27500.Vertex p G → OMA.S_arxiv_2607_27500.Vertex p G → Prop :=
    fun A B => A.1 ≤ B.1 ∨ B.1 ≤ A.1
  let C : Set (OMA.S_arxiv_2607_27500.Vertex p G) := {B | Relation.EqvGen R E B}
  let φ : OMA.S_arxiv_2607_27500.realization p G → ℝ :=
    fun w => ∑ A : OMA.S_arxiv_2607_27500.Vertex p G, if A ∈ C then w.1 A else 0
  have hφ_cont : Continuous φ := by
    refine continuous_finsetSum Finset.univ fun A _ => ?_
    by_cases hA : A ∈ C
    · simp only [hA, ↓reduceIte]
      exact (continuous_apply A).comp continuous_subtype_val
    · simp only [hA, ↓reduceIte]
      exact continuous_const
  have hφ_01 : ∀ w : OMA.S_arxiv_2607_27500.realization p G, φ w = 0 ∨ φ w = 1 := by
    intro w
    by_cases h0 : φ w = 0
    · exact Or.inl h0
    · right
      obtain ⟨A₀, _, hA₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      have hA₀C : A₀ ∈ C := by
        by_contra hnot
        simp [hnot] at hA₀
      have hwA₀ : w.1 A₀ ≠ 0 := by simpa [hA₀C] using hA₀
      have h_eq : ∀ B : OMA.S_arxiv_2607_27500.Vertex p G,
          (if B ∈ C then w.1 B else 0) = w.1 B := by
        intro B
        by_cases hBC : B ∈ C
        · simp [hBC]
        · simp only [hBC, ↓reduceIte]
          by_contra hwB
          have hrel : R A₀ B := w.2.2.2 A₀ B hwA₀ (Ne.symm hwB)
          exact hBC (Relation.EqvGen.trans E A₀ B hA₀C (Relation.EqvGen.rel A₀ B hrel))
      have hsum : φ w = ∑ B : OMA.S_arxiv_2607_27500.Vertex p G, w.1 B :=
        Finset.sum_congr rfl fun B _ => h_eq B
      rw [hsum]
      convert w.2.2.1
  have hsingle : ∀ A : OMA.S_arxiv_2607_27500.Vertex p G,
      Pi.single A (1 : ℝ) ∈ OMA.S_arxiv_2607_27500.realization p G := by
    intro A
    refine ⟨?_, ?_, ?_⟩
    · intro B
      by_cases hBA : B = A
      · subst hBA; simp
      · simp [Pi.single_eq_of_ne hBA]
    · have hsum1 : (∑ B : OMA.S_arxiv_2607_27500.Vertex p G, Pi.single A (1 : ℝ) B) = 1 := by
        simp [Pi.single_apply]
      convert hsum1
    · intro B₁ B₂ hB₁ hB₂
      have h1 : B₁ = A := by
        by_contra hne
        exact hB₁ (Pi.single_eq_of_ne hne _)
      have h2 : B₂ = A := by
        by_contra hne
        exact hB₂ (Pi.single_eq_of_ne hne _)
      subst h1; subst h2
      exact Or.inl le_rfl
  let wE : OMA.S_arxiv_2607_27500.realization p G := ⟨Pi.single E 1, hsingle E⟩
  let wF : OMA.S_arxiv_2607_27500.realization p G := ⟨Pi.single F 1, hsingle F⟩
  have hEC : E ∈ C := Relation.EqvGen.refl E
  have hφE : φ wE = 1 := by
    have hrewrite : φ wE = ∑ A : OMA.S_arxiv_2607_27500.Vertex p G, Pi.single E (1 : ℝ) A := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hAE : A = E
      · subst hAE; simp [wE, hEC]
      · simp [wE, Pi.single_eq_of_ne hAE]
    rw [hrewrite]
    simp [Pi.single_apply]
  by_contra hFC
  have hFC' : F ∉ C := hFC
  have hφF : φ wF = 0 := by
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hAF : A = F
    · subst hAF; simp only [hFC', ↓reduceIte]
    · simp [wF, Pi.single_eq_of_ne hAF]
  have hs : IsPreconnected (φ '' Set.univ) :=
    isPreconnected_univ.image φ hφ_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ φ '' Set.univ := ⟨wF, Set.mem_univ _, hφF⟩
  have h1_mem : (1 : ℝ) ∈ φ '' Set.univ := ⟨wE, Set.mem_univ _, hφE⟩
  have hinter := hs (Set.Iio (1 / 2 : ℝ)) (Set.Ioi (1 / 2 : ℝ)) isOpen_Iio isOpen_Ioi
    (by
      rintro x ⟨w, -, rfl⟩
      rcases hφ_01 w with h | h <;> rw [h]
      · left; norm_num
      · right; norm_num)
    ⟨0, h0_mem, by norm_num⟩
    ⟨1, h1_mem, by norm_num⟩
  rcases hinter with ⟨x, -, hx1, hx2⟩
  rw [Set.mem_Iio] at hx1
  rw [Set.mem_Ioi] at hx2
  linarith

theorem exists_normal_pgroup_of_isNilpotent {p : ℕ} (hp : p.Prime)
    {G : Type} [Group G] [Finite G] (hnil : Group.IsNilpotent G)
    (hC : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G)) :
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hnil
  obtain ⟨E⟩ := nonempty_vertex_of_contractible hC
  obtain ⟨P, hEP⟩ := (vertex_isPGroup E).exists_le_sylow
  refine ⟨P.toSubgroup, ?_, inferInstance, P.isPGroup'⟩
  intro hbot
  exact E.2.1 (le_bot_iff.mp (hEP.trans hbot.le))

def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    ¬ Group.IsNilpotent G →
    ((∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
      (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)) →
    ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) →
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    ¬ Group.IsNilpotent G →
    ¬ ((∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
      (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)) →
    ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) →
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_27500.main := by
  intro h1 h2 p hp G _ _ hC
  by_cases hnil : Group.IsNilpotent G
  · exact exists_normal_pgroup_of_isNilpotent hp hnil hC
  · by_cases hspec :
      (∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
        (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)
    · exact h1 p hp G hnil hspec hC
    · exact h2 p hp G hnil hspec hC

end OMA.R_arxiv_2607_27500_R1

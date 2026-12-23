import OMAStatements.S_mo_501488

/-!
Credit: @bigdegenenergy.

Choose the continuum as the size of the underlying set. The usual real line
realizes the lower endpoint, by the cardinality theorem for open sets of
infinite second-countable Hausdorff spaces. The remaining hypothesis concerns
only the strictly larger numbers of open sets at that fixed underlying size.
-/

namespace OMA.R_mo_501488_R1

open Cardinal

/-- The open sets of an infinite second-countable Hausdorff space have cardinality continuum. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Infinite X] [T2Space X] [SecondCountableTopology X],
    #{s : Set X | IsOpen s} = 𝔠

/-- Realize the strict upper part of the interval of open-set cardinalities at size continuum. -/
def H2 : Prop :=
  ∀ μ : Cardinal.{0}, 𝔠 < μ → μ ≤ 2 ^ 𝔠 →
    ∃ (X : Type) (_ : TopologicalSpace X), #X = 𝔠 ∧ ConnectedSpace X ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = μ

/-- A countable basis gives the upper bound; unions from a disjoint sequence give the lower bound. -/
theorem secondCountable_open_cardinality : H1 := by
  intro X t hInf hHaus hSecond
  classical
  apply le_antisymm
  · obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis (α := X)
    haveI : Countable B := hBc
    let encode (V : {s : Set X | IsOpen s}) : Set B := {b | (b : Set X) ⊆ V.val}
    have decode_le {V W : {s : Set X | IsOpen s}} (h : encode V ⊆ encode W) :
        V.val ⊆ W.val := by
      intro x hx
      obtain ⟨s, hs, hxs, hsV⟩ := hB.exists_subset_of_mem_open hx V.property
      have hsW : (⟨s, hs⟩ : B) ∈ encode W := h (show (⟨s, hs⟩ : B) ∈ encode V from hsV)
      exact hsW hxs
    have hinj : Function.Injective encode := by
      intro V W he
      exact Subtype.ext (Set.Subset.antisymm (decode_le he.le) (decode_le he.symm.le))
    calc
      #{s : Set X | IsOpen s} ≤ #(Set B) := mk_le_of_injective hinj
      _ = 2 ^ #B := mk_set
      _ ≤ 2 ^ ℵ₀ := power_le_power_left (by simp) mk_le_aleph0
      _ = 𝔠 := two_power_aleph0
  · obtain ⟨U, hU, hopen, hdisj⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (X := X)
    choose x hx using fun n => (hU n).nonempty
    let encode (A : Set ℕ) : {s : Set X | IsOpen s} :=
      ⟨⋃ n ∈ A, U n, isOpen_biUnion (fun n _ => hopen n)⟩
    have recover (A : Set ℕ) (n : ℕ) : x n ∈ (encode A).val ↔ n ∈ A := by
      change x n ∈ (⋃ i ∈ A, U i) ↔ n ∈ A
      constructor
      · intro h
        obtain ⟨m, hmA, hxm⟩ := Set.mem_iUnion₂.mp h
        have hnm : n = m := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hx n) hxm
        rwa [hnm]
      · exact fun hn => Set.mem_iUnion₂.mpr ⟨n, hn, hx n⟩
    have hinj : Function.Injective encode := by
      intro A B he
      exact Set.ext (fun n => (recover A n).symm.trans ((he ▸ recover B n)))
    rw [← mk_set_nat]
    exact mk_le_of_injective hinj

theorem main : H1 → H2 → type_of% @OMA.S_mo_501488.main := by
  intro h1 h2
  refine ⟨𝔠, aleph0_le_continuum, ?_⟩
  intro μ hlow hupp
  rcases eq_or_lt_of_le hlow with he | hlt
  · subst μ
    exact ⟨ℝ, inferInstance, mk_real, inferInstance, inferInstance, h1 ℝ⟩
  · exact h2 μ hlt hupp

end OMA.R_mo_501488_R1

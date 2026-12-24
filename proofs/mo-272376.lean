import OMAStatements.S_mo_272376
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_272376

theorem card_word (r s : ℕ) : Nat.card (Word r s) = ∑ d ∈ Finset.Ico 2 s, r ^ d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  exact Finset.sum_coe_sort (Finset.Ico 2 s) (fun d => r ^ d)

instance idealsFinite (K : Type) [Field K] [Finite K] (r s : ℕ) : Finite (Ideals K r s) := by
  apply Finite.of_injective (fun U : Ideals K r s => (U.1 : Set (Word r s → K)))
  intro U W h
  exact Subtype.ext (SetLike.coe_injective h)

theorem exists_range (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (U : Submodule K V) : ∃ f : V →ₗ[K] V, LinearMap.range f = U := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  refine ⟨U.subtype ∘ₗ U.linearProjOfIsCompl W hW, ?_⟩
  rw [LinearMap.range_comp_of_range_eq_top]
  · exact Submodule.range_subtype U
  · rw [LinearMap.range_eq_top]
    intro x
    exact ⟨x, Submodule.linearProjOfIsCompl_apply_left hW x⟩

theorem upper (K : Type) [Field K] [Finite K] (r s : ℕ) :
    Nat.card (Ideals K r s) ≤
      (Nat.card K) ^ ((∑ d ∈ Finset.Ico 2 s, r ^ d) ^ 2) := by
  classical
  let g : Ideals K r s → Matrix (Word r s) (Word r s) K :=
    fun U => LinearMap.toMatrix' (Classical.choose (exists_range K U.1))
  have hg : Function.Injective g := by
    intro U W h
    have h2 := LinearMap.toMatrix'.injective h
    apply Subtype.ext
    rw [← Classical.choose_spec (exists_range K U.1), ← Classical.choose_spec (exists_range K W.1)]
    exact congrArg LinearMap.range h2
  calc Nat.card (Ideals K r s) ≤ Nat.card (Matrix (Word r s) (Word r s) K) :=
        Nat.card_le_card_of_injective g hg
    _ = (Nat.card K) ^ ((∑ d ∈ Finset.Ico 2 s, r ^ d) ^ 2) := by
        unfold Matrix
        rw [Nat.card_fun, Nat.card_fun, card_word, ← pow_mul, sq]

/-- A top-degree word. -/
def top {r s : ℕ} (hs : 3 ≤ s) (v : Fin (s - 1) → Fin r) : Word r s :=
  ⟨⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, v⟩

def wset {r s : ℕ} (hs : 3 ≤ s) (S : Set (Fin (s - 1) → Fin r)) : Set (Word r s) :=
  {w | ∃ v ∈ S, w = top hs v}

def coordSub (K : Type) [Field K] {r s : ℕ} (hs : 3 ≤ s) (S : Set (Fin (s - 1) → Fin r)) :
    Submodule K (Word r s → K) where
  carrier := {f | ∀ w, w ∉ wset hs S → f w = 0}
  add_mem' := by
    intro f g hf hg w hw
    simp [hf w hw, hg w hw]
  zero_mem' := by intro w _; rfl
  smul_mem' := by
    intro c f hf w hw
    simp [hf w hw]

theorem not_mem_wset_of_lt {r s : ℕ} (hs : 3 ≤ s) (S : Set (Fin (s - 1) → Fin r))
    (w : Word r s) (hw : w.1.val < s - 1) : w ∉ wset hs S := by
  rintro ⟨v, _, rfl⟩
  simp [top] at hw

theorem coordSub_ideal (K : Type) [Field K] {r s : ℕ} (hs : 3 ≤ s)
    (S : Set (Fin (s - 1) → Fin r)) :
    ∀ (a : Fin r) (f : Word r s → K), f ∈ coordSub K hs S →
      leftShift a f ∈ coordSub K hs S ∧ rightShift a f ∈ coordSub K hs S := by
  intro a f hf
  constructor
  · intro w _
    unfold leftShift
    split_ifs with h1 h2
    · apply hf
      apply not_mem_wset_of_lt
      have := (Finset.mem_Ico.mp w.1.property).2
      simp only
      omega
    · rfl
    · rfl
  · intro w _
    unfold rightShift
    split_ifs with h1 h2
    · apply hf
      apply not_mem_wset_of_lt
      have := (Finset.mem_Ico.mp w.1.property).2
      simp only
      omega
    · rfl
    · rfl

theorem top_inj {r s : ℕ} (hs : 3 ≤ s) (v v' : Fin (s - 1) → Fin r)
    (h : top hs v = top hs v') : v = v' := by
  unfold top at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem coordSub_inj (K : Type) [Field K] {r s : ℕ} (hs : 3 ≤ s)
    (S S' : Set (Fin (s - 1) → Fin r)) (h : coordSub K hs S = coordSub K hs S') :
    S ⊆ S' := by
  classical
  intro v hv
  have hm : (Pi.single (top hs v) (1 : K) : Word r s → K) ∈ coordSub K hs S := by
    intro w hw
    have : w ≠ top hs v := by
      rintro rfl; exact hw ⟨v, hv, rfl⟩
    simp [Pi.single_apply, this]
  rw [h] at hm
  by_contra hc
  have := hm (top hs v) (by
    rintro ⟨v', hv', he⟩
    rw [top_inj hs _ _ he] at hc
    exact hc hv')
  simp at this

theorem lower (K : Type) [Field K] [Finite K] (r s : ℕ) (hs : 3 ≤ s) :
    2 ^ (r ^ (s - 1)) ≤ Nat.card (Ideals K r s) := by
  let g : Set (Fin (s - 1) → Fin r) → Ideals K r s :=
    fun S => ⟨coordSub K hs S, coordSub_ideal K hs S⟩
  have hg : Function.Injective g := by
    intro S S' h
    have h' : coordSub K hs S = coordSub K hs S' := congrArg Subtype.val h
    exact Set.Subset.antisymm (coordSub_inj K hs S S' h') (coordSub_inj K hs S' S h'.symm)
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card, Fintype.card_set] at this
  simpa using this

end OMA.S_mo_272376

theorem OMA.solution : type_of% @OMA.S_mo_272376.main := by
  intro K _ _ r s hs
  exact ⟨OMA.S_mo_272376.lower K r s hs, OMA.S_mo_272376.upper K r s⟩

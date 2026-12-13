import OMAStatements.S_mo_92517
import Mathlib

open OMA.S_mo_92517

namespace OMA.Sol92517

variable {V : Type} (H : SimpleGraph V)

/-- Points of a vertex `u` are near the tail of every edge sequence at `u`. -/
def T : TopologicalSpace (V ⊕ (Sym2 V × ℕ)) where
  IsOpen U := ∀ u, Sum.inl u ∈ U → ∃ N : ℕ, ∀ w, H.Adj u w → ∀ n, N ≤ n →
    Sum.inr (s(u, w), n) ∈ U
  isOpen_univ := fun _ _ => ⟨0, fun _ _ _ _ => trivial⟩
  isOpen_inter := fun s t hs ht u hu => by
    obtain ⟨N1, h1⟩ := hs u hu.1
    obtain ⟨N2, h2⟩ := ht u hu.2
    exact ⟨max N1 N2, fun w hw n hn =>
      ⟨h1 w hw n (le_of_max_le_left hn), h2 w hw n (le_of_max_le_right hn)⟩⟩
  isOpen_sUnion := fun S hS u hu => by
    obtain ⟨s, hs, hus⟩ := hu
    obtain ⟨N, hN⟩ := hS s hs u hus
    exact ⟨N, fun w hw n hn => ⟨s, hs, hN w hw n hn⟩⟩

def nb (u : V) : Set (V ⊕ (Sym2 V × ℕ)) :=
  {x | x = Sum.inl u ∨ ∃ w n, H.Adj u w ∧ x = Sum.inr (s(u, w), n)}

theorem nb_open (u : V) : @IsOpen _ (T H) (nb H u) := by
  intro x hx
  rcases hx with hx | ⟨w, n, _, hx⟩
  · cases hx
    exact ⟨0, fun w hw n _ => Or.inr ⟨w, n, hw, rfl⟩⟩
  · cases hx

end OMA.Sol92517

open OMA.Sol92517 in
theorem OMA.solution : type_of% @OMA.S_mo_92517.main := by
  intro V H
  letI := T H
  refine ⟨V ⊕ (Sym2 V × ℕ), T H, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hne, hns⟩
      by_contra hnadj
      have huv : u ≠ v := fun h => hne (by rw [h])
      apply hns
      refine ⟨nb H u, nb H v, nb_open H u, nb_open H v,
        Set.singleton_subset_iff.2 (Or.inl rfl), Set.singleton_subset_iff.2 (Or.inl rfl), ?_⟩
      rw [Set.disjoint_left]
      rintro x (hx | ⟨w, n, hw, hx⟩) (hy | ⟨w', n', hw', hy⟩)
      · subst hx; cases hy; exact huv rfl
      · subst hx; cases hy
      · subst hx; cases hy
      · subst hx
        simp only [Sum.inr.injEq, Prod.mk.injEq, Sym2.eq_iff] at hy
        rcases hy with ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
        · exact huv h1
        · subst h2; exact hnadj hw
    · intro hadj
      refine ⟨fun h => H.ne_of_adj hadj (Sum.inl_injective h), ?_⟩
      rintro ⟨U, W, hU, hW, hsU, hsW, hd⟩
      have hU' : ∀ u, Sum.inl u ∈ U → ∃ N : ℕ, ∀ w, H.Adj u w → ∀ n, N ≤ n →
          Sum.inr (s(u, w), n) ∈ U := hU
      have hW' : ∀ u, Sum.inl u ∈ W → ∃ N : ℕ, ∀ w, H.Adj u w → ∀ n, N ≤ n →
          Sum.inr (s(u, w), n) ∈ W := hW
      obtain ⟨N1, h1⟩ := hU' u (hsU rfl)
      obtain ⟨N2, h2⟩ := hW' v (hsW rfl)
      have p1 := h1 v hadj (max N1 N2) (le_max_left _ _)
      have p2 := h2 u hadj.symm (max N1 N2) (le_max_right _ _)
      rw [Sym2.eq_swap] at p2
      exact Set.disjoint_left.1 hd p1 p2
  · intro x hx y
    rcases x with u | p
    · exact absurd ⟨u, rfl⟩ hx
    rintro ⟨hne, hns⟩
    apply hns
    refine ⟨{Sum.inr p}, {Sum.inr p}ᶜ, ?_, ?_, subset_rfl, ?_, disjoint_compl_right⟩
    · intro u hu
      cases hu
    · intro u _
      refine ⟨p.2 + 1, fun w _ n hn h => ?_⟩
      have h' : (Sum.inr (s(u, w), n) : V ⊕ (Sym2 V × ℕ)) = Sum.inr p := h
      rw [Sum.inr.injEq] at h'
      have := congrArg Prod.snd h'
      simp only at this
      omega
    · exact Set.singleton_subset_iff.2 (fun h => hne (Eq.symm h))

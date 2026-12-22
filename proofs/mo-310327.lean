import OMAStatements.S_mo_310327

/-!
For the general notion of equational Noetherianity see E. Daniyarova,
A. Myasnikov and V. Remeslennikov, Algebraic geometry over algebraic
structures III, https://arxiv.org/abs/1002.4243.
Here we use Hilbert's basis theorem in the ambient polynomial ring and
choose whole term equations from the original system. Equality of ideals
gives a single finite choice valid for all coefficient algebras.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_310327

open MvPolynomial

variable {Op V D I K : Type} {ar : Op → ℕ} [CommRing K]
  {B : Type} [CommRing B] [Algebra K B]

private theorem interpret_coord (p : Operations K D ar) (x : V → D → B)
    (u : Term ar V) (j : D) :
    aeval (Function.uncurry x) (coord p u j) = interpret p x u j := by
  induction u generalizing j with
  | var v => rw [coord, aeval_X, interpret]; rfl
  | app o args ih =>
    rw [coord, aeval_bind₁, interpret]
    have eq : (fun u : Fin (ar o) × D =>
        aeval (Function.uncurry x) (coord p (args u.1) u.2)) =
        (fun u : Fin (ar o) × D => interpret p x (args u.1) u.2) :=
      funext fun u => ih u.1 u.2
    rw [eq]

private theorem solution_iff (p : Operations K D ar) (s t : I → Term ar V)
    (J : Set I) (x : V → D → B) :
    (∀ i ∈ J, interpret p x (s i) = interpret p x (t i)) ↔
      equationIdeal p s t J ≤ RingHom.ker (aeval (R := K) (Function.uncurry x)).toRingHom := by
  rw [equationIdeal, Ideal.span_le]
  constructor
  · intro h q hq
    obtain ⟨i, hi, j, rfl⟩ := hq
    change aeval (Function.uncurry x) (coord p (s i) j - coord p (t i) j) = 0
    rw [map_sub, interpret_coord, interpret_coord, h i hi, sub_self]
  · intro h i hi
    funext j
    have hq := h (show coord p (s i) j - coord p (t i) j ∈
      {q | ∃ k ∈ J, ∃ l, coord p (s k) l - coord p (t k) l = q} from ⟨i, hi, j, rfl⟩)
    change aeval (Function.uncurry x) (coord p (s i) j - coord p (t i) j) = 0 at hq
    rwa [map_sub, interpret_coord, interpret_coord, sub_eq_zero] at hq

end OMA.S_mo_310327

open OMA.S_mo_310327

theorem OMA.solution : type_of% @OMA.S_mo_310327.main := by
  classical
  intro K _ _ Op V D I _ _ ar p s t
  let S : Set (MvPolynomial (V × D) K) :=
    {q | ∃ i ∈ (Set.univ : Set I), ∃ j, coord p (s i) j - coord p (t i) j = q}
  obtain ⟨G, hG, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).mp
      (Ideal.fg_of_isNoetherianRing (Ideal.span S))
  have witnesses (q : G) : ∃ i, ∃ j, coord p (s i) j - coord p (t i) j = q.val := by
    obtain ⟨i, _, h⟩ := hG q.property
    exact ⟨i, h⟩
  obtain ⟨index, hindex⟩ := Classical.axiomOfChoice witnesses
  let F := Finset.univ.image index
  have hF : equationIdeal p s t F = equationIdeal p s t Set.univ := by
    apply le_antisymm
    · apply Ideal.span_mono
      rintro q ⟨i, _, j, h⟩
      exact ⟨i, Set.mem_univ _, j, h⟩
    · change Submodule.span (MvPolynomial (V × D) K) S ≤ _
      rw [he, Submodule.span_le]
      intro q hq
      let g : G := ⟨q, hq⟩
      obtain ⟨j, hj⟩ := hindex g
      exact Ideal.subset_span ⟨index g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩, j, hj⟩
  refine ⟨F, hF, ?_⟩
  intro B _ _ x
  change (∀ i ∈ (F : Set I), interpret p x (s i) = interpret p x (t i)) ↔ _
  rw [solution_iff, hF, ← solution_iff]
  simp

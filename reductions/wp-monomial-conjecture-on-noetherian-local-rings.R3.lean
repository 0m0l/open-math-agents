import OMAStatements.S_wp_monomial_conjecture_on_noetherian_local_rings

/-!
# Monomial conjecture via top-dimensional domain components

This formalization of a standard reduction for Hochster's monomial conjecture
uses two facts: finite Krull dimension is attained on a prime quotient, and
a single failure of monomial nonmembership propagates to every later exponent.
The remaining domain theorem therefore needs nonmembership only at arbitrarily
large exponents. The general theorem is known mathematically, as recorded in
the original statement (André, 2018).
-/

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3

open IsLocalRing

/-- A top-dimensional irreducible component of an affine scheme. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ), ringKrullDim R = d →
    ∃ P : Ideal R, P.IsPrime ∧ ringKrullDim (R ⧸ P) = d

/-- Cofinal nonmembership for local domains. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ),
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ∀ N : ℕ, ∃ t ≥ N,
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

lemma parameter_image {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R)
    (hI : I.radical = maximalIdeal R) : (I.map f).radical = maximalIdeal S := by
  have e : Ideal.map f I.radical = maximalIdeal S := by
    rw [hI, map_maximalIdeal_of_surjective f hf]
  apply le_antisymm
  · have h : I.map f ≤ maximalIdeal S := e ▸ Ideal.map_mono (f := f) Ideal.le_radical
    exact (Ideal.radical_mono h).trans (Ideal.IsPrime.radical (inferInstance :
      (maximalIdeal S).IsPrime)).le
  · rw [← e]
    exact Ideal.map_radical_le f

lemma propagate {R : Type} [CommRing R] {d : ℕ} (x : Fin d → R) (t : ℕ)
    (ht : (∏ i, x i) ^ t ∈ Ideal.span (Set.range fun i => x i ^ (t + 1))) :
    ∀ s ≥ t, (∏ i, x i) ^ s ∈ Ideal.span (Set.range fun i => x i ^ (s + 1)) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ht
  | succ s _ ih =>
    rw [pow_succ]
    let J := Ideal.span (Set.range fun i => x i ^ (s + 1 + 1))
    change _ * _ ∈ J
    generalize (∏ i, x i) ^ s = y at ih ⊢
    induction ih using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have h : x i ^ (s+1+1) ∈ J := Ideal.subset_span ⟨i,rfl⟩
      rw [← Finset.prod_erase_mul _ x (Finset.mem_univ i), mul_left_comm,
        ← pow_succ]
      exact J.mul_mem_left _ h
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact J.add_mem ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left _ hb

theorem main : H1 → H2 → type_of% @OMA.S_wp_monomial_conjecture_on_noetherian_local_rings.main := by
  intro h1 h2 R _ _ _ d hd x hx t ht
  obtain ⟨P,hP,hD⟩ := h1 R d hd
  let f := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ P) := IsLocalRing.of_surjective' f hf
  have hy := parameter_image f hf _ hx
  rw [Ideal.map_span, ← Set.range_comp] at hy
  obtain ⟨s,hs,hbad⟩ := h2 _ d hD (f ∘ x) hy t
  have hm := Ideal.mem_map_of_mem f (propagate x t ht s hs)
  rw [Ideal.map_span, ← Set.range_comp, map_pow, map_prod] at hm
  apply hbad
  simpa only [Function.comp_def, map_pow] using hm

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3

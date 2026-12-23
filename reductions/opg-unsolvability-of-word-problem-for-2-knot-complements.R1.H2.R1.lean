import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1

/-!
# Trivial-Conjugator Collapse and Non-Trivial Wirtinger Split for 2-Knot Complements (`R1.H2`)

Unconditionally proves that for every `m : ℕ` and every connected spanning graph `(p, q)` on
`Fin (m + 1)` with trivial conjugators (`∀ i, w i = 1`), the Wirtinger group `PresentedGroup R`
embeds into `FreeGroup (Fin 1) ≃ ℤ` (in fact is isomorphic to it). This reduces the entire
trivial-conjugator family (including `m = 0`) to a single smooth embedding of the unknotted
2-sphere (`H1`), isolating genuinely non-trivial Wirtinger presentations (`1 ≤ m` and
`∃ i, w i ≠ 1`) in `H2`.
-/

namespace OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements

private lemma trivial_conjugator_injective {m : ℕ}
    (p q : Fin m → Fin (m + 1)) (w : Fin m → FreeGroup (Fin (m + 1)))
    (hconn : ∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) 0 v)
    (hw : ∀ i, w i = 1) :
    let R := Set.range (fun i : Fin m =>
      FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹)
    ∃ φ : PresentedGroup R →* FreeGroup (Fin 1), Function.Injective φ := by
  intro R
  have hrel : ∀ r ∈ R, FreeGroup.lift (fun _ : Fin (m + 1) => FreeGroup.of (0 : Fin 1)) r = 1 := by
    rintro r ⟨i, rfl⟩
    simp [hw i]
  let φ : PresentedGroup R →* FreeGroup (Fin 1) := PresentedGroup.toGroup hrel
  let ψ : FreeGroup (Fin 1) →* PresentedGroup R :=
    FreeGroup.lift (fun _ : Fin 1 => PresentedGroup.of (rels := R) (0 : Fin (m + 1)))
  have hgen_rel : ∀ u v : Fin (m + 1),
      Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) u v →
      PresentedGroup.of (rels := R) u = PresentedGroup.of (rels := R) v := by
    intro u v huv
    induction huv with
    | rel x y hxy =>
      obtain ⟨i, rfl, rfl⟩ := hxy
      have hmem : FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹ ∈ R := ⟨i, rfl⟩
      have hone : PresentedGroup.mk R (FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹) = 1 := by
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
      rw [hw i, mul_one, one_mul, map_mul, map_inv] at hone
      exact mul_inv_eq_one.mp hone
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hgen : ∀ v : Fin (m + 1),
      PresentedGroup.of (rels := R) (0 : Fin (m + 1)) = PresentedGroup.of (rels := R) v :=
    fun v => hgen_rel 0 v (hconn v)
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change ψ (φ (PresentedGroup.mk R g)) = PresentedGroup.mk R g
      induction g using FreeGroup.induction_on with
      | C1 => simp
      | of v =>
        change ψ (φ (PresentedGroup.of v)) = PresentedGroup.of v
        rw [PresentedGroup.toGroup.of]
        simp [ψ, hgen v]
      | inv_of v =>
        change ψ (φ ((PresentedGroup.of v)⁻¹)) = (PresentedGroup.of v)⁻¹
        rw [map_inv, map_inv, PresentedGroup.toGroup.of]
        simp [ψ, hgen v]
      | mul a b ha hb =>
        rw [map_mul, map_mul, map_mul, ha, hb]
  exact ⟨φ, hleft.injective⟩

/-- Unknotted 2-sphere base case: existence of a smooth `S² ↪ ℝ⁴` whose complement fundamental
group contains an infinite cyclic subgroup (`FreeGroup (Fin 1)`). -/
def H1 : Prop :=
  ∃ (e : S2 → E4) (x : ↥(Set.range e)ᶜ), IsSmoothEmbedding e ∧
    ∃ h : FreeGroup (Fin 1) →* FundamentalGroup (↥(Set.range e)ᶜ) x, Function.Injective h

/-- Non-trivial connected Wirtinger presentations (`1 ≤ m` and `∃ i, w i ≠ 1`). -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (p q : Fin m → Fin (m + 1)) (w : Fin m → FreeGroup (Fin (m + 1))),
    (∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) 0 v) →
    (∃ i, w i ≠ 1) →
    let R := Set.range (fun i : Fin m =>
      FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹)
    ∃ (e : S2 → E4) (x : ↥(Set.range e)ᶜ), IsSmoothEmbedding e ∧
      ∃ h : PresentedGroup R →* FundamentalGroup (↥(Set.range e)ᶜ) x, Function.Injective h

theorem main : H1 → H2 → OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1.H2 := by
  intro h1 h2 m p q w hconn
  by_cases hw : ∀ i, w i = 1
  · obtain ⟨e, x, he, h₀, hinj₀⟩ := h1
    obtain ⟨φ, hinjφ⟩ := trivial_conjugator_injective p q w hconn hw
    exact ⟨e, x, he, h₀.comp φ, hinj₀.comp hinjφ⟩
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
    exact h2 m hm p q w hconn ⟨i, hi⟩

end OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1

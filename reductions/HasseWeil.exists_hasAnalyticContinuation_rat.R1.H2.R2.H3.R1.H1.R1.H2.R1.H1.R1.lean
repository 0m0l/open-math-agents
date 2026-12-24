import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1
-- Credit: @drdedge

/-!
# A criterion using products indexed by square relations

Equalities for doubled primes determine each eigenvalue up to sign.
On the nonzero traces, products indexed by square relations ensure that the
signs arise from one quadratic character. Zero traces impose no sign condition.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1

open UpperHalfPlane
open scoped Classical

/-- Test only trace products on tuples with square product modulo m. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ T : ℕ → Module.End ℤ (ℕ → ℤ),
    (∀ p : ℕ, ∀ a : ℕ → ℤ, ∀ n : ℕ,
      T p a n = a (p*n) + if p ∣ n then (p : ℤ)*a (n/p) else 0) →
    ∃ S : ℕ, 0 < S ∧ ∀ bound b : ℕ,
      let P := {p : ℕ // p.Prime ∧ ¬ p ∣ S^2 ∧ p ≤ bound}
      let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
      ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧
      ∃ D m : ℕ, 0 < D ∧ 0 < m ∧ D ∣ S ∧ m ∣ S ∧
      ∃ χ : R →+* ZMod ℓ,
        (∀ a : R, (∀ x : ℕ → ℤ,
          (∃ f : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
            ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ)) →
          ∀ n : ℕ, 0 < n → n.Coprime S → a.val x n = 0) → χ a = 0) ∧
        ∀ l : List P, IsSquare (l.map (fun p => (p.val : ZMod m))).prod →
          (l.map (fun p : P => χ ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩)).prod =
            (l.map (fun p => (E.LFunction p.val : ZMod ℓ))).prod

/-- Sign data subject to the square relations extend to a quadratic character. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (I : Type) (a : I → ZMod m), (∀ i, IsUnit (a i)) →
    ∀ ε : I → ℤˣ, (∀ l : List I, IsSquare (l.map a).prod → (l.map ε).prod = 1) →
      ∃ ψ : MulChar (ZMod m) ℤ, ψ.IsQuadratic ∧ ∀ i, ψ (a i) = (ε i : ℤ)

section

lemma lift_signs (extend : H2) {I : Type} {m ℓ : ℕ} (hm : 0 < m)
    [Fact ℓ.Prime] (hℓ : 2 < ℓ) (a : I → ZMod m) (hu : ∀ i, IsUnit (a i))
    (y t : I → ZMod ℓ)
    (h : ∀ l : List I, IsSquare (l.map a).prod → (l.map y).prod = (l.map t).prod) :
    ∃ ψ : MulChar (ZMod m) ℤ, ψ.IsQuadratic ∧
      ∀ i, y i = (ψ (a i) : ZMod ℓ) * t i := by
  have sign (i : I) : y i = t i ∨ y i = - t i := by
    apply eq_or_eq_neg_of_sq_eq_sq
    have ht := h [i,i] (by simp)
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sq] using ht
  let J := {i : I // t i ≠ 0}
  have he (j : J) : ∃ s : ℤˣ, y j.val = ((s : ℤ) : ZMod ℓ) * t j.val := by
    rcases sign j.val with hpos|hneg
    · exact ⟨1, by simp [hpos]⟩
    · exact ⟨-1, by simp [hneg]⟩
  choose ε hε using he
  let f := fun j : J => a j.val
  let Y := fun j : J => y j.val
  let T := fun j : J => t j.val
  have prod (l : List J) :
      (l.map Y).prod = (((l.map ε).prod : ℤ) : ZMod ℓ) * (l.map T).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih, Units.val_mul, Int.cast_mul]
      rw [show Y i = ((ε i : ℤ) : ZMod ℓ) * T i from hε i]
      ring
  have nz (l : List J) : (l.map T).prod ≠ 0 := by
    induction l with
    | nil => exact one_ne_zero
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_ne_zero i.property ih
  have ok (l : List J) (hl : IsSquare (l.map f).prod) : (l.map ε).prod = 1 := by
    have ht : (l.map Y).prod = (l.map T).prod := by
      simpa only [List.map_map, Function.comp_def, Y, T] using
        h (l.map Subtype.val) (by simpa only [List.map_map, Function.comp_def, f] using hl)
    have hcast : (((l.map ε).prod : ℤ) : ZMod ℓ) = 1 :=
      mul_right_cancel₀ (nz l) ((prod l).symm.trans (ht.trans (one_mul _).symm))
    rcases Int.units_eq_one_or (l.map ε).prod with e|e
    · exact e
    rw [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hcast
    have hz : ((2 : ℕ) : ZMod ℓ) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination -hcast
    exact (hℓ.not_ge (Nat.le_of_dvd (by decide : 0 < 2)
      ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 2).mp hz))).elim
  obtain ⟨ψ,hψ,hf⟩ := extend m hm J f (fun j => hu j.val) ε ok
  refine ⟨ψ,hψ,?_⟩
  intro i
  by_cases hi : t i = 0
  · have hy : y i = 0 := by simpa [hi] using sign i
    rw [hi,hy,mul_zero]
  let j : J := ⟨i,hi⟩
  change y j.val = (ψ (f j) : ZMod ℓ) * t j.val
  rw [hf]
  exact hε j

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro projective extend A B hAB E hn T act
  obtain ⟨S,hS,h⟩ := projective A B hAB hn T act
  refine ⟨S,hS,?_⟩
  intro bound b
  let P := {p : ℕ // p.Prime ∧ ¬ p ∣ S^2 ∧ p ≤ bound}
  let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
  let gen (p : P) : R := ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩
  obtain ⟨ℓ,hb,hℓ,D,m,hD,hm,hDS,hmS,χ,hχ,ht⟩ := h bound (max b 2)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let a := fun p : P => (p.val : ZMod m)
  have hu (p : P) : IsUnit (a p) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply p.property.1.coprime_iff_not_dvd.mpr
    intro hpm
    exact p.property.2.1 ((hpm.trans hmS).trans (dvd_pow_self S (by decide : (2 : ℕ) ≠ 0)))
  obtain ⟨ψ,hψ,hp⟩ := lift_signs extend hm (lt_of_le_of_lt (le_max_right b 2) hb) a hu
    (fun p => χ (gen p)) (fun p => (E.LFunction p.val : ZMod ℓ)) ht
  refine ⟨ℓ,lt_of_le_of_lt (le_max_left b 2) hb,hℓ,D,m,hD,hm,hDS,hmS,ψ,hψ,χ,hχ,?_⟩
  intro p
  rw [Int.cast_mul]
  exact hp p

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1


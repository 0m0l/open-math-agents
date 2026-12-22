import OMAStatements.S_mo_351425
import Mathlib

open OMA.S_mo_351425 Matrix.GeneralLinearGroup Polynomial

namespace FrobHelpers

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

lemma detF (p : ℕ) [Fact p.Prime] [CharP R p] {n : ℕ} (s : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    det (frobGL R p s n A) = det A ^ (p ^ s) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact ((iterateFrobenius R p s).map_det A.val).symm

lemma detInj : Function.Injective (det (n := Fin 1) (R := R)) := by
  intro A B h
  have e : A.val.det = B.val.det := congrArg Units.val h
  rw [Matrix.det_fin_one, Matrix.det_fin_one] at e
  apply Units.ext
  ext i j
  simpa only [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)] using e

lemma torsion {G : Type} [CommGroup G] {q : ℕ} (hq : 0 < q) (x a b : G) :
    x ^ q = a * x * b⁻¹ ↔ x ^ (q - 1) = a * b⁻¹ := by
  conv_rhs => rw [← mul_left_inj x, ← pow_succ, Nat.sub_add_cancel hq, mul_right_comm a b⁻¹ x]

lemma big (s : ℕ) (hs : 0 < s) : 1 < p ^ s :=
  one_lt_pow₀ (Fact.out : p.Prime).one_lt hs.ne'

lemma bound [IsDomain R] (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) :
    (frobFixSet R p s).Finite ∧ (frobFixSet R p s).ncard ≤ p ^ s := by
  classical
  let f : R[X] := X ^ (p ^ s) - X
  have hd : f.natDegree = p ^ s := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using (big (p := p) s hs : 1 < p ^ s)
  have hn : f ≠ 0 := by
    intro e
    have := big (p := p) s hs
    rw [e, natDegree_zero] at hd
    omega
  have he : frobFixSet R p s = ↑f.roots.toFinset := by
    ext x
    simp [frobFixSet, mem_roots hn, IsRoot.def, show f.eval x = x ^ (p ^ s) - x by simp [f],
      sub_eq_zero]
  rw [he, Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _, (Multiset.toFinset_card_le _).trans (f.card_roots'.trans hd.le)⟩

lemma periodic (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] {ι : Type} [Finite ι]
    (x : ι → K) : ∃ s : ℕ, 0 < s ∧ ∀ i, x i ^ (p ^ s) = x i := by
  let L := IntermediateField.adjoin (ZMod p) (Set.range x)
  haveI : Finite (Set.range x) := Set.finite_range x
  haveI : FiniteDimensional (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  haveI : Finite L := Module.finite_of_finite (ZMod p)
  letI := Fintype.ofFinite L
  refine ⟨Module.finrank (ZMod p) L, Module.finrank_pos, fun i => ?_⟩
  let y : L := ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have h := FiniteField.pow_card y
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at h
  exact congrArg (fun z : L => (z : K)) h

end FrobHelpers

open FrobHelpers

theorem OMA.solution : type_of% @OMA.S_mo_351425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp R _ _ ι s n g g₁ g₂
    constructor
    · intro hg i j k
      rw [← map_mul, hg]
    · rintro ⟨h, hh⟩
      exact ⟨fun i => frobGL R p s n (h i), fun i j => by
        simp only [hh, map_mul, map_mul, map_inv]⟩
  · intro p hp R _ _ ι s g
    unfold Cohomologous IsTrivialCocycle
    apply exists_congr
    intro h
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    dsimp only
    rw [← detInj.eq_iff, detF, map_mul, map_mul, map_inv, ← detInj.eq_iff
      (a := (g i j) ^ (p ^ s - 1)), map_pow, map_mul, map_inv]
    exact torsion (pow_pos hp.out.pos s) _ _ _
  · intro p hp R S _ _ _ _ φ ι s n g h hg hh
    have commute (x : Matrix.GeneralLinearGroup (Fin n) R) :
        frobGL S p s n (mapGL φ n x) = mapGL φ n (frobGL R p s n x) := by
      apply Units.ext
      ext i j
      exact (map_pow φ (x.val i j) (p ^ s)).symm
    have glue (i j : ι) (A : Matrix.GeneralLinearGroup (Fin n) S)
        (ha : frobGL S p s n A = mapGL φ n (h i) * A) :
        frobGL S p s n ((mapGL φ n (g i j))⁻¹ * A) =
          mapGL φ n (h j) * ((mapGL φ n (g i j))⁻¹ * A) := by
      rw [map_mul, map_inv, commute, hh, map_mul, map_mul, map_inv, ha]
      group
    refine ⟨glue, ?_⟩
    rintro ⟨k, A, ha⟩
    refine ⟨fun j => (mapGL φ n (g k j))⁻¹ * A, ?_, fun j => glue k j A ha⟩
    intro i j
    dsimp only
    rw [← hg k i j, map_mul]
    group
  · intro p hp S _ _ _ s n hs h A B ha hb
    have e : frobGL S p s n (A⁻¹ * B) = A⁻¹ * B := by
      rw [map_mul, map_inv, ha, hb]
      group
    refine ⟨e, fun i j => ?_, bound p s hs⟩
    exact congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) S => x.val i j) e
  · intro p hp R _ _ s hs a
    have e : derivative (X ^ (p ^ s) - C (a : R) * X) = - C (a : R) := by
      simp [derivative_X_pow, Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow hs.ne']
    rw [e]
    exact ⟨rfl, (a.isUnit.map C).neg⟩
  · intro p hp K _ _ _ _ G _ _ n ρ
    obtain ⟨s, hs, he⟩ := periodic p
      (fun t : G × Fin n × Fin n => (ρ t.1).val t.2.1 t.2.2)
    refine ⟨s, hs, fun g => ?_⟩
    apply Units.ext
    ext i j
    exact he (g, i, j)
  · intro p hp R _ _ ι s n g hg
    obtain ⟨h, hh⟩ := hg
    refine ⟨fun i => det (h i), fun i j => ?_⟩
    apply (torsion (pow_pos hp.out.pos s) _ _ _).mp
    dsimp only at hh
    rw [← detF, hh, map_mul, map_mul, map_inv]
  · intro p hp s hs h
    have e := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_X] at e
    exact (big (p := p) s hs).ne' e

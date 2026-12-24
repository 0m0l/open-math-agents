import OMAStatements.S_mo_300242

open OMA.S_mo_300242
namespace OMA_Helpers

variable (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

noncomputable abbrev stage (i : ℕ) : R →+* PerfColim R p :=
  DirectLimit.Ring.of (fun _ : ℕ => R) (fun _ _ h => frobMap R p h) i

lemma nextStage (i : ℕ) (x : R) : stage R p (i+1) x ^ p = stage R p i x := by
  rw [← map_pow]
  have h := DirectLimit.Ring.of_f (G := fun _ : ℕ => R)
    (f := fun _ _ h => frobMap R p h) (Nat.le_succ i) x
  simpa only [frobMap, show i.succ - i = 1 by omega, frobStep, RingHom.comp_apply,
    RingHom.id_apply, frobenius_def] using! h

lemma perfect : PerfectRing (PerfColim R p) p := by
  refine ⟨?_, ?_⟩
  · intro a b
    induction a, b using DirectLimit.induction₂ with
    | _ i x y =>
      change stage R p i x ^ p = stage R p i y ^ p → stage R p i x = stage R p i y
      rw [← map_pow, ← map_pow]
      intro h
      obtain ⟨j, hx, hy, e⟩ := Quotient.eq.mp h
      apply Quotient.sound
      refine ⟨j+1, Nat.le.step hx, Nat.le.step hy, ?_⟩
      change frobStep R p (j+1-i) x = frobStep R p (j+1-i) y
      change frobStep R p (j-i) (x^p) = frobStep R p (j-i) (y^p) at e
      rw [map_pow, map_pow] at e
      rw [Nat.succ_sub hx, frobStep]
      exact e
  · intro a
    induction a using DirectLimit.induction with
    | _ i x => exact ⟨stage R p (i+1) x, nextStage R p i x⟩

lemma reduced : IsReduced (PerfColim R p) := by
  have := perfect R p
  constructor
  rintro x ⟨n, hn⟩
  apply (powMulEquiv (PerfColim R p) (p^n)).injective
  change x ^ (p^n) = 0 ^ (p^n)
  rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  exact pow_eq_zero_of_le ((Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_left hp.out.two_le n)) hn

lemma inj [IsDomain R] (i : ℕ) : Function.Injective (stage R p i) := by
  apply DirectLimit.mk_injective (fun _ _ h => frobMap R p h)
  intro j k h
  unfold frobMap
  induction k-j with
  | zero => exact Function.injective_id
  | succ n ih => exact (frobenius_inj R p).comp ih

lemma domain [IsDomain R] : IsDomain (PerfColim R p) := by
  have : NoZeroDivisors (PerfColim R p) := by
    constructor
    intro a b
    induction a, b using DirectLimit.induction₂ with
    | _ i x y =>
      change stage R p i x * stage R p i y = 0 → stage R p i x = 0 ∨ stage R p i y = 0
      rw [← map_mul, ← map_zero (stage R p i), (inj R p i).eq_iff,
        (inj R p i).eq_iff, (inj R p i).eq_iff, mul_eq_zero]
      exact id
  exact NoZeroDivisors.to_isDomain _

lemma strict [IsDomain R] (I : Ideal R) (fg : I.FG) (h : I ≠ ⊥) (ht : I ≠ ⊤)
    (n : ℕ) (hn : 2 ≤ n) : ¬ I ≤ I ^ n := by
  intro le
  have hh : I ≤ I ^ 2 := le.trans (Ideal.pow_le_pow_right hn)
  rw [pow_two] at hh
  exact ((Ideal.isIdempotentElem_iff_eq_bot_or_top I fg).mp
    (le_antisymm Ideal.mul_le_left hh)).elim h ht

omit [CharP R p] [Fact p.Prime] in
lemma root (I : Ideal R) [IsReduced (R ⧸ I)] (x : R) (hx : x^p ∈ I) : x ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsNilpotent.eq_zero
  exact ⟨p, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hx⟩

lemma result [IsDomain R] [IsNoetherianRing R] (I : Ideal R) (h : I ≠ ⊥) (ht : I ≠ ⊤) :
    ¬ IsReduced (R ⧸ I.map (frobenius R p)) ∧
    ¬ IsReduced (PerfColim R p ⧸ I.map (toPerf R p)) ∧
    IsReduced (PerfQuot R p I ht) ∧ PerfectRing (PerfQuot R p I ht) p ∧
    ¬ Function.Bijective (relFrob R p I ht) ∧
    IsEmpty ((PerfColim R p ⧸ I.map (toPerf R p)) ≃+* PerfQuot R p I ht) := by
  have fg : I.FG := IsNoetherian.noetherian I
  constructor
  · intro red
    apply strict R I fg h ht p hp.out.two_le
    have le : I.map (frobenius R p) ≤ I ^ p := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => Ideal.pow_mem_pow hx p
    intro x hx
    exact le (root R p _ x (Ideal.mem_map_of_mem (frobenius R p) hx))
  have := charPQuot R p I ht
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  have : IsDomain (PerfColim R p) := domain R p
  have : IsReduced (PerfQuot R p I ht) := reduced (R ⧸ I) p
  let J := I.map (toPerf R p)
  have bad : ¬ IsReduced (PerfColim R p ⧸ J) := by
    intro red
    have hJ : J ≠ ⊥ := by
      obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      intro e
      have mem : toPerf R p x ∈ J := Ideal.mem_map_of_mem _ hx
      rw [e, Ideal.mem_bot] at mem
      exact ne (inj R p 0 (mem.trans (map_zero (toPerf R p)).symm))
    have htJ : J ≠ ⊤ := by
      apply Ideal.Quotient.nontrivial_iff.mp
      exact (relFrob R p I ht).domain_nontrivial
    apply strict _ J (Ideal.FG.map fg _) hJ htJ p hp.out.two_le
    intro x hx
    obtain ⟨y, rfl⟩ := (perfect R p).bijective_frobenius.surjective x
    exact Ideal.pow_mem_pow (root _ p J y hx) p
  exact ⟨bad, inferInstance, perfect (R ⧸ I) p,
    fun b => bad (isReduced_of_injective (relFrob R p I ht) b.1),
    ⟨fun e => bad (isReduced_of_injective e e.injective)⟩⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_300242.main := by
  intro p hp
  constructor
  · intro R _ _ _ _ _
    exact result R p
  · intro k _ _ _ n _ I h ht
    obtain ⟨a, b, _, _, c, d⟩ := result _ p I h ht
    exact ⟨a, b, c, d⟩

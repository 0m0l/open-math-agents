import OMAReductions.R_mo_486551_R1
import Mathlib

/-!
Rings of integers isomorphic to `Z`. Transporting the one-element basis of `Z`, the ring
`O_K` has a `Z`-basis of size one, and every nonzero ideal has the same rank, so `d = 1`.
Then `I = (g)` with `g = b 0`, the tuple gives the element `x0 * g`, and
`(x0 g) = (g) P` cancels (in the Dedekind domain `O_K`) to `(x0) = P`. So a tuple counts
exactly when `x0` is a prime element of `O_K`, i.e. (through the isomorphism, which fixes
integers) when `|x0|` is a prime number. The integers in `[-B, B]` with prime absolute value
are the primes up to `B` and their negatives: `2 pi(B)` of them.
-/

open NumberField

namespace OMA.P_mo_486551_R1_H1

open OMA.S_mo_486551 (goodTuples)

/-- Integers in `[-B, B]` whose absolute value is prime: twice the primes up to `B`. -/
lemma count_signed (B : ℕ) :
    ((Finset.Icc (-(B : ℤ)) B).filter (fun z : ℤ => z.natAbs.Prime)).card =
      2 * Nat.primeCounting B := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  set S := (Finset.Icc (-(B : ℤ)) B).filter (fun z : ℤ => z.natAbs.Prime)
  set Pr := (Finset.range (B + 1)).filter Nat.Prime
  have hpos : (S.filter (fun z : ℤ => 0 < z)).card = Pr.card := by
    apply Finset.card_nbij' (fun z : ℤ => z.natAbs) (fun p : ℕ => (p : ℤ))
    · intro z hz
      simp only [S, Pr, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range] at hz ⊢
      exact ⟨by omega, hz.1.2⟩
    · intro p hp
      simp only [S, Pr, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range, Int.natAbs_natCast] at hp ⊢
      have := hp.2.two_le
      exact ⟨⟨⟨by omega, by omega⟩, hp.2⟩, by omega⟩
    · intro z hz
      simp only [S, Finset.mem_coe, Finset.mem_filter] at hz
      show ((z.natAbs : ℕ) : ℤ) = z
      omega
    · intro p _
      simp
  have hneg : (S.filter (fun z : ℤ => ¬ 0 < z)).card = Pr.card := by
    apply Finset.card_nbij' (fun z : ℤ => z.natAbs) (fun p : ℕ => -(p : ℤ))
    · intro z hz
      simp only [S, Pr, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range] at hz ⊢
      exact ⟨by omega, hz.1.2⟩
    · intro p hp
      simp only [S, Pr, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range, Int.natAbs_neg, Int.natAbs_natCast] at hp ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hp.2⟩, by omega⟩
    · intro z hz
      simp only [S, Finset.mem_coe, Finset.mem_filter] at hz
      show -((z.natAbs : ℕ) : ℤ) = z
      omega
    · intro p _
      simp
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun z : ℤ => 0 < z), hpos, hneg]
  ring

theorem test_H1 : ∀ (K : Type) [Field K] [NumberField K], Nonempty (𝓞 K ≃+* ℤ) →
    ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ I),
        d = 1 ∧ ∀ B : ℕ, goodTuples b B = 2 * Nat.primeCounting B := by
  intro K _ _ hφ I hI d b
  obtain ⟨φ⟩ := hφ
  -- the rank
  have hd : d = 1 := by
    let e : ℤ ≃ₗ[ℤ] 𝓞 K := φ.symm.toAddEquiv.toIntLinearEquiv
    let b1 : Module.Basis (Fin 1) ℤ (𝓞 K) := (Module.Basis.singleton (Fin 1) ℤ).map e
    have h1 := Ideal.finrank_eq_finrank b1 I hI
    have h2 := Module.finrank_eq_card_basis b
    have h3 := Module.finrank_eq_card_basis b1
    simp only [Fintype.card_fin] at h2 h3
    rw [h3] at h1
    rw [← h2]
    exact h1
  refine ⟨hd, ?_⟩
  subst hd
  intro B
  -- the generator
  set g : 𝓞 K := ((b 0 : I) : 𝓞 K) with hgdef
  have hg0 : g ≠ 0 := by
    intro h
    apply b.ne_zero 0
    exact Subtype.ext h
  have hIg : I = Ideal.span {g} := by
    apply le_antisymm
    · intro y hy
      have hrep := b.sum_repr ⟨y, hy⟩
      rw [Fin.sum_univ_one] at hrep
      rw [Ideal.mem_span_singleton']
      refine ⟨(b.repr ⟨y, hy⟩ 0 : 𝓞 K), ?_⟩
      have := congrArg (fun z : I => (z : 𝓞 K)) hrep
      rw [Submodule.coe_smul_of_tower, zsmul_eq_mul] at this
      exact this
    · exact (Ideal.span_singleton_le_iff_mem I).mpr (b 0).2
  have hspan0 : Ideal.span {g} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hg0
  -- the condition on a tuple
  have hcond : ∀ x : Fin 1 → ℤ,
      ((∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ (B : ℤ)) ∧
        ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧
          Ideal.span {((∑ i : Fin 1, x i • b i : I) : 𝓞 K)} = I * P) ↔
      x 0 ∈ (Finset.Icc (-(B : ℤ)) B).filter (fun z : ℤ => z.natAbs.Prime) := by
    intro x
    have hsum : ((∑ i : Fin 1, x i • b i : I) : 𝓞 K) = ((x 0 : ℤ) : 𝓞 K) * g := by
      rw [Fin.sum_univ_one, Submodule.coe_smul_of_tower, zsmul_eq_mul]
    have hcast : φ ((x 0 : ℤ) : 𝓞 K) = x 0 := by simp
    rw [hsum, Fin.forall_fin_one, Finset.mem_filter, Finset.mem_Icc]
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨P, hP, hPb, hPeq⟩
      rw [← Ideal.span_singleton_mul_span_singleton, hIg, mul_comm] at hPeq
      have hPx : Ideal.span {((x 0 : ℤ) : 𝓞 K)} = P := mul_left_cancel₀ hspan0 hPeq
      have hx0 : ((x 0 : ℤ) : 𝓞 K) ≠ 0 := by
        intro h
        apply hPb
        rw [← hPx, h, Ideal.span_singleton_eq_bot]
      have hpr : Prime ((x 0 : ℤ) : 𝓞 K) := (Ideal.span_singleton_prime hx0).mp (hPx ▸ hP)
      have hpr' : Prime (x 0) := by
        rw [← hcast]
        exact (MulEquiv.prime_iff φ).mpr hpr
      exact Int.prime_iff_natAbs_prime.mp hpr'
    · intro hp
      have hpr' : Prime (x 0) := Int.prime_iff_natAbs_prime.mpr hp
      have hpr : Prime ((x 0 : ℤ) : 𝓞 K) := by
        rw [← hcast] at hpr'
        exact (MulEquiv.prime_iff φ).mp hpr'
      refine ⟨Ideal.span {((x 0 : ℤ) : 𝓞 K)}, (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr,
        ?_, ?_⟩
      · rw [Ne, Ideal.span_singleton_eq_bot]
        exact hpr.ne_zero
      · rw [← Ideal.span_singleton_mul_span_singleton, hIg, mul_comm]
  unfold goodTuples
  rw [← count_signed B, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeEquivRight hcond).trans
    (Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) ℤ) (fun x => Iff.rfl)))

end OMA.P_mo_486551_R1_H1

theorem OMA.solution : OMA.R_mo_486551_R1.H1 := OMA.P_mo_486551_R1_H1.test_H1

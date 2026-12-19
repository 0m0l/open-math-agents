import OMAStatements.S_arxiv_2408_06530
import Mathlib

open OMA.S_arxiv_2408_06530

def monoSet {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (N : ℕ) : Set R :=
  {x | ∃ a : Fin h → ℕ, ∑ i, a i = N ∧ x = ∏ i, g i ^ a i}

lemma pow_le_mono {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (N : ℕ) :
    (Ideal.span (Set.range g)) ^ N ≤ Ideal.span (monoSet g N) := by
  induction N with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top]
    exact top_le_iff.mpr ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, by simp⟩))
  | succ N ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span]
    apply Ideal.span_mono
    rintro _ ⟨x, ⟨a, ha, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    refine ⟨a + Pi.single k 1, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, ha]
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      simp [Pi.single_apply, Finset.prod_ite_eq]

lemma prod_mem_pow {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (b : Fin h → ℕ) :
    ∏ i, g i ^ b i ∈ (Ideal.span (Set.range g)) ^ (∑ i, b i) := by
  classical
  have : ∀ s : Finset (Fin h), ∏ i ∈ s, g i ^ b i ∈ (Ideal.span (Set.range g)) ^ (∑ i ∈ s, b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self x)) _) ih
  exact this Finset.univ

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ I q
  have hq : 0 < q := by show 0 < p ^ e; exact pow_pos hp.pos e
  constructor
  · refine (pow_le_mono g _).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hr : ∑ i, a i % q ≤ h * (q - 1) := by
      calc ∑ i, a i % q ≤ ∑ _i : Fin h, (q - 1) :=
            Finset.sum_le_sum fun i _ => by have := Nat.mod_lt (a i) hq; omega
        _ = h * (q - 1) := by simp
    have hsplit : ∑ i, a i = q * ∑ i, a i / q + ∑ i, a i % q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Nat.div_add_mod (a i) q).symm
    have hb : ℓ + 1 ≤ ∑ i, a i / q := by
      by_contra hc
      rw [not_le] at hc; have hcomm := Nat.mul_comm ℓ q
      have : q * ∑ i, a i / q ≤ q * ℓ := Nat.mul_le_mul_left _ (by omega)
      omega
    have hprod : ∏ i, g i ^ a i = (∏ i, g i ^ (a i / q)) ^ q * ∏ i, g i ^ (a i % q) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (a i / q) q, Nat.div_add_mod]
    rw [hprod]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩)
    exact Ideal.pow_le_pow_right hb (prod_mem_pow g _)
  · rw [frobeniusPower, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := Ideal.pow_mem_pow hx q
    rwa [← pow_mul] at this

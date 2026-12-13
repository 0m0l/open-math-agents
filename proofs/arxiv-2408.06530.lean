import OMAStatements.S_arxiv_2408_06530
import Mathlib

namespace OMA.P_arxiv_2408_06530

open OMA.S_arxiv_2408_06530

/-- The ideal spanned by the monomials of total degree n in the generators. -/
def monoIdeal {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (n : ℕ) : Ideal R :=
  Ideal.span {x | ∃ α : Fin h → ℕ, ∑ j, α j = n ∧ x = ∏ j, g j ^ α j}

lemma pow_le_mono {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (n : ℕ) :
    Ideal.span (Set.range g) ^ n ≤ monoIdeal g n := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono_left ih) ?_
    unfold monoIdeal
    rw [Ideal.span_mul_span']
    apply Ideal.span_le.mpr
    rintro _ ⟨x, ⟨α, hα, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
    apply Ideal.subset_span
    refine ⟨α + Pi.single j 1, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hα]
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · simp

lemma lower {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (q ℓ : ℕ) (hq : 0 < q) :
    Ideal.span (Set.range g) ^ (ℓ * q + h * (q - 1) + 1) ≤
      frobeniusPower (Ideal.span (Set.range g) ^ (ℓ + 1)) q := by
  refine le_trans (pow_le_mono g _) ?_
  unfold monoIdeal
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  have hsplit : ∏ j, g j ^ α j = (∏ j, g j ^ (α j / q)) ^ q * ∏ j, g j ^ (α j % q) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← pow_mul, ← pow_add, mul_comm (α j / q) q, Nat.div_add_mod]
  have hsum : ∑ j, α j = q * ∑ j, α j / q + ∑ j, α j % q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (Nat.div_add_mod _ _).symm)
  have hr : ∑ j, α j % q ≤ h * (q - 1) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin h)) (fun j => α j % q) (q - 1)
      (fun j _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hq))
    simpa using this
  have hb : ℓ + 1 ≤ ∑ j, α j / q := by
    by_contra hc
    have : q * ∑ j, α j / q ≤ q * ℓ := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hmem : ∏ j, g j ^ (α j / q) ∈ Ideal.span (Set.range g) ^ (ℓ + 1) := by
    apply Ideal.pow_le_pow_right hb
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Ideal.prod_mem_prod
    intro j _
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) _
  rw [hsplit]
  apply Ideal.mul_mem_right
  exact Ideal.subset_span ⟨_, hmem, rfl⟩

lemma upper {R : Type} [CommRing R] (I : Ideal R) (q ℓ : ℕ) :
    frobeniusPower (I ^ (ℓ + 1)) q ≤ I ^ ((ℓ + 1) * q) := by
  unfold frobeniusPower
  rw [Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [pow_mul]
  exact Ideal.pow_mem_pow hx q

theorem solution_main : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ
  exact ⟨lower g (p ^ e) ℓ (pow_pos hp.pos e), upper _ (p ^ e) ℓ⟩

end OMA.P_arxiv_2408_06530

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main :=
  OMA.P_arxiv_2408_06530.solution_main

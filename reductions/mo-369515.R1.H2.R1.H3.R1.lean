import OMAReductions.R_mo_369515_R1_H2_R1

/-!
Reduction of the odd negative blocks. Credit: @iliyaaa7, assisted by Codex.
The matrix follows @Ciphore (#296174) and Stanley's reversal decomposition.
The diagonal sum gives the Fibonacci term without either spectral assumption.
The remaining questions separate the exceptional roots from rational factorization.
-/
namespace OMA.R_mo_369515_R1_H2_R1_H3_R1
open Finset Polynomial UniqueFactorizationMonoid

/-- Zero occurs, and one occurs simply. No prescribed multiplicity at zero. -/
def H1 : Prop := ∀ i : ℕ,
  let d := 2 * i + 5
  let A := (show Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℚ from
      fun i j =>
        let e : ℕ → ℕ → ℚ := fun a b =>
          Nat.choose a b + if a ≤ b then Nat.choose (d - a) (b - a) else 0
        e i j + (-1 : ℚ) * e i (d - j))
  ∃ (k : ℕ) (q : ℚ[X]), q.Monic ∧ q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0 ∧
    A.charpoly = X ^ (k+1) * (X - C 1) * q

/-- Away from zero and one, no monic divisor admits a nontrivial splitting. -/
def H2 : Prop := ∀ i : ℕ,
  let d := 2 * i + 5
  let A := (show Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℚ from
      fun i j =>
        let e : ℕ → ℕ → ℚ := fun a b =>
          Nat.choose a b + if a ≤ b then Nat.choose (d - a) (b - a) else 0
        e i j + (-1 : ℚ) * e i (d - j))
  ∀ q : ℚ[X], q.Monic → q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
    q ∣ A.charpoly → q = 1 ∨ Irreducible q

lemma half (d : ℕ) (h : d % 2 = 1) :
    ∑ i ∈ range ((d+1)/2), Nat.choose (d-i) i = Nat.fib (d+1) := by
  rw [Nat.fib_succ_eq_sum_choose, ← Finset.Nat.sum_antidiagonal_swap (f := fun p => Nat.choose p.1 p.2)]
  change _ = ∑ p ∈ antidiagonal d, Nat.choose p.2 p.1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose j i)]
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  simp only [mem_range] at hi hn
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem trace_odd (d : ℕ) (h : d % 2 = 1) (s : ℚ) :
    (show Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℚ from
      fun i j =>
        let e : ℕ → ℕ → ℚ := fun a b =>
          Nat.choose a b + if a ≤ b then Nat.choose (d - a) (b - a) else 0
        e i j + s * e i (d - j)).trace = (d : ℚ) + 1 + s * Nat.fib (d+1) := by
  have diag (i : Fin ((d+1)/2)) : (show Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℚ from
      fun i j =>
        let e : ℕ → ℕ → ℚ := fun a b =>
          Nat.choose a b + if a ≤ b then Nat.choose (d - a) (b - a) else 0
        e i j + s * e i (d - j)) i i =
      2 + s * (Nat.choose (d-i.val) i.val : ℚ) := by
    have lt : i.val < d-i.val := by omega
    simp [Nat.choose_eq_zero_of_lt lt,lt.le,Nat.choose_symm lt.le]
    ring
  apply Eq.trans (b := ∑ i : Fin ((d+1)/2), ((2 : ℚ) + s * (Nat.choose (d-i.val) i.val : ℚ)))
  · exact Finset.sum_congr rfl (fun i _ => diag i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.choose (d-i) i : ℚ)), ← Nat.cast_sum, half d h]
  congr 1
  exact_mod_cast (show ((d+1)/2)*2 = d+1 by omega)

lemma coeff_split (k : ℕ) (q : ℚ[X]) (hm : q.Monic) :
    (X ^ (k+1) * (X - C 1) * q).nextCoeff = -1 + q.nextCoeff := by
  have hx : (X : ℚ[X]).Monic := monic_X
  have hy := monic_X_sub_C (1 : ℚ)
  rw [((hx.pow _).mul hy).nextCoeff_mul hm, (hx.pow _).nextCoeff_mul hy,
    hx.nextCoeff_pow, nextCoeff_X_sub_C]
  simp [Polynomial.nextCoeff]

lemma support_split (k : ℕ) (q : ℚ[X]) (hm : q.Monic) (hi : Irreducible q) :
    (normalizedFactors (X ^ (k+1) * (X - C 1) * q)).toFinset = {X, X - C 1, q} := by
  have hx : (X : ℚ[X]).Monic := monic_X
  have hy := monic_X_sub_C (1 : ℚ)
  rw [normalizedFactors_mul ((hx.pow _).mul hy).ne_zero hm.ne_zero,
    normalizedFactors_mul (hx.pow _).ne_zero hy.ne_zero, normalizedFactors_pow,
    normalizedFactors_irreducible irreducible_X,
    normalizedFactors_irreducible (irreducible_X_sub_C _),
    normalizedFactors_irreducible hi, hx.normalize_eq_self, hy.normalize_eq_self,
    hm.normalize_eq_self]
  ext p
  simp [Multiset.mem_nsmul, or_assoc]

theorem main : H1 → H2 → OMA.R_mo_369515_R1_H2_R1.H3 := by
  intro h1 h2 i
  let d := 2 * i + 5
  obtain ⟨k,q,hm,hz,ho,hp⟩ := h1 i
  have ht := trace_odd d (by unfold d; omega) (-1)
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff] at ht
  have hc : q.nextCoeff = (Nat.fib (d+1) : ℚ) - d := by
    have he := congrArg Polynomial.nextCoeff hp
    rw [coeff_split k q hm] at he
    have ht' := (congrArg Neg.neg he.symm).trans ht
    linarith
  have hi : Irreducible q := by
    rcases h2 i q hm hz ho (by rw [hp]; exact dvd_mul_left q _) with h | h
    · have hf : (d : ℚ) < Nat.fib (d+1) := by
        exact_mod_cast (Nat.lt_succ_self d).trans_le (Nat.le_fib_self (by unfold d; omega))
      rw [h, show (1 : ℚ[X]).nextCoeff = 0 by simp [Polynomial.nextCoeff]] at hc
      linarith
    · exact h
  refine ⟨q, ?_, hc⟩
  exact (congrArg (fun p : ℚ[X] => (normalizedFactors p).toFinset) hp).trans
    (support_split k q hm hi)

end OMA.R_mo_369515_R1_H2_R1_H3_R1

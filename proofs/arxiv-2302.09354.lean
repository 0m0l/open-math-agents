import OMAStatements.S_arxiv_2302_09354
import Mathlib

open OMA.S_arxiv_2302_09354

theorem OMA.qint2302 (n : ℕ) : qint (n + 1) ≠ 0 := by
  unfold qint
  have h : (∑ i ∈ Finset.range (n + 1), (RatFunc.X : RatFunc ℚ) ^ i)
      = algebraMap (Polynomial ℚ) (RatFunc ℚ) (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, RatFunc.algebraMap_X]
  rw [h]
  intro h0
  have h1 : (∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℚ) ^ i) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (h0.trans (map_zero _).symm)
  have h2 := congrArg (Polynomial.eval 1) h1
  simp [Polynomial.eval_finset_sum] at h2
  have h3 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  linarith

theorem OMA.qfact2302 (n : ℕ) : qfact n ≠ 0 := by
  unfold qfact
  exact Finset.prod_ne_zero_iff.2 fun i _ => OMA.qint2302 i

theorem OMA.closed2302 : ∀ (n : ℕ) (j : Fin n → ℕ),
    gaussProd n j = qfact (∑ k, j k) / ∏ k, qfact (j k) := by
  intro n
  induction n with
  | zero =>
    intro j
    simp [gaussProd, qfact]
  | succ n ih =>
    intro j
    have hpart : ∀ k : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.castSucc k), j i
          = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), j (Fin.castSucc i) := by
      intro k
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc,
        if_neg (not_le.2 (Fin.castSucc_lt_last k)), add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact if_congr Fin.castSucc_le_castSucc_iff rfl rfl
    have hlast : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.last n), j i
        = (∑ k : Fin n, j (Fin.castSucc k)) + j (Fin.last n) := by
      rw [Finset.filter_true_of_mem (fun i _ => Fin.le_last i), Fin.sum_univ_castSucc]
    have ih' := ih (fun k => j (Fin.castSucc k))
    unfold gaussProd at ih' ⊢
    rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl (fun k _ => by rw [hpart k]), ih', hlast,
      Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    unfold gauss
    rw [Nat.add_sub_cancel]
    have h1 := OMA.qfact2302 (∑ k : Fin n, j (Fin.castSucc k))
    have h2 := OMA.qfact2302 (j (Fin.last n))
    have h3 : (∏ k : Fin n, qfact (j (Fin.castSucc k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => OMA.qfact2302 _
    field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [OMA.closed2302 n j, OMA.closed2302 n (j ∘ ω)]
  have h1 : ∑ k, (j ∘ ω) k = ∑ k, j k := Equiv.sum_comp ω j
  have h2 : ∏ k, qfact ((j ∘ ω) k) = ∏ k, qfact (j k) := Equiv.prod_comp ω (fun k => qfact (j k))
  rw [h1, h2]

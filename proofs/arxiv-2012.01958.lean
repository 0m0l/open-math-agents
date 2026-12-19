import OMAStatements.S_arxiv_2012_01958
import Mathlib

namespace OMA.P_arxiv_2012_01958

open MvPolynomial OMA.S_arxiv_2012_01958

theorem diagAct_monomial {k : Type*} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (s : Fin (n + 1) →₀ ℕ) (c : k) :
    diagAct e w (monomial s c) = monomial s (c * e ^ (∑ i, w i * s i)) := by
  unfold diagAct
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, ← map_pow, ← pow_mul, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, algebraMap_eq, C_mul]
  ring

theorem coeff_diagAct {k : Type*} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) (s : Fin (n + 1) →₀ ℕ) :
    coeff s (diagAct e w p) = coeff s p * e ^ (∑ i, w i * s i) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [diagAct_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, add_mul]

theorem dvd_of_inv {k : Type*} [Field k] {n d : ℕ} {e : k} (he : IsPrimitiveRoot e d)
    (w : Fin (n + 1) → ℕ) {p : MvPolynomial (Fin (n + 1)) k} (hp : diagAct e w p = p)
    {s : Fin (n + 1) →₀ ℕ} (hs : coeff s p ≠ 0) : d ∣ ∑ i, w i * s i := by
  have h := congrArg (coeff s) hp
  rw [coeff_diagAct] at h
  have h1 : e ^ (∑ i, w i * s i) = 1 :=
    mul_left_cancel₀ hs (h.trans (mul_one _).symm)
  exact (he.pow_eq_one_iff_dvd _).mp h1

theorem sum_count_mul (n : ℕ) (α : Fin (n + 1) → ℕ) (m : Multiset (Fin (n + 1))) :
    ∑ i, α i * m.count i = (m.map α).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.count_cons, mul_add, Finset.sum_add_distrib, ih, Multiset.map_cons,
      Multiset.sum_cons]
    simp [add_comm]

theorem sum_count (n : ℕ) (m : Multiset (Fin (n + 1))) :
    ∑ i, m.count i = Multiset.card m := by
  have := sum_count_mul n (fun _ => 1) m
  simp only [one_mul, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at this
  exact this

theorem sum_eq_card (n : ℕ) (s : Fin (n + 1) →₀ ℕ) :
    ∑ i, s i = Multiset.card (Finsupp.toMultiset s) := by
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem egz_split (n d : ℕ) (α : Fin (n + 1) → ℕ) (s : Fin (n + 1) →₀ ℕ)
    (h : 2 * d - 1 ≤ ∑ i, s i) :
    ∃ t ≤ s, ∑ i, t i = d ∧ d ∣ ∑ i, α i * t i := by
  classical
  set M := Finsupp.toMultiset s with hM
  have hcard : 2 * d - 1 ≤ M.toEnumFinset.card := by
    rw [Multiset.card_toEnumFinset, hM, ← sum_eq_card]; exact h
  obtain ⟨T, hT, hTc, hTd⟩ :=
    Int.erdos_ginzburg_ziv (n := d) (s := M.toEnumFinset) (fun p => (α p.1 : ℤ)) hcard
  set t' := T.1.map Prod.fst with ht'def
  have ht' : t' ≤ M := Multiset.map_fst_le_of_subset_toEnumFinset hT
  refine ⟨Multiset.toFinsupp t', ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro i
    rw [Multiset.toFinsupp_apply, ← Finsupp.count_toMultiset s i]
    exact Multiset.count_le_of_le i ht'
  · simp only [Multiset.toFinsupp_apply]
    rw [sum_count, ht'def, Multiset.card_map]
    exact hTc
  · simp only [Multiset.toFinsupp_apply]
    rw [sum_count_mul]
    have key : ((t'.map α).sum : ℤ) = ∑ p ∈ T, (α p.1 : ℤ) := by
      rw [Finset.sum_eq_multiset_sum, ht'def, Multiset.map_map, Nat.cast_multiset_sum,
        Multiset.map_map]
      rfl
    rw [← key] at hTd
    exact Int.natCast_dvd_natCast.mp hTd

theorem split_step (n d : ℕ) (hd : 0 < d) (α : Fin (n + 1) → ℕ) (s : Fin (n + 1) →₀ ℕ)
    (h1 : d ∣ ∑ i, s i) (h2 : d ∣ ∑ i, α i * s i) (h0 : ∑ i, s i ≠ 0) :
    ∃ t ≤ s, ∑ i, t i = d ∧ d ∣ ∑ i, α i * t i := by
  by_cases heq : ∑ i, s i = d
  · exact ⟨s, le_rfl, heq, h2⟩
  · apply egz_split
    obtain ⟨c, hc⟩ := h1
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact heq hc
    have : 2 ≤ c := by omega
    rw [hc]
    have : 2 * d ≤ d * c := by nlinarith
    omega

theorem mono_mem {k : Type} [Field k] (n d : ℕ) (e : k) (α : Fin (n + 1) → ℕ)
    (hd : 0 < d) (he : IsPrimitiveRoot e d) :
    ∀ N : ℕ, ∀ s : Fin (n + 1) →₀ ℕ, ∑ i, s i = N → d ∣ N → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ Algebra.adjoin k
          {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
            m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro s hsN hdN hα
  by_cases h0 : N = 0
  · subst h0
    have hs0 : s = 0 := by
      ext i
      have := (Finset.sum_eq_zero_iff.mp hsN) i (Finset.mem_univ i)
      simpa using this
    subst hs0
    rw [← C_apply, C_1]
    exact Subalgebra.one_mem _
  · obtain ⟨t, hts, htd, htα⟩ := split_step n d hd α s (hsN ▸ hdN) hα (hsN ▸ h0)
    have hsplit : s = t + (s - t) := (add_tsub_cancel_of_le hts).symm
    have hsum : ∑ i, s i = ∑ i, t i + ∑ i, (s - t) i := by
      conv_lhs => rw [hsplit]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have hwsum : ∑ i, α i * s i = ∑ i, α i * t i + ∑ i, α i * (s - t) i := by
      conv_lhs => rw [hsplit]
      simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
    have hmul : monomial s (1 : k) = monomial t 1 * monomial (s - t) 1 := by
      rw [monomial_mul, one_mul, ← hsplit]
    rw [hmul]
    apply Subalgebra.mul_mem
    · apply Algebra.subset_adjoin
      refine ⟨t, rfl, htd, ?_⟩
      rw [diagAct_monomial, (he.pow_eq_one_iff_dvd _).mpr htα, mul_one]
    · have hd' : d ∣ ∑ i, α i * (s - t) i := by
        rw [hwsum] at hα
        exact (Nat.dvd_add_right htα).mp hα
      refine ih (N - d) (by omega) (s - t) (by omega) ?_ hd'
      apply Nat.dvd_sub hdN (dvd_refl d)

theorem solution_main : type_of% @OMA.S_arxiv_2012_01958.main := by
  intro k _ n d e α hn hnd he _ _ _
  have hd : 0 < d := by omega
  ext p
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨h1, h2⟩
    rw [p.as_sum]
    apply Subalgebra.sum_mem
    intro s hs
    have hs' : coeff s p ≠ 0 := (mem_support_iff.mp hs)
    have hA := dvd_of_inv he α h1 hs'
    have hB := dvd_of_inv he (fun _ => 1) h2 hs'
    simp only [one_mul] at hB
    have hm := mono_mem n d e α hd he _ s rfl hB hA
    have : monomial s (coeff s p) = C (coeff s p) * monomial s 1 := by
      rw [C_mul_monomial, mul_one]
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hm
  · intro hp
    let T : Subalgebra k (MvPolynomial (Fin (n + 1)) k) :=
      AlgHom.equalizer (diagAct e α) (AlgHom.id k _) ⊓
        AlgHom.equalizer (diagAct e (fun _ => 1)) (AlgHom.id k _)
    have hle : Algebra.adjoin k
        {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
          m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} ≤ T := by
      apply Algebra.adjoin_le
      rintro m ⟨s, rfl, hsd, hinv⟩
      refine ⟨hinv, ?_⟩
      show diagAct e (fun _ => 1) (monomial s 1) = monomial s 1
      rw [diagAct_monomial]
      simp only [one_mul, hsd, he.pow_eq_one, mul_one]
    have := hle hp
    exact ⟨this.1, this.2⟩

end OMA.P_arxiv_2012_01958

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main :=
  OMA.P_arxiv_2012_01958.solution_main

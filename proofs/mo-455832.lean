import OMAStatements.S_mo_455832
import Mathlib

open Polynomial

namespace OMA.S_mo_455832

universe u
variable {K : Type u} [Field K]

theorem split_mem {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (s : Finset K) (hs : s.card = n)
    (c : K) (hc : c ≠ 0) (p : K[X]) (hp : p = (∏ a ∈ s, (X - C a)) * C c) : p ∈ E K n G := by
  have hm : (∏ a ∈ s, (X - C a) : K[X]).Monic := monic_prod_X_sub_C (fun a : K => a) s
  have hp0 : p ≠ 0 := by
    rw [hp]
    exact mul_ne_zero hm.ne_zero (C_ne_zero.2 hc)
  have hev : ∀ (L : Type u) [Field L] [Algebra K L] (x : L),
      aeval x p = (∏ a ∈ s, (x - algebraMap K L a)) * algebraMap K L c := by
    intro L _ _ x
    rw [hp]
    simp only [map_mul, map_prod, map_sub, aeval_X, aeval_C]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, natDegree_mul_C hc]
    exact (natDegree_finsetProd_X_sub_C_eq_card s (fun a : K => a)).trans hs
  · rw [hp]
    exact (separable_prod_X_sub_C_iff'.2 (fun x _ y _ h => h)).mul_unit (isUnit_C.2 hc.isUnit)
  · have hroot : ∀ x : p.SplittingField, x ∈ p.rootSet p.SplittingField ↔
        ∃ a ∈ s, algebraMap K p.SplittingField a = x := by
      intro x
      rw [mem_rootSet, hev p.SplittingField x]
      constructor
      · rintro ⟨-, hx⟩
        rcases mul_eq_zero.1 hx with h | h
        · obtain ⟨a, ha, h0⟩ := Finset.prod_eq_zero_iff.1 h
          exact ⟨a, ha, (sub_eq_zero.1 h0).symm⟩
        · exact absurd ((map_eq_zero _).1 h) hc
      · rintro ⟨a, ha, rfl⟩
        refine ⟨hp0, ?_⟩
        rw [Finset.prod_eq_zero (f := fun b => algebraMap K p.SplittingField a -
          algebraMap K p.SplittingField b) ha (sub_self _), zero_mul]
    let e : s ≃ p.rootSet p.SplittingField :=
      Equiv.ofBijective
        (fun a => ⟨algebraMap K p.SplittingField a, (hroot _).2 ⟨a, a.2, rfl⟩⟩)
        ⟨fun a b h => Subtype.ext
            ((algebraMap K p.SplittingField).injective (congrArg Subtype.val h)),
          fun x => by
            obtain ⟨a, ha, h⟩ := (hroot x).1 x.2
            exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
    refine ⟨(Finset.equivFinOfCardEq hs).symm.trans e, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
    exact AlgEquiv.commutes (σ : p.SplittingField ≃ₐ[K] p.SplittingField)
      (((Finset.equivFinOfCardEq hs).symm i : s) : K)

theorem line_eval {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (p q : K[X]) (t : K) :
    (MvPolynomial.aeval
      (fun i : Fin (n + 1) => C (p.coeff (i : ℕ)) + C (q.coeff (i : ℕ)) * X) F : K[X]).eval t =
    MvPolynomial.eval (fun i : Fin (n + 1) => (p + C t * q).coeff (i : ℕ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, ← C_eq_algebraMap, eval_C]
  | add f g hf hg => simp only [map_add, eval_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, eval_mul, hf, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rw [eval_add, eval_C, eval_mul, eval_C, eval_X, coeff_add, coeff_C_mul, mul_comm t]

theorem key {n : ℕ} [Infinite K] (G : Subgroup (Equiv.Perm (Fin n)))
    (F : MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ p ∈ E K n G, MvPolynomial.eval (fun i : Fin (n + 1) => p.coeff (i : ℕ)) F = 0)
    (j : ℕ) : ∀ (s : Finset K) (r : K[X]), s.card + j = n → r.natDegree = j → r ≠ 0 →
      MvPolynomial.eval
        (fun i : Fin (n + 1) => ((∏ a ∈ s, (X - C a)) * r).coeff (i : ℕ)) F = 0 := by
  classical
  induction j with
  | zero =>
    intro s r hs hr hr0
    obtain ⟨c, rfl⟩ : ∃ c, r = C c := ⟨_, eq_C_of_natDegree_eq_zero hr⟩
    exact hF _ (split_mem G s (by omega) c (C_ne_zero.1 hr0) _ rfl)
  | succ j ih =>
    intro s r hs hr hr0
    obtain ⟨m, hm⟩ : ∃ m : K[X], m = ∏ a ∈ s, (X - C a) := ⟨_, rfl⟩
    rw [← hm]
    obtain ⟨u, hu⟩ : ∃ u : K[X], u = MvPolynomial.aeval
      (fun i : Fin (n + 1) => C ((m * r).coeff (i : ℕ)) + C (m.coeff (i : ℕ)) * X) F := ⟨_, rfl⟩
    have hroots : ∀ b : K, b ∉ s → (u.comp (-r)).IsRoot b := by
      intro b hb
      rw [IsRoot, eval_comp, hu, line_eval]
      have hroot : (r - C (r.eval b)).IsRoot b := by simp
      have hfac := mul_divByMonic_eq_iff_isRoot.2 hroot
      obtain ⟨r2, hr2⟩ : ∃ r2 : K[X], r2 = (r - C (r.eval b)) /ₘ (X - C b) := ⟨_, rfl⟩
      rw [← hr2] at hfac
      have hdeg : r2.natDegree = j := by
        rw [hr2, natDegree_divByMonic _ (monic_X_sub_C b), natDegree_sub_C, hr,
          natDegree_X_sub_C]
        omega
      have hr2ne : r2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfac
        have h1 := congrArg natDegree hfac
        rw [natDegree_sub_C, hr] at h1
        simp at h1
      have h2 := ih (insert b s) r2 (by rw [Finset.card_insert_of_notMem hb]; omega) hdeg hr2ne
      have heq : (∏ a ∈ insert b s, (X - C a)) * r2 = m * r + C (eval b (-r)) * m := by
        rw [Finset.prod_insert hb, ← hm, mul_right_comm, hfac]
        simp only [eval_neg, C_neg]
        ring
      rw [← heq]
      exact h2
    have hu0 : u.comp (-r) = 0 :=
      eq_zero_of_infinite_isRoot _
        ((s.finite_toSet.infinite_compl).mono (fun b hb => hroots b (by simpa using hb)))
    have hu' : u = 0 := by
      rcases comp_eq_zero_iff.1 hu0 with h | ⟨-, h⟩
      · exact h
      · exfalso
        have h1 := congrArg natDegree h
        rw [natDegree_neg, hr, natDegree_C] at h1
        omega
    have h3 := line_eval F (m * r) m 0
    rw [← hu, hu'] at h3
    simpa using h3.symm

end OMA.S_mo_455832

open OMA.S_mo_455832

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  have h := key G F hF n ∅
  have hz : ∀ v : Fin (n + 1) → K,
      MvPolynomial.eval v (F * MvPolynomial.X (Fin.last n)) = 0 := by
    intro v
    by_cases hv : v (Fin.last n) = 0
    · simp [hv]
    · obtain ⟨r, hr⟩ : ∃ r : K[X], r = ∑ i : Fin (n + 1), C (v i) * X ^ (i : ℕ) := ⟨_, rfl⟩
      have hcoeff : ∀ i : Fin (n + 1), r.coeff (i : ℕ) = v i := by
        intro i
        simp [hr, coeff_C_mul, coeff_X_pow, Fin.val_inj]
      have hr0 : r ≠ 0 := fun h0 => hv (by rw [← hcoeff, h0, coeff_zero])
      have hdeg : r.natDegree = n := by
        apply le_antisymm
        · have h1 := degree_sum_fin_lt v
          rw [← hr] at h1
          exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hr0).2 h1)
        · exact le_natDegree_of_ne_zero (by rw [← Fin.val_last n, hcoeff]; exact hv)
      have h4 := h r (by simp) hdeg hr0
      simp only [Finset.prod_empty, one_mul] at h4
      rw [funext hcoeff] at h4
      simp [h4]
  have h5 := MvPolynomial.funext (p := F * MvPolynomial.X (Fin.last n)) (q := 0)
    (by simpa using hz)
  exact (mul_eq_zero.1 h5).resolve_right (MvPolynomial.X_ne_zero _)

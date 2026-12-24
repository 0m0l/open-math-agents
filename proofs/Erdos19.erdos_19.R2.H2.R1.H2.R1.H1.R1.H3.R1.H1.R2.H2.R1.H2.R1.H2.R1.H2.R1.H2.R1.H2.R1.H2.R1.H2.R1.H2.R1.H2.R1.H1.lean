import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`R2.H2` `n ≥ 42` cutoff leaf Wave 19):
Proves Per-Component Galvin List Edge-Coloring (`E19GalvinWave19`) + Unbounded Precoloring `U0 ⊆ L.erase b`
+ Misra-Gries Vizing (`E19VizingWave17`) + Exact-`c` Peeling + Bidir Q-Deficit Hall SDR + Local AT + Full ERT. -/

open Finset
open scoped Classical

namespace E19AlonTarsi

open Finset MvPolynomial
open scoped Classical

/-- **Univariate remainder / quotient at `X i - C c`** for `P : MvPolynomial σ ℚ`:
`P = (X i - C c) * Q + R` where `Q` has totalDegree strictly less than `P` (or `Q = 0`)
and `R` has `X i`-degree `0` with `eval a R = eval (Function.update a i c) P`! -/
private lemma mvpoly_div_X_sub_C {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℚ) (i : σ) (c : ℚ) :
    ∃ (Q R : MvPolynomial σ ℚ),
      P = (X i - C c) * Q + R ∧
      (∀ m : σ →₀ ℕ, m ∈ R.support → m i = 0) ∧
      (∀ m : σ →₀ ℕ, m ∈ Q.support → m.sum (fun _ k => k) + 1 ≤ P.totalDegree) ∧
      (∀ a : σ → ℚ, eval a R = eval (Function.update a i c) P) := by
  classical
  let qMon (m : σ →₀ ℕ) (r : ℚ) : MvPolynomial σ ℚ :=
    ∑ j ∈ Finset.range (m i), monomial (Finsupp.update m i j) (r * c ^ (m i - 1 - j))
  let rMon (m : σ →₀ ℕ) (r : ℚ) : MvPolynomial σ ℚ :=
    monomial (m.erase i) (r * c ^ (m i))
  have hmon_eq : ∀ (m : σ →₀ ℕ) (r : ℚ),
      monomial m r = (X i - C c) * qMon m r + rMon m r := by
    intro m r
    have htel : ∀ k : ℕ, ∀ (m0 : σ →₀ ℕ), m0 i = 0 →
        monomial (m0 + Finsupp.single i k) r =
        (X i - C c) * (∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k - 1 - j))) +
        monomial m0 (r * c ^ k) := by
      intro k
      induction k with
      | zero =>
        intro m0 _
        simp
      | succ k ih =>
        intro m0 hm0
        rw [Finset.sum_range_succ, mul_add]
        have hsum_eq : ∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k + 1 - 1 - j)) =
            C c * ∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k - 1 - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
          rw [hexp, pow_succ, C_mul_monomial]
          congr 1; ring
        have hih := ih m0 hm0
        have hlast : (X i - C c) * monomial (m0 + Finsupp.single i k) (r * c ^ (k + 1 - 1 - k)) =
            monomial (m0 + Finsupp.single i (k + 1)) r - monomial (m0 + Finsupp.single i k) (r * c) := by
          have h0 : k + 1 - 1 - k = 0 := by omega
          rw [h0, pow_zero, mul_one, sub_mul, X, monomial_mul, C_mul_monomial]
          have hadd : Finsupp.single i 1 + (m0 + Finsupp.single i k) = m0 + Finsupp.single i (k + 1) := by
            ext x; by_cases hx : x = i
            · subst hx; simp; omega
            · simp [hx]
          rw [hadd, one_mul, mul_comm c r]
        have hc_ih : monomial (m0 + Finsupp.single i k) (r * c) =
            (X i - C c) * (C c * ∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k - 1 - j))) +
            monomial m0 (r * c ^ (k + 1)) := by
          have h1 := congrArg (C c * ·) hih
          rw [mul_add, ← mul_assoc, mul_comm (C c) (X i - C c), mul_assoc, C_mul_monomial, C_mul_monomial] at h1
          rw [mul_comm c r] at h1
          rw [h1, pow_succ]
          congr 1; congr 1; ring
        rw [hsum_eq, hlast]
        linear_combination hc_ih
    have hm_split : m = m.erase i + Finsupp.single i (m i) := by
      ext x; by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    have hupd : ∀ j, Finsupp.update m i j = m.erase i + Finsupp.single i j := by
      intro j; ext x; by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    dsimp only [qMon, rMon]
    simp_rw [hupd]
    conv_lhs => rw [hm_split]
    exact htel (m i) (m.erase i) (Finsupp.erase_same)
  let Q := ∑ m ∈ P.support, qMon m (P.coeff m)
  let R := ∑ m ∈ P.support, rMon m (P.coeff m)
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum]
    dsimp only [Q, R]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hmon_eq m (P.coeff m)
  · intro m hm
    have hmem := MvPolynomial.mem_support_iff.mp hm
    by_contra hne
    apply hmem
    dsimp only [R]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m0 _ => ?_
    dsimp only [rMon]
    rw [coeff_monomial, if_neg]
    intro heq; exact hne (heq ▸ Finsupp.erase_same)
  · intro m hm
    have hmem := MvPolynomial.mem_support_iff.mp hm
    by_contra hgt
    apply hmem
    dsimp only [Q]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m0 hm0 => ?_
    dsimp only [qMon]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_monomial, if_neg]
    intro heq
    have hjm : j < m0 i := Finset.mem_range.mp hj
    have hsum_lt : (Finsupp.update m0 i j).sum (fun _ k => k) + 1 ≤ m0.sum (fun _ k => k) := by
      have h1 : m0.sum (fun _ k => k) = (m0.erase i).sum (fun _ k => k) + m0 i := by
        have hsp : m0 = m0.erase i + Finsupp.single i (m0 i) := by
          ext x; by_cases hx : x = i <;> simp [hx]
        conv_lhs => rw [hsp]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      have h2 : (Finsupp.update m0 i j).sum (fun _ k => k) = (m0.erase i).sum (fun _ k => k) + j := by
        have hsp : Finsupp.update m0 i j = m0.erase i + Finsupp.single i j := by
          ext x; by_cases hx : x = i <;> simp [hx]
        conv_lhs => rw [hsp]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      omega
    have hdeg : m0.sum (fun _ k => k) ≤ P.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) hm0
    rw [← heq] at hgt
    omega
  · intro a
    conv_rhs => rw [P.as_sum]
    dsimp only [R]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [rMon]
    rw [eval_monomial, eval_monomial]
    have hsp : m = m.erase i + Finsupp.single i (m i) := by
      ext x; by_cases hx : x = i <;> simp [hx]
    have hprod_eq : m.prod (fun x k => Function.update a i c x ^ k) =
        (m.erase i).prod (fun x k => a x ^ k) * c ^ m i := by
      conv_lhs => rw [hsp]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hsing : (Finsupp.single i (m i)).prod (fun x k => Function.update a i c x ^ k) = c ^ m i := by
        rw [Finsupp.prod_single_index (h := fun x k => Function.update a i c x ^ k) (pow_zero _), Function.update_self]
      rw [hsing]
      congr 1
      refine Finsupp.prod_congr fun x hx => ?_
      have hxi : x ≠ i := fun h => by subst h; exact Finsupp.notMem_support_iff.mpr Finsupp.erase_same hx
      rw [Function.update_of_ne hxi]
    rw [hprod_eq]; ring

/-- **Combinatorial Nullstellensatz (Alon 1999, Theorem 1.2)** over `ℚ`:
If `P : MvPolynomial σ ℚ` has `P.totalDegree ≤ d.sum (fun _ k => k)` and `P.coeff d ≠ 0`,
and `∀ i, d i < (S i).card`, then there exists `a : σ → ℚ` with `∀ i, a i ∈ S i` and `eval a P ≠ 0`! -/
private theorem combinatorial_nullstellensatz {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℚ) (d : σ →₀ ℕ)
    (hdeg : P.totalDegree ≤ d.sum (fun _ k => k))
    (hcoeff : P.coeff d ≠ 0)
    (S : σ → Finset ℚ)
    (hS : ∀ i : σ, d i < (S i).card) :
    ∃ a : σ → ℚ, (∀ i : σ, a i ∈ S i) ∧ eval a P ≠ 0 := by
  classical
  have aux : ∀ N : ℕ, ∀ (P : MvPolynomial σ ℚ) (d : σ →₀ ℕ),
      d.sum (fun _ k => k) = N →
      P.totalDegree ≤ N →
      P.coeff d ≠ 0 →
      ∀ (S : σ → Finset ℚ), (∀ i, d i < (S i).card) →
      ∃ a : σ → ℚ, (∀ i, a i ∈ S i) ∧ eval a P ≠ 0 := by
    intro N
    induction N with
    | zero =>
      intro P d hsum hdeg hcoeff S hS
      have hd0 : d = 0 := by
        ext i
        have hle : d i ≤ d.sum (fun _ k => k) := by
          by_cases hi : i ∈ d.support
          · exact Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hd0
      have hPconst : P = C (P.coeff 0) := by
        ext m
        by_cases hm : m = 0
        · subst hm; simp
        · rw [coeff_C, if_neg (Ne.symm hm)]
          by_contra hne
          have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : m.sum (fun _ k => k) ≤ P.totalDegree :=
            Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) hmem
          have hpos : 0 < m.sum (fun _ k => k) := by
            have hne_supp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
            obtain ⟨i, hi⟩ := hne_supp
            have hi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            exact lt_of_lt_of_le hi_pos (Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hi)
          omega
      have hpick : ∀ i : σ, ∃ x, x ∈ S i := fun i => Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hS i))
      refine ⟨fun i => (hpick i).choose, fun i => (hpick i).choose_spec, ?_⟩
      rw [hPconst, eval_C]; exact hcoeff
    | succ N ih =>
      intro P d hsum hdeg hcoeff S hS
      have hd_ne : d ≠ 0 := by
        intro h0; subst h0; simp at hsum
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
      have hdi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      obtain ⟨c, hcSi⟩ := Finset.card_pos.mp (lt_trans hdi_pos (hS i))
      obtain ⟨Q, R, hPeq, hRdeg0, hQdeg, hReval⟩ := mvpoly_div_X_sub_C P i c
      let d' : σ →₀ ℕ := Finsupp.update d i (d i - 1)
      have hd'_sum : d'.sum (fun _ k => k) = N := by
        have h1 : d.sum (fun _ k => k) = (d.erase i).sum (fun _ k => k) + d i := by
          have hsp : d = d.erase i + Finsupp.single i (d i) := by ext x; by_cases hx : x = i <;> simp [hx]
          conv_lhs => rw [hsp]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        have h2 : d'.sum (fun _ k => k) = (d.erase i).sum (fun _ k => k) + (d i - 1) := by
          have hsp : d' = d.erase i + Finsupp.single i (d i - 1) := by ext x; by_cases hx : x = i <;> simp [hx, d']
          conv_lhs => rw [hsp]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        omega
      have hQ_tdeg : Q.totalDegree ≤ N := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have := hQdeg m hm
        omega
      have hRcoeff : R.coeff d = 0 := by
        by_contra hne
        have := hRdeg0 d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have hQcoeff_d : Q.coeff d = 0 := by
        by_contra hne
        have := hQdeg d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have hQcoeff_d' : Q.coeff d' = P.coeff d := by
        have h1 : P.coeff d = ((X i - C c) * Q + R).coeff d := congrArg (coeff d) hPeq
        rw [coeff_add, hRcoeff, add_zero, sub_mul, coeff_sub, coeff_C_mul, hQcoeff_d, mul_zero, sub_zero] at h1
        have hadd : Finsupp.single i 1 + d' = d := by
          ext x; by_cases hx : x = i
          · subst hx; simp [d']; omega
          · simp [hx, d']
        have hXmul : (X i * Q).coeff d = Q.coeff d' := by
          conv_lhs => rw [Q.as_sum]
          rw [Finset.mul_sum, coeff_sum]
          have hterm : ∀ m ∈ Q.support, (X i * monomial m (Q.coeff m)).coeff d =
              if m = d' then Q.coeff m else 0 := by
            intro m _
            rw [X, monomial_mul, one_mul, coeff_monomial]
            have hiff : Finsupp.single i 1 + m = d ↔ m = d' := by
              rw [← hadd]; exact add_right_inj _
            rw [if_congr hiff rfl rfl]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hm : d' ∈ Q.support
          · rw [if_pos hm]
          · rw [if_neg hm]; exact (MvPolynomial.notMem_support_iff.mp hm).symm
        rw [hXmul] at h1
        exact h1.symm
      let S' : σ → Finset ℚ := Function.update S i ((S i).erase c)
      have hS' : ∀ j, d' j < (S' j).card := by
        intro j
        by_cases hj : j = i
        · subst hj
          have hd'j : d' j = d j - 1 := by simp [d']
          have hS'j : S' j = (S j).erase c := Function.update_self j _ S
          rw [hd'j, hS'j]
          have := Finset.card_erase_add_one hcSi
          have := hS j
          omega
        · have hd'j : d' j = d j := by simp [d', hj]
          have hS'j : S' j = S j := Function.update_of_ne hj _ S
          rw [hd'j, hS'j]
          exact hS j
      obtain ⟨a, haS', hQa⟩ := ih Q d' hd'_sum hQ_tdeg (hQcoeff_d'.symm ▸ hcoeff) S' hS'
      by_cases hPa : eval a P ≠ 0
      · refine ⟨a, fun j => ?_, hPa⟩
        by_cases hj : j = i
        · subst hj; exact Finset.mem_of_mem_erase (by simpa [S'] using haS' j)
        · simpa [S', hj] using haS' j
      · push Not at hPa
        have hai_ne : a i ≠ c := (Finset.mem_erase.mp (by simpa [S'] using haS' i)).1
        have hRa_ne : eval a R ≠ 0 := by
          have he := congrArg (eval a) hPeq
          simp only [map_add, map_mul, map_sub, eval_X, eval_C] at he
          intro hR0
          rw [hPa, hR0, add_zero] at he
          rcases mul_eq_zero.mp he.symm with h1 | h2
          · exact hai_ne (sub_eq_zero.mp h1)
          · exact hQa h2
        refine ⟨Function.update a i c, fun j => ?_, by rwa [← hReval a]⟩
        by_cases hj : j = i
        · subst hj; simpa using hcSi
        · rw [Function.update_of_ne hj]; simpa [S', hj] using haS' j
  exact aux (d.sum (fun _ k => k)) P d rfl hdeg hcoeff S hS

/-- **Alon-Tarsi List Coloring Theorem (1992)** for ANY finite set of blocks `E` on `Fin n`! -/
private theorem alon_tarsi_list_coloring {n : ℕ} (hn : 0 < n)
    (E : Finset (Finset (Fin n)))
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (hAsub : A ⊆ E ×ˢ E)
    (hAcov : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → (a, b) ∈ A ∨ (b, a) ∈ A)
    (hEE_EO :
      let Eul := A.powerset.filter fun H => ∀ v ∈ E, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card
      (Eul.filter fun H => Even H.card).card ≠ (Eul.filter fun H => Odd H.card).card)
    (lists : Finset (Fin n) → Finset (Fin n))
    (hlist : ∀ v ∈ E, (A.filter fun e => e.1 = v).card < (lists v).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ v ∈ E, c v ∈ lists v) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  classical
  let P : MvPolynomial (Finset (Fin n)) ℚ := ∏ e ∈ A, (X e.1 - X e.2)
  let d : Finset (Fin n) →₀ ℕ := ∑ e ∈ A, Finsupp.single e.1 1
  have hd_apply : ∀ v : Finset (Fin n), d v = (A.filter fun e => e.1 = v).card := by
    intro v
    dsimp only [d]
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    simp [Finset.sum_boole]
  have hd_sum : d.sum (fun _ k => k) = A.card := by
    have : ∀ (T : Finset (Finset (Fin n) × Finset (Fin n))),
        (∑ e ∈ T, Finsupp.single e.1 (1 : ℕ)).sum (fun _ k => k) = T.card := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert e T he ih =>
        rw [Finset.sum_insert he, Finset.card_insert_of_notMem he,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, ih]
        omega
    exact this A
  have hP_deg : P.totalDegree ≤ d.sum (fun _ k => k) := by
    rw [hd_sum]
    calc P.totalDegree ≤ ∑ e ∈ A, (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ A, 1 := Finset.sum_le_sum fun e _ => by
          calc (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree
              ≤ max (X e.1 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree
                    (X e.2 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree := MvPolynomial.totalDegree_sub _ _
            _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]
      _ = A.card := by simp
  have hP_exp : P = ∑ H ∈ A.powerset,
      monomial ((∑ e ∈ A \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1)) ((-1 : ℚ) ^ H.card) := by
    have hprod_add : ∀ (T : Finset (Finset (Fin n) × Finset (Fin n))),
        ∏ e ∈ T, (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ) =
        ∑ H ∈ T.powerset,
          monomial ((∑ e ∈ T \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1)) ((-1 : ℚ) ^ H.card) := by
      intro T
      have h1 : ∏ e ∈ T, (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ) =
          ∏ e ∈ T, ((-X e.2) + X e.1) := Finset.prod_congr rfl fun e _ => by ring
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun H _ => ?_
      have hX1 : ∀ (U : Finset (Finset (Fin n) × Finset (Fin n))),
          ∏ e ∈ U, (X e.1 : MvPolynomial (Finset (Fin n)) ℚ) = monomial (∑ e ∈ U, Finsupp.single e.1 1) 1 := by
        intro U
        induction U using Finset.induction with
        | empty => simp [monomial_zero']
        | insert e U he ih =>
          rw [Finset.prod_insert he, Finset.sum_insert he, ih, X, monomial_mul, one_mul]
      have hX2 : ∀ (U : Finset (Finset (Fin n) × Finset (Fin n))),
          ∏ e ∈ U, (-X e.2 : MvPolynomial (Finset (Fin n)) ℚ) =
          monomial (∑ e ∈ U, Finsupp.single e.2 1) ((-1 : ℚ) ^ U.card) := by
        intro U
        induction U using Finset.induction with
        | empty => simp [monomial_zero']
        | insert e U he ih =>
          rw [Finset.prod_insert he, Finset.sum_insert he, Finset.card_insert_of_notMem he, ih]
          have hneg : (-X e.2 : MvPolynomial (Finset (Fin n)) ℚ) = monomial (Finsupp.single e.2 1) (-1) := by
            rw [X, ← map_neg]
          rw [hneg, monomial_mul, pow_succ']
      rw [hX2 H, hX1 (T \ H), monomial_mul, mul_one, add_comm]
    exact hprod_add A
  have hEul_iff : ∀ H ∈ A.powerset,
      ((∑ e ∈ A \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1) = d) ↔
      (∀ v ∈ E, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card) := by
    intro H hH
    have hHA : H ⊆ A := Finset.mem_powerset.mp hH
    have hsum_split : (∑ e ∈ A \ H, Finsupp.single e.1 (1 : ℕ)) + (∑ e ∈ H, Finsupp.single e.1 1) = d := by
      dsimp only [d]; rw [Finset.sum_sdiff hHA]
    constructor
    · intro heq v _
      have h1 := congrArg (fun f : Finset (Fin n) →₀ ℕ => f v) heq
      have h2 := congrArg (fun f : Finset (Fin n) →₀ ℕ => f v) hsum_split
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at h1 h2
      have hc1 : (∑ e ∈ H, if e.1 = v then (1 : ℕ) else 0) = (H.filter fun e => e.1 = v).card := by
        simp [Finset.sum_boole]
      have hc2 : (∑ e ∈ H, if e.2 = v then (1 : ℕ) else 0) = (H.filter fun e => e.2 = v).card := by
        simp [Finset.sum_boole]
      omega
    · intro hbal
      rw [← hsum_split]
      congr 1
      ext v
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      have hc1 : (∑ e ∈ H, if e.1 = v then (1 : ℕ) else 0) = (H.filter fun e => e.1 = v).card := by
        simp [Finset.sum_boole]
      have hc2 : (∑ e ∈ H, if e.2 = v then (1 : ℕ) else 0) = (H.filter fun e => e.2 = v).card := by
        simp [Finset.sum_boole]
      rw [hc1, hc2]
      by_cases hv : v ∈ E
      · exact (hbal v hv).symm
      · have h01 : H.filter (fun e => e.1 = v) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he h1; exact hv (h1 ▸ (Finset.mem_product.mp (hAsub (hHA he))).1)
        have h02 : H.filter (fun e => e.2 = v) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he h2; exact hv (h2 ▸ (Finset.mem_product.mp (hAsub (hHA he))).2)
        rw [h01, h02]
  have hP_coeff : P.coeff d ≠ 0 := by
    rw [hP_exp, coeff_sum]
    simp_rw [coeff_monomial]
    let Eul := A.powerset.filter fun H => ∀ v ∈ E, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card
    have hsum_eul : ∑ H ∈ A.powerset,
        (if (∑ e ∈ A \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1) = d then (-1 : ℚ) ^ H.card else 0) =
        ∑ H ∈ Eul, (-1 : ℚ) ^ H.card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [if_congr (hEul_iff H hH) rfl rfl]
    rw [hsum_eul]
    have hpart : ∑ H ∈ Eul, (-1 : ℚ) ^ H.card =
        ((Eul.filter fun H => Even H.card).card : ℚ) - ((Eul.filter fun H => Odd H.card).card : ℚ) := by
      have h1 := Finset.sum_filter_add_sum_filter_not Eul (fun H => Even H.card) (fun H => (-1 : ℚ) ^ H.card)
      have hev : ∑ H ∈ Eul.filter (fun H => Even H.card), (-1 : ℚ) ^ H.card =
          ((Eul.filter fun H => Even H.card).card : ℚ) := by
        calc ∑ H ∈ Eul.filter (fun H => Even H.card), (-1 : ℚ) ^ H.card
            = ∑ _H ∈ Eul.filter (fun H => Even H.card), (1 : ℚ) :=
              Finset.sum_congr rfl fun H hH => Even.neg_one_pow (Finset.mem_filter.mp hH).2
          _ = _ := by simp
      have hodd_eq : Eul.filter (fun H => ¬ Even H.card) = Eul.filter (fun H => Odd H.card) := by
        ext H; simp [Nat.not_even_iff_odd]
      have hodd : ∑ H ∈ Eul.filter (fun H => ¬ Even H.card), (-1 : ℚ) ^ H.card =
          -((Eul.filter fun H => Odd H.card).card : ℚ) := by
        rw [hodd_eq]
        calc ∑ H ∈ Eul.filter (fun H => Odd H.card), (-1 : ℚ) ^ H.card
            = ∑ _H ∈ Eul.filter (fun H => Odd H.card), (-1 : ℚ) :=
              Finset.sum_congr rfl fun H hH => Odd.neg_one_pow (Finset.mem_filter.mp hH).2
          _ = _ := by simp
      linarith
    rw [hpart]
    intro h0
    have heq_q : ((Eul.filter fun H => Even H.card).card : ℚ) = ((Eul.filter fun H => Odd H.card).card : ℚ) := by linarith
    exact hEE_EO (by exact_mod_cast heq_q)
  let S (v : Finset (Fin n)) : Finset ℚ :=
    if v ∈ E then (lists v).image (fun x : Fin n => (x.1 : ℚ)) else {0}
  have hS : ∀ v, d v < (S v).card := by
    intro v
    rw [hd_apply v]
    by_cases hv : v ∈ E
    · dsimp only [S]; rw [if_pos hv]
      have hinj : Set.InjOn (fun x : Fin n => (x.1 : ℚ)) (lists v : Set (Fin n)) := fun x _ y _ h => by
        dsimp only at h
        exact Fin.ext (by exact_mod_cast h)
      rw [Finset.card_image_of_injOn hinj]
      exact hlist v hv
    · dsimp only [S]; rw [if_neg hv, Finset.card_singleton]
      have h0 : A.filter (fun e => e.1 = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he h1; exact hv (h1 ▸ (Finset.mem_product.mp (hAsub he)).1)
      rw [h0, Finset.card_empty]; omega
  obtain ⟨a, haS, hPa⟩ := combinatorial_nullstellensatz P d hP_deg hP_coeff S hS
  have hback : ∀ v ∈ E, ∃ x ∈ lists v, (x.1 : ℚ) = a v := fun v hv => by
    have h := haS v; dsimp only [S] at h; rw [if_pos hv] at h
    exact Finset.mem_image.mp h
  let c (v : Finset (Fin n)) : Fin n := if h : v ∈ E then (hback v h).choose else ⟨0, hn⟩
  refine ⟨c, ?_, ?_⟩
  · intro v hv; dsimp only [c]; rw [dif_pos hv]; exact (hback v hv).choose_spec.1
  · intro u hu v hv huv hmeet heq
    have hu_eq : ((c u).1 : ℚ) = a u := by dsimp only [c]; rw [dif_pos hu]; exact (hback u hu).choose_spec.2
    have hv_eq : ((c v).1 : ℚ) = a v := by dsimp only [c]; rw [dif_pos hv]; exact (hback v hv).choose_spec.2
    have hauv : a u = a v := by rw [← hu_eq, ← hv_eq, heq]
    have hPeval : eval a P = ∏ e ∈ A, (a e.1 - a e.2) := by
      dsimp only [P]; rw [map_prod]; refine Finset.prod_congr rfl fun e _ => by simp
    apply hPa
    rw [hPeval]
    rcases hAcov u hu v hv huv hmeet with h1 | h2
    · exact Finset.prod_eq_zero h1 (by simp [hauv])
    · exact Finset.prod_eq_zero h2 (by simp [hauv])

end E19AlonTarsi

namespace E19ERTWave15

/-- Cut-based connectedness of the intersection graph on a finite family of blocks `G`. -/
def Conn {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ X ⊆ G, X.Nonempty → (G \ X).Nonempty →
    ∃ x ∈ X, ∃ y ∈ G \ X, (x ∩ y).Nonempty

/-- `k`-step BFS reachability from a seed set `B` inside `G`. -/
def reachS {n : ℕ} (G B : Finset (Finset (Fin n))) : ℕ → Finset (Finset (Fin n))
  | 0 => B
  | k + 1 =>
    let R := reachS G B k
    R ∪ G.filter fun u => ∃ v ∈ R, (u ∩ v).Nonempty

private lemma reachS_sub {n : ℕ} {G B : Finset (Finset (Fin n))} (hBG : B ⊆ G) :
    ∀ k, reachS G B k ⊆ G
  | 0 => hBG
  | k + 1 => Finset.union_subset (reachS_sub hBG k) (Finset.filter_subset _ _)

private lemma reachS_mono {n : ℕ} {G B : Finset (Finset (Fin n))} :
    ∀ k, reachS G B k ⊆ reachS G B (k + 1)
  | _ => Finset.subset_union_left

private lemma reachS_base_sub {n : ℕ} {G B : Finset (Finset (Fin n))} :
    ∀ k, B ⊆ reachS G B k
  | 0 => Finset.Subset.rfl
  | k + 1 => (reachS_base_sub k).trans (reachS_mono k)

private lemma reachS_step_mem {n : ℕ} {G B : Finset (Finset (Fin n))} {u v : Finset (Fin n)}
    {k : ℕ} (hu : u ∈ G) (hv : v ∈ reachS G B k) (hmeet : (u ∩ v).Nonempty) :
    u ∈ reachS G B (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, hmeet⟩)

private lemma reachS_card_full {n : ℕ} {G B : Finset (Finset (Fin n))}
    (hBG : B ⊆ G) (hBne : B.Nonempty) (hconn : Conn G) : reachS G B G.card = G := by
  have hgrow : ∀ k, reachS G B k = G ∨ k + 1 ≤ (reachS G B k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Finset.card_pos.mpr hBne)
    | succ k ih =>
      rcases ih with hfull | hge
      · left; exact Finset.Subset.antisymm (reachS_sub hBG (k + 1)) (hfull.symm.subset.trans (reachS_mono k))
      · by_cases heq : reachS G B k = G
        · left; exact Finset.Subset.antisymm (reachS_sub hBG (k + 1)) (heq.symm.subset.trans (reachS_mono k))
        · right
          have hsub := reachS_sub hBG k
          have hdiff : (G \ reachS G B k).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact heq (Finset.Subset.antisymm hsub hempty)
          obtain ⟨b0, hb0⟩ := hBne
          obtain ⟨v, hvR, u, huD, hmeet⟩ :=
            hconn (reachS G B k) hsub ⟨b0, reachS_base_sub k hb0⟩ hdiff
          obtain ⟨huG, huNR⟩ := Finset.mem_sdiff.mp huD
          have huR1 : u ∈ reachS G B (k + 1) :=
            reachS_step_mem huG hvR (by rw [Finset.inter_comm]; exact hmeet)
          have hlt : (reachS G B k).card < (reachS G B (k + 1)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨reachS_mono k, fun h => huNR (h ▸ huR1)⟩)
          omega
  rcases hgrow G.card with hfull | hge
  · exact hfull
  · have hle := Finset.card_le_card (reachS_sub hBG G.card); omega

/-- Every connected graph `G` with a proper nonempty connected subgraph `B ⊂ G` has a vertex
`z ∈ G \ B` such that `Conn (G.erase z)` and `z` has a neighbor in `G.erase z`. -/
private lemma exists_noncut_outside {n : ℕ} {G B : Finset (Finset (Fin n))}
    (hBG : B ⊆ G) (hBne : B.Nonempty) (hBconn : Conn B) (hdiff : (G \ B).Nonempty) (hconn : Conn G) :
    ∃ z ∈ G \ B, Conn (G.erase z) ∧ ∃ w ∈ G.erase z, (z ∩ w).Nonempty := by
  have hex : ∀ u ∈ G, ∃ k, u ∈ reachS G B k := fun u hu =>
    ⟨G.card, (reachS_card_full hBG hBne hconn).symm ▸ hu⟩
  let dist (u : Finset (Fin n)) : ℕ := if h : u ∈ G then Nat.find (hex u h) else 0
  have hdist_mem : ∀ u (hu : u ∈ G), u ∈ reachS G B (dist u) := fun u hu => by
    dsimp only [dist]; rw [dif_pos hu]; exact Nat.find_spec (hex u hu)
  have hdist_min : ∀ u (hu : u ∈ G) k, u ∈ reachS G B k → dist u ≤ k := fun u hu k hk => by
    dsimp only [dist]; rw [dif_pos hu]; exact Nat.find_min' (hex u hu) hk
  have hdist_zero_iff : ∀ u ∈ G, dist u = 0 ↔ u ∈ B := fun u hu => by
    constructor
    · intro h0; have hm := hdist_mem u hu; rw [h0] at hm; exact hm
    · intro huB; exact Nat.eq_zero_of_le_zero (hdist_min u hu 0 huB)
  obtain ⟨z0, hz0⟩ := hdiff
  have hz0G : z0 ∈ G := (Finset.mem_sdiff.mp hz0).1
  obtain ⟨z, hzG, hz_max⟩ := Finset.exists_max_image G dist ⟨z0, hz0G⟩
  have hdz_pos : 0 < dist z := by
    have h0 := (Finset.mem_sdiff.mp hz0).2
    have hdz0 : 0 < dist z0 := by
      by_contra hle; exact h0 ((hdist_zero_iff z0 hz0G).mp (by omega))
    have := hz_max z0 hz0G; omega
  have hzNB : z ∉ B := fun hzB => by have := (hdist_zero_iff z hzG).mpr hzB; omega
  have hpred : ∀ u ∈ G, 0 < dist u → ∃ v ∈ G, dist v < dist u ∧ (u ∩ v).Nonempty := by
    intro u hu hpos
    have huR := hdist_mem u hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [hm] at huR
    rcases Finset.mem_union.mp huR with hprev | hnew
    · have hle := hdist_min u hu m hprev; omega
    · obtain ⟨_, v, hvR, hmeet⟩ := Finset.mem_filter.mp hnew
      have hvG := reachS_sub hBG m hvR
      have hdv := hdist_min v hvG m hvR
      exact ⟨v, hvG, by omega, hmeet⟩
  obtain ⟨w, hwG, hdw_lt, hzw_meet⟩ := hpred z hzG hdz_pos
  have hw_ne_z : w ≠ z := fun h => by rw [h] at hdw_lt; omega
  refine ⟨z, Finset.mem_sdiff.mpr ⟨hzG, hzNB⟩, ?_, w, Finset.mem_erase.mpr ⟨hw_ne_z, hwG⟩, hzw_meet⟩
  have hB_er : B ⊆ G.erase z := fun u hu => Finset.mem_erase.mpr ⟨fun h => hzNB (h ▸ hu), hBG hu⟩
  have hreach_er : ∀ k, ∀ u ∈ G.erase z, dist u ≤ k → u ∈ reachS (G.erase z) B k := by
    intro k
    induction k with
    | zero =>
      intro u hu hd0
      have huG := (Finset.mem_erase.mp hu).2
      exact (hdist_zero_iff u huG).mp (by omega)
    | succ k ih =>
      intro u hu hle
      by_cases hdu0 : dist u = 0
      · exact reachS_mono k (ih u hu (by omega))
      · obtain ⟨v, hvG, hdv_lt, huv⟩ := hpred u (Finset.mem_erase.mp hu).2 (by omega)
        have hv_ne_z : v ≠ z := fun h => by
          have := hz_max u (Finset.mem_erase.mp hu).2; rw [h] at hdv_lt; omega
        have hvE : v ∈ G.erase z := Finset.mem_erase.mpr ⟨hv_ne_z, hvG⟩
        exact reachS_step_mem hu (ih v hvE (by omega)) huv
  intro X hXsub hXne hDne
  by_cases hBX : B ⊆ X
  · by_contra hno; push Not at hno
    have hstep : ∀ k, reachS (G.erase z) B k ⊆ X := by
      intro k
      induction k with
      | zero => exact hBX
      | succ k ih =>
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact ih h1
        · obtain ⟨huE, v, hvR, huv⟩ := Finset.mem_filter.mp h2
          by_contra huNX
          exact huv.ne_empty (by rw [Finset.inter_comm]; exact hno v (ih hvR) u (Finset.mem_sdiff.mpr ⟨huE, huNX⟩))
    obtain ⟨d, hdD⟩ := hDne
    have hdE : d ∈ G.erase z := (Finset.mem_sdiff.mp hdD).1
    have hdX : d ∈ X := hstep (dist d) (hreach_er (dist d) d hdE le_rfl)
    exact (Finset.mem_sdiff.mp hdD).2 hdX
  · by_cases hBD : B ⊆ (G.erase z) \ X
    · by_contra hno; push Not at hno
      have hstep : ∀ k, reachS (G.erase z) B k ⊆ (G.erase z) \ X := by
        intro k
        induction k with
        | zero => exact hBD
        | succ k ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact ih h1
          · obtain ⟨huE, v, hvR, huv⟩ := Finset.mem_filter.mp h2
            by_contra huND
            have huX : u ∈ X := by
              by_contra huNX; exact huND (Finset.mem_sdiff.mpr ⟨huE, huNX⟩)
            exact huv.ne_empty (hno u huX v (ih hvR))
      obtain ⟨x, hxX⟩ := hXne
      have hxE : x ∈ G.erase z := hXsub hxX
      have hxD : x ∈ (G.erase z) \ X := hstep (dist x) (hreach_er (dist x) x hxE le_rfl)
      exact (Finset.mem_sdiff.mp hxD).2 hxX
    · have hBX_ne : (B ∩ X).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hBD; intro b hb
        refine Finset.mem_sdiff.mpr ⟨hB_er hb, fun hbX => ?_⟩
        have : b ∈ B ∩ X := Finset.mem_inter.mpr ⟨hb, hbX⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have hBD_ne : (B \ (B ∩ X)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hBX (hempty.trans Finset.inter_subset_right)
      obtain ⟨x, hx, y, hy, hm⟩ := hBconn (B ∩ X) Finset.inter_subset_left hBX_ne hBD_ne
      obtain ⟨hyB, hyN⟩ := Finset.mem_sdiff.mp hy
      have hyNX : y ∉ X := fun hyX => hyN (Finset.mem_inter.mpr ⟨hyB, hyX⟩)
      exact ⟨x, (Finset.mem_inter.mp hx).2, y, Finset.mem_sdiff.mpr ⟨hB_er hyB, hyNX⟩, hm⟩

/-- **Reverse-BFS Peel onto Connected Degree-Choosable Subgraph**:
If `Conn C`, `B ⊆ C` is nonempty and connected, `∀ u ∈ C, deg_C(u) ≤ |L u|`, and `B` is
`L'`-list-colorable for every `L'` satisfying `∀ u ∈ B, deg_B(u) ≤ |L' u|`, then `C` is `L`-list-colorable. -/
theorem peel_connected_onto_subgraph {n : ℕ}
    {C B : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hBC : B ⊆ C) (hBne : B.Nonempty) (hBconn : Conn B) (hCconn : Conn C)
    (hle : ∀ u ∈ C, ((C.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card)
    (hBcol : ∀ L' : Finset (Fin n) → Finset (Fin n),
      (∀ u ∈ B, ((B.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L' u).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ B, c u ∈ L' u) ∧
        (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v)) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ C, c u ∈ L u) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  have hind : ∀ m : ℕ, ∀ G : Finset (Finset (Fin n)), ∀ LG : Finset (Fin n) → Finset (Fin n),
      (G \ B).card = m → B ⊆ G → Conn G →
      (∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LG u).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ G, c u ∈ LG u) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
    intro m
    induction m with
    | zero =>
      intro G LG hm hBG _ hleG
      have hGB : G = B := by
        have hs : G \ B = ∅ := Finset.card_eq_zero.mp hm
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs) hBG
      subst hGB; exact hBcol LG hleG
    | succ m ih =>
      intro G LG hm hBG hGconn hleG
      have hdiff : (G \ B).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hzD, hconn_er, w, hwE, hzw⟩ := exists_noncut_outside hBG hBne hBconn hdiff hGconn
      obtain ⟨hzG, hzNB⟩ := Finset.mem_sdiff.mp hzD
      have hdz_pos : 0 < ((G.erase z).filter fun v => (z ∩ v).Nonempty).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwE, hzw⟩⟩
      obtain ⟨cz, hcz⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdz_pos (hleG z hzG))
      let LG' (u : Finset (Fin n)) : Finset (Fin n) :=
        if (u ∩ z).Nonempty then (LG u).erase cz else LG u
      have hdeg_step : ∀ u ∈ G.erase z,
          (((G.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card +
            (if (u ∩ z).Nonempty then 1 else 0) =
          ((G.erase u).filter fun v => (u ∩ v).Nonempty).card := by
        intro u hu
        have huz : u ≠ z := (Finset.mem_erase.mp hu).1
        have hzEu : z ∈ G.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzG⟩
        by_cases hmeet : (u ∩ z).Nonempty
        · rw [if_pos hmeet]
          have hmem : z ∈ (G.erase u).filter fun v => (u ∩ v).Nonempty := Finset.mem_filter.mpr ⟨hzEu, hmeet⟩
          have heq : ((G.erase z).erase u).filter (fun v => (u ∩ v).Nonempty) =
              ((G.erase u).filter fun v => (u ∩ v).Nonempty).erase z := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq]; exact Finset.card_erase_add_one hmem
        · rw [if_neg hmeet, Nat.add_zero]
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hvu, _, hvG⟩, huv⟩ => ⟨⟨hvu, hvG⟩, huv⟩,
                 fun ⟨⟨hvu, hvG⟩, huv⟩ => ⟨⟨hvu, fun hvz => hmeet (hvz ▸ huv), hvG⟩, huv⟩⟩
      have hL'_card : ∀ u, (LG u).card ≤ (LG' u).card + (if (u ∩ z).Nonempty then 1 else 0) := fun u => by
        dsimp only [LG']
        by_cases hmeet : (u ∩ z).Nonempty
        · rw [if_pos hmeet, if_pos hmeet]
          by_cases hc : cz ∈ LG u
          · have := Finset.card_erase_add_one hc; omega
          · rw [Finset.erase_eq_of_notMem hc]; omega
        · rw [if_neg hmeet, if_neg hmeet]; omega
      have hBG' : B ⊆ G.erase z := fun u hu => Finset.mem_erase.mpr ⟨fun h => hzNB (h ▸ hu), hBG hu⟩
      have hsd_eq : (G.erase z) \ B = (G \ B).erase z := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : ((G.erase z) \ B).card = m := by
        rw [hsd_eq]; have := Finset.card_erase_add_one hzD; omega
      have hle' : ∀ u ∈ G.erase z, (((G.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LG' u).card := fun u hu => by
        have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hleG u (Finset.mem_erase.mp hu).2; omega
      obtain ⟨c', hc'L, hc'p⟩ := ih (G.erase z) LG' hcard' hBG' hconn_er hle'
      refine ⟨fun u => if u = z then cz else c' u, ?_, ?_⟩
      · intro u hu; dsimp only
        by_cases huz : u = z
        · subst huz; rw [if_pos rfl]; exact hcz
        · rw [if_neg huz]
          have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
          dsimp only [LG'] at hc; split_ifs at hc
          · exact Finset.erase_subset _ _ hc
          · exact hc
      · intro u hu v hv huv hmeet heq; dsimp only at heq
        by_cases huz : u = z <;> by_cases hvz : v = z
        · exact huv (huz.trans hvz.symm)
        · subst huz; rw [if_pos rfl, if_neg hvz] at heq
          have hc := hc'L v (Finset.mem_erase.mpr ⟨hvz, hv⟩)
          dsimp only [LG'] at hc
          rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at hc
          exact (Finset.mem_erase.mp hc).1 heq.symm
        · subst hvz; rw [if_neg huz, if_pos rfl] at heq
          have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
          dsimp only [LG'] at hc
          rw [if_pos hmeet] at hc
          exact (Finset.mem_erase.mp hc).1 heq
        · rw [if_neg huz, if_neg hvz] at heq
          exact hc'p u (Finset.mem_erase.mpr ⟨huz, hu⟩) v (Finset.mem_erase.mpr ⟨hvz, hv⟩) huv hmeet heq
  exact hind (C \ B).card C L rfl hBC hCconn hle

/-- Connected graph with `deg_G(u) ≤ |L u|` everywhere and strict slack `deg_G(y) < |L y|` at `y ∈ G`
is `L`-list-colorable. -/
theorem connected_one_slack_list_color {n : ℕ}
    {G : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)} {y : Finset (Fin n)}
    (hy : y ∈ G) (hconn : Conn G)
    (hle : ∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card)
    (hlt : ((G.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ G, c u ∈ L u) ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  have hind : ∀ m : ℕ, ∀ H : Finset (Finset (Fin n)), ∀ LH : Finset (Fin n) → Finset (Fin n),
      H.card = m → y ∈ H → Conn H →
      (∀ u ∈ H, ((H.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LH u).card) →
      ((H.erase y).filter fun v => (y ∩ v).Nonempty).card < (LH y).card →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ H, c u ∈ LH u) ∧
        (∀ u ∈ H, ∀ v ∈ H, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
    intro m
    induction m with
    | zero => intro H _ h0 hyH; have := Finset.card_pos.mpr ⟨y, hyH⟩; omega
    | succ m ih =>
      intro H LH hm hyH hHconn hleH hltH
      by_cases hm0 : m = 0
      · subst hm0
        have hH1 : H = {y} := by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hm
          rw [hu] at hyH; rw [Finset.mem_singleton.mp hyH]; exact hu
        obtain ⟨cy, hcy⟩ := Finset.card_pos.mp (by omega : 0 < (LH y).card)
        refine ⟨fun _ => cy, ?_, ?_⟩
        · intro u hu; rw [hH1, Finset.mem_singleton] at hu; subst hu; exact hcy
        · intro u hu v hv huv; rw [hH1, Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
      · have hdiff : (H \ {y}).Nonempty := by
          have hs : (H \ {y}).card + ({y} : Finset _).card = H.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hyH)
          rw [Finset.card_singleton] at hs
          exact Finset.card_pos.mp (by omega)
        have h1conn : Conn ({y} : Finset (Finset (Fin n))) := by
          intro X hXs hXne hDne
          obtain ⟨a, ha⟩ := hXne; obtain ⟨b, hb⟩ := hDne
          have ha1 : a = y := Finset.mem_singleton.mp (hXs ha)
          have hb1 : b = y := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hb).1
          exact ((Finset.mem_sdiff.mp hb).2 (hb1 ▸ ha1 ▸ ha)).elim
        obtain ⟨z, hzD, hconn_er, w, hwE, hzw⟩ :=
          exists_noncut_outside (Finset.singleton_subset_iff.mpr hyH) ⟨y, Finset.mem_singleton_self y⟩ h1conn hdiff hHconn
        obtain ⟨hzH, hzNy⟩ := Finset.mem_sdiff.mp hzD
        have hzy : z ≠ y := fun h => hzNy (Finset.mem_singleton.mpr h)
        have hdz_pos : 0 < ((H.erase z).filter fun v => (z ∩ v).Nonempty).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwE, hzw⟩⟩
        obtain ⟨cz, hcz⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdz_pos (hleH z hzH))
        let LH' (u : Finset (Fin n)) : Finset (Fin n) :=
          if (u ∩ z).Nonempty then (LH u).erase cz else LH u
        have hdeg_step : ∀ u ∈ H.erase z,
            (((H.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card +
              (if (u ∩ z).Nonempty then 1 else 0) =
            ((H.erase u).filter fun v => (u ∩ v).Nonempty).card := by
          intro u hu
          have huz : u ≠ z := (Finset.mem_erase.mp hu).1
          have hzEu : z ∈ H.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzH⟩
          by_cases hmeet : (u ∩ z).Nonempty
          · rw [if_pos hmeet]
            have hmem : z ∈ (H.erase u).filter fun v => (u ∩ v).Nonempty := Finset.mem_filter.mpr ⟨hzEu, hmeet⟩
            have heq : ((H.erase z).erase u).filter (fun v => (u ∩ v).Nonempty) =
                ((H.erase u).filter fun v => (u ∩ v).Nonempty).erase z := by
              ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq]; exact Finset.card_erase_add_one hmem
          · rw [if_neg hmeet, Nat.add_zero]
            congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨hvu, _, hvH⟩, huv⟩ => ⟨⟨hvu, hvH⟩, huv⟩,
                   fun ⟨⟨hvu, hvH⟩, huv⟩ => ⟨⟨hvu, fun hvz => hmeet (hvz ▸ huv), hvH⟩, huv⟩⟩
        have hL'_card : ∀ u, (LH u).card ≤ (LH' u).card + (if (u ∩ z).Nonempty then 1 else 0) := fun u => by
          dsimp only [LH']; by_cases hmeet : (u ∩ z).Nonempty
          · rw [if_pos hmeet, if_pos hmeet]
            by_cases hc : cz ∈ LH u
            · have := Finset.card_erase_add_one hc; omega
            · rw [Finset.erase_eq_of_notMem hc]; omega
          · rw [if_neg hmeet, if_neg hmeet]; omega
        have hyE : y ∈ H.erase z := Finset.mem_erase.mpr ⟨hzy.symm, hyH⟩
        have hcard_er : (H.erase z).card = m := by have := Finset.card_erase_add_one hzH; omega
        have hle' : ∀ u ∈ H.erase z, (((H.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LH' u).card := fun u hu => by
          have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hleH u (Finset.mem_erase.mp hu).2; omega
        have hlt' : (((H.erase z).erase y).filter fun v => (y ∩ v).Nonempty).card < (LH' y).card := by
          have h1 := hdeg_step y hyE; have h2 := hL'_card y; omega
        obtain ⟨c', hc'L, hc'p⟩ := ih (H.erase z) LH' hcard_er hyE hconn_er hle' hlt'
        refine ⟨fun u => if u = z then cz else c' u, ?_, ?_⟩
        · intro u hu; dsimp only
          by_cases huz : u = z
          · subst huz; rw [if_pos rfl]; exact hcz
          · rw [if_neg huz]; have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
            dsimp only [LH'] at hc; split_ifs at hc; exact Finset.erase_subset _ _ hc; exact hc
        · intro u hu v hv huv hmeet heq; dsimp only at heq
          by_cases huz : u = z <;> by_cases hvz : v = z
          · exact huv (huz.trans hvz.symm)
          · subst huz; rw [if_pos rfl, if_neg hvz] at heq
            have hc := hc'L v (Finset.mem_erase.mpr ⟨hvz, hv⟩)
            dsimp only [LH'] at hc; rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at hc
            exact (Finset.mem_erase.mp hc).1 heq.symm
          · subst hvz; rw [if_neg huz, if_pos rfl] at heq
            have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
            dsimp only [LH'] at hc; rw [if_pos hmeet] at hc
            exact (Finset.mem_erase.mp hc).1 heq
          · rw [if_neg huz, if_neg hvz] at heq
            exact hc'p u (Finset.mem_erase.mpr ⟨huz, hu⟩) v (Finset.mem_erase.mpr ⟨hvz, hv⟩) huv hmeet heq
  exact hind G.card G L rfl hy hconn hle hlt

/-- **Different-List Non-Cut Edge Theorem**. -/
theorem degree_list_color_of_diff_list_noncut {n : ℕ}
    {G : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hle : ∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card)
    {x y : Finset (Fin n)} (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) (hmeet : (x ∩ y).Nonempty)
    {cx : Fin n} (hcx : cx ∈ L x) (hcy : cx ∉ L y) (hconn : Conn (G.erase x)) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ G, c u ∈ L u) ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  let L' (u : Finset (Fin n)) : Finset (Fin n) := if (u ∩ x).Nonempty then (L u).erase cx else L u
  have hdeg_step : ∀ u ∈ G.erase x,
      (((G.erase x).erase u).filter fun v => (u ∩ v).Nonempty).card +
        (if (u ∩ x).Nonempty then 1 else 0) =
      ((G.erase u).filter fun v => (u ∩ v).Nonempty).card := by
    intro u hu
    have hux : u ≠ x := (Finset.mem_erase.mp hu).1
    have hxEu : x ∈ G.erase u := Finset.mem_erase.mpr ⟨hux.symm, hx⟩
    by_cases hm : (u ∩ x).Nonempty
    · rw [if_pos hm]
      have hmem : x ∈ (G.erase u).filter fun v => (u ∩ v).Nonempty := Finset.mem_filter.mpr ⟨hxEu, hm⟩
      have heq : ((G.erase x).erase u).filter (fun v => (u ∩ v).Nonempty) =
          ((G.erase u).filter fun v => (u ∩ v).Nonempty).erase x := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq]; exact Finset.card_erase_add_one hmem
    · rw [if_neg hm, Nat.add_zero]
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hvu, _, hvG⟩, huv⟩ => ⟨⟨hvu, hvG⟩, huv⟩,
             fun ⟨⟨hvu, hvG⟩, huv⟩ => ⟨⟨hvu, fun hvx => hm (hvx ▸ huv), hvG⟩, huv⟩⟩
  have hL'_card : ∀ u, (L u).card ≤ (L' u).card + (if (u ∩ x).Nonempty then 1 else 0) := fun u => by
    dsimp only [L']; by_cases hm : (u ∩ x).Nonempty
    · rw [if_pos hm, if_pos hm]
      by_cases hc : cx ∈ L u
      · have := Finset.card_erase_add_one hc; omega
      · rw [Finset.erase_eq_of_notMem hc]; omega
    · rw [if_neg hm, if_neg hm]; omega
  have hyE : y ∈ G.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hLy_eq : L' y = L y := by
    dsimp only [L']; rw [if_pos (by rw [Finset.inter_comm]; exact hmeet), Finset.erase_eq_of_notMem hcy]
  have hle' : ∀ u ∈ G.erase x, (((G.erase x).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L' u).card := fun u hu => by
    have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hle u (Finset.mem_erase.mp hu).2; omega
  have hlt' : (((G.erase x).erase y).filter fun v => (y ∩ v).Nonempty).card < (L' y).card := by
    have h1 := hdeg_step y hyE
    rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at h1
    have h3 := hle y hy; rw [hLy_eq]; omega
  obtain ⟨c', hc'L, hc'p⟩ := connected_one_slack_list_color hyE hconn hle' hlt'
  refine ⟨fun u => if u = x then cx else c' u, ?_, ?_⟩
  · intro u hu; dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl]; exact hcx
    · rw [if_neg hux]; have hc := hc'L u (Finset.mem_erase.mpr ⟨hux, hu⟩)
      dsimp only [L'] at hc; split_ifs at hc; exact Finset.erase_subset _ _ hc; exact hc
  · intro u hu v hv huv hm heq; dsimp only at heq
    by_cases hux : u = x <;> by_cases hvx : v = x
    · exact huv (hux.trans hvx.symm)
    · subst hux; rw [if_pos rfl, if_neg hvx] at heq
      have hc := hc'L v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
      dsimp only [L'] at hc; rw [if_pos (by rw [Finset.inter_comm]; exact hm)] at hc
      exact (Finset.mem_erase.mp hc).1 heq.symm
    · subst hvx; rw [if_neg hux, if_pos rfl] at heq
      have hc := hc'L u (Finset.mem_erase.mpr ⟨hux, hu⟩)
      dsimp only [L'] at hc; rw [if_pos hm] at hc
      exact (Finset.mem_erase.mp hc).1 heq
    · rw [if_neg hux, if_neg hvx] at heq
      exact hc'p u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv hm heq

/-- **2-Connected Cherry Theorem**. -/
theorem degree_list_color_of_cherry_2conn {n : ℕ}
    {G : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hle : ∀ z ∈ G, ((G.erase z).filter fun t => (z ∩ t).Nonempty).card ≤ (L z).card)
    {u v w : Finset (Fin n)} (hu : u ∈ G) (hv : v ∈ G) (hw : w ∈ G)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hmuv : (u ∩ v).Nonempty) (hmvw : (v ∩ w).Nonempty) (hduw : Disjoint u w)
    (hconn_uw : Conn ((G.erase u).erase w)) (hconn_v : Conn (G.erase v)) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ z ∈ G, c z ∈ L z) ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) := by
  by_cases hcommon : (L u ∩ L w).Nonempty
  · obtain ⟨c0, hc0⟩ := hcommon
    obtain ⟨hc0u, hc0w⟩ := Finset.mem_inter.mp hc0
    let G' := (G.erase u).erase w
    let L' (z : Finset (Fin n)) : Finset (Fin n) :=
      if (z ∩ u).Nonempty ∨ (z ∩ w).Nonempty then (L z).erase c0 else L z
    have hdeg_drop : ∀ z ∈ G',
        ((G'.erase z).filter fun t => (z ∩ t).Nonempty).card +
          (if (z ∩ u).Nonempty then 1 else 0) + (if (z ∩ w).Nonempty then 1 else 0) =
        ((G.erase z).filter fun t => (z ∩ t).Nonempty).card := by
      intro z hz
      obtain ⟨hzw, hz1⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzu, hzG⟩ := Finset.mem_erase.mp hz1
      let N := (G.erase z).filter fun t => (z ∩ t).Nonempty
      let N' := (G'.erase z).filter fun t => (z ∩ t).Nonempty
      have hsub : N' ⊆ N := fun t ht => by
        obtain ⟨htE, hmt⟩ := Finset.mem_filter.mp ht
        obtain ⟨htz, htG'⟩ := Finset.mem_erase.mp htE
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htz, (Finset.mem_erase.mp (Finset.mem_erase.mp htG').2).2⟩, hmt⟩
      have hsd : (N \ N').card = (if (z ∩ u).Nonempty then 1 else 0) + (if (z ∩ w).Nonempty then 1 else 0) := by
        have heq : N \ N' = ({u, w} : Finset _).filter fun t => (z ∩ t).Nonempty := by
          ext t; simp only [N, N', G', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨htz, htG⟩, hmt⟩, hnot⟩
            refine ⟨?_, hmt⟩
            by_contra hnuw; push Not at hnuw
            exact hnot ⟨⟨htz, hnuw.2, hnuw.1, htG⟩, hmt⟩
          · rintro ⟨rfl | rfl, hmt⟩
            · exact ⟨⟨⟨hzu.symm, hu⟩, hmt⟩, fun h => h.1.2.2.1 rfl⟩
            · exact ⟨⟨⟨hzw.symm, hw⟩, hmt⟩, fun h => h.1.2.1 rfl⟩
        rw [heq]
        by_cases h1 : (z ∩ u).Nonempty <;> by_cases h2 : (z ∩ w).Nonempty
        · rw [if_pos h1, if_pos h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = {u, w} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
          rw [this, Finset.card_pair huw]
        · rw [if_pos h1, if_neg h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = {u} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hm⟩ => h.resolve_right (fun hw' => h2 (hw' ▸ hm)), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
          rw [this, Finset.card_singleton]
        · rw [if_neg h1, if_pos h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = {w} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hm⟩ => h.resolve_left (fun hu' => h1 (hu' ▸ hm)), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
          rw [this, Finset.card_singleton]
        · rw [if_neg h1, if_neg h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hm⟩; exact h1 hm; exact h2 hm
          rw [this, Finset.card_empty]
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      dsimp only [N, N'] at hadd hsd; omega
    have hL'_card : ∀ z, (L z).card ≤ (L' z).card + (if (z ∩ u).Nonempty ∨ (z ∩ w).Nonempty then 1 else 0) := fun z => by
      dsimp only [L']; by_cases hm : (z ∩ u).Nonempty ∨ (z ∩ w).Nonempty
      · rw [if_pos hm, if_pos hm]
        by_cases hc : c0 ∈ L z
        · have := Finset.card_erase_add_one hc; omega
        · rw [Finset.erase_eq_of_notMem hc]; omega
      · rw [if_neg hm, if_neg hm]; omega
    have hvG' : v ∈ G' := Finset.mem_erase.mpr ⟨hvw, Finset.mem_erase.mpr ⟨huv.symm, hv⟩⟩
    have hle' : ∀ z ∈ G', ((G'.erase z).filter fun t => (z ∩ t).Nonempty).card ≤ (L' z).card := fun z hz => by
      have h1 := hdeg_drop z hz; have h2 := hL'_card z
      have h3 := hle z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      by_cases a : (z ∩ u).Nonempty <;> by_cases b : (z ∩ w).Nonempty <;> simp [a, b] at h1 h2 <;> omega
    have hlt' : ((G'.erase v).filter fun t => (v ∩ t).Nonempty).card < (L' v).card := by
      have h1 := hdeg_drop v hvG'; have h2 := hL'_card v; have h3 := hle v hv
      have hm1 : (v ∩ u).Nonempty := by rw [Finset.inter_comm]; exact hmuv
      simp [hm1, hmvw] at h1 h2; omega
    obtain ⟨c', hc'L, hc'p⟩ := connected_one_slack_list_color hvG' hconn_uw hle' hlt'
    refine ⟨fun z => if z = u ∨ z = w then c0 else c' z, ?_, ?_⟩
    · intro z hz; dsimp only
      by_cases hzuw : z = u ∨ z = w
      · rw [if_pos hzuw]; rcases hzuw with rfl | rfl; exact hc0u; exact hc0w
      · rw [if_neg hzuw]; push Not at hzuw
        have hc := hc'L z (Finset.mem_erase.mpr ⟨hzuw.2, Finset.mem_erase.mpr ⟨hzuw.1, hz⟩⟩)
        dsimp only [L'] at hc; split_ifs at hc; exact Finset.erase_subset _ _ hc; exact hc
    · intro x hx y hy hxy hm heq; dsimp only at heq
      by_cases hxuw : x = u ∨ x = w <;> by_cases hyuw : y = u ∨ y = w
      · rcases hxuw with rfl | rfl <;> rcases hyuw with rfl | rfl
        · exact hxy rfl
        · exact hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw)
        · exact hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw.symm)
        · exact hxy rfl
      · rw [if_pos hxuw, if_neg hyuw] at heq; push Not at hyuw
        have hc := hc'L y (Finset.mem_erase.mpr ⟨hyuw.2, Finset.mem_erase.mpr ⟨hyuw.1, hy⟩⟩)
        dsimp only [L'] at hc
        have hmy : (y ∩ u).Nonempty ∨ (y ∩ w).Nonempty := by
          rcases hxuw with rfl | rfl
          · exact Or.inl (by rw [Finset.inter_comm]; exact hm)
          · exact Or.inr (by rw [Finset.inter_comm]; exact hm)
        rw [if_pos hmy] at hc; exact (Finset.mem_erase.mp hc).1 heq.symm
      · rw [if_neg hxuw, if_pos hyuw] at heq; push Not at hxuw
        have hc := hc'L x (Finset.mem_erase.mpr ⟨hxuw.2, Finset.mem_erase.mpr ⟨hxuw.1, hx⟩⟩)
        dsimp only [L'] at hc
        have hmx : (x ∩ u).Nonempty ∨ (x ∩ w).Nonempty := by
          rcases hyuw with rfl | rfl; exact Or.inl hm; exact Or.inr hm
        rw [if_pos hmx] at hc; exact (Finset.mem_erase.mp hc).1 heq
      · rw [if_neg hxuw, if_neg hyuw] at heq; push Not at hxuw hyuw
        exact hc'p x (Finset.mem_erase.mpr ⟨hxuw.2, Finset.mem_erase.mpr ⟨hxuw.1, hx⟩⟩)
          y (Finset.mem_erase.mpr ⟨hyuw.2, Finset.mem_erase.mpr ⟨hyuw.1, hy⟩⟩) hxy hm heq
  · have hdw_pos : 0 < ((G.erase w).filter fun t => (w ∩ t).Nonempty).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, by rw [Finset.inter_comm]; exact hmvw⟩⟩
    obtain ⟨cw, hcw⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdw_pos (hle w hw))
    by_cases hcwv : cw ∈ L v
    · have hcwu : cw ∉ L u := fun h => hcommon ⟨cw, Finset.mem_inter.mpr ⟨h, hcw⟩⟩
      exact degree_list_color_of_diff_list_noncut hle hv hu huv.symm (by rw [Finset.inter_comm]; exact hmuv) hcwv hcwu hconn_v
    · have hconn_w : Conn (G.erase w) := by
        intro X hXsub hXne hDne
        by_cases huX : u ∈ X
        · by_cases hX1 : X = {u}
          · subst hX1
            have hvD : v ∈ (G.erase w) \ {u} := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, by simp [huv.symm]⟩
            exact ⟨u, Finset.mem_singleton_self u, v, hvD, hmuv⟩
          · have hX'ne : (X.erase u).Nonempty := by
              obtain ⟨a, haX, hau⟩ : ∃ a ∈ X, a ≠ u := by
                by_contra hno; push Not at hno
                exact hX1 (Finset.Subset.antisymm (fun a ha => Finset.mem_singleton.mpr (hno a ha))
                  (Finset.singleton_subset_iff.mpr huX))
              exact ⟨a, Finset.mem_erase.mpr ⟨hau, haX⟩⟩
            have hX'sub : X.erase u ⊆ (G.erase u).erase w := fun a ha => by
              obtain ⟨hau, haX⟩ := Finset.mem_erase.mp ha
              obtain ⟨haw, haG⟩ := Finset.mem_erase.mp (hXsub haX)
              exact Finset.mem_erase.mpr ⟨haw, Finset.mem_erase.mpr ⟨hau, haG⟩⟩
            have hD'eq : ((G.erase u).erase w) \ (X.erase u) = (G.erase w) \ X := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨⟨haw, hau, haG⟩, hna⟩; exact ⟨⟨haw, haG⟩, fun haX => hna ⟨hau, haX⟩⟩
              · rintro ⟨⟨haw, haG⟩, hna⟩
                exact ⟨⟨haw, fun hau => hna (hau ▸ huX), haG⟩, fun ⟨_, haX⟩ => hna haX⟩
            obtain ⟨x, hx', y, hy', hm⟩ := hconn_uw (X.erase u) hX'sub hX'ne (hD'eq.symm ▸ hDne)
            exact ⟨x, (Finset.mem_erase.mp hx').2, y, hD'eq ▸ hy', hm⟩
        · by_cases hD1 : (G.erase w) \ X = {u}
          · have hvX : v ∈ X := by
              by_contra hvNX
              have hvD : v ∈ (G.erase w) \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, hvNX⟩
              rw [hD1, Finset.mem_singleton] at hvD; exact huv hvD.symm
            exact ⟨v, hvX, u, hD1.symm ▸ Finset.mem_singleton_self u, by rw [Finset.inter_comm]; exact hmuv⟩
          · have hX'sub : X ⊆ (G.erase u).erase w := fun a ha => by
              obtain ⟨haw, haG⟩ := Finset.mem_erase.mp (hXsub ha)
              exact Finset.mem_erase.mpr ⟨haw, Finset.mem_erase.mpr ⟨fun hau => huX (hau ▸ ha), haG⟩⟩
            have hD'eq : ((G.erase u).erase w) \ X = ((G.erase w) \ X).erase u := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
            have hD'ne : (((G.erase w) \ X).erase u).Nonempty := by
              obtain ⟨a, haD, hau⟩ : ∃ a ∈ (G.erase w) \ X, a ≠ u := by
                by_contra hno; push Not at hno
                have huD : u ∈ (G.erase w) \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huw, hu⟩, huX⟩
                exact hD1 (Finset.Subset.antisymm (fun a ha => Finset.mem_singleton.mpr (hno a ha))
                  (Finset.singleton_subset_iff.mpr huD))
              exact ⟨a, Finset.mem_erase.mpr ⟨hau, haD⟩⟩
            obtain ⟨x, hxX, y, hyD', hm⟩ := hconn_uw X hX'sub hXne (hD'eq.symm ▸ hD'ne)
            exact ⟨x, hxX, y, (Finset.mem_erase.mp (hD'eq ▸ hyD')).2, hm⟩
      exact degree_list_color_of_diff_list_noncut hle hw hv hvw.symm (by rw [Finset.inter_comm]; exact hmvw) hcw hcwv hconn_w

private lemma mod_succ_ne {i m : ℕ} (hi : i < m) (hm : 2 ≤ m) : (i + 1) % m ≠ i := by
  by_cases h : i + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

private lemma mod_pred_ne {i m : ℕ} (hi : i < m) (hm : 2 ≤ m) : (i + m - 1) % m ≠ i := by
  by_cases h : i = 0
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have : i + m - 1 = (i - 1) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_succ_ne_pred {i m : ℕ} (hi : i < m) (hm : 3 ≤ m) :
    (i + 1) % m ≠ (i + m - 1) % m := by
  by_cases h0 : i = 0
  · subst h0; rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hp : (i + m - 1) % m = i - 1 := by
      have : i + m - 1 = (i - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    by_cases h1 : i + 1 < m
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : i + 1 = m := by omega
      rw [this, Nat.mod_self]; omega

private lemma mod_pred_succ {i m : ℕ} (hi : i < m) (hm : 2 ≤ m) :
    ((i + m - 1) % m + 1) % m = i := by
  by_cases h0 : i = 0
  · subst h0; rw [Nat.zero_add]
    have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have hp : (i + m - 1) % m = i - 1 := by
      have : i + m - 1 = (i - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    have : i - 1 + 1 = i := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma mod_off_pos {j ix m : ℕ} (hj : j < m) (hix : ix < m) (hne : j ≠ ix) :
    1 ≤ (j + m - ix) % m := by
  by_cases h : ix < j
  · have : j + m - ix = (j - ix) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_add_ne_self {ix k m : ℕ} (hix : ix < m) (hk1 : 1 ≤ k) (hkm : k < m) :
    (ix + k) % m ≠ ix := by
  by_cases h : ix + k < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : ix + k = (ix + k - m) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_even_succ_parity {i m : ℕ} (hi : i < m) (heven : m % 2 = 0) :
    ((i + 1) % m) % 2 ≠ i % 2 := by
  by_cases h : i + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

/-- **Cyclic Ordering of Connected 2-Regular Graphs**:
Every connected 2-regular graph `B` (`3 ≤ B.card`) admits a cyclic enumeration `p : List _`
covering `B` without duplicates where adjacent blocks in `B` are cyclic neighbors in `p`. -/
private theorem conn_two_reg_cycle {n : ℕ} {B : Finset (Finset (Fin n))}
    (hBconn : Conn B) (h3 : 3 ≤ B.card)
    (h2reg : ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2) :
    ∃ p : List (Finset (Fin n)), p.Nodup ∧ p.toFinset = B ∧ p.length = B.card ∧
      ∀ i : ℕ, (hi : i < p.length) →
        (p[i] ∩ p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))).Nonempty := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hrB⟩ := hBne
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [h2reg r hrB]; omega : 0 < ((B.erase r).filter fun y => (r ∩ y).Nonempty).card)
  obtain ⟨hx0E, hrx0⟩ := Finset.mem_filter.mp hx0
  obtain ⟨hx0ne, hx0B⟩ := Finset.mem_erase.mp hx0E
  let isPath (p : List (Finset (Fin n))) : Prop :=
    2 ≤ p.length ∧ p.Nodup ∧ (∀ u ∈ p, u ∈ B) ∧
    ∀ i : ℕ, (hi : i + 1 < p.length) → (p[i] ∩ p[i + 1]).Nonempty
  have hp0 : isPath [r, x0] := by
    refine ⟨by simp, by simp [hx0ne.symm], ?_, ?_⟩
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl; exact hrB; exact hx0B
    · intro i hi; simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hrx0
  have hext : ∀ m : ℕ, ∀ p : List (Finset (Fin n)), isPath p → B.card - p.length ≤ m →
      ∃ q : List (Finset (Fin n)), isPath q ∧ 3 ≤ q.length ∧
        ∀ hi : 0 < q.length, (q[q.length - 1]'(by omega) ∩ q[0]'hi).Nonempty := by
    intro m
    induction m with
    | zero =>
      intro p hp hm
      have hlen : p.length = B.card := by
        have hsub : p.toFinset ⊆ B := fun u hu => hp.2.2.1 u (List.mem_toFinset.mp hu)
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hp.2.1] at hc; omega
      have hto : p.toFinset = B := Finset.eq_of_subset_of_card_le
        (fun u hu => hp.2.2.1 u (List.mem_toFinset.mp hu))
        (by rw [List.toFinset_card_of_nodup hp.2.1, hlen])
      let last := p[p.length - 1]'(by have := hp.1; omega)
      let prev := p[p.length - 2]'(by have := hp.1; omega)
      have hlastB : last ∈ B := hp.2.2.1 last (List.getElem_mem _)
      have hprev_last : (prev ∩ last).Nonempty := by
        have := hp.2.2.2 (p.length - 2) (by have := hp.1; omega)
        have heq : p.length - 2 + 1 = p.length - 1 := by have := hp.1; omega
        simpa [prev, last, heq] using this
      have hprev_ne : prev ≠ last := fun h => by
        have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨p.length - 2, by have := hp.1; omega⟩)
          (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) h
        have := congrArg Fin.val hnd; dsimp only at this; have := hp.1; omega
      have hNcard : (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card = 1 := by
        have hpm : prev ∈ (B.erase last).filter fun y => (last ∩ y).Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hprev_ne, hp.2.2.1 prev (List.getElem_mem _)⟩,
            by rw [Finset.inter_comm]; exact hprev_last⟩
        have h1 := Finset.card_erase_add_one hpm
        rw [h2reg last hlastB] at h1; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card)
      obtain ⟨hw_ne_prev, hwF⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwE, hlast_w⟩ := Finset.mem_filter.mp hwF
      obtain ⟨hw_ne_last, hwB⟩ := Finset.mem_erase.mp hwE
      have hwp : w ∈ p := List.mem_toFinset.mp (hto.symm ▸ hwB)
      obtain ⟨j, hj, hpw⟩ := List.getElem_of_mem hwp
      have hj0 : j = 0 := by
        by_contra hjne0
        have hj_lt : j < p.length - 2 := by
          by_contra hge
          have h1 : j = p.length - 2 ∨ j = p.length - 1 := by omega
          rcases h1 with rfl | rfl
          · exact hw_ne_prev hpw.symm
          · exact hw_ne_last hpw.symm
        have h3n : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _) ⊆
            (B.erase w).filter fun y => (w ∩ y).Nonempty := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
            · intro heq
              have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
              have := congrArg Fin.val hnd; dsimp only at this; omega
            · rw [← hpw, Finset.inter_comm]
              have hstep := hp.2.2.2 (j - 1) (by omega)
              have hidx : j - 1 + 1 = j := by omega
              simpa [hidx] using hstep
          · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
            · intro heq
              have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
              have := congrArg Fin.val hnd; dsimp only at this; omega
            · rw [← hpw]; exact hp.2.2.2 j (by omega)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_last.symm, hlastB⟩, by rw [Finset.inter_comm]; exact hlast_w⟩
        have hne12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun heq => by
          have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) heq
          have := congrArg Fin.val hnd; dsimp only at this; omega
        have hne13 : p[j - 1]'(by omega) ≠ last := fun heq => by
          have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
          have := congrArg Fin.val hnd; dsimp only at this; omega
        have hne23 : p[j + 1]'(by omega) ≠ last := fun heq => by
          have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
          have := congrArg Fin.val hnd; dsimp only at this; omega
        have hcard3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
              Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
        have hle := Finset.card_le_card h3n
        rw [hcard3, h2reg w hwB] at hle; omega
      subst hj0
      refine ⟨p, hp, by omega, fun _ => ?_⟩
      simpa [last, hpw] using hlast_w
    | succ m ih =>
      intro p hp hm
      let last := p[p.length - 1]'(by have := hp.1; omega)
      let prev := p[p.length - 2]'(by have := hp.1; omega)
      have hlastB : last ∈ B := hp.2.2.1 last (List.getElem_mem _)
      have hprev_last : (prev ∩ last).Nonempty := by
        have := hp.2.2.2 (p.length - 2) (by have := hp.1; omega)
        have heq : p.length - 2 + 1 = p.length - 1 := by have := hp.1; omega
        simpa [prev, last, heq] using this
      have hprev_ne : prev ≠ last := fun h => by
        have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨p.length - 2, by have := hp.1; omega⟩)
          (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) h
        have := congrArg Fin.val hnd; dsimp only at this; have := hp.1; omega
      have hNcard : (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card = 1 := by
        have hpm : prev ∈ (B.erase last).filter fun y => (last ∩ y).Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hprev_ne, hp.2.2.1 prev (List.getElem_mem _)⟩,
            by rw [Finset.inter_comm]; exact hprev_last⟩
        have h1 := Finset.card_erase_add_one hpm
        rw [h2reg last hlastB] at h1; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card)
      obtain ⟨hw_ne_prev, hwF⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwE, hlast_w⟩ := Finset.mem_filter.mp hwF
      obtain ⟨hw_ne_last, hwB⟩ := Finset.mem_erase.mp hwE
      by_cases hwp : w ∈ p
      · obtain ⟨j, hj, hpw⟩ := List.getElem_of_mem hwp
        have hj0 : j = 0 := by
          by_contra hjne0
          have hj_lt : j < p.length - 2 := by
            by_contra hge
            have h1 : j = p.length - 2 ∨ j = p.length - 1 := by omega
            rcases h1 with rfl | rfl
            · exact hw_ne_prev hpw.symm
            · exact hw_ne_last hpw.symm
          have h3n : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _) ⊆
              (B.erase w).filter fun y => (w ∩ y).Nonempty := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
              · intro heq
                have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
                have := congrArg Fin.val hnd; dsimp only at this; omega
              · rw [← hpw, Finset.inter_comm]
                have hstep := hp.2.2.2 (j - 1) (by omega)
                have hidx : j - 1 + 1 = j := by omega
                simpa [hidx] using hstep
            · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
              · intro heq
                have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
                have := congrArg Fin.val hnd; dsimp only at this; omega
              · rw [← hpw]; exact hp.2.2.2 j (by omega)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_last.symm, hlastB⟩, by rw [Finset.inter_comm]; exact hlast_w⟩
          have hne12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun heq => by
            have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) heq
            have := congrArg Fin.val hnd; dsimp only at this; omega
          have hne13 : p[j - 1]'(by omega) ≠ last := fun heq => by
            have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
            have := congrArg Fin.val hnd; dsimp only at this; omega
          have hne23 : p[j + 1]'(by omega) ≠ last := fun heq => by
            have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
            have := congrArg Fin.val hnd; dsimp only at this; omega
          have hcard3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
                Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
          have hle := Finset.card_le_card h3n
          rw [hcard3, h2reg w hwB] at hle; omega
        subst hj0
        have hp3 : 3 ≤ p.length := by
          by_contra hlt
          have hp2 : p.length = 2 := by have := hp.1; omega
          have hprev0 : prev = p[0]'hj := by dsimp only [prev]; congr 1; omega
          exact hw_ne_prev (hpw.symm.trans hprev0.symm)
        refine ⟨p, hp, hp3, fun _ => ?_⟩
        simpa [last, hpw] using hlast_w
      · have hp' : isPath (p ++ [w]) := by
          refine ⟨by simp; have := hp.1; omega, ?_, ?_, ?_⟩
          · rw [List.nodup_append]; exact ⟨hp.2.1, List.nodup_singleton w, fun a ha b hb => by simp at hb; subst hb; exact fun h => hwp (h ▸ ha)⟩
          · intro u hu; simp only [List.mem_append, List.mem_singleton] at hu
            rcases hu with h1 | rfl; exact hp.2.2.1 u h1; exact hwB
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < p.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hp.2.2.2 i hlt
            · have hi_eq : i = p.length - 1 := by omega
              subst hi_eq
              rw [List.getElem_append_left (by have := hp.1; omega)]
              have hidx : p.length - 1 + 1 = p.length := by have := hp.1; omega
              have hr : (p ++ [w])[p.length - 1 + 1]'(by simp; have := hp.1; omega) = w := by
                rw [List.getElem_append_right (by omega)]; simp [hidx]
              rw [hr]; exact hlast_w
        have hlen' : (p ++ [w]).length = p.length + 1 := by simp
        have hsub' : (p ++ [w]).toFinset ⊆ B := fun u hu => hp'.2.2.1 u (List.mem_toFinset.mp hu)
        have hcle := Finset.card_le_card hsub'
        rw [List.toFinset_card_of_nodup hp'.2.1, hlen'] at hcle
        exact ih (p ++ [w]) hp' (by omega)
  obtain ⟨q, hq, hq3, hwrap⟩ := hext B.card [r, x0] hp0 (by omega)
  have hqsub : q.toFinset ⊆ B := fun u hu => hq.2.2.1 u (List.mem_toFinset.mp hu)
  have hcyc : ∀ i : ℕ, (hi : i < q.length) →
      (q[i] ∩ q[(i + 1) % q.length]'(Nat.mod_lt _ (by omega))).Nonempty := by
    intro i hi
    by_cases hlast : i + 1 < q.length
    · have hmod : (i + 1) % q.length = i + 1 := Nat.mod_eq_of_lt hlast
      simpa [hmod] using hq.2.2.2 i hlast
    · have hi_eq : i = q.length - 1 := by omega
      subst hi_eq
      have hmod : (q.length - 1 + 1) % q.length = 0 := by
        have : q.length - 1 + 1 = q.length := by omega
        rw [this, Nat.mod_self]
      simpa [hmod] using hwrap (by omega)
  have hqeq : q.toFinset = B := by
    by_contra hne
    have hdiff : (B \ q.toFinset).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.Subset.antisymm hqsub hempty)
    have hqne : q.toFinset.Nonempty := ⟨q[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
    obtain ⟨u, huQ, y, hyD, huy⟩ := hBconn q.toFinset hqsub hqne hdiff
    obtain ⟨hyB, hyNQ⟩ := Finset.mem_sdiff.mp hyD
    obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem (List.mem_toFinset.mp huQ)
    let j1 := (i + 1) % q.length
    let j2 := (i + q.length - 1) % q.length
    have hj1 : j1 < q.length := Nat.mod_lt _ (by omega)
    have hj2 : j2 < q.length := Nat.mod_lt _ (by omega)
    have hj1_ne_i : j1 ≠ i := mod_succ_ne hi (by omega)
    have hj2_ne_i : j2 ≠ i := mod_pred_ne hi (by omega)
    have hj1_ne_j2 : j1 ≠ j2 := mod_succ_ne_pred hi hq3
    have hne1 : q[j1]'hj1 ≠ u := fun h => hj1_ne_i (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq.2.1) (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨i, hi⟩) (h.trans hqi.symm)))
    have hne2 : q[j2]'hj2 ≠ u := fun h => hj2_ne_i (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq.2.1) (a₁ := ⟨j2, hj2⟩) (a₂ := ⟨i, hi⟩) (h.trans hqi.symm)))
    have hne12 : q[j1]'hj1 ≠ q[j2]'hj2 := fun h => hj1_ne_j2 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq.2.1) (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j2, hj2⟩) h))
    have hne_y1 : y ≠ q[j1]'hj1 := fun h => hyNQ (h ▸ List.mem_toFinset.mpr (List.getElem_mem _))
    have hne_y2 : y ≠ q[j2]'hj2 := fun h => hyNQ (h ▸ List.mem_toFinset.mpr (List.getElem_mem _))
    have hne_yu : y ≠ u := fun h => hyNQ (h ▸ huQ)
    have hm1 : (u ∩ q[j1]'hj1).Nonempty := by rw [← hqi]; exact hcyc i hi
    have hm2 : (u ∩ q[j2]'hj2).Nonempty := by
      have hstep := hcyc j2 hj2
      have hmod : (j2 + 1) % q.length = i := mod_pred_succ hi (by omega)
      rw [← hqi, Finset.inter_comm]
      simpa [hmod] using hstep
    have h3n : ({q[j1]'hj1, q[j2]'hj2, y} : Finset _) ⊆ (B.erase u).filter fun z => (u ∩ z).Nonempty := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hq.2.2.1 _ (List.getElem_mem _)⟩, hm1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2, hq.2.2.1 _ (List.getElem_mem _)⟩, hm2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_yu, hyB⟩, huy⟩
    have hcard3 : ({q[j1]'hj1, q[j2]'hj2, y} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne_y1.symm]),
          Finset.card_insert_of_notMem (by simp [hne_y2.symm]), Finset.card_singleton]
    have hle := Finset.card_le_card h3n
    rw [hcard3, h2reg u (hqsub huQ)] at hle; omega
  refine ⟨q, hq.2.1, hqeq, ?_, hcyc⟩
  rw [← hqeq, List.toFinset_card_of_nodup hq.2.1]

/-- **Even-Cycle 2-Choosability**:
Every connected 2-regular graph `B` of even size `4 ≤ B.card` with `2 ≤ |L x|` for all `x ∈ B`
is `L`-list-colorable. -/
theorem even_cycle_degree_list_color {n : ℕ}
    {B : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hBconn : Conn B) (heven : Even B.card) (h4 : 4 ≤ B.card)
    (h2reg : ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)
    (hle : ∀ x ∈ B, 2 ≤ (L x).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ B, c u ∈ L u) ∧
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  obtain ⟨q, hq_nd, hq_to, hq_len, hq_cyc⟩ := conn_two_reg_cycle hBconn (by omega) h2reg
  have hm4 : 4 ≤ q.length := by omega
  have hq_pos : 0 < q.length := by omega
  have hq_ge2 : 2 ≤ q.length := by omega
  have hq_ge3 : 3 ≤ q.length := by omega
  have hadj_cyc : ∀ i j : ℕ, (hi : i < q.length) → (hj : j < q.length) → i ≠ j →
      (q[i] ∩ q[j]).Nonempty → j = (i + 1) % q.length ∨ i = (j + 1) % q.length := by
    intro i j hi hj hij hmeet
    by_contra hnot; push Not at hnot
    let j1 := (i + 1) % q.length
    let j2 := (i + q.length - 1) % q.length
    have hj1 : j1 < q.length := Nat.mod_lt _ hq_pos
    have hj2 : j2 < q.length := Nat.mod_lt _ hq_pos
    have hne_j_j1 : j ≠ j1 := hnot.1
    have hne_j_j2 : j ≠ j2 := by
      intro h; apply hnot.2
      have h1 : (j2 + 1) % q.length = i := mod_pred_succ hi hq_ge2
      rw [h, h1]
    have hj1_ne_i : j1 ≠ i := mod_succ_ne hi hq_ge2
    have hj2_ne_i : j2 ≠ i := mod_pred_ne hi hq_ge2
    have hj1_ne_j2 : j1 ≠ j2 := mod_succ_ne_pred hi hq_ge3
    have inj := List.nodup_iff_injective_getElem.mp hq_nd
    have hne1 : q[j1]'hj1 ≠ q[i]'hi := fun h => hj1_ne_i (congrArg Fin.val (inj (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨i, hi⟩) h))
    have hne2 : q[j2]'hj2 ≠ q[i]'hi := fun h => hj2_ne_i (congrArg Fin.val (inj (a₁ := ⟨j2, hj2⟩) (a₂ := ⟨i, hi⟩) h))
    have hne3 : q[j]'hj ≠ q[i]'hi := fun h => hij.symm (congrArg Fin.val (inj (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) h))
    have hne12 : q[j1]'hj1 ≠ q[j2]'hj2 := fun h => hj1_ne_j2 (congrArg Fin.val (inj (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j2, hj2⟩) h))
    have hne13 : q[j1]'hj1 ≠ q[j]'hj := fun h => hne_j_j1.symm (congrArg Fin.val (inj (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j, hj⟩) h))
    have hne23 : q[j2]'hj2 ≠ q[j]'hj := fun h => hne_j_j2.symm (congrArg Fin.val (inj (a₁ := ⟨j2, hj2⟩) (a₂ := ⟨j, hj⟩) h))
    have hqmem : ∀ k (hk : k < q.length), q[k]'hk ∈ B := fun k hk => hq_to ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
    have hm1 : (q[i]'hi ∩ q[j1]'hj1).Nonempty := hq_cyc i hi
    have hm2 : (q[i]'hi ∩ q[j2]'hj2).Nonempty := by
      have hstep := hq_cyc j2 hj2
      have hmod : (j2 + 1) % q.length = i := mod_pred_succ hi hq_ge2
      rw [Finset.inter_comm]; simpa [hmod] using hstep
    have h3n : ({q[j1]'hj1, q[j2]'hj2, q[j]'hj} : Finset _) ⊆ (B.erase (q[i]'hi)).filter fun z => (q[i]'hi ∩ z).Nonempty := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hqmem j1 hj1⟩, hm1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2, hqmem j2 hj2⟩, hm2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne3, hqmem j hj⟩, hmeet⟩
    have hcard3 : ({q[j1]'hj1, q[j2]'hj2, q[j]'hj} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hc := Finset.card_le_card h3n
    rw [hcard3, h2reg _ (hqmem i hi)] at hc; omega
  by_cases hdiff : ∃ i : ℕ, ∃ hi : i < q.length,
      L (q[i]'hi) ≠ L (q[(i + 1) % q.length]'(Nat.mod_lt _ hq_pos))
  · obtain ⟨i0, hi0, hneL⟩ := hdiff
    let j0 := (i0 + 1) % q.length
    have hj0 : j0 < q.length := Nat.mod_lt _ hq_pos
    have hex_c : ∃ x y : Finset (Fin n), ∃ ix iy : ℕ, ∃ hix : ix < q.length, ∃ hiy : iy < q.length,
        x = q[ix]'hix ∧ y = q[iy]'hiy ∧ ix ≠ iy ∧ (x ∩ y).Nonempty ∧
        (L x \ L y).Nonempty := by
      by_cases h1 : (L (q[i0]'hi0) \ L (q[j0]'hj0)).Nonempty
      · exact ⟨q[i0]'hi0, q[j0]'hj0, i0, j0, hi0, hj0, rfl, rfl, (mod_succ_ne hi0 hq_ge2).symm, hq_cyc i0 hi0, h1⟩
      · have hsub1 : L (q[i0]'hi0) ⊆ L (q[j0]'hj0) :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h1)
        have h2 : (L (q[j0]'hj0) \ L (q[i0]'hi0)).Nonempty := by
          by_contra hempty
          have hsub2 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
          exact hneL (Finset.Subset.antisymm hsub1 hsub2)
        exact ⟨q[j0]'hj0, q[i0]'hi0, j0, i0, hj0, hi0, rfl, rfl, mod_succ_ne hi0 hq_ge2,
          by rw [Finset.inter_comm]; exact hq_cyc i0 hi0, h2⟩
    obtain ⟨x, y, ix, iy, hix, hiy, rfl, rfl, hixy, hxy_meet, cx, hcxD⟩ := hex_c
    obtain ⟨hcx, hcy⟩ := Finset.mem_sdiff.mp hcxD
    have hxB : q[ix]'hix ∈ B := hq_to ▸ List.mem_toFinset.mpr (List.getElem_mem hix)
    have hyB : q[iy]'hiy ∈ B := hq_to ▸ List.mem_toFinset.mpr (List.getElem_mem hiy)
    have hxy_ne : q[ix]'hix ≠ q[iy]'hiy := fun h => hixy (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd) (a₁ := ⟨ix, hix⟩) (a₂ := ⟨iy, hiy⟩) h))
    have hconn_er : Conn (B.erase (q[ix]'hix)) := by
      intro X hXsub hXne hDne
      have hidx_step : ∀ k : ℕ, k + 1 < q.length →
          (q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) ∩
           q[(ix + k + 1) % q.length]'(Nat.mod_lt _ hq_pos)).Nonempty := by
        intro k _
        have hmod : ((ix + k) % q.length + 1) % q.length = (ix + k + 1) % q.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [hmod] using hq_cyc ((ix + k) % q.length) (Nat.mod_lt _ hq_pos)
      have hex_k : ∀ u ∈ B.erase (q[ix]'hix), ∃ k : ℕ, 1 ≤ k ∧ k < q.length ∧
          u = q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) := by
        intro u hu
        obtain ⟨hune, huB⟩ := Finset.mem_erase.mp hu
        have huQ : u ∈ q := List.mem_toFinset.mp (by rw [hq_to]; exact huB)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huQ
        have hjx : j ≠ ix := fun h => hune (by subst h; rfl)
        let k := (j + q.length - ix) % q.length
        refine ⟨k, mod_off_pos hj hix hjx, Nat.mod_lt _ hq_pos, ?_⟩
        · congr 1
          dsimp only [k]
          have h1 : ix + (j + q.length - ix) = j + q.length := by omega
          have hmod : (ix + (j + q.length - ix) % q.length) % q.length = j := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          exact hmod.symm
      by_contra hno; push Not at hno
      have hmem_er : ∀ k : ℕ, 1 ≤ k → k < q.length →
          q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) ∈ B.erase (q[ix]'hix) := by
        intro k hk1 hkm
        refine Finset.mem_erase.mpr ⟨?_, by rw [← hq_to]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
        intro heq
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
          (a₁ := ⟨(ix + k) % q.length, Nat.mod_lt _ hq_pos⟩) (a₂ := ⟨ix, hix⟩) heq)
        exact mod_add_ne_self hix hk1 hkm hidx
      have hconst : ∀ k : ℕ, 1 ≤ k → k < q.length →
          (q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) ∈ X ↔
           q[(ix + 1) % q.length]'(Nat.mod_lt _ hq_pos) ∈ X) := by
        intro k hk1 hkm
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; rfl
          · have hprev := ih (by omega) (by omega)
            have hstep := hidx_step k (by omega)
            have h1 := hmem_er k (by omega) (by omega)
            have h2 := hmem_er (k + 1) (by omega) hkm
            constructor
            · intro h2X; rw [← hprev]; by_contra h1NX
              exact hstep.ne_empty (by rw [Finset.inter_comm]; exact hno _ h2X _ (Finset.mem_sdiff.mpr ⟨h1, h1NX⟩))
            · intro h1X; rw [← hprev] at h1X; by_contra h2NX
              exact hstep.ne_empty (hno _ h1X _ (Finset.mem_sdiff.mpr ⟨h2, h2NX⟩))
      obtain ⟨x0, hx0X⟩ := hXne; obtain ⟨d0, hd0D⟩ := hDne
      obtain ⟨kx, hkx1, hkxm, rfl⟩ := hex_k x0 (hXsub hx0X)
      obtain ⟨kd, hkd1, hkdm, rfl⟩ := hex_k d0 (Finset.mem_sdiff.mp hd0D).1
      have h1 := (hconst kx hkx1 hkxm).mp hx0X
      have h2 := (hconst kd hkd1 hkdm).mpr h1
      exact (Finset.mem_sdiff.mp hd0D).2 h2
    have hdeg_le : ∀ u ∈ B, ((B.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card := fun u hu => by
      rw [h2reg u hu]; exact hle u hu
    exact degree_list_color_of_diff_list_noncut hdeg_le hxB hyB hxy_ne hxy_meet hcx hcy hconn_er
  · push Not at hdiff
    have hall_eq : ∀ i : ℕ, (hi : i < q.length) → L (q[i]'hi) = L (q[0]'hq_pos) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hstep := hdiff i (by omega)
        have hmod : (i + 1) % q.length = i + 1 := Nat.mod_eq_of_lt hi
        have hstep' : L (q[i]'(by omega)) = L (q[i + 1]'hi) := by simpa [hmod] using hstep
        exact hstep'.symm.trans (ih (by omega))
    have hL0_ge2 : 2 ≤ (L (q[0]'hq_pos)).card := hle _ (by rw [← hq_to]; exact List.mem_toFinset.mpr (List.getElem_mem _))
    obtain ⟨c0, hc0, c1, hc1, hc01⟩ := Finset.one_lt_card.mp (by omega : 1 < (L (q[0]'hq_pos)).card)
    have hidx_of : ∀ u ∈ B, ∃ i : ℕ, ∃ hi : i < q.length, q[i]'hi = u := fun u hu =>
      List.getElem_of_mem (List.mem_toFinset.mp (by rw [hq_to]; exact hu))
    let c (u : Finset (Fin n)) : Fin n :=
      if h : u ∈ B then
        if (hidx_of u h).choose % 2 = 0 then c0 else c1
      else c0
    have hc_idx : ∀ i (hi : i < q.length), c (q[i]'hi) = if i % 2 = 0 then c0 else c1 := by
      intro i hi
      have hmem : q[i]'hi ∈ B := by rw [← hq_to]; exact List.mem_toFinset.mpr (List.getElem_mem hi)
      dsimp only [c]; rw [dif_pos hmem]
      have heq : (hidx_of (q[i]'hi) hmem).choose = i := by
        have hspec := (hidx_of (q[i]'hi) hmem).choose_spec
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
          (a₁ := ⟨(hidx_of (q[i]'hi) hmem).choose, hspec.choose⟩) (a₂ := ⟨i, hi⟩) hspec.choose_spec)
      rw [heq]
    refine ⟨c, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := hidx_of u hu
      rw [hc_idx i hi, hall_eq i hi]
      split_ifs <;> assumption
    · intro u hu v hv huv hmeet
      obtain ⟨i, hi, rfl⟩ := hidx_of u hu
      obtain ⟨j, hj, rfl⟩ := hidx_of v hv
      have hij : i ≠ j := fun h => huv (by subst h; rfl)
      rw [hc_idx i hi, hc_idx j hj]
      have hmod2 : q.length % 2 = 0 := by rw [hq_len]; exact Nat.even_iff.mp heven
      rcases hadj_cyc i j hi hj hij hmeet with rfl | rfl
      · have hpar : ((i + 1) % q.length) % 2 ≠ i % 2 := mod_even_succ_parity hi hmod2
        split_ifs with h1 h2
        · exfalso; exact hpar (h2.trans h1.symm)
        · exact hc01
        · exact hc01.symm
        · exfalso; omega
      · have hpar : ((j + 1) % q.length) % 2 ≠ j % 2 := mod_even_succ_parity hj hmod2
        split_ifs with h1 h2
        · exfalso; exact hpar (h1.trans h2.symm)
        · exact hc01
        · exact hc01.symm
        · exfalso; omega

/-- Hall's Marriage Theorem SDR coloring on any subset `C`: if every `S ⊆ C` has
`S.card ≤ (S.biUnion L).card`, then `C` has an injective `L`-list-coloring (hence proper!). -/
theorem hall_indep_cover_list_color {n : ℕ} (hn : 0 < n)
    {C : Finset (Finset (Fin n))}
    {L : Finset (Fin n) → Finset (Fin n)}
    (F : Finset (Finset (Finset (Fin n))))
    (hcov : C ⊆ F.biUnion id)
    (hind : ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty)
    (hhall : ∀ S ⊆ F, S.card ≤ (S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v).card) :
    ∃ cC : Finset (Fin n) → Fin n,
      (∀ u ∈ C, cC u ∈ L u) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v) := by
  classical
  let avail (I : Finset (Finset (Fin n))) : Finset (Fin n) :=
    Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v
  have hsub : ∀ s : Finset F, s.card ≤ (s.biUnion fun I : F => avail I.1).card := by
    intro s
    have h1 : (s.image Subtype.val).card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have h2 : (s.image Subtype.val).biUnion avail = s.biUnion fun I : F => avail I.1 := by
      ext x; simp
    rw [← h1, ← h2]
    exact hhall (s.image Subtype.val) (fun I hI => by obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI; exact J.2)
  obtain ⟨f, hfinj, hfl⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun I : F => avail I.1)).mp hsub
  refine ⟨fun u => if h : ∃ I ∈ F, u ∈ I then f ⟨h.choose, h.choose_spec.1⟩ else ⟨0, hn⟩, ?_, ?_⟩
  · intro u hu
    have hex : ∃ I ∈ F, u ∈ I := by
      obtain ⟨I, hIF, huI⟩ := Finset.mem_biUnion.mp (hcov hu)
      exact ⟨I, hIF, huI⟩
    dsimp only; rw [dif_pos hex]
    have hm := hfl ⟨hex.choose, hex.choose_spec.1⟩
    exact (Finset.mem_filter.mp hm).2 u hex.choose_spec.2
  · intro u hu v hv huv hmt heq
    have hexu : ∃ I ∈ F, u ∈ I := by
      obtain ⟨I, hIF, huI⟩ := Finset.mem_biUnion.mp (hcov hu); exact ⟨I, hIF, huI⟩
    have hexv : ∃ I ∈ F, v ∈ I := by
      obtain ⟨I, hIF, hvI⟩ := Finset.mem_biUnion.mp (hcov hv); exact ⟨I, hIF, hvI⟩
    dsimp only at heq; rw [dif_pos hexu, dif_pos hexv] at heq
    have hIeq : hexu.choose = hexv.choose := congrArg Subtype.val (hfinj heq)
    have hvI : v ∈ hexu.choose := hIeq ▸ hexv.choose_spec.2
    exact hind hexu.choose hexu.choose_spec.1 u hexu.choose_spec.2 v hvI huv hmt

theorem multi_component_pair_hall_ert_list_color {n : ℕ} (hn : 0 < n)
    {R : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hcomp : ∀ C ⊆ R, C.Nonempty → Conn C → (∀ x ∈ C, ∀ y ∈ R \ C, Disjoint x y) →
      (∃ F : Finset (Finset (Finset (Fin n))), C ⊆ F.biUnion id ∧
        (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
        ∀ S ⊆ F, S.card ≤ (S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v).card) ∨
      ((∀ u ∈ C, ((C.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card) ∧
        ((∃ y ∈ C, ((C.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card) ∨
         (∃ x ∈ C, ∃ y ∈ C, (x ∩ y).Nonempty ∧ (L x \ L y).Nonempty ∧ Conn (C.erase x)) ∨
         (∃ B ⊆ C, B.Nonempty ∧ Conn B ∧
           ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ Disjoint u w ∧
             Conn ((B.erase u).erase w) ∧ Conn (B.erase v)) ∨
         (∃ B ⊆ C, 4 ≤ B.card ∧ Even B.card ∧ Conn B ∧
           ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2))) ∨
      (∃ cC : Finset (Fin n) → Fin n,
        (∀ u ∈ C, cC u ∈ L u) ∧
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v))) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ R, c u ∈ L u) ∧
      (∀ u ∈ R, ∀ v ∈ R, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  have hind : ∀ m : ℕ, ∀ G : Finset (Finset (Fin n)), G.card ≤ m →
      (∀ C ⊆ G, C.Nonempty → Conn C → (∀ x ∈ C, ∀ y ∈ G \ C, Disjoint x y) →
        (∃ F : Finset (Finset (Finset (Fin n))), C ⊆ F.biUnion id ∧
          (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
          ∀ S ⊆ F, S.card ≤ (S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v).card) ∨
        ((∀ u ∈ C, ((C.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card) ∧
          ((∃ y ∈ C, ((C.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card) ∨
           (∃ x ∈ C, ∃ y ∈ C, (x ∩ y).Nonempty ∧ (L x \ L y).Nonempty ∧ Conn (C.erase x)) ∨
           (∃ B ⊆ C, B.Nonempty ∧ Conn B ∧
             ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ Disjoint u w ∧
               Conn ((B.erase u).erase w) ∧ Conn (B.erase v)) ∨
           (∃ B ⊆ C, 4 ≤ B.card ∧ Even B.card ∧ Conn B ∧
             ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2))) ∨
        (∃ cC : Finset (Fin n) → Fin n,
          (∀ u ∈ C, cC u ∈ L u) ∧
          (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v))) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ G, c u ∈ L u) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
    intro m
    induction m with
    | zero =>
      intro G hm _
      have hG0 : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      subst hG0
      exact ⟨fun _ => ⟨0, hn⟩, fun u hu => (Finset.notMem_empty u hu).elim,
        fun u hu => (Finset.notMem_empty u hu).elim⟩
    | succ m ih =>
      intro G hm hcompG
      by_cases hG0 : G = ∅
      · subst hG0
        exact ⟨fun _ => ⟨0, hn⟩, fun u hu => (Finset.notMem_empty u hu).elim,
          fun u hu => (Finset.notMem_empty u hu).elim⟩
      · obtain ⟨r, hrG⟩ := Finset.nonempty_iff_ne_empty.mpr hG0
        let C := reachS G {r} G.card
        have hCsub : C ⊆ G := reachS_sub (Finset.singleton_subset_iff.mpr hrG) G.card
        have hrC : r ∈ C := reachS_base_sub G.card (Finset.mem_singleton_self r)
        have hCne : C.Nonempty := ⟨r, hrC⟩
        have hCfix : reachS G {r} (G.card + 1) = C := by
          have hstep : ∀ k, reachS G {r} (k + 1) = reachS G {r} k →
              ∀ t, reachS G {r} (k + t) = reachS G {r} k := by
            intro k hk t
            induction t with
            | zero => rfl
            | succ t iht =>
              have h1 : reachS G {r} (k + (t + 1)) =
                  reachS G {r} (k + t) ∪ G.filter fun u => ∃ v ∈ reachS G {r} (k + t), (u ∩ v).Nonempty := rfl
              rw [h1, iht]; exact hk
          have hex : ∃ k ≤ G.card, reachS G {r} (k + 1) = reachS G {r} k := by
            by_contra hno; push Not at hno
            have hgrow : ∀ k ≤ G.card + 1, k + 1 ≤ (reachS G {r} k).card := by
              intro k hk
              induction k with
              | zero => simp [reachS]
              | succ k ihk =>
                have hne := hno k (by omega)
                have hlt : (reachS G {r} k).card < (reachS G {r} (k + 1)).card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨reachS_mono k, fun h => hne h.symm⟩)
                have := ihk (by omega); omega
            have h1 := hgrow G.card (by omega)
            have h2 := Finset.card_le_card (reachS_sub (Finset.singleton_subset_iff.mpr hrG) G.card)
            omega
          obtain ⟨k, hk, hfix⟩ := hex
          have h1 := hstep k hfix (G.card + 1 - k)
          have h2 := hstep k hfix (G.card - k)
          have ha : k + (G.card + 1 - k) = G.card + 1 := by omega
          have hb : k + (G.card - k) = G.card := by omega
          rw [ha] at h1; rw [hb] at h2; exact h1.trans h2.symm
        have hCsep : ∀ x ∈ C, ∀ y ∈ G \ C, Disjoint x y := by
          intro x hx y hy
          obtain ⟨hyG, hyNC⟩ := Finset.mem_sdiff.mp hy
          refine Finset.disjoint_iff_inter_eq_empty.mpr ?_
          by_contra hne
          have hmt : (y ∩ x).Nonempty := by rw [Finset.inter_comm]; exact Finset.nonempty_iff_ne_empty.mpr hne
          exact hyNC (hCfix ▸ reachS_step_mem hyG hx hmt)
        have hCconn : Conn C := by
          intro X hXsub hXne hDne
          have hreach_C : ∀ k, ∀ u ∈ reachS G {r} k, u ∈ reachS C {r} k := by
            intro k
            induction k with
            | zero => intro u hu; exact hu
            | succ k ih =>
              intro u hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact reachS_mono k (ih u h1)
              · obtain ⟨huG, v, hvR, huv⟩ := Finset.mem_filter.mp h2
                have huC : u ∈ C := by
                  by_contra huNC
                  have hvC : v ∈ C := by
                    have hstep : ∀ t, reachS G {r} t ⊆ C := by
                      intro t
                      by_cases ht : t ≤ G.card
                      · have : ∀ a b, a ≤ b → reachS G {r} a ⊆ reachS G {r} b := fun a b hab => by
                          induction hab with
                          | refl => exact Finset.Subset.rfl
                          | step _ ihs => exact ihs.trans (reachS_mono _)
                        exact this t G.card ht
                      · have hfix_all : ∀ s, reachS G {r} (G.card + s) = C := by
                          intro s
                          induction s with
                          | zero => rfl
                          | succ s ihs =>
                            have h1 : reachS G {r} (G.card + (s + 1)) =
                                reachS G {r} (G.card + s) ∪ G.filter fun w => ∃ z ∈ reachS G {r} (G.card + s), (w ∩ z).Nonempty := rfl
                            rw [h1, ihs]; exact hCfix
                        have heq : t = G.card + (t - G.card) := by omega
                        rw [heq, hfix_all]
                    exact hstep k hvR
                  have hdisj := hCsep v hvC u (Finset.mem_sdiff.mpr ⟨huG, huNC⟩)
                  exact huv.ne_empty (by rw [Finset.inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp hdisj)
                exact reachS_step_mem huC (ih v hvR) huv
          have hcross : ∀ A D : Finset (Finset (Fin n)), A ⊆ C → D = C \ A → r ∈ A → D.Nonempty →
              ∃ a ∈ A, ∃ b ∈ D, (a ∩ b).Nonempty := by
            intro A D hA hD hrA hDne'
            by_contra hno; push Not at hno
            have hstep : ∀ k, reachS C {r} k ⊆ A := by
              intro k
              induction k with
              | zero => exact Finset.singleton_subset_iff.mpr hrA
              | succ k ih =>
                intro u hu
                rcases Finset.mem_union.mp hu with h1 | h2
                · exact ih h1
                · obtain ⟨huC, v, hvR, huv⟩ := Finset.mem_filter.mp h2
                  by_contra huNA
                  have huD : u ∈ D := by rw [hD]; exact Finset.mem_sdiff.mpr ⟨huC, huNA⟩
                  exact huv.ne_empty (by rw [Finset.inter_comm]; exact hno v (ih hvR) u huD)
            obtain ⟨d, hdD⟩ := hDne'
            have hdC : d ∈ C := by rw [hD] at hdD; exact (Finset.mem_sdiff.mp hdD).1
            have hdA : d ∈ A := hstep G.card (hreach_C G.card d hdC)
            rw [hD] at hdD; exact (Finset.mem_sdiff.mp hdD).2 hdA
          by_cases hrX : r ∈ X
          · exact hcross X (C \ X) hXsub rfl hrX hDne
          · have hrD : r ∈ C \ X := Finset.mem_sdiff.mpr ⟨hrC, hrX⟩
            have hXeq : X = C \ (C \ X) := by
              ext u; simp only [Finset.mem_sdiff]
              exact ⟨fun h => ⟨hXsub h, fun ⟨_, hn⟩ => hn h⟩, fun ⟨hu, hn⟩ => by by_contra h; exact hn ⟨hu, h⟩⟩
            obtain ⟨d, hdD, x, hxX, hm⟩ := hcross (C \ X) X Finset.sdiff_subset hXeq hrD hXne
            exact ⟨x, hxX, d, hdD, by rw [Finset.inter_comm]; exact hm⟩
        have hcC_ex : ∃ cC : Finset (Fin n) → Fin n,
            (∀ u ∈ C, cC u ∈ L u) ∧
            (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v) := by
          rcases hcompG C hCsub hCne hCconn hCsep with ⟨F, hcovF, hindF, hhallF⟩ | ⟨hleC, hert⟩ | hdirect
          · exact hall_indep_cover_list_color hn F hcovF hindF hhallF
          · rcases hert with
              ⟨y, hyC, hlt⟩ | ⟨x, hxC, y, hyC, hxy_mt, hdiffL, hconn_x⟩ |
              ⟨B, hBC, hBne, hBconn, u, huB, v, hvB, w, hwB, hmuv, hmvw, hduw, hconn_uw, hconn_v⟩ |
              ⟨B, hBC, hB4, hBeven, hBconn, hB2reg⟩
            · exact connected_one_slack_list_color hyC hCconn hleC hlt
            · obtain ⟨cx, hcxD⟩ := hdiffL
              obtain ⟨hcx, hcy⟩ := Finset.mem_sdiff.mp hcxD
              have hxy_ne : x ≠ y := fun h => hcy (h ▸ hcx)
              exact degree_list_color_of_diff_list_noncut hleC hxC hyC hxy_ne hxy_mt hcx hcy hconn_x
            · refine peel_connected_onto_subgraph hBC hBne hBconn hCconn hleC fun L' hleB => ?_
              have huw : u ≠ w := fun h => by
                have hne : u.Nonempty := hmuv.mono Finset.inter_subset_left
                exact hne.ne_empty (by simpa [h] using Finset.disjoint_iff_inter_eq_empty.mp hduw)
              have huv : u ≠ v := fun h => by
                rw [h] at hduw; exact hmvw.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw)
              have hvw : v ≠ w := fun h => by
                rw [← h] at hduw; exact hmuv.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw)
              exact degree_list_color_of_cherry_2conn hleB huB hvB hwB huv hvw huw hmuv hmvw hduw hconn_uw hconn_v
            · refine peel_connected_onto_subgraph hBC (Finset.card_pos.mp (by omega)) hBconn hCconn hleC fun L' hleB => ?_
              exact even_cycle_degree_list_color hBconn hBeven hB4 hB2reg (fun x hx => by
                have := hleB x hx; rw [hB2reg x hx] at this; exact this)
          · exact hdirect
        obtain ⟨cC, hcCL, hcCp⟩ := hcC_ex
        let G' := G \ C
        have hG'card : G'.card ≤ m := by
          dsimp only [G']
          have hadd := Finset.card_sdiff_add_card_eq_card hCsub
          have hpos := Finset.card_pos.mpr hCne
          omega
        obtain ⟨cRest, hcRL, hcRp⟩ := ih G' hG'card (by
          intro D hDG' hDne hDconn hDsep
          refine hcompG D (hDG'.trans Finset.sdiff_subset) hDne hDconn fun x hx y hy => ?_
          obtain ⟨hyG, hyND⟩ := Finset.mem_sdiff.mp hy
          by_cases hyC : y ∈ C
          · exact (hCsep y hyC x (hDG' hx)).symm
          · exact hDsep x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyG, hyC⟩, hyND⟩))
        refine ⟨fun u => if u ∈ C then cC u else cRest u, ?_, ?_⟩
        · intro u hu; dsimp only
          by_cases huC : u ∈ C
          · rw [if_pos huC]; exact hcCL u huC
          · rw [if_neg huC]; exact hcRL u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)
        · intro u hu v hv huv hmeet; dsimp only
          by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
          · rw [if_pos huC, if_pos hvC]; exact hcCp u huC v hvC huv hmeet
          · exfalso; exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hCsep u huC v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)))
          · exfalso; exact hmeet.ne_empty (by rw [Finset.inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp (hCsep v hvC u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)))
          · rw [if_neg huC, if_neg hvC]; exact hcRp u (Finset.mem_sdiff.mpr ⟨hu, huC⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩) huv hmeet
  exact hind R.card R le_rfl hcomp

end E19ERTWave15

namespace E19VizingWave17

open Finset

private def isProper {n k : ℕ} (E : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin k) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

private def usedAt {n k : ℕ} (E : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin k)
    (v : Fin n) : Finset (Fin k) :=
  (E.filter (v ∈ ·)).image c

private def freeAt {n k : ℕ} (E : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin k)
    (v : Fin n) : Finset (Fin k) :=
  Finset.univ \ usedAt E c v

private lemma mem_freeAt_iff {n k : ℕ} {E : Finset (Finset (Fin n))} {c : Finset (Fin n) → Fin k}
    {v : Fin n} {γ : Fin k} :
    γ ∈ freeAt E c v ↔ ∀ e ∈ E, v ∈ e → c e ≠ γ := by
  simp only [freeAt, usedAt, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, not_exists, not_and]
  exact ⟨fun h e he hv hce => h e ⟨he, hv⟩ hce, fun h e ⟨he, hv⟩ hce => h e he hv hce⟩

private lemma freeAt_nonempty {n k : ℕ} {E : Finset (Finset (Fin n))} {c : Finset (Fin n) → Fin k}
    {v : Fin n} (hdeg : (E.filter (v ∈ ·)).card + 1 ≤ k) :
    (freeAt E c v).Nonempty := by
  have hlt : (usedAt E c v).card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : (usedAt E c v).card ≤ (E.filter (v ∈ ·)).card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.sdiff_nonempty.mpr (fun hsub => by
    have := Finset.card_le_card hsub; omega)

private lemma unique_edge_of_color {n k : ℕ} {E : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → Fin k} (hprop : isProper E c) {v : Fin n} {a b : Finset (Fin n)}
    (ha : a ∈ E) (hb : b ∈ E) (hva : v ∈ a) (hvb : v ∈ b) (hcol : c a = c b) : a = b := by
  by_contra hne
  exact hprop a ha b hb hne ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩ hcol

private lemma pair_eq_of_mem {n : ℕ} {e : Finset (Fin n)} (h2 : e.card = 2) {u : Fin n} (hu : u ∈ e) :
    ∃ v : Fin n, u ≠ v ∧ e = ({u, v} : Finset (Fin n)) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
  rcases Finset.mem_insert.mp hu with rfl | hb
  · exact ⟨b, hab, rfl⟩
  · have hbu : u = b := Finset.mem_singleton.mp hb
    subst hbu
    exact ⟨a, hab.symm, Finset.pair_comm a u⟩

-- ============================================================================
-- Part 1: Degree <= 2 component has at most 2 vertices of degree <= 1
-- ============================================================================

private lemma walk_exists_crossing {V : Type*} {G : SimpleGraph V} {S : List V}
    {w u : V} (p : G.Walk w u) (hw : w ∉ S) (hu : u ∈ S) :
    ∃ a b : V, G.Adj a b ∧ a ∉ S ∧ b ∈ S := by
  induction p with
  | nil => exact absurd hu hw
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact ⟨x, y, hxy, hw, hy⟩
    · exact ih hy hu

private lemma path_start_has_adj_in_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (huv : u ≠ v) :
    ∃ x ∈ p.support, G.Adj u x := by
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ y _ huy q =>
    exact ⟨y, by simp [SimpleGraph.Walk.support_cons], huy⟩

private lemma path_end_has_adj_in_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (huv : u ≠ v) :
    ∃ x ∈ p.support, G.Adj v x := by
  obtain ⟨x, hx, hadj⟩ := path_start_has_adj_in_support p.reverse huv.symm
  exact ⟨x, by simpa [SimpleGraph.Walk.support_reverse] using hx, hadj⟩

private lemma path_interior_two_adjs {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∃ x y : V, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj z x ∧ G.Adj z y := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzu
  | @cons a b c hab q ih =>
    have hnodup : (a :: q.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
    have ha_not_q : a ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := hp.of_cons
    have hz_q : z ∈ q.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      exact hz.resolve_left hzu
    by_cases hzb : z = b
    · subst hzb
      obtain ⟨y, hy, hzy⟩ := path_start_has_adj_in_support q hzv
      refine ⟨a, y, fun hay => ha_not_q (hay ▸ hy), ?_, ?_, hab.symm, hzy⟩
      · simp [SimpleGraph.Walk.support_cons]
      · simp [SimpleGraph.Walk.support_cons, hy]
    · obtain ⟨x, y, hxy, hx, hy, hzx, hzy⟩ := ih hq_path hz_q hzb hzv
      exact ⟨x, y, hxy, by simp [SimpleGraph.Walk.support_cons, hx],
        by simp [SimpleGraph.Walk.support_cons, hy], hzx, hzy⟩

private lemma comp_at_most_two_deg_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s u v w : Fin n}
    (hdeg2 : ∀ x : Fin n, G.Reachable s x → (Finset.univ.filter (G.Adj x ·)).card ≤ 2)
    (hu : G.Reachable s u) (hv : G.Reachable s v) (hw : G.Reachable s w)
    (hdu : (Finset.univ.filter (G.Adj u ·)).card ≤ 1)
    (hdv : (Finset.univ.filter (G.Adj v ·)).card ≤ 1)
    (hdw : (Finset.univ.filter (G.Adj w ·)).card ≤ 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : False := by
  have huv_r : G.Reachable u v := hu.symm.trans hv
  obtain ⟨P, hP⟩ := huv_r.exists_isPath
  by_cases hwP : w ∈ P.support
  · obtain ⟨x, y, hxy, _, _, hwx, hwy⟩ := path_interior_two_adjs P hP hwP huw.symm hvw.symm
    have h2 : 2 ≤ (Finset.univ.filter (G.Adj w ·)).card := by
      calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hxy).symm
        _ ≤ (Finset.univ.filter (G.Adj w ·)).card := Finset.card_le_card (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [Finset.mem_filter]
            rcases ht with rfl | rfl
            · exact ⟨Finset.mem_univ _, hwx⟩
            · exact ⟨Finset.mem_univ _, hwy⟩)
    omega
  · have hwu_r : G.Reachable w u := hw.symm.trans hu
    obtain ⟨Q, _hQ⟩ := hwu_r.exists_isPath
    have hu_in_P : u ∈ P.support := SimpleGraph.Walk.start_mem_support P
    obtain ⟨a, b, hab, haP, hbP⟩ := walk_exists_crossing Q hwP hu_in_P
    by_cases hbu : b = u
    · subst hbu
      obtain ⟨x, hxP, hux⟩ := path_start_has_adj_in_support P huv
      have hax : a ≠ x := fun h => haP (h ▸ hxP)
      have h2 : 2 ≤ (Finset.univ.filter (G.Adj b ·)).card := by
        calc 2 = ({a, x} : Finset (Fin n)).card := (Finset.card_pair hax).symm
          _ ≤ (Finset.univ.filter (G.Adj b ·)).card := Finset.card_le_card (fun t ht => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rw [Finset.mem_filter]
              rcases ht with rfl | rfl
              · exact ⟨Finset.mem_univ _, hab.symm⟩
              · exact ⟨Finset.mem_univ _, hux⟩)
      omega
    · by_cases hbv : b = v
      · subst hbv
        obtain ⟨x, hxP, hvx⟩ := path_end_has_adj_in_support P huv
        have hax : a ≠ x := fun h => haP (h ▸ hxP)
        have h2 : 2 ≤ (Finset.univ.filter (G.Adj b ·)).card := by
          calc 2 = ({a, x} : Finset (Fin n)).card := (Finset.card_pair hax).symm
            _ ≤ (Finset.univ.filter (G.Adj b ·)).card := Finset.card_le_card (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rw [Finset.mem_filter]
                rcases ht with rfl | rfl
                · exact ⟨Finset.mem_univ _, hab.symm⟩
                · exact ⟨Finset.mem_univ _, hvx⟩)
        omega
      · obtain ⟨x, y, hxy, hxP, hyP, hbx, hby⟩ := path_interior_two_adjs P hP hbP hbu hbv
        have hax : a ≠ x := fun h => haP (h ▸ hxP)
        have hay : a ≠ y := fun h => haP (h ▸ hyP)
        have hb_reach : G.Reachable s b := by
          have hub : G.Reachable u b :=
            SimpleGraph.Reachable.trans (SimpleGraph.Reachable.refl u)
              ⟨P.takeUntil b hbP⟩
          exact hu.trans hub
        have hdb := hdeg2 b hb_reach
        have h3 : 3 ≤ (Finset.univ.filter (G.Adj b ·)).card := by
          have hcard3 : ({a, x, y} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
            simp [hax, hay]
          calc 3 = ({a, x, y} : Finset (Fin n)).card := hcard3.symm
            _ ≤ (Finset.univ.filter (G.Adj b ·)).card := Finset.card_le_card (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rw [Finset.mem_filter]
                rcases ht with rfl | rfl | rfl
                · exact ⟨Finset.mem_univ _, hab.symm⟩
                · exact ⟨Finset.mem_univ _, hbx⟩
                · exact ⟨Finset.mem_univ _, hby⟩)
        omega

-- ============================================================================
-- Part 2: Kempe (α, β)-chain graph & component swap
-- ============================================================================

private def kempeGraph {n k : ℕ} (E : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin k)
    (α β : Fin k) : SimpleGraph (Fin n) :=
  { Adj := fun u v => u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ E ∧ (c {u, v} = α ∨ c {u, v} = β)
    symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2.1, by rw [Finset.pair_comm]; exact h.2.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

private lemma kempe_deg_le_two {n k : ℕ} {E : Finset (Finset (Fin n))} {c : Finset (Fin n) → Fin k}
    (hprop : isProper E c) (α β : Fin k) (v : Fin n) [DecidableRel (kempeGraph E c α β).Adj] :
    (Finset.univ.filter ((kempeGraph E c α β).Adj v ·)).card ≤ 2 := by
  let S := Finset.univ.filter ((kempeGraph E c α β).Adj v ·)
  have hinj : Set.InjOn (fun w => c {v, w}) (S : Set (Fin n)) := by
    intro w1 hw1 w2 hw2 hceq
    have h1 : v ≠ w1 ∧ ({v, w1} : Finset (Fin n)) ∈ E ∧ (c {v, w1} = α ∨ c {v, w1} = β) :=
      (Finset.mem_filter.mp hw1).2
    have h2 : v ≠ w2 ∧ ({v, w2} : Finset (Fin n)) ∈ E ∧ (c {v, w2} = α ∨ c {v, w2} = β) :=
      (Finset.mem_filter.mp hw2).2
    have heq := unique_edge_of_color hprop (v := v) h1.2.1 h2.2.1 (by simp) (by simp) hceq
    have hw1_in : w1 ∈ ({v, w2} : Finset (Fin n)) := heq ▸ by simp
    rcases Finset.mem_insert.mp hw1_in with hvw1 | hww
    · exact absurd hvw1.symm h1.1
    · exact Finset.mem_singleton.mp hww
  have hsub : S.image (fun w => c {v, w}) ⊆ {α, β} := by
    intro γ hγ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
    have h1 : v ≠ w ∧ ({v, w} : Finset (Fin n)) ∈ E ∧ (c {v, w} = α ∨ c {v, w} = β) :=
      (Finset.mem_filter.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h1.2.2
  calc S.card = (S.image (fun w => c {v, w})).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({α, β} : Finset (Fin k)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma kempe_deg_le_one_of_free {n k : ℕ} {E : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → Fin k} (hprop : isProper E c) (α β : Fin k) {v : Fin n}
    (hfree : α ∈ freeAt E c v ∨ β ∈ freeAt E c v) [DecidableRel (kempeGraph E c α β).Adj] :
    (Finset.univ.filter ((kempeGraph E c α β).Adj v ·)).card ≤ 1 := by
  let S := Finset.univ.filter ((kempeGraph E c α β).Adj v ·)
  have hinj : Set.InjOn (fun w => c {v, w}) (S : Set (Fin n)) := by
    intro w1 hw1 w2 hw2 hceq
    have h1 : v ≠ w1 ∧ ({v, w1} : Finset (Fin n)) ∈ E ∧ (c {v, w1} = α ∨ c {v, w1} = β) :=
      (Finset.mem_filter.mp hw1).2
    have h2 : v ≠ w2 ∧ ({v, w2} : Finset (Fin n)) ∈ E ∧ (c {v, w2} = α ∨ c {v, w2} = β) :=
      (Finset.mem_filter.mp hw2).2
    have heq := unique_edge_of_color hprop (v := v) h1.2.1 h2.2.1 (by simp) (by simp) hceq
    have hw1_in : w1 ∈ ({v, w2} : Finset (Fin n)) := heq ▸ by simp
    rcases Finset.mem_insert.mp hw1_in with hvw1 | hww
    · exact absurd hvw1.symm h1.1
    · exact Finset.mem_singleton.mp hww
  rcases hfree with hα | hβ
  · have hsub : S.image (fun w => c {v, w}) ⊆ {β} := by
      intro γ hγ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
      have h1 : v ≠ w ∧ ({v, w} : Finset (Fin n)) ∈ E ∧ (c {v, w} = α ∨ c {v, w} = β) :=
        (Finset.mem_filter.mp hw).2
      have hne : c {v, w} ≠ α := (mem_freeAt_iff.mp hα) {v, w} h1.2.1 (by simp)
      simp only [Finset.mem_singleton]
      exact h1.2.2.resolve_left hne
    calc S.card = (S.image (fun w => c {v, w})).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({β} : Finset (Fin k)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton β
  · have hsub : S.image (fun w => c {v, w}) ⊆ {α} := by
      intro γ hγ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
      have h1 : v ≠ w ∧ ({v, w} : Finset (Fin n)) ∈ E ∧ (c {v, w} = α ∨ c {v, w} = β) :=
        (Finset.mem_filter.mp hw).2
      have hne : c {v, w} ≠ β := (mem_freeAt_iff.mp hβ) {v, w} h1.2.1 (by simp)
      simp only [Finset.mem_singleton]
      exact h1.2.2.resolve_right hne
    calc S.card = (S.image (fun w => c {v, w})).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({α} : Finset (Fin k)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton α

private def swapColor {k : ℕ} (α β γ : Fin k) : Fin k :=
  if γ = α then β else if γ = β then α else γ

private lemma swapColor_inj {k : ℕ} (α β : Fin k) : Function.Injective (swapColor α β) := by
  intro x y h
  dsimp only [swapColor] at h
  split_ifs at h <;> subst_vars <;> first | rfl | contradiction

private noncomputable def kempeSwap {n k : ℕ} (E : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin k) (α β : Fin k) (s : Fin n) (e : Finset (Fin n)) : Fin k :=
  open Classical in
  if ∃ v ∈ e, (kempeGraph E c α β).Reachable s v then swapColor α β (c e) else c e

private lemma kempeSwap_eq_at_vertex {n k : ℕ} {E : Finset (Finset (Fin n))}
    (hE2 : ∀ e ∈ E, e.card = 2) {c : Finset (Fin n) → Fin k}
    (α β : Fin k) (s : Fin n) {e : Finset (Fin n)} (he : e ∈ E) {v : Fin n} (hv : v ∈ e) :
    kempeSwap E c α β s e =
      open Classical in
      if (kempeGraph E c α β).Reachable s v then swapColor α β (c e) else c e := by
  classical
  dsimp only [kempeSwap]
  by_cases hrv : (kempeGraph E c α β).Reachable s v
  · rw [if_pos ⟨v, hv, hrv⟩, if_pos hrv]
  · rw [if_neg hrv]
    by_cases hex : ∃ w ∈ e, (kempeGraph E c α β).Reachable s w
    · rw [if_pos hex]
      obtain ⟨w, hw, hrw⟩ := hex
      obtain ⟨u, hvu, rfl⟩ := pair_eq_of_mem (hE2 e he) hv
      have hwu : w = u := by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact absurd hrw hrv
        · exact Finset.mem_singleton.mp hw'
      subst hwu
      by_cases hab : c {v, w} = α ∨ c {v, w} = β
      · have hadj : (kempeGraph E c α β).Adj w v :=
          ⟨hvu.symm, by rwa [Finset.pair_comm], by rwa [Finset.pair_comm]⟩
        exact absurd (hrw.trans hadj.reachable) hrv
      · push Not at hab
        simp only [swapColor, if_neg hab.1, if_neg hab.2]
    · rw [if_neg hex]

private lemma kempeSwap_proper {n k : ℕ} {E : Finset (Finset (Fin n))}
    (hE2 : ∀ e ∈ E, e.card = 2) {c : Finset (Fin n) → Fin k} (hprop : isProper E c)
    (α β : Fin k) (s : Fin n) :
    isProper E (kempeSwap E c α β s) := by
  classical
  intro a ha b hb hne ⟨v, hv⟩
  obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
  rw [kempeSwap_eq_at_vertex hE2 α β s ha hva, kempeSwap_eq_at_vertex hE2 α β s hb hvb]
  have hcab : c a ≠ c b := hprop a ha b hb hne ⟨v, hv⟩
  split_ifs
  · exact fun h => hcab (swapColor_inj α β h)
  · exact hcab

private lemma kempeSwap_free_of_reach {n k : ℕ} {E : Finset (Finset (Fin n))}
    (hE2 : ∀ e ∈ E, e.card = 2) {c : Finset (Fin n) → Fin k}
    (α β : Fin k) (s v : Fin n) (hr : (kempeGraph E c α β).Reachable s v)
    {γ : Fin k} (hγ : γ ∈ freeAt E c v) :
    swapColor α β γ ∈ freeAt E (kempeSwap E c α β s) v := by
  classical
  rw [mem_freeAt_iff] at hγ ⊢
  intro e he hv
  rw [kempeSwap_eq_at_vertex hE2 α β s he hv, if_pos hr]
  exact fun h => hγ e he hv (swapColor_inj α β h)

private lemma kempeSwap_free_of_not_reach {n k : ℕ} {E : Finset (Finset (Fin n))}
    (hE2 : ∀ e ∈ E, e.card = 2) {c : Finset (Fin n) → Fin k}
    (α β : Fin k) (s v : Fin n) (hnr : ¬ (kempeGraph E c α β).Reachable s v)
    {γ : Fin k} (hγ : γ ∈ freeAt E c v) :
    γ ∈ freeAt E (kempeSwap E c α β s) v := by
  classical
  rw [mem_freeAt_iff] at hγ ⊢
  intro e he hv
  rw [kempeSwap_eq_at_vertex hE2 α β s he hv, if_neg hnr]
  exact hγ e he hv

private lemma kempeSwap_free_other {n k : ℕ} {E : Finset (Finset (Fin n))}
    (hE2 : ∀ e ∈ E, e.card = 2) {c : Finset (Fin n) → Fin k}
    (α β : Fin k) (s v : Fin n) {γ : Fin k} (hγα : γ ≠ α) (hγβ : γ ≠ β)
    (hγ : γ ∈ freeAt E c v) :
    γ ∈ freeAt E (kempeSwap E c α β s) v := by
  classical
  by_cases hr : (kempeGraph E c α β).Reachable s v
  · have h1 := kempeSwap_free_of_reach hE2 α β s v hr hγ
    simpa [swapColor, hγα, hγβ] using h1
  · exact kempeSwap_free_of_not_reach hE2 α β s v hr hγ

-- ============================================================================
-- Part 3: Vizing Fan & Shift
-- ============================================================================

private def IsFan {n k : ℕ} (E' : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin k)
    (x y0 : Fin n) (F : List (Fin n)) : Prop :=
  F.Nodup ∧ 0 < F.length ∧ F.head? = some y0 ∧ x ∉ F ∧
  ∀ (i : ℕ) (hi : i + 1 < F.length),
    ({x, F[i + 1]} : Finset (Fin n)) ∈ E' ∧ c {x, F[i + 1]} ∈ freeAt E' c (F[i]'(by omega))

private lemma isFan_get0 {n k : ℕ} {E' : Finset (Finset (Fin n))} {c : Finset (Fin n) → Fin k}
    {x y0 : Fin n} {F : List (Fin n)} (hF : IsFan E' c x y0 F) :
    F[0]'hF.2.1 = y0 := by
  have hpos := hF.2.1
  have h1 : F.head? = some (F[0]'hpos) := by
    cases F with
    | nil => simp at hpos
    | cons a l => rfl
  exact Option.some.inj (h1.symm.trans hF.2.2.1)

private lemma shift_fan {n k : ℕ} {E : Finset (Finset (Fin n))} (_hE2 : ∀ e ∈ E, e.card = 2)
    {x y0 : Fin n} (hxy0 : x ≠ y0) (he0 : ({x, y0} : Finset (Fin n)) ∈ E)
    {c : Finset (Fin n) → Fin k} (hprop : isProper (E.erase {x, y0}) c)
    {F : List (Fin n)} (hF : IsFan (E.erase {x, y0}) c x y0 F)
    {β : Fin k} (hβx : β ∈ freeAt (E.erase {x, y0}) c x)
    (hβlast : β ∈ freeAt (E.erase {x, y0}) c (F[F.length - 1]'(by have := hF.2.1; omega))) :
    ∃ c' : Finset (Fin n) → Fin k, isProper E c' := by
  classical
  -- Induction on F.length!
  generalize hlen : F.length = L
  induction L generalizing F c y0 with
  | zero => exact absurd hlen (by have := hF.2.1; omega)
  | succ m ih =>
    cases m with
    | zero =>
      -- F = [y0], β is free at both x and y0! Just color {x, y0} with β.
      have hlast0 : F[0]'(by omega) = y0 := isFan_get0 hF
      have hβy0 : β ∈ freeAt (E.erase {x, y0}) c y0 := by
        simpa [hlen, hlast0] using hβlast
      refine ⟨fun e => if e = {x, y0} then β else c e, ?_⟩
      intro a ha b hb hne ⟨v, hv⟩
      obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
      by_cases ha0 : a = {x, y0}
      · subst ha0
        dsimp only; rw [if_pos rfl, if_neg hne.symm]
        have hb' : b ∈ E.erase {x, y0} := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
        rcases Finset.mem_insert.mp hva with rfl | hva'
        · exact ((mem_freeAt_iff.mp hβx) b hb' hvb).symm
        · have hv0 : v = y0 := Finset.mem_singleton.mp hva'
          subst hv0
          exact ((mem_freeAt_iff.mp hβy0) b hb' hvb).symm
      · by_cases hb0 : b = {x, y0}
        · subst hb0
          dsimp only; rw [if_neg ha0, if_pos rfl]
          have ha' : a ∈ E.erase {x, y0} := Finset.mem_erase.mpr ⟨ha0, ha⟩
          rcases Finset.mem_insert.mp hvb with rfl | hvb'
          · exact (mem_freeAt_iff.mp hβx) a ha' hva
          · have hv0 : v = y0 := Finset.mem_singleton.mp hvb'
            subst hv0
            exact (mem_freeAt_iff.mp hβy0) a ha' hva
        · dsimp only; rw [if_neg ha0, if_neg hb0]
          exact hprop a (Finset.mem_erase.mpr ⟨ha0, ha⟩) b (Finset.mem_erase.mpr ⟨hb0, hb⟩) hne ⟨v, hv⟩
    | succ m' =>
      have h1lt : 1 < F.length := by omega
      let y1 := F[1]
      have hstep0 := hF.2.2.2.2 0 h1lt
      have he1_er : ({x, y1} : Finset (Fin n)) ∈ E.erase {x, y0} := hstep0.1
      have he1_E : ({x, y1} : Finset (Fin n)) ∈ E := (Finset.mem_erase.mp he1_er).2
      have hxy1 : x ≠ y1 := fun h => hF.2.2.2.1 (h ▸ List.getElem_mem h1lt)
      let γ := c {x, y1}
      have hγ_y0 : γ ∈ freeAt (E.erase {x, y0}) c y0 := by
        simpa [isFan_get0 hF, γ, y1] using hstep0.2
      let c1 : Finset (Fin n) → Fin k := fun e => if e = {x, y0} then γ else c e
      have hprop1 : isProper (E.erase {x, y1}) c1 := by
        intro a ha b hb hne ⟨v, hv⟩
        obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
        have ha_E := (Finset.mem_erase.mp ha).2
        have hb_E := (Finset.mem_erase.mp hb).2
        have ha_ne1 := (Finset.mem_erase.mp ha).1
        have hb_ne1 := (Finset.mem_erase.mp hb).1
        by_cases ha0 : a = {x, y0}
        · subst ha0
          dsimp only [c1]; rw [if_pos rfl, if_neg hne.symm]
          have hb_er0 : b ∈ E.erase {x, y0} := Finset.mem_erase.mpr ⟨hne.symm, hb_E⟩
          rcases Finset.mem_insert.mp hva with rfl | hva'
          · exact fun h => hb_ne1 (unique_edge_of_color hprop (v := v) he1_er hb_er0 (by simp) hvb h).symm
          · have hv0 : v = y0 := Finset.mem_singleton.mp hva'
            subst hv0
            exact ((mem_freeAt_iff.mp hγ_y0) b hb_er0 hvb).symm
        · by_cases hb0 : b = {x, y0}
          · subst hb0
            dsimp only [c1]; rw [if_neg ha0, if_pos rfl]
            have ha_er0 : a ∈ E.erase {x, y0} := Finset.mem_erase.mpr ⟨ha0, ha_E⟩
            rcases Finset.mem_insert.mp hvb with rfl | hvb'
            · exact fun h => ha_ne1 (unique_edge_of_color hprop (v := v) ha_er0 he1_er hva (by simp) h)
            · have hv0 : v = y0 := Finset.mem_singleton.mp hvb'
              subst hv0
              exact (mem_freeAt_iff.mp hγ_y0) a ha_er0 hva
          · dsimp only [c1]; rw [if_neg ha0, if_neg hb0]
            exact hprop a (Finset.mem_erase.mpr ⟨ha0, ha_E⟩) b (Finset.mem_erase.mpr ⟨hb0, hb_E⟩) hne ⟨v, hv⟩
      have hfree_c1_of_ne_y0 : ∀ (v : Fin n) (δ : Fin k),
          v ≠ y0 → (v = x → δ ≠ γ) →
          δ ∈ freeAt (E.erase {x, y0}) c v → δ ∈ freeAt (E.erase {x, y1}) c1 v := by
        intro v δ hvy0 hvx hδ
        rw [mem_freeAt_iff] at hδ ⊢
        intro e he hv
        have he_E := (Finset.mem_erase.mp he).2
        by_cases he0' : e = {x, y0}
        · subst he0'
          dsimp only [c1]; rw [if_pos rfl]
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (hvx rfl).symm
          · exact absurd (Finset.mem_singleton.mp hv') hvy0
        · dsimp only [c1]; rw [if_neg he0']
          exact hδ e (Finset.mem_erase.mpr ⟨he0', he_E⟩) hv
      have hβ_ne_γ : β ≠ γ := fun h => (mem_freeAt_iff.mp hβx) {x, y1} he1_er (by simp) h.symm
      have hβx1 : β ∈ freeAt (E.erase {x, y1}) c1 x :=
        hfree_c1_of_ne_y0 x β hxy0 (fun _ => hβ_ne_γ) hβx
      let F' := F.tail
      have hF'_len : F'.length = m' + 1 := by simp [F', hlen]
      have hF'_get : ∀ (j : ℕ) (hj : j < F'.length), F'[j] = F[j + 1]'(by simp [F'] at hj; omega) := by
        intro j hj; simp [F']
      have hF'_nodup : F'.Nodup := by
        cases hFc : F with
        | nil => simp [hFc] at hlen
        | cons hd tl =>
          have hnd := hF.1; rw [hFc] at hnd
          simpa [F', hFc] using (List.nodup_cons.mp hnd).2
      have hF'_head : F'.head? = some y1 := by
        cases hFc : F with
        | nil => simp [hFc] at hlen
        | cons hd tl =>
          cases tl with
          | nil => simp [hFc] at hlen
          | cons hd2 tl2 =>
            simp [F', y1, hFc]
      have hF'_mem_ne_y0 : ∀ (j : ℕ) (hj : j < F'.length), F'[j] ≠ y0 := by
        intro j hj
        rw [hF'_get j hj, ← isFan_get0 hF]
        intro heq
        have hidx := (List.Nodup.getElem_inj_iff hF.1).mp heq
        omega
      have hF' : IsFan (E.erase {x, y1}) c1 x y1 F' := by
        refine ⟨hF'_nodup, by omega, hF'_head, ?_, ?_⟩
        · intro hxF'
          exact hF.2.2.2.1 (List.mem_of_mem_tail hxF')
        · intro i hi
          have hiF : i + 1 + 1 < F.length := by simp [F'] at hi; omega
          have hst := hF.2.2.2.2 (i + 1) hiF
          rw [hF'_get (i + 1) hi, hF'_get i (by omega)]
          have he_ne1 : ({x, F[i + 1 + 1]} : Finset (Fin n)) ≠ {x, y1} := by
            intro heq
            have hmem : F[i + 1 + 1] ∈ ({x, y1} : Finset (Fin n)) := heq ▸ by simp
            rcases Finset.mem_insert.mp hmem with hfx | hfy1
            · exact hF.2.2.2.1 (hfx ▸ List.getElem_mem hiF)
            · have hfy := Finset.mem_singleton.mp hfy1
              have hidx := (List.Nodup.getElem_inj_iff hF.1).mp hfy
              omega
          have he_ne0 : ({x, F[i + 1 + 1]} : Finset (Fin n)) ≠ {x, y0} := (Finset.mem_erase.mp hst.1).1
          have he_er1 : ({x, F[i + 1 + 1]} : Finset (Fin n)) ∈ E.erase {x, y1} :=
            Finset.mem_erase.mpr ⟨he_ne1, (Finset.mem_erase.mp hst.1).2⟩
          have hc1_eq : c1 {x, F[i + 1 + 1]} = c {x, F[i + 1 + 1]} := by
            dsimp only [c1]; rw [if_neg he_ne0]
          refine ⟨he_er1, ?_⟩
          rw [hc1_eq]
          have hne_y0 : F[i + 1] ≠ y0 := by
            rw [← hF'_get i (by omega)]; exact hF'_mem_ne_y0 i (by omega)
          have hne_x : F[i + 1] ≠ x := fun h => hF.2.2.2.1 (h ▸ List.getElem_mem (by omega))
          exact hfree_c1_of_ne_y0 F[i + 1] _ hne_y0 (fun hx => absurd hx hne_x) hst.2
      have hβlast1 : β ∈ freeAt (E.erase {x, y1}) c1 (F'[F'.length - 1]'(by omega)) := by
        have hidx_eq : F'[F'.length - 1]'(by omega) = F[F.length - 1]'(by omega) := by
          rw [hF'_get (F'.length - 1) (by omega)]
          congr 1; omega
        rw [hidx_eq]
        have hne_y0 : F[F.length - 1] ≠ y0 := by
          rw [← hidx_eq]; exact hF'_mem_ne_y0 (F'.length - 1) (by omega)
        have hne_x : F[F.length - 1] ≠ x := fun h => hF.2.2.2.1 (h ▸ List.getElem_mem (by omega))
        exact hfree_c1_of_ne_y0 _ β hne_y0 (fun hx => absurd hx hne_x) hβlast
      exact ih hxy1 he1_E hprop1 hF' hβx1 hβlast1 hF'_len

-- ============================================================================
-- Part 4: Main Vizing Step & Theorem
-- ============================================================================

private lemma vizing_step {n k : ℕ} {E : Finset (Finset (Fin n))} (hE2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (v ∈ ·)).card + 1 ≤ k)
    {x y0 : Fin n} (hxy0 : x ≠ y0) (he0 : ({x, y0} : Finset (Fin n)) ∈ E)
    {c : Finset (Fin n) → Fin k} (hprop : isProper (E.erase {x, y0}) c) :
    ∃ c' : Finset (Fin n) → Fin k, isProper E c' := by
  classical
  let E' := E.erase {x, y0}
  have hE'2 : ∀ e ∈ E', e.card = 2 := fun e he => hE2 e (Finset.mem_erase.mp he).2
  have hdeg' : ∀ v : Fin n, (E'.filter (v ∈ ·)).card + 1 ≤ k := fun v => by
    have hsub : E'.filter (v ∈ ·) ⊆ E.filter (v ∈ ·) :=
      Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    exact le_trans (Nat.add_le_add_right (Finset.card_le_card hsub) 1) (hdeg v)
  -- Downward induction on n - F.length
  suffices hrec : ∀ (rem : ℕ) (F : List (Fin n)),
      IsFan E' c x y0 F → n - F.length ≤ rem → ∃ c' : Finset (Fin n) → Fin k, isProper E c' by
    have hF0 : IsFan E' c x y0 [y0] :=
      ⟨by simp, by simp, rfl, by simp [hxy0], fun i hi => by simp at hi⟩
    exact hrec n [y0] hF0 (Nat.sub_le n 1)
  intro rem
  induction rem with
  | zero =>
    intro F hF hle
    -- Impossible since x ∉ F and F.Nodup => F.length < n, so n - F.length >= 1!
    have hlt : F.length < n := by
      have hsub : F.toFinset ⊆ Finset.univ.erase x := fun v hv => by
        rw [Finset.mem_erase]
        exact ⟨fun h => hF.2.2.2.1 (h ▸ List.mem_toFinset.mp hv), Finset.mem_univ v⟩
      have h1 : F.length = F.toFinset.card := (List.toFinset_card_of_nodup hF.1).symm
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at h2
      omega
    omega
  | succ rem' ih =>
    intro F hF hrem
    have hFpos : 0 < F.length := hF.2.1
    let ym := F[F.length - 1]'(by omega)
    obtain ⟨α, hαx⟩ := freeAt_nonempty (hdeg' x) (c := c)
    obtain ⟨β, hβm⟩ := freeAt_nonempty (hdeg' ym) (c := c)
    by_cases hβx : β ∈ freeAt E' c x
    · exact shift_fan hE2 hxy0 he0 hprop hF hβx hβm
    · -- β is used on some edge {x, z} ∈ E'
      have hβ_used : ∃ e ∈ E', x ∈ e ∧ c e = β := by
        by_contra hnone; push Not at hnone
        exact hβx (mem_freeAt_iff.mpr hnone)
      obtain ⟨ez, hez, hxez, hcez⟩ := hβ_used
      obtain ⟨z, hxz, rfl⟩ := pair_eq_of_mem (hE'2 ez hez) hxez
      by_cases hzF : z ∈ F
      · -- z = F[j] for some 1 ≤ j < F.length - 1
        obtain ⟨j, hj_lt, hzj⟩ := List.getElem_of_mem hzF
        have hj_ne0 : j ≠ 0 := by
          intro hj0; subst hj0
          have hz0 : z = y0 := hzj.symm.trans (isFan_get0 hF)
          subst hz0
          exact (Finset.mem_erase.mp hez).1 rfl
        have hj_nem : j ≠ F.length - 1 := by
          intro hjm
          have hzm : z = ym := by dsimp only [ym]; rw [← hzj]; congr 1
          subst hzm
          exact (mem_freeAt_iff.mp hβm) {x, ym} hez (by simp) hcez
        have hj1 : 1 ≤ j := by omega
        have hjm1 : j - 1 < F.length - 1 := by omega
        let yj1 := F[j - 1]'(by omega)
        have hα_ne_β : α ≠ β := fun h => hβx (h ▸ hαx)
        let G := kempeGraph E' c α β
        let c' := kempeSwap E' c α β x
        have hprop' : isProper E' c' := kempeSwap_proper hE'2 hprop α β x
        -- In c', β is now free at x (since α was free at x and x ∈ Comp(x))
        have hβx' : β ∈ freeAt E' c' x := by
          have h1 := kempeSwap_free_of_reach hE'2 α β x x (SimpleGraph.Reachable.refl x) hαx
          simpa [swapColor, c'] using h1
        -- Check whether yj1 is reachable from x in G!
        by_cases hr_j1 : G.Reachable x yj1
        · -- Case A: yj1 ∈ Comp(x) -> then ym ∉ Comp(x) by comp_at_most_two_deg_le_one!
          have hnr_m : ¬ G.Reachable x ym := by
            intro hr_m
            have hdeg2 : ∀ v : Fin n, G.Reachable x v → (Finset.univ.filter (G.Adj v ·)).card ≤ 2 :=
              fun v _ => kempe_deg_le_two hprop α β v
            have hdx : (Finset.univ.filter (G.Adj x ·)).card ≤ 1 :=
              kempe_deg_le_one_of_free hprop α β (Or.inl hαx)
            have hβ_j1 : β ∈ freeAt E' c yj1 := by
              have hst := hF.2.2.2.2 (j - 1) (by omega)
              have hj_eq : j - 1 + 1 = j := by omega
              have hz_eq : F[j - 1 + 1]'(by omega) = z := by rw [← hzj]; congr 1
              rw [hz_eq, hcez] at hst
              exact hst.2
            have hdj1 : (Finset.univ.filter (G.Adj yj1 ·)).card ≤ 1 :=
              kempe_deg_le_one_of_free hprop α β (Or.inr hβ_j1)
            have hdm : (Finset.univ.filter (G.Adj ym ·)).card ≤ 1 :=
              kempe_deg_le_one_of_free hprop α β (Or.inr hβm)
            have hxj1 : x ≠ yj1 := fun h => hF.2.2.2.1 (h ▸ List.getElem_mem (by omega))
            have hxm : x ≠ ym := fun h => hF.2.2.2.1 (h ▸ List.getElem_mem (by omega))
            have hj1m : yj1 ≠ ym := fun h => by
              have hidx := (List.Nodup.getElem_inj_iff hF.1).mp h; omega
            exact comp_at_most_two_deg_le_one G hdeg2 (SimpleGraph.Reachable.refl x) hr_j1 hr_m
              hdx hdj1 hdm hxj1 hxm hj1m
          -- Full fan F stays a valid fan for c'!
          have hF' : IsFan E' c' x y0 F := by
            refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun i hi => ?_⟩
            have hst := hF.2.2.2.2 i hi
            refine ⟨hst.1, ?_⟩
            by_cases hij : i + 1 = j
            · -- Edge {x, F[j]} = {x, z} changed from β to α, and yj1 = F[i] ∈ Comp(x) missed β so now misses α!
              have hFi_eq : F[i] = yj1 := by dsimp only [yj1]; congr 1; omega
              have hFz_eq : F[i + 1] = z := by rw [← hzj]; congr 1
              rw [hFz_eq, hFi_eq]
              have hc'_eq : c' {x, z} = α := by
                dsimp only [c']
                rw [kempeSwap_eq_at_vertex hE'2 α β x hez (v := x) (by simp),
                    if_pos (SimpleGraph.Reachable.refl x), hcez]
                simp [swapColor, hα_ne_β.symm]
              rw [hc'_eq]
              have hβ_j1 : β ∈ freeAt E' c yj1 := by
                rw [hFz_eq, hFi_eq, hcez] at hst; exact hst.2
              have h1 := kempeSwap_free_of_reach hE'2 α β x yj1 hr_j1 hβ_j1
              simpa [swapColor, hα_ne_β.symm, c'] using h1
            · -- Edge {x, F[i+1]} ≠ {x, z}, so its color is neither α nor β!
              have hne_α : c {x, F[i + 1]} ≠ α := (mem_freeAt_iff.mp hαx) {x, F[i + 1]} hst.1 (by simp)
              have hne_β : c {x, F[i + 1]} ≠ β := by
                intro hEq
                have heq := unique_edge_of_color hprop (v := x) hst.1 hez (by simp) (by simp) (hEq.trans hcez.symm)
                have hmem : F[i + 1] ∈ ({x, z} : Finset (Fin n)) := heq ▸ by simp
                rcases Finset.mem_insert.mp hmem with hfx | hfz
                · exact hF.2.2.2.1 (hfx ▸ List.getElem_mem hi)
                · have hfz' : F[i + 1] = F[j] := (Finset.mem_singleton.mp hfz).trans hzj.symm
                  exact hij ((List.Nodup.getElem_inj_iff hF.1).mp hfz')
              have hc'_eq : c' {x, F[i + 1]} = c {x, F[i + 1]} := by
                dsimp only [c']
                rw [kempeSwap_eq_at_vertex hE'2 α β x hst.1 (v := x) (by simp),
                    if_pos (SimpleGraph.Reachable.refl x)]
                simp [swapColor, hne_α, hne_β]
              rw [hc'_eq]
              exact kempeSwap_free_other hE'2 α β x F[i] hne_α hne_β hst.2
          have hβm' : β ∈ freeAt E' c' ym :=
            kempeSwap_free_of_not_reach hE'2 α β x ym hnr_m hβm
          exact shift_fan hE2 hxy0 he0 hprop' hF' hβx' hβm'
        · -- Case B: yj1 ∉ Comp(x) -> prefix fan F.take j is valid for c' with β free at x and yj1!
          let Fp := F.take j
          have hFp_len : Fp.length = j := by simp [Fp, Nat.min_eq_left (by omega : j ≤ F.length)]
          have hFp_get : ∀ (i : ℕ) (hi : i < Fp.length), Fp[i] = F[i]'(by omega) := by
            intro i hi; simp [Fp]
          have hFp_head : Fp.head? = some y0 := by
            cases hFc : F with
            | nil => simp [hFc] at hFpos
            | cons hd tl =>
              cases j with
              | zero => omega
              | succ j' =>
                have hhd : hd = y0 := Option.some.inj (by simpa [hFc] using hF.2.2.1)
                simp [Fp, hFc, hhd]
          have hFp : IsFan E' c' x y0 Fp := by
            refine ⟨hF.1.sublist (List.take_sublist j F), by omega, hFp_head,
              fun hx => hF.2.2.2.1 (List.mem_of_mem_take hx), fun i hi => ?_⟩
            have hi_lt : i + 1 < j := by omega
            have hiF : i + 1 < F.length := by omega
            rw [hFp_get (i + 1) hi, hFp_get i (by omega)]
            have hst := hF.2.2.2.2 i hiF
            have hne_α : c {x, F[i + 1]} ≠ α := (mem_freeAt_iff.mp hαx) {x, F[i + 1]} hst.1 (by simp)
            have hne_β : c {x, F[i + 1]} ≠ β := by
              intro hEq
              have heq := unique_edge_of_color hprop (v := x) hst.1 hez (by simp) (by simp) (hEq.trans hcez.symm)
              have hmem : F[i + 1] ∈ ({x, z} : Finset (Fin n)) := heq ▸ by simp
              rcases Finset.mem_insert.mp hmem with hfx | hfz
              · exact hF.2.2.2.1 (hfx ▸ List.getElem_mem hiF)
              · have hfz' : F[i + 1] = F[j] := (Finset.mem_singleton.mp hfz).trans hzj.symm
                have := (List.Nodup.getElem_inj_iff hF.1).mp hfz'; omega
            have hc'_eq : c' {x, F[i + 1]} = c {x, F[i + 1]} := by
              dsimp only [c']
              rw [kempeSwap_eq_at_vertex hE'2 α β x hst.1 (v := x) (by simp),
                  if_pos (SimpleGraph.Reachable.refl x)]
              simp [swapColor, hne_α, hne_β]
            refine ⟨hst.1, ?_⟩
            rw [hc'_eq]
            exact kempeSwap_free_other hE'2 α β x F[i] hne_α hne_β hst.2
          have hβ_j1 : β ∈ freeAt E' c yj1 := by
            have hst := hF.2.2.2.2 (j - 1) (by omega)
            have hz_eq : F[j - 1 + 1]'(by omega) = z := by rw [← hzj]; congr 1; omega
            rw [hz_eq, hcez] at hst
            exact hst.2
          have hFp_last_lt : Fp.length - 1 < Fp.length := by omega
          have hβlast' : β ∈ freeAt E' c' (Fp[Fp.length - 1]'hFp_last_lt) := by
            have hlast_eq : Fp[Fp.length - 1]'hFp_last_lt = yj1 := by
              rw [hFp_get (Fp.length - 1) hFp_last_lt]
              dsimp only [yj1]; congr 1; omega
            rw [hlast_eq]
            exact kempeSwap_free_of_not_reach hE'2 α β x yj1 hr_j1 hβ_j1
          exact shift_fan hE2 hxy0 he0 hprop' hFp hβx' hβlast'
      · -- z ∉ F: extend fan to F ++ [z] and apply downward induction!
        let F2 := F ++ [z]
        have hF2_len : F2.length = F.length + 1 := by simp [F2]
        have hF2_head : F2.head? = some y0 := by
          cases hFc : F with
          | nil => simp [hFc] at hFpos
          | cons hd tl =>
            have hhd : hd = y0 := Option.some.inj (by simpa [hFc] using hF.2.2.1)
            simp [F2, hFc, hhd]
        have hF2 : IsFan E' c x y0 F2 := by
          refine ⟨List.nodup_append.mpr ⟨hF.1, List.nodup_singleton z,
            fun a ha b hb hab => by rw [List.mem_singleton.mp hb] at hab; exact hzF (hab ▸ ha)⟩,
            by omega, hF2_head, ?_, fun i hi => ?_⟩
          · simp [F2, hF.2.2.2.1, hxz]
          · by_cases hi_old : i + 1 < F.length
            · have hi0 : i < F.length := by omega
              simpa [F2, List.getElem_append_left hi_old, List.getElem_append_left hi0] using
                hF.2.2.2.2 i hi_old
            · have hi_eq : i = F.length - 1 := by omega
              have hi0 : i < F.length := by omega
              have hget_last : F2[i + 1] = z := by
                simp [F2, List.getElem_append_right (by omega : F.length ≤ i + 1),
                  show i + 1 - F.length = 0 by omega]
              have hget_prev : F2[i] = ym := by
                dsimp only [F2, ym]
                rw [List.getElem_append_left hi0]
                congr 1
              rw [hget_last, hget_prev, hcez]
              exact ⟨hez, hβm⟩
        have hlt_n : F.length < n := by
          have hsub : F.toFinset ⊆ Finset.univ.erase x := fun v hv => by
            rw [Finset.mem_erase]
            exact ⟨fun h => hF.2.2.2.1 (h ▸ List.mem_toFinset.mp hv), Finset.mem_univ v⟩
          have h1 : F.length = F.toFinset.card := (List.toFinset_card_of_nodup hF.1).symm
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at h2
          omega
        exact ih F2 hF2 (by omega)

theorem vizing_fin_coloring {n k : ℕ} (hk : 1 ≤ k) (E : Finset (Finset (Fin n)))
    (hE2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (v ∈ ·)).card + 1 ≤ k) :
    ∃ c : Finset (Fin n) → Fin k,
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  generalize hcard : E.card = m
  induction m generalizing E with
  | zero =>
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE0
    exact ⟨fun _ => ⟨0, by omega⟩, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | succ m' ih =>
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e0, he0⟩ := hne
    obtain ⟨x, y0, hxy0, rfl⟩ := Finset.card_eq_two.mp (hE2 e0 he0)
    have hcard' : (E.erase {x, y0}).card = m' := by
      have := Finset.card_erase_of_mem he0; omega
    have hE'2 : ∀ e ∈ E.erase {x, y0}, e.card = 2 := fun e he => hE2 e (Finset.mem_erase.mp he).2
    have hdeg' : ∀ v : Fin n, ((E.erase {x, y0}).filter (v ∈ ·)).card + 1 ≤ k := fun v => by
      have hsub : (E.erase {x, y0}).filter (v ∈ ·) ⊆ E.filter (v ∈ ·) :=
        Finset.filter_subset_filter _ (Finset.erase_subset _ _)
      exact le_trans (Nat.add_le_add_right (Finset.card_le_card hsub) 1) (hdeg v)
    obtain ⟨c, hc⟩ := ih (E.erase {x, y0}) hE'2 hdeg' hcard'
    exact vizing_step hE2 hdeg hxy0 he0 hc

/-- Palette-restricted Vizing edge-coloring: given any palette `Pal : Finset (Fin n)` with
`∀ v, (E.filter (v ∈ ·)).card + 1 ≤ Pal.card`, produces a proper edge-coloring `c : Finset (Fin n) → Fin n`
taking values strictly inside `Pal` on `E`. -/
theorem vizing_palette_coloring {n : ℕ} (hn : 1 ≤ n) (E : Finset (Finset (Fin n))) (Pal : Finset (Fin n))
    (hE2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (v ∈ ·)).card + 1 ≤ Pal.card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ e ∈ E, c e ∈ Pal) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  by_cases hE0 : E = ∅
  · subst hE0
    exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  · have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
    obtain ⟨e0, he0⟩ := hEne
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (by rw [hE2 e0 he0]; omega : 0 < e0.card)
    have hPal1 : 1 ≤ Pal.card := le_trans (by omega) (hdeg v0)
    obtain ⟨c0, hc0⟩ := vizing_fin_coloring hPal1 E hE2 hdeg
    let emb : Fin Pal.card ≃ {x : Fin n // x ∈ Pal} := (Fintype.equivFinOfCardEq (Fintype.card_coe Pal)).symm
    refine ⟨fun e => (emb (c0 e)).1, fun e _ => (emb (c0 e)).2, fun a ha b hb hne hmt heq => ?_⟩
    have hsub : emb (c0 a) = emb (c0 b) := Subtype.ext heq
    exact hc0 a ha b hb hne hmt (emb.injective hsub)

end E19VizingWave17

namespace E19GalvinWave19

private lemma bip_edge_decomp {n : ℕ} {X e : Finset (Fin n)}
    (h1 : (e ∩ X).card = 1) (h2 : e.card = 2) :
    ∃ a b : Fin n, a ∈ X ∧ b ∉ X ∧ a ≠ b ∧ e = {a, b} := by
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
  have ha_mem : a ∈ e ∩ X := by rw [ha_eq]; exact Finset.mem_singleton_self a
  obtain ⟨hae, haX⟩ := Finset.mem_inter.mp ha_mem
  have her_card : (e.erase a).card = 1 := by
    have := Finset.card_erase_add_one hae; omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp her_card
  have hb_mem : b ∈ e.erase a := by rw [hb_eq]; exact Finset.mem_singleton_self b
  obtain ⟨hba, hbe⟩ := Finset.mem_erase.mp hb_mem
  have hbX : b ∉ X := by
    intro hbX'
    have hbin : b ∈ e ∩ X := Finset.mem_inter.mpr ⟨hbe, hbX'⟩
    rw [ha_eq] at hbin
    exact hba (Finset.mem_singleton.mp hbin)
  refine ⟨a, b, haX, hbX, hba.symm, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hze
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have hzer : z ∈ e.erase a := Finset.mem_erase.mpr ⟨hza, hze⟩
      rw [hb_eq] at hzer
      exact Finset.mem_singleton.mp hzer
  · rintro (rfl | rfl)
    · exact hae
    · exact hbe

private lemma bip_edge_unique_X {n : ℕ} {X e : Finset (Fin n)} {a1 a2 : Fin n}
    (h1 : (e ∩ X).card = 1) (ha1 : a1 ∈ e) (ha1X : a1 ∈ X) (ha2 : a2 ∈ e) (ha2X : a2 ∈ X) :
    a1 = a2 := by
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
  have h1' : a1 ∈ ({a} : Finset (Fin n)) := ha_eq ▸ Finset.mem_inter.mpr ⟨ha1, ha1X⟩
  have h2' : a2 ∈ ({a} : Finset (Fin n)) := ha_eq ▸ Finset.mem_inter.mpr ⟨ha2, ha2X⟩
  exact (Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm

private lemma bip_edge_unique_notX {n : ℕ} {X e : Finset (Fin n)} {b1 b2 : Fin n}
    (h1 : (e ∩ X).card = 1) (h2 : e.card = 2)
    (hb1 : b1 ∈ e) (hb1X : b1 ∉ X) (hb2 : b2 ∈ e) (hb2X : b2 ∉ X) :
    b1 = b2 := by
  obtain ⟨a, b, haX, hbX, hab, rfl⟩ := bip_edge_decomp h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb1 hb2
  rcases hb1 with rfl | rfl
  · exact (hb1X haX).elim
  · rcases hb2 with rfl | rfl
    · exact (hb2X haX).elim
    · rfl

/- ### Part 1: König's Bipartite Edge-Coloring Theorem -/

private lemma exists_missing_color {n : ℕ} {K : Finset (Finset (Fin n))} {Δ : ℕ}
    (χ : Finset (Fin n) → ℕ) (v : Fin n)
    (hdeg : (K.filter (v ∈ ·)).card < Δ) :
    ∃ c < Δ, ∀ e ∈ K, v ∈ e → χ e ≠ c := by
  let used := (K.filter (v ∈ ·)).image χ
  have hcard : used.card < Δ := Finset.card_image_le.trans_lt hdeg
  have hne : (Finset.range Δ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hsub : Finset.range Δ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hem
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hcr, hcnu⟩ := Finset.mem_sdiff.mp hc
  refine ⟨c, Finset.mem_range.mp hcr, fun e he hve hce => hcnu ?_⟩
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩, hce⟩

private def konigStep {n : ℕ} (K : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (χ : Finset (Fin n) → ℕ) (c1 c2 : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ (X.filter fun x => ∃ y ∈ S, y ∉ X ∧ ∃ e ∈ K, χ e = c1 ∧ x ∈ e ∧ y ∈ e)
    ∪ ((Finset.univ \ X).filter fun y => ∃ x ∈ S, x ∈ X ∧ ∃ e ∈ K, χ e = c2 ∧ x ∈ e ∧ y ∈ e)

private def konigReach {n : ℕ} (K : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (χ : Finset (Fin n) → ℕ) (c1 c2 : ℕ) (b : Fin n) : ℕ → Finset (Fin n)
  | 0 => {b}
  | k + 1 => konigStep K X χ c1 c2 (konigReach K X χ c1 c2 b k)

private lemma konigReach_mono {n : ℕ} (K : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (χ : Finset (Fin n) → ℕ) (c1 c2 : ℕ) (b : Fin n) (k : ℕ) :
    konigReach K X χ c1 c2 b k ⊆ konigReach K X χ c1 c2 b (k + 1) := by
  intro v hv
  simp only [konigReach, konigStep, Finset.mem_union]
  exact Or.inl (Or.inl hv)

private lemma konigReach_fp {n : ℕ} (K : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (χ : Finset (Fin n) → ℕ) (c1 c2 : ℕ) (b : Fin n) :
    ∃ k ≤ n, konigReach K X χ c1 c2 b (k + 1) = konigReach K X χ c1 c2 b k := by
  by_contra hno
  push Not at hno
  have hlt : ∀ k ≤ n, (konigReach K X χ c1 c2 b k).card < (konigReach K X χ c1 c2 b (k + 1)).card := by
    intro k hk
    have hsub := konigReach_mono K X χ c1 c2 b k
    have hssub : konigReach K X χ c1 c2 b k ⊂ konigReach K X χ c1 c2 b (k + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hno k hk h.symm⟩
    exact Finset.card_lt_card hssub
  have hge : ∀ k ≤ n + 1, k + 1 ≤ (konigReach K X χ c1 c2 b k).card := by
    intro k
    induction k with
    | zero => intro _; simp [konigReach]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hlt k (by omega)
      omega
  have hbig := hge n (by omega)
  have hle : (konigReach K X χ c1 c2 b n).card ≤ n := by
    simpa using Finset.card_le_univ (konigReach K X χ c1 c2 b n)
  omega

private lemma konigReach_invariants {n : ℕ} {K : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    {χ : Finset (Fin n) → ℕ} {c1 c2 : ℕ} {a b : Fin n}
    (haX : a ∈ X) (hbX : b ∉ X)
    (ha_miss : ∀ e ∈ K, a ∈ e → χ e ≠ c1) :
    ∀ k, a ∉ konigReach K X χ c1 c2 b k ∧
      (∀ x ∈ konigReach K X χ c1 c2 b k, x ∈ X →
        ∃ y ∈ konigReach K X χ c1 c2 b k, y ∉ X ∧ ∃ e ∈ K, χ e = c1 ∧ x ∈ e ∧ y ∈ e) ∧
      (∀ y ∈ konigReach K X χ c1 c2 b k, y ∉ X → y ≠ b →
        ∃ x ∈ konigReach K X χ c1 c2 b k, x ∈ X ∧ ∃ e ∈ K, χ e = c2 ∧ x ∈ e ∧ y ∈ e) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [konigReach, Finset.mem_singleton]; intro h; exact hbX (h ▸ haX)
    · intro x hx hxX; simp only [konigReach, Finset.mem_singleton] at hx; exact (hbX (hx ▸ hxX)).elim
    · intro y hy _ hyb; simp only [konigReach, Finset.mem_singleton] at hy; exact (hyb hy).elim
  | succ k ih =>
    obtain ⟨iha, ihX, ihY⟩ := ih
    have hsub := konigReach_mono K X χ c1 c2 b k
    refine ⟨?_, ?_, ?_⟩
    · simp only [konigReach, konigStep, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      rintro ((ha1 | ⟨_, y, _, _, e, heK, hce, hae, _⟩) | ⟨⟨_, haNX⟩, _⟩)
      · exact iha ha1
      · exact ha_miss e heK hae hce
      · exact haNX haX
    · intro x hx hxX
      simp only [konigReach, konigStep, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hx
      rcases hx with (hx1 | ⟨_, y, hyR, hyNX, e, heK, hce, hxe, hye⟩) | ⟨⟨_, hxNX⟩, _⟩
      · obtain ⟨y, hyR, hyNX, e, heK, hce, hxe, hye⟩ := ihX x hx1 hxX
        exact ⟨y, hsub hyR, hyNX, e, heK, hce, hxe, hye⟩
      · exact ⟨y, hsub hyR, hyNX, e, heK, hce, hxe, hye⟩
      · exact (hxNX hxX).elim
    · intro y hy hyNX hyb
      simp only [konigReach, konigStep, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hy
      rcases hy with (hy1 | ⟨hyX, _⟩) | ⟨_, x, hxR, hxX, e, heK, hce, hxe, hye⟩
      · obtain ⟨x, hxR, hxX, e, heK, hce, hxe, hye⟩ := ihY y hy1 hyNX hyb
        exact ⟨x, hsub hxR, hxX, e, heK, hce, hxe, hye⟩
      · exact (hyNX hyX).elim
      · exact ⟨x, hsub hxR, hxX, e, heK, hce, hxe, hye⟩

private theorem konig_edge_coloring {n : ℕ}
    (K : Finset (Finset (Fin n))) (X : Finset (Fin n)) (Δ : ℕ)
    (hbip : ∀ e ∈ K, (e ∩ X).card = 1 ∧ e.card = 2)
    (hdeg : ∀ v : Fin n, (K.filter (v ∈ ·)).card ≤ Δ) :
    ∃ χ : Finset (Fin n) → ℕ,
      (∀ e ∈ K, χ e < Δ) ∧
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → (e ∩ f).Nonempty → χ e ≠ χ f) := by
  induction K using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert e0 K' he0 ih =>
    have hbip' : ∀ e ∈ K', (e ∩ X).card = 1 ∧ e.card = 2 := fun e he => hbip e (Finset.mem_insert_of_mem he)
    have hdeg' : ∀ v : Fin n, (K'.filter (v ∈ ·)).card ≤ Δ := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e0 K'))).trans (hdeg v)
    obtain ⟨χ, hlt, hprop⟩ := ih hbip' hdeg'
    obtain ⟨a, b, haX, hbX, hab, he0_eq⟩ := bip_edge_decomp (hbip e0 (Finset.mem_insert_self e0 K')).1
      (hbip e0 (Finset.mem_insert_self e0 K')).2
    have hdeg_lt : ∀ v ∈ e0, (K'.filter (v ∈ ·)).card < Δ := fun v hv => by
      have h1 : (insert e0 K').filter (v ∈ ·) = insert e0 (K'.filter (v ∈ ·)) := by
        rw [Finset.filter_insert, if_pos hv]
      have h2 : e0 ∉ K'.filter (v ∈ ·) := fun h => he0 (Finset.mem_filter.mp h).1
      have h3 := hdeg v
      rw [h1, Finset.card_insert_of_notMem h2] at h3
      omega
    obtain ⟨c1, hc1_lt, ha_miss⟩ := exists_missing_color χ a (hdeg_lt a (by rw [he0_eq]; simp))
    obtain ⟨c2, hc2_lt, hb_miss⟩ := exists_missing_color χ b (hdeg_lt b (by rw [he0_eq]; simp))
    by_cases hceq : c1 = c2
    · refine ⟨fun e => if e = e0 then c1 else χ e, ?_, ?_⟩
      · intro e he; dsimp only
        by_cases h : e = e0
        · rw [if_pos h]; exact hc1_lt
        · rw [if_neg h]; exact hlt e ((Finset.mem_insert.mp he).resolve_left h)
      · intro e he f hf hef hmt; dsimp only
        by_cases he' : e = e0 <;> by_cases hf' : f = e0
        · exact (hef (he'.trans hf'.symm)).elim
        · rw [if_pos he', if_neg hf']
          have hfK : f ∈ K' := (Finset.mem_insert.mp hf).resolve_left hf'
          obtain ⟨z, hz⟩ := hmt
          obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
          rw [he', he0_eq] at hze
          rcases Finset.mem_insert.mp hze with rfl | hzb
          · exact (ha_miss f hfK hzf).symm
          · rw [Finset.mem_singleton.mp hzb] at hzf; rw [hceq]; exact (hb_miss f hfK hzf).symm
        · rw [if_neg he', if_pos hf']
          have heK : e ∈ K' := (Finset.mem_insert.mp he).resolve_left he'
          obtain ⟨z, hz⟩ := hmt
          obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
          rw [hf', he0_eq] at hzf
          rcases Finset.mem_insert.mp hzf with rfl | hzb
          · exact ha_miss e heK hze
          · rw [Finset.mem_singleton.mp hzb] at hze; rw [hceq]; exact hb_miss e heK hze
        · rw [if_neg he', if_neg hf']
          exact hprop e ((Finset.mem_insert.mp he).resolve_left he')
            f ((Finset.mem_insert.mp hf).resolve_left hf') hef hmt
    · -- Kempe swap c1 <-> c2 on alternating component R of b!
      obtain ⟨kfp, _, hfp⟩ := konigReach_fp K' X χ c1 c2 b
      set R := konigReach K' X χ c1 c2 b kfp with hR_def
      obtain ⟨haNR, hRX, hRY⟩ := konigReach_invariants haX hbX ha_miss kfp
      have hbR : b ∈ R := by
        have h0 : b ∈ konigReach K' X χ c1 c2 b 0 := by simp [konigReach]
        have hmono : ∀ j, konigReach K' X χ c1 c2 b 0 ⊆ konigReach K' X χ c1 c2 b j := by
          intro j; induction j with
          | zero => exact Subset.refl _
          | succ j ih => exact ih.trans (konigReach_mono K' X χ c1 c2 b j)
        exact hmono kfp h0
      -- Closure property: for any e ∈ K' with χ e ∈ {c1, c2}, both endpoints of e are in R iff either is in R!
      have hclosed : ∀ e ∈ K', (χ e = c1 ∨ χ e = c2) → ∀ u ∈ e, ∀ v ∈ e, u ∈ R → v ∈ R := by
        intro e heK hce u hue v hve huR
        obtain ⟨x, y, hxX, hyNX, hxy, heq⟩ := bip_edge_decomp (hbip' e heK).1 (hbip' e heK).2
        have hstep : konigStep K' X χ c1 c2 R = R := by simpa [konigReach, hR_def] using hfp
        have hx_iff_y : x ∈ R ↔ y ∈ R := by
          rcases hce with h1 | h2
          · constructor
            · intro hxR
              obtain ⟨y', hy'R, hy'NX, e', he'K, hce', hxe', hy'e'⟩ := hRX x hxR hxX
              have hee' : e' = e := by
                by_contra hne
                exact hprop e' he'K e heK hne ⟨x, Finset.mem_inter.mpr ⟨hxe', by rw [heq]; simp⟩⟩ (hce'.trans h1.symm)
              subst hee'
              have hyy' : y = y' := bip_edge_unique_notX (hbip' e' he'K).1 (hbip' e' he'K).2
                (by rw [heq]; simp) hyNX hy'e' hy'NX
              exact hyy' ▸ hy'R
            · intro hyR
              rw [← hstep]
              simp only [konigStep, Finset.mem_union, Finset.mem_filter]
              exact Or.inl (Or.inr ⟨hxX, y, hyR, hyNX, e, heK, h1, by rw [heq]; simp, by rw [heq]; simp⟩)
          · constructor
            · intro hxR
              rw [← hstep]
              simp only [konigStep, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              exact Or.inr ⟨⟨Finset.mem_univ _, hyNX⟩, x, hxR, hxX, e, heK, h2, by rw [heq]; simp, by rw [heq]; simp⟩
            · intro hyR
              have hyb : y ≠ b := fun h => hb_miss e heK (by rw [← h, heq]; simp) h2
              obtain ⟨x', hx'R, hx'X, e', he'K, hce', hx'e', hye'⟩ := hRY y hyR hyNX hyb
              have hee' : e' = e := by
                by_contra hne
                exact hprop e' he'K e heK hne ⟨y, Finset.mem_inter.mpr ⟨hye', by rw [heq]; simp⟩⟩ (hce'.trans h2.symm)
              subst hee'
              have hxx' : x = x' := bip_edge_unique_X (hbip' e' he'K).1 (by rw [heq]; simp) hxX hx'e' hx'X
              exact hxx' ▸ hx'R
        rw [heq] at hue hve
        simp only [Finset.mem_insert, Finset.mem_singleton] at hue hve
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact huR
        · exact hx_iff_y.mp huR
        · exact hx_iff_y.mpr huR
        · exact huR
      -- Define swapped coloring on K' and give e0 color c1!
      let χ' : Finset (Fin n) → ℕ := fun e =>
        if e = e0 then c1
        else if (e ∩ R).Nonempty then (if χ e = c1 then c2 else if χ e = c2 then c1 else χ e)
        else χ e
      refine ⟨χ', ?_, ?_⟩
      · intro e he
        dsimp only [χ']
        by_cases h0 : e = e0
        · rw [if_pos h0]; exact hc1_lt
        · rw [if_neg h0]
          have heK : e ∈ K' := (Finset.mem_insert.mp he).resolve_left h0
          split_ifs <;> first | exact hc1_lt | exact hc2_lt | exact hlt e heK
      · intro e he f hf hef hmt
        dsimp only [χ']
        by_cases he0' : e = e0 <;> by_cases hf0' : f = e0
        · exact (hef (he0'.trans hf0'.symm)).elim
        · rw [if_pos he0', if_neg hf0']
          have hfK : f ∈ K' := (Finset.mem_insert.mp hf).resolve_left hf0'
          obtain ⟨z, hz⟩ := hmt
          obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
          rw [he0', he0_eq] at hze
          rcases Finset.mem_insert.mp hze with rfl | hzb
          · -- f meets e0 at z (= a) ∉ R!
            have hfNR : ¬ (f ∩ R).Nonempty ∨ (χ f ≠ c1 ∧ χ f ≠ c2) := by
              by_cases h12 : χ f = c1 ∨ χ f = c2
              · left; rintro ⟨w, hw⟩
                obtain ⟨hwf, hwR⟩ := Finset.mem_inter.mp hw
                exact haNR (hclosed f hfK h12 w hwf z hzf hwR)
              · right; push Not at h12; exact h12
            rcases hfNR with hnr | ⟨hn1, hn2⟩
            · rw [if_neg hnr]; exact (ha_miss f hfK hzf).symm
            · split_ifs <;> omega
          · -- f meets e0 at b ∈ R! So (f ∩ R).Nonempty is true, and χ f ≠ c2!
            rw [Finset.mem_singleton.mp hzb] at hzf
            have hfR : (f ∩ R).Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hzf, hbR⟩⟩
            rw [if_pos hfR]
            have hfn2 : χ f ≠ c2 := hb_miss f hfK hzf
            by_cases h1 : χ f = c1
            · rw [if_pos h1]; exact hceq
            · rw [if_neg h1, if_neg hfn2]; exact Ne.symm h1
        · rw [if_neg he0', if_pos hf0']
          have heK : e ∈ K' := (Finset.mem_insert.mp he).resolve_left he0'
          obtain ⟨z, hz⟩ := hmt
          obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
          rw [hf0', he0_eq] at hzf
          rcases Finset.mem_insert.mp hzf with rfl | hzb
          · have heNR : ¬ (e ∩ R).Nonempty ∨ (χ e ≠ c1 ∧ χ e ≠ c2) := by
              by_cases h12 : χ e = c1 ∨ χ e = c2
              · left; rintro ⟨w, hw⟩
                obtain ⟨hwe, hwR⟩ := Finset.mem_inter.mp hw
                exact haNR (hclosed e heK h12 w hwe z hze hwR)
              · right; push Not at h12; exact h12
            rcases heNR with hnr | ⟨hn1, hn2⟩
            · rw [if_neg hnr]; exact ha_miss e heK hze
            · split_ifs <;> omega
          · rw [Finset.mem_singleton.mp hzb] at hze
            have heR : (e ∩ R).Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hze, hbR⟩⟩
            rw [if_pos heR]
            have hen2 : χ e ≠ c2 := hb_miss e heK hze
            by_cases h1 : χ e = c1
            · rw [if_pos h1]; exact Ne.symm hceq
            · rw [if_neg h1, if_neg hen2]; exact h1
        · rw [if_neg he0', if_neg hf0']
          have heK : e ∈ K' := (Finset.mem_insert.mp he).resolve_left he0'
          have hfK : f ∈ K' := (Finset.mem_insert.mp hf).resolve_left hf0'
          have hne_c : χ e ≠ χ f := hprop e heK f hfK hef hmt
          obtain ⟨z, hz⟩ := hmt
          obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
          -- For any edge g ∈ {e, f} with χ g ∈ {c1, c2}, (g ∩ R).Nonempty ↔ z ∈ R!
          have hmem_iff : ∀ g ∈ K', z ∈ g → (χ g = c1 ∨ χ g = c2) → ((g ∩ R).Nonempty ↔ z ∈ R) := by
            intro g hgK hzg hcg
            constructor
            · rintro ⟨w, hw⟩; obtain ⟨hwg, hwR⟩ := Finset.mem_inter.mp hw
              exact hclosed g hgK hcg w hwg z hzg hwR
            · intro hzR; exact ⟨z, Finset.mem_inter.mpr ⟨hzg, hzR⟩⟩
          by_cases hzR : z ∈ R
          · by_cases heR : (e ∩ R).Nonempty <;> by_cases hfR : (f ∩ R).Nonempty
            · rw [if_pos heR, if_pos hfR]
              split_ifs <;> omega
            · rw [if_pos heR, if_neg hfR]
              have hfn : ¬ (χ f = c1 ∨ χ f = c2) := fun h => hfR ((hmem_iff f hfK hzf h).mpr hzR)
              split_ifs <;> omega
            · rw [if_neg heR, if_pos hfR]
              have hen : ¬ (χ e = c1 ∨ χ e = c2) := fun h => heR ((hmem_iff e heK hze h).mpr hzR)
              split_ifs <;> omega
            · rw [if_neg heR, if_neg hfR]; exact hne_c
          · by_cases heR : (e ∩ R).Nonempty <;> by_cases hfR : (f ∩ R).Nonempty
            · rw [if_pos heR, if_pos hfR]
              have hen : ¬ (χ e = c1 ∨ χ e = c2) := fun h => hzR ((hmem_iff e heK hze h).mp heR)
              have hfn : ¬ (χ f = c1 ∨ χ f = c2) := fun h => hzR ((hmem_iff f hfK hzf h).mp hfR)
              split_ifs <;> omega
            · rw [if_pos heR, if_neg hfR]
              have hen : ¬ (χ e = c1 ∨ χ e = c2) := fun h => hzR ((hmem_iff e heK hze h).mp heR)
              split_ifs <;> omega
            · rw [if_neg heR, if_pos hfR]
              have hfn : ¬ (χ f = c1 ∨ χ f = c2) := fun h => hzR ((hmem_iff f hfK hzf h).mp hfR)
              split_ifs <;> omega
            · rw [if_neg heR, if_neg hfR]; exact hne_c

/- ### Part 2: Gale-Shapley Stable-Matching Kernel on Any Induced Subgraph `H ⊆ K` -/

private def galvinOut {n : ℕ} (X : Finset (Fin n)) (χ : Finset (Fin n) → ℕ)
    (e f : Finset (Fin n)) : Prop :=
  e ≠ f ∧ ∃ z ∈ e ∩ f, (z ∈ X ∧ χ f < χ e) ∨ (z ∉ X ∧ χ e < χ f)

private def gsProp {n : ℕ} (X : Finset (Fin n)) (χ : Finset (Fin n) → ℕ)
    (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.filter fun e => ∀ f ∈ A, ∀ x ∈ X, x ∈ e → x ∈ f → χ e ≤ χ f

private lemma gale_shapley_aux {n : ℕ} (X : Finset (Fin n)) (χ : Finset (Fin n) → ℕ)
    (H : Finset (Finset (Fin n)))
    (hbip : ∀ e ∈ H, (e ∩ X).card = 1 ∧ e.card = 2)
    (hprop : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → χ e ≠ χ f) :
    ∀ k, ∀ A ⊆ H, A.card ≤ k →
      (∀ e ∈ H \ A, ∃ f ∈ gsProp X χ A, ∃ y, y ∉ X ∧ y ∈ e ∧ y ∈ f ∧ χ e < χ f) →
      ∃ I ⊆ H,
        (∀ e ∈ I, ∀ f ∈ I, e ≠ f → ¬ (e ∩ f).Nonempty) ∧
        (∀ e ∈ H \ I, ∃ f ∈ I, galvinOut X χ e f) := by
  intro k
  induction k with
  | zero =>
    intro A hAH hA0 hInv
    have hAem : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA0)
    have hHem : H = ∅ := by
      by_contra hne
      obtain ⟨e, heH⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨f, hfP, _⟩ := hInv e (Finset.mem_sdiff.mpr ⟨heH, by simp [hAem]⟩)
      have hfA : f ∈ A := (Finset.mem_filter.mp hfP).1
      rw [hAem] at hfA; exact Finset.notMem_empty _ hfA
    exact ⟨∅, Finset.empty_subset H, fun _ h => (Finset.notMem_empty _ h).elim,
      fun e he => (Finset.notMem_empty e (hHem ▸ (Finset.mem_sdiff.mp he).1)).elim⟩
  | succ k ih =>
    intro A hAH hAk hInv
    set P := gsProp X χ A with hP_def
    have hPA : P ⊆ A := Finset.filter_subset _ A
    have hPH : P ⊆ H := hPA.trans hAH
    by_cases hmatch : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → ¬ (e ∩ f).Nonempty
    · refine ⟨P, hPH, hmatch, fun e he => ?_⟩
      obtain ⟨heH, heNP⟩ := Finset.mem_sdiff.mp he
      by_cases heA : e ∈ A
      · -- e ∈ A \ P: pick minimum-χ edge in A at e's unique X-endpoint!
        obtain ⟨a, _, haX, _, _, heq⟩ := bip_edge_decomp (hbip e heH).1 (hbip e heH).2
        have hae : a ∈ e := by rw [heq]; simp
        have hne : (A.filter (a ∈ ·)).Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heA, hae⟩⟩
        obtain ⟨f, hf_in, hf_min⟩ := Finset.exists_min_image (A.filter (a ∈ ·)) χ hne
        obtain ⟨hfA, haf⟩ := Finset.mem_filter.mp hf_in
        have hfP : f ∈ P := by
          refine Finset.mem_filter.mpr ⟨hfA, fun g hgA x hxX hxf hxg => ?_⟩
          have hxa : x = a := bip_edge_unique_X (hbip f (hAH hfA)).1 hxf hxX haf haX
          subst hxa
          exact hf_min g (Finset.mem_filter.mpr ⟨hgA, hxg⟩)
        have hfe : f ≠ e := fun h => heNP (h ▸ hfP)
        have hlt : χ f < χ e := by
          have hle := hf_min e (Finset.mem_filter.mpr ⟨heA, hae⟩)
          have hne_c := hprop f (hAH hfA) e heH hfe ⟨a, Finset.mem_inter.mpr ⟨haf, hae⟩⟩
          omega
        exact ⟨f, hfP, hfe.symm, a, Finset.mem_inter.mpr ⟨hae, haf⟩, Or.inl ⟨haX, hlt⟩⟩
      · -- e ∈ H \ A: use hInv!
        obtain ⟨f, hfP, y, hyNX, hye, hyf, hlt⟩ := hInv e (Finset.mem_sdiff.mpr ⟨heH, heA⟩)
        have hef : e ≠ f := fun h => heNP (h ▸ hfP)
        exact ⟨f, hfP, hef, y, Finset.mem_inter.mpr ⟨hye, hyf⟩, Or.inr ⟨hyNX, hlt⟩⟩
    · -- P is not a matching: pick colliding e1, e2 ∈ P sharing some y ∉ X with χ e1 < χ e2!
      push Not at hmatch
      obtain ⟨e1, he1P, e2, he2P, hne12, ⟨z, hz⟩⟩ := hmatch
      obtain ⟨hze1, hze2⟩ := Finset.mem_inter.mp hz
      have hzNX : z ∉ X := by
        intro hzX
        have hle1 := (Finset.mem_filter.mp he1P).2 e2 (hPA he2P) z hzX hze1 hze2
        have hle2 := (Finset.mem_filter.mp he2P).2 e1 (hPA he1P) z hzX hze2 hze1
        have hne_c := hprop e1 (hPH he1P) e2 (hPH he2P) hne12 ⟨z, hz⟩
        omega
      have hne_c : χ e1 ≠ χ e2 := hprop e1 (hPH he1P) e2 (hPH he2P) hne12 ⟨z, hz⟩
      -- WLOG pick elo, ehi with χ elo < χ ehi
      have hex_pair : ∃ elo ∈ P, ∃ ehi ∈ P, elo ≠ ehi ∧ z ∈ elo ∧ z ∈ ehi ∧ χ elo < χ ehi := by
        by_cases hlt : χ e1 < χ e2
        · exact ⟨e1, he1P, e2, he2P, hne12, hze1, hze2, hlt⟩
        · exact ⟨e2, he2P, e1, he1P, hne12.symm, hze2, hze1, by omega⟩
      obtain ⟨elo, heloP, ehi, hehiP, hnelh, hzlo, hzhi, hlt_lh⟩ := hex_pair
      set A' := A.erase elo with hA'_def
      have hA'H : A' ⊆ H := (Finset.erase_subset elo A).trans hAH
      have hA'k : A'.card ≤ k := by
        have := Finset.card_erase_add_one (hPA heloP); rw [hA'_def]; omega
      have hP_sub : P.erase elo ⊆ gsProp X χ A' := by
        intro f hf
        obtain ⟨hfl, hfP⟩ := Finset.mem_erase.mp hf
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hfl, hPA hfP⟩, fun g hg x hxX hxf hxg => ?_⟩
        exact (Finset.mem_filter.mp hfP).2 g (Finset.mem_of_mem_erase hg) x hxX hxf hxg
      have hehiP' : ehi ∈ gsProp X χ A' := hP_sub (Finset.mem_erase.mpr ⟨hnelh.symm, hehiP⟩)
      have hInv' : ∀ e ∈ H \ A', ∃ f ∈ gsProp X χ A', ∃ y, y ∉ X ∧ y ∈ e ∧ y ∈ f ∧ χ e < χ f := by
        intro e he
        obtain ⟨heH, heNA'⟩ := Finset.mem_sdiff.mp he
        by_cases helo : e = elo
        · subst helo
          exact ⟨ehi, hehiP', z, hzNX, hzlo, hzhi, hlt_lh⟩
        · have heNA : e ∉ A := fun h => heNA' (Finset.mem_erase.mpr ⟨helo, h⟩)
          obtain ⟨f, hfP, y, hyNX, hye, hyf, hlt⟩ := hInv e (Finset.mem_sdiff.mpr ⟨heH, heNA⟩)
          by_cases hfl : f = elo
          · subst hfl
            have hyz : y = z := bip_edge_unique_notX (hbip f (hPH hfP)).1 (hbip f (hPH hfP)).2
              hyf hyNX hzlo hzNX
            subst hyz
            exact ⟨ehi, hehiP', y, hyNX, hye, hzhi, lt_trans hlt hlt_lh⟩
          · exact ⟨f, hP_sub (Finset.mem_erase.mpr ⟨hfl, hfP⟩), y, hyNX, hye, hyf, hlt⟩
      exact ih A' hA'H hA'k hInv'

private lemma gale_shapley_kernel {n : ℕ} (X : Finset (Fin n)) (χ : Finset (Fin n) → ℕ)
    (H : Finset (Finset (Fin n)))
    (hbip : ∀ e ∈ H, (e ∩ X).card = 1 ∧ e.card = 2)
    (hprop : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → χ e ≠ χ f) :
    ∃ I ⊆ H,
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → ¬ (e ∩ f).Nonempty) ∧
      (∀ e ∈ H \ I, ∃ f ∈ I, galvinOut X χ e f) :=
  gale_shapley_aux X χ H hbip hprop H.card H (Subset.refl H) (le_refl _)
    (fun _ h => by simp at h)

/- ### Part 3: Bondy-Boppana-Siegel Kernel List-Coloring Lemma -/

private lemma kernel_list_coloring {n : ℕ} (hn : 0 < n)
    (out : Finset (Fin n) → Finset (Fin n) → Prop)
    (K : Finset (Finset (Fin n)))
    (hker : ∀ H ⊆ K, ∃ I ⊆ H,
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → ¬ (e ∩ f).Nonempty) ∧
      (∀ e ∈ H \ I, ∃ f ∈ I, out e f)) :
    ∀ s, ∀ L : Finset (Fin n) → Finset (Fin n),
      (∑ e ∈ K, (L e).card) ≤ s →
      (∀ e ∈ K, (K.filter (out e)).card < (L e).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ e ∈ K, c e ∈ L e) ∧
        (∀ e ∈ K, ∀ f ∈ K, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f) := by
  intro s
  induction s generalizing K with
  | zero =>
    intro L hs hL
    have hKem : K = ∅ := by
      by_contra hne
      obtain ⟨e, heK⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < (L e).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (hL e heK)
      have hle : (L e).card ≤ ∑ x ∈ K, (L x).card :=
        Finset.single_le_sum (f := fun x => (L x).card) (fun _ _ => Nat.zero_le _) heK
      omega
    exact ⟨fun _ => ⟨0, hn⟩, fun _ h => (Finset.notMem_empty _ (hKem ▸ h)).elim,
      fun _ h => (Finset.notMem_empty _ (hKem ▸ h)).elim⟩
  | succ s ih =>
    intro L hs hL
    by_cases hKem : K = ∅
    · exact ⟨fun _ => ⟨0, hn⟩, fun _ h => (Finset.notMem_empty _ (hKem ▸ h)).elim,
        fun _ h => (Finset.notMem_empty _ (hKem ▸ h)).elim⟩
    · obtain ⟨e0, he0K⟩ := Finset.nonempty_iff_ne_empty.mpr hKem
      have hL0_pos : 0 < (L e0).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (hL e0 he0K)
      obtain ⟨γ, hγ0⟩ := Finset.card_pos.mp hL0_pos
      set H := K.filter fun e => γ ∈ L e with hH_def
      have hHK : H ⊆ K := Finset.filter_subset _ K
      obtain ⟨I, hIH, hIind, hIabs⟩ := hker H hHK
      have hIK : I ⊆ K := hIH.trans hHK
      have hIne : I.Nonempty := by
        by_contra hIem
        have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIem
        have he0H : e0 ∈ H := Finset.mem_filter.mpr ⟨he0K, hγ0⟩
        obtain ⟨f, hfI, _⟩ := hIabs e0 (Finset.mem_sdiff.mpr ⟨he0H, by simp [hI0]⟩)
        rw [hI0] at hfI; exact Finset.notMem_empty _ hfI
      set K' := K \ I with hK'_def
      let L' : Finset (Fin n) → Finset (Fin n) := fun e => (L e).erase γ
      have hker' : ∀ H' ⊆ K', ∃ I' ⊆ H',
          (∀ e ∈ I', ∀ f ∈ I', e ≠ f → ¬ (e ∩ f).Nonempty) ∧
          (∀ e ∈ H' \ I', ∃ f ∈ I', out e f) := fun H' hH' => hker H' (hH'.trans Finset.sdiff_subset)
      have hs' : (∑ e ∈ K', (L' e).card) ≤ s := by
        have hle1 : ∑ e ∈ K', (L' e).card ≤ ∑ e ∈ K', (L e).card :=
          Finset.sum_le_sum fun e _ => Finset.card_le_card (Finset.erase_subset γ (L e))
        have hposI : 1 ≤ ∑ e ∈ I, (L e).card := by
          obtain ⟨e1, he1I⟩ := hIne
          have hγ1 : γ ∈ L e1 := (Finset.mem_filter.mp (hIH he1I)).2
          have h1 : 1 ≤ (L e1).card := Finset.card_pos.mpr ⟨γ, hγ1⟩
          exact h1.trans (Finset.single_le_sum (f := fun x => (L x).card) (fun _ _ => Nat.zero_le _) he1I)
        have hsum_part : (∑ e ∈ K', (L e).card) + ∑ e ∈ I, (L e).card = ∑ e ∈ K, (L e).card := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hIK]
        omega
      have hL' : ∀ e ∈ K', (K'.filter (out e)).card < (L' e).card := by
        intro e heK'
        obtain ⟨heK, heNI⟩ := Finset.mem_sdiff.mp heK'
        by_cases hγe : γ ∈ L e
        · have heH : e ∈ H := Finset.mem_filter.mpr ⟨heK, hγe⟩
          obtain ⟨f, hfI, hout⟩ := hIabs e (Finset.mem_sdiff.mpr ⟨heH, heNI⟩)
          have hssub : K'.filter (out e) ⊂ K.filter (out e) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun heq => ?_⟩
            have hf_in : f ∈ K.filter (out e) := Finset.mem_filter.mpr ⟨hIK hfI, hout⟩
            rw [← heq] at hf_in
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf_in).1).2 hfI
          have hlt1 := Finset.card_lt_card hssub
          have hlt2 := hL e heK
          have her : (L' e).card + 1 = (L e).card := Finset.card_erase_add_one hγe
          omega
        · have heq : L' e = L e := Finset.erase_eq_of_notMem hγe
          rw [heq]
          exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans_lt (hL e heK)
      obtain ⟨c', hc'L, hc'p⟩ := ih K' hker' L' hs' hL'
      refine ⟨fun e => if e ∈ I then γ else c' e, ?_, ?_⟩
      · intro e heK; dsimp only
        by_cases heI : e ∈ I
        · rw [if_pos heI]; exact (Finset.mem_filter.mp (hIH heI)).2
        · rw [if_neg heI]
          exact Finset.mem_of_mem_erase (hc'L e (Finset.mem_sdiff.mpr ⟨heK, heI⟩))
      · intro e heK f hfK hef hmt; dsimp only
        by_cases heI : e ∈ I <;> by_cases hfI : f ∈ I
        · exact (hIind e heI f hfI hef hmt).elim
        · rw [if_pos heI, if_neg hfI]
          have := hc'L f (Finset.mem_sdiff.mpr ⟨hfK, hfI⟩)
          exact (Finset.mem_erase.mp this).1.symm
        · rw [if_neg heI, if_pos hfI]
          have := hc'L e (Finset.mem_sdiff.mpr ⟨heK, heI⟩)
          exact (Finset.mem_erase.mp this).1
        · rw [if_neg heI, if_neg hfI]
          exact hc'p e (Finset.mem_sdiff.mpr ⟨heK, heI⟩) f (Finset.mem_sdiff.mpr ⟨hfK, hfI⟩) hef hmt

/- ### Part 4: Galvin's List Edge-Coloring Theorem (1995) -/

theorem galvin_list_coloring {n : ℕ} (hn : 0 < n)
    (K : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (hbip : ∀ e ∈ K, (e ∩ X).card = 1 ∧ e.card = 2)
    (L : Finset (Fin n) → Finset (Fin n))
    (hL : ∀ e ∈ K, ∀ v : Fin n, (K.filter (v ∈ ·)).card ≤ (L e).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ e ∈ K, c e ∈ L e) ∧
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f) := by
  let Δ := Finset.sup (Finset.univ : Finset (Fin n)) fun v => (K.filter (v ∈ ·)).card
  have hdeg : ∀ v : Fin n, (K.filter (v ∈ ·)).card ≤ Δ := fun v =>
    Finset.le_sup (f := fun v => (K.filter (v ∈ ·)).card) (Finset.mem_univ v)
  have hΔ_le : ∀ e ∈ K, Δ ≤ (L e).card := fun e he =>
    Finset.sup_le fun v _ => hL e he v
  obtain ⟨χ, hχlt, hχprop⟩ := konig_edge_coloring K X Δ hbip hdeg
  have hker : ∀ H ⊆ K, ∃ I ⊆ H,
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → ¬ (e ∩ f).Nonempty) ∧
      (∀ e ∈ H \ I, ∃ f ∈ I, galvinOut X χ e f) := fun H hHK =>
    gale_shapley_kernel X χ H (fun e he => hbip e (hHK he))
      (fun e he f hf => hχprop e (hHK he) f (hHK hf))
  have hout_lt : ∀ e ∈ K, (K.filter (galvinOut X χ e)).card < (L e).card := by
    intro e heK
    obtain ⟨a, b, haX, hbX, hab, heq⟩ := bip_edge_decomp (hbip e heK).1 (hbip e heK).2
    let Sa := K.filter fun f => f ≠ e ∧ a ∈ f ∧ χ f < χ e
    let Sb := K.filter fun f => f ≠ e ∧ b ∈ f ∧ χ e < χ f
    have hsub : K.filter (galvinOut X χ e) ⊆ Sa ∪ Sb := by
      intro f hf
      obtain ⟨hfK, hef, z, hz, hcase⟩ := Finset.mem_filter.mp hf
      obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
      rw [heq] at hze
      rcases Finset.mem_insert.mp hze with rfl | hzb
      · rcases hcase with ⟨_, hlt⟩ | ⟨hzNX, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfK, hef.symm, hzf, hlt⟩)
        · exact (hzNX haX).elim
      · rw [Finset.mem_singleton.mp hzb] at hzf hcase
        rcases hcase with ⟨hbX', _⟩ | ⟨_, hlt⟩
        · exact (hbX hbX').elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfK, hef.symm, hzf, hlt⟩)
    have hSa_inj : Set.InjOn χ (Sa : Set (Finset (Fin n))) := fun f1 hf1 f2 hf2 heq_c => by
      by_contra hne
      obtain ⟨hf1K, _, ha1, _⟩ := Finset.mem_filter.mp hf1
      obtain ⟨hf2K, _, ha2, _⟩ := Finset.mem_filter.mp hf2
      exact hχprop f1 hf1K f2 hf2K hne ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩ heq_c
    have hSb_inj : Set.InjOn χ (Sb : Set (Finset (Fin n))) := fun f1 hf1 f2 hf2 heq_c => by
      by_contra hne
      obtain ⟨hf1K, _, hb1, _⟩ := Finset.mem_filter.mp hf1
      obtain ⟨hf2K, _, hb2, _⟩ := Finset.mem_filter.mp hf2
      exact hχprop f1 hf1K f2 hf2K hne ⟨b, Finset.mem_inter.mpr ⟨hb1, hb2⟩⟩ heq_c
    have hSa_card : Sa.card ≤ χ e := by
      rw [← Finset.card_image_of_injOn hSa_inj]
      have hsub_r : Sa.image χ ⊆ Finset.range (χ e) := by
        intro c hc; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2.2
      exact (Finset.card_le_card hsub_r).trans (by simp)
    have hSb_card : Sb.card ≤ Δ - 1 - χ e := by
      rw [← Finset.card_image_of_injOn hSb_inj]
      have hsub_r : Sb.image χ ⊆ Finset.Ico (χ e + 1) Δ := by
        intro c hc; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hfK, _, _, hgt⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_Ico.mpr ⟨by omega, hχlt f hfK⟩
      exact (Finset.card_le_card hsub_r).trans (by rw [Nat.card_Ico]; omega)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le Sa Sb)
    have h2 := hχlt e heK
    have h3 := hΔ_le e heK
    omega
  exact kernel_list_coloring hn (galvinOut X χ) K hker (∑ e ∈ K, (L e).card) L (le_refl _) hout_lt

end E19GalvinWave19

namespace E19TargetBWave19

open Finset E19AlonTarsi E19ERTWave15 E19VizingWave17 E19GalvinWave19
open scoped Classical

/-- Exact-`c` forbidden palette of a block `e` from precolored `U0` and `b` (color `g`). -/
def forb {n : ℕ} (b : Finset (Fin n)) (U0 : Finset (Finset (Fin n)))
    (g : Fin n) (c : Finset (Fin n) → Fin n) (e : Finset (Fin n)) : Finset (Fin n) :=
  ((U0.filter fun a => (e ∩ a).Nonempty).image c) ∪ (if (e ∩ b).Nonempty then {g} else ∅)

private lemma not_mem_forb_spec {n : ℕ} {b e : Finset (Fin n)} {U0 : Finset (Finset (Fin n))}
    {g col : Fin n} {c : Finset (Fin n) → Fin n} (hnot : col ∉ forb b U0 g c e) :
    ((e ∩ b).Nonempty → col ≠ g) ∧ (∀ a ∈ U0, (e ∩ a).Nonempty → col ≠ c a) := by
  refine ⟨fun hmb heq => ?_, fun a ha hma heq => ?_⟩
  · apply hnot; exact Finset.mem_union_right _ (by rw [if_pos hmb]; exact Finset.mem_singleton.mpr heq)
  · apply hnot; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hma⟩, heq.symm⟩)

/-- Compact connectedness predicate matching `X ≠ ∅` notation. -/
def ConnNe {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ X ⊆ G, X ≠ ∅ → G \ X ≠ ∅ → ∃ x ∈ X, ∃ y ∈ G \ X, (x ∩ y).Nonempty

private lemma conn_iff_connNe {n : ℕ} {G : Finset (Finset (Fin n))} : Conn G ↔ ConnNe G := by
  constructor
  · intro h X hX hXne hDne
    exact h X hX (Finset.nonempty_iff_ne_empty.mpr hXne) (Finset.nonempty_iff_ne_empty.mpr hDne)
  · intro h X hX hXne hDne
    exact h X hX (Finset.nonempty_iff_ne_empty.mp hXne) (Finset.nonempty_iff_ne_empty.mp hDne)

/-- Peel `W \ P` onto an already-colored core `P ⊆ W`, avoiding `forb b U0 g c`. -/
private theorem peel_W_onto_P {n : ℕ}
    (b : Finset (Fin n)) (U0 P W : Finset (Finset (Fin n))) (hPW : P ⊆ W)
    (g : Fin n) (c c0 : Finset (Fin n) → Fin n)
    (hc0_b : ∀ e ∈ P, (e ∩ b).Nonempty → c0 e ≠ g)
    (hc0_p : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).Nonempty → c0 e ≠ c0 f)
    (hc0_U0 : ∀ e ∈ P, ∀ a ∈ U0, (e ∩ a).Nonempty → c0 e ≠ c a)
    (hpeel : ∀ S ⊆ W \ P, S ≠ ∅ →
      ∃ e ∈ S, (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        (forb b U0 g c e).card < n) :
    ∃ cW : Finset (Fin n) → Fin n,
      (∀ e ∈ W, (e ∩ b).Nonempty → cW e ≠ g) ∧
      (∀ e ∈ W, ∀ f ∈ W, e ≠ f → (e ∩ f).Nonempty → cW e ≠ cW f) ∧
      (∀ e ∈ W, ∀ a ∈ U0, (e ∩ a).Nonempty → cW e ≠ c a) := by
  classical
  have hind : ∀ k : ℕ, ∀ S ⊆ W \ P, S.card = k →
      ∃ cS : Finset (Fin n) → Fin n,
        (∀ e ∈ P ∪ S, (e ∩ b).Nonempty → cS e ≠ g) ∧
        (∀ e ∈ P ∪ S, ∀ f ∈ P ∪ S, e ≠ f → (e ∩ f).Nonempty → cS e ≠ cS f) ∧
        (∀ e ∈ P ∪ S, ∀ a ∈ U0, (e ∩ a).Nonempty → cS e ≠ c a) := by
    intro k
    induction k with
    | zero =>
      intro S _ hk
      have hSe : S = ∅ := Finset.card_eq_zero.mp hk
      subst hSe; rw [Finset.union_empty]; exact ⟨c0, hc0_b, hc0_p, hc0_U0⟩
    | succ k ih =>
      intro S hSsub hScard
      obtain ⟨e, heS, hlt⟩ := hpeel S hSsub (Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)))
      have heNP : e ∉ P := (Finset.mem_sdiff.mp (hSsub heS)).2
      have hSer_sub : S.erase e ⊆ W \ P := (Finset.erase_subset _ _).trans hSsub
      have hSer_card : (S.erase e).card = k := by have := Finset.card_erase_add_one heS; omega
      obtain ⟨c', hc'_b, hc'_p, hc'_U0⟩ := ih (S.erase e) hSer_sub hSer_card
      have hU_eq : (P ∪ S).erase e = P ∪ S.erase e := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hxe, h⟩ => h.elim (fun hg => Or.inl hg) (fun hs => Or.inr ⟨hxe, hs⟩),
               fun h => h.elim (fun hg => ⟨fun h' => heNP (h' ▸ hg), Or.inl hg⟩)
                 (fun ⟨hxe, hs⟩ => ⟨hxe, Or.inr hs⟩)⟩
      let F : Finset (Fin n) :=
        (((P ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c') ∪ forb b U0 g c e
      have hFcard : F.card ≤ (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
          (forb b U0 g c e).card := by
        rw [hU_eq]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      have hfree_pos : 0 < (Finset.univ \ F).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨ce, hce⟩ := Finset.card_pos.mp hfree_pos
      have hce_notF : ce ∉ F := (Finset.mem_sdiff.mp hce).2
      have hce_notforb : ce ∉ forb b U0 g c e := fun h => hce_notF (Finset.mem_union_right _ h)
      have hce_spec := not_mem_forb_spec hce_notforb
      refine ⟨fun x => if x = e then ce else c' x, ?_, ?_, ?_⟩
      · intro x hx hxb; dsimp only
        by_cases hxe : x = e
        · subst hxe; rw [if_pos rfl]; exact hce_spec.1 hxb
        · rw [if_neg hxe]; exact hc'_b x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩) hxb
      · intro x hx y hy hxy hmeet heq; dsimp only at heq
        by_cases hxe : x = e <;> by_cases hye : y = e
        · exact hxy (hxe.trans hye.symm)
        · have hy' : y ∈ P ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩
          rw [if_pos hxe, if_neg hye] at heq; subst hxe
          exact hce_notF (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy', hmeet⟩, heq.symm⟩))
        · have hx' : x ∈ P ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩
          rw [if_neg hxe, if_pos hye] at heq; subst hye
          exact hce_notF (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', by rw [Finset.inter_comm]; exact hmeet⟩, heq⟩))
        · rw [if_neg hxe, if_neg hye] at heq
          exact hc'_p x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩)
            y (hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩) hxy hmeet heq
      · intro x hx a ha hmeet heq; dsimp only at heq
        by_cases hxe : x = e
        · subst hxe; rw [if_pos rfl] at heq; exact hce_spec.2 a ha hmeet heq
        · rw [if_neg hxe] at heq
          exact hc'_U0 x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩) a ha hmeet heq
  obtain ⟨cW, h1, h2, h3⟩ := hind (W \ P).card (W \ P) Subset.rfl rfl
  rw [Finset.union_sdiff_of_subset hPW] at h1 h2 h3
  exact ⟨cW, h1, h2, h3⟩

/-- Color `Q` via Alon-Tarsi avoiding `forb b U0 g c` and an already-colored set `G_prev` (`∅` or `R`). -/
private theorem color_Q_avoiding {n : ℕ} (hn : 0 < n)
    (b : Finset (Fin n)) (U0 G_prev Q : Finset (Finset (Fin n)))
    (g : Fin n) (c c_prev : Finset (Fin n) → Fin n)
    (AQ : Finset (Finset (Fin n) × Finset (Fin n)))
    (hAQsub : AQ ⊆ Q ×ˢ Q)
    (hAQcov : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ AQ ∨ (y, x) ∈ AQ)
    (hAQEE : ((AQ.powerset.filter fun H => ∀ v ∈ Q, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
             ((AQ.powerset.filter fun H => ∀ v ∈ Q, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card)
    (hAQout : ∀ e ∈ Q, (AQ.filter (·.1 = e)).card +
      (G_prev.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card < n) :
    ∃ cQ : Finset (Fin n) → Fin n,
      (∀ e ∈ Q, (e ∩ b).Nonempty → cQ e ≠ g) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (x ∩ y).Nonempty → cQ x ≠ cQ y) ∧
      (∀ e ∈ Q, ∀ f ∈ G_prev, (e ∩ f).Nonempty → cQ e ≠ c_prev f) ∧
      (∀ e ∈ Q, ∀ a ∈ U0, (e ∩ a).Nonempty → cQ e ≠ c a) := by
  classical
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ \ (forb b U0 g c e ∪ (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
  have hlist_gt : ∀ e ∈ Q, (AQ.filter (·.1 = e)).card < (lists e).card := by
    intro e he
    have ho := hAQout e he
    have hu := Finset.card_union_le (forb b U0 g c e) ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
    have hP : ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card ≤
        (G_prev.filter fun f => (e ∩ f).Nonempty).card := Finset.card_image_le
    have hlc : (lists e).card = n -
        (forb b U0 g c e ∪ (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card := by
      dsimp only [lists]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨cQ, hcQL, hcQprop⟩ := alon_tarsi_list_coloring hn Q AQ hAQsub hAQcov hAQEE lists hlist_gt
  refine ⟨cQ, ?_, hcQprop, ?_, ?_⟩
  · intro e he hmb
    have hnot := (Finset.mem_sdiff.mp (hcQL e he)).2
    exact (not_mem_forb_spec fun h => hnot (Finset.mem_union_left _ h)).1 hmb
  · intro e he f hf hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcQL e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hmeet⟩, heq.symm⟩))
  · intro e he a ha hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcQL e he)).2
    exact (not_mem_forb_spec fun h => hnot (Finset.mem_union_left _ h)).2 a ha hmeet heq

/-- Color `R` component-by-component avoiding `forb b U0 g c` and an already-colored set `G_prev` (`∅` or `Q`)
using ANY of:
  (1) Q-deficit unbounded independent-set cover Hall SDR,
  (2) Component-local Alon-Tarsi,
  (3) Component-local Misra-Gries Vizing edge-coloring (`vz`),
  (4) Full Non-Gallai-Tree ERT (strict slack / different lists / cherry / even cycle). -/
private theorem color_R_avoiding {n : ℕ} (hn : 0 < n)
    (b : Finset (Fin n)) (U0 G_prev R : Finset (Finset (Fin n)))
    (g : Fin n) (c c_prev : Finset (Fin n) → Fin n)
    (hcomp : ∀ K : Finset (Finset (Fin n)),
      (K ⊆ R ∧ K ≠ ∅ ∧ ConnNe K ∧ ∀ x ∈ K, ∀ y ∈ R \ K, ¬ (x ∩ y).Nonempty) →
      (∃ F : Finset (Finset (Finset (Fin n))), K ⊆ F.biUnion id ∧
        (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
        ∀ S ⊆ F, S.card + (G_prev.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty).card ≤
          (S.biUnion fun I => Finset.univ \ I.biUnion fun v => forb b U0 g c v).card) ∨
      (∃ AK ⊆ K ×ˢ K,
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ AK ∨ (y, x) ∈ AK) ∧
        ((AK.powerset.filter fun H => ∀ v ∈ K, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
        ((AK.powerset.filter fun H => ∀ v ∈ K, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card ∧
        ∀ e ∈ K, (AK.filter (·.1 = e)).card + (G_prev.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card < n) ∨
      ((∀ e ∈ K, e.card = 2) ∧
        ∀ v : Fin n, (K.filter (v ∈ ·)).card + 1 + (K.biUnion fun e => forb b U0 g c e).card +
          (G_prev.filter fun q => ∃ e ∈ K, (e ∩ q).Nonempty).card ≤ n) ∨
      ((∃ X : Finset (Fin n), ∀ e ∈ K, (e ∩ X).card = 1 ∧ e.card = 2) ∧
        ∀ e ∈ K, ∀ v : Fin n, (K.filter (v ∈ ·)).card +
          (G_prev.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card ≤ n) ∨
      ((∀ e ∈ K, ((K.erase e).filter fun f => (e ∩ f).Nonempty).card +
          (G_prev.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card ≤ n) ∧
        ((∃ y ∈ K, ((K.erase y).filter fun f => (y ∩ f).Nonempty).card +
          (G_prev.filter fun f => (y ∩ f).Nonempty).card + (forb b U0 g c y).card < n) ∨
        (G_prev = ∅ ∧ ∃ x ∈ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧
          forb b U0 g c y \ forb b U0 g c x ≠ ∅ ∧ ConnNe (K.erase x)) ∨
        (∃ B ⊆ K, ConnNe B ∧
          ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ ¬ (u ∩ w).Nonempty ∧
            ConnNe ((B.erase u).erase w) ∧ ConnNe (B.erase v)) ∨
        (∃ B ⊆ K, 4 ≤ B.card ∧ Even B.card ∧ ConnNe B ∧
          ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)))) :
    ∃ cR : Finset (Fin n) → Fin n,
      (∀ e ∈ R, (e ∩ b).Nonempty → cR e ≠ g) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → (x ∩ y).Nonempty → cR x ≠ cR y) ∧
      (∀ e ∈ R, ∀ f ∈ G_prev, (e ∩ f).Nonempty → cR e ≠ c_prev f) ∧
      (∀ e ∈ R, ∀ a ∈ U0, (e ∩ a).Nonempty → cR e ≠ c a) := by
  classical
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ \ (forb b U0 g c e ∪ (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
  have hlist_card : ∀ e, n - ((G_prev.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card) ≤ (lists e).card := by
    intro e
    have hu := Finset.card_union_le (forb b U0 g c e) ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
    have hP : ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card ≤
        (G_prev.filter fun f => (e ∩ f).Nonempty).card := Finset.card_image_le
    have hlc : (lists e).card = n -
        (forb b U0 g c e ∪ (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card := by
      dsimp only [lists]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨cR, hcRL, hcRprop⟩ := multi_component_pair_hall_ert_list_color hn (L := lists) (by
    intro K hKR hKne hKconn hKsep
    have hKarg : K ⊆ R ∧ K ≠ ∅ ∧ ConnNe K ∧ ∀ x ∈ K, ∀ y ∈ R \ K, ¬ (x ∩ y).Nonempty :=
      ⟨hKR, Finset.nonempty_iff_ne_empty.mp hKne, conn_iff_connNe.mp hKconn,
        fun x hx y hy hm => hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hKsep x hx y hy))⟩
    rcases hcomp K hKarg with ⟨F, hcovF, hindF, hhallF⟩ | ⟨AK, hAKsub, hAKcov, hAKEE, hAKout⟩ | ⟨hK2, hKvdeg⟩ | ⟨⟨X, hXbip⟩, hKgv⟩ | ⟨hdegK, hert⟩
    · left
      refine ⟨F, hcovF, hindF, fun S hSF => ?_⟩
      let Qhit := G_prev.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty
      let Bad := Qhit.image c_prev
      let Base := S.biUnion fun I => Finset.univ \ I.biUnion fun v => forb b U0 g c v
      have hsub : Base \ Bad ⊆ S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ lists v := by
        intro γ hγ
        obtain ⟨hγBase, hγNotBad⟩ := Finset.mem_sdiff.mp hγ
        obtain ⟨I, hIS, hγI⟩ := Finset.mem_biUnion.mp hγBase
        obtain ⟨_, hγNotForb⟩ := Finset.mem_sdiff.mp hγI
        refine Finset.mem_biUnion.mpr ⟨I, hIS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvI => ?_⟩⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with hforb | hprev
        · exact hγNotForb (Finset.mem_biUnion.mpr ⟨v, hvI, hforb⟩)
        · obtain ⟨q, hqF, hcq⟩ := Finset.mem_image.mp hprev
          obtain ⟨hqG, hvq⟩ := Finset.mem_filter.mp hqF
          exact hγNotBad (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqG, I, hIS, v, hvI, hvq⟩, hcq⟩)
      have hcard_le := Finset.card_le_card hsub
      have hsdiff := Finset.le_card_sdiff Bad Base
      have hbad_le : Bad.card ≤ Qhit.card := Finset.card_image_le
      have hh : S.card + Qhit.card ≤ Base.card := hhallF S hSF
      omega
    · right; right
      exact alon_tarsi_list_coloring hn K AK hAKsub hAKcov hAKEE lists (fun e he => by
        have ho := hAKout e he; have hl := hlist_card e; omega)
    · right; right
      let BadK : Finset (Fin n) :=
        (K.biUnion fun e => forb b U0 g c e) ∪
        ((G_prev.filter fun q => ∃ e ∈ K, (e ∩ q).Nonempty).image c_prev)
      let Pal : Finset (Fin n) := Finset.univ \ BadK
      have hPal_card : ∀ v : Fin n, (K.filter (v ∈ ·)).card + 1 ≤ Pal.card := by
        intro v
        have hv := hKvdeg v
        have hu : BadK.card ≤ (K.biUnion fun e => forb b U0 g c e).card +
            ((G_prev.filter fun q => ∃ e ∈ K, (e ∩ q).Nonempty).image c_prev).card :=
          Finset.card_union_le _ _
        have himg : ((G_prev.filter fun q => ∃ e ∈ K, (e ∩ q).Nonempty).image c_prev).card ≤
            (G_prev.filter fun q => ∃ e ∈ K, (e ∩ q).Nonempty).card := Finset.card_image_le
        have hpc : Pal.card = n - BadK.card := by
          dsimp only [Pal]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨cK, hcKPal, hcKprop⟩ := vizing_palette_coloring (by omega : 1 ≤ n) K Pal hK2 hPal_card
      refine ⟨cK, fun e he => ?_, hcKprop⟩
      have hnotBad : cK e ∉ BadK := (Finset.mem_sdiff.mp (hcKPal e he)).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hnotBad ?_⟩
      rcases Finset.mem_union.mp hmem with hforb | hprev
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hforb⟩)
      · obtain ⟨q, hqF, hcq⟩ := Finset.mem_image.mp hprev
        obtain ⟨hqG, heq⟩ := Finset.mem_filter.mp hqF
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqG, e, he, heq⟩, hcq⟩)
    · right; right
      exact galvin_list_coloring hn K X hXbip lists (fun e he v => by
        have hv := hKgv e he v; have hl := hlist_card e; omega)
    · right; left
      refine ⟨fun e he => by have hd := hdegK e he; have hl := hlist_card e; omega, ?_⟩
      rcases hert with
        ⟨y, hyK, hlt⟩ | ⟨hGp0, x, hxK, y, hyK, hmt, hdiff, hconn_x⟩ |
        ⟨B, hBK, hBcn, u, hu, v, hv, w, hw, huv, hvw, huw, hcuw, hcv⟩ |
        ⟨B, hBK, hB4, hBev, hBcn, hB2⟩
      · left; refine ⟨y, hyK, ?_⟩; have hl := hlist_card y; omega
      · right; left
        obtain ⟨cx, hcx⟩ := Finset.nonempty_iff_ne_empty.mpr hdiff
        obtain ⟨hcx_y, hcx_nx⟩ := Finset.mem_sdiff.mp hcx
        refine ⟨x, hxK, y, hyK, hmt, ⟨cx, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩, conn_iff_connNe.mpr hconn_x⟩
        · dsimp only [lists]; rw [hGp0]; simp [Finset.mem_sdiff, hcx_nx]
        · dsimp only [lists]; rw [hGp0]; simp [Finset.mem_sdiff, hcx_y]
      · right; right; left
        exact ⟨B, hBK, ⟨u, hu⟩, conn_iff_connNe.mpr hBcn,
          u, hu, v, hv, w, hw, huv, hvw,
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp huw),
          conn_iff_connNe.mpr hcuw, conn_iff_connNe.mpr hcv⟩
      · right; right; right
        exact ⟨B, hBK, hB4, hBev, conn_iff_connNe.mpr hBcn, hB2⟩)
  refine ⟨cR, ?_, hcRprop, ?_, ?_⟩
  · intro e he hmb
    have hnot := (Finset.mem_sdiff.mp (hcRL e he)).2
    exact (not_mem_forb_spec fun h => hnot (Finset.mem_union_left _ h)).1 hmb
  · intro e he f hf hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcRL e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hmeet⟩, heq.symm⟩))
  · intro e he a ha hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcRL e he)).2
    exact (not_mem_forb_spec fun h => hnot (Finset.mem_union_left _ h)).2 a ha hmeet heq

/-- Master Wave 18 Target B + `R2.H2` coloring theorem:
12-Color Extended `U0 ⊆ L.erase b` + Exact-`c` Peel of `W \ P`
+ Per-Component Misra-Gries Vizing Edge-Coloring (`vz`)
+ Bidirectional Q-Deficit Unbounded Hall SDR + Component-Local Alon-Tarsi + Full ERT + Alon-Tarsi. -/
theorem color_of_unb_vizing_galvin_bidir_hall_localat_ert {n : ℕ} (hn : 0 < n)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n)) (_hbL : b ∈ L)
    (g : Fin n) (c : Finset (Fin n) → Fin n)
    (U0 P Q : Finset (Finset (Fin n)))
    (hU0sub : U0 ⊆ L.erase b)
    (hc_b : ∀ a ∈ U0, (a ∩ b).Nonempty → c a ≠ g)
    (hc_p : ∀ a ∈ U0, ∀ d ∈ U0, a ≠ d → (a ∩ d).Nonempty → c a ≠ c d)
    (hPW : P ⊆ (L.erase b) \ U0) (_hQP : Q ⊆ P)
    (hpeel : ∀ S ⊆ ((L.erase b) \ U0) \ P, S ≠ ∅ →
      ∃ e ∈ S, (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        (forb b U0 g c e).card < n)
    (hcore :
      let R := P \ Q
      let cp (K : Finset (Finset (Fin n))) :=
        K ⊆ R ∧ K ≠ ∅ ∧ ConnNe K ∧ ∀ x ∈ K, ∀ y ∈ R \ K, ¬ (x ∩ y).Nonempty
      let ng (K : Finset (Finset (Fin n))) :=
        (∃ B ⊆ K, ConnNe B ∧
          ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ ¬ (u ∩ w).Nonempty ∧
            ConnNe ((B.erase u).erase w) ∧ ConnNe (B.erase v)) ∨
        (∃ B ⊆ K, 4 ≤ B.card ∧ Even B.card ∧ ConnNe B ∧
          ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)
      let sl (T K : Finset (Finset (Fin n))) :=
        ∃ y ∈ K, ((K.erase y).filter fun f => (y ∩ f).Nonempty).card +
          (T.filter fun f => (y ∩ f).Nonempty).card + (forb b U0 g c y).card < n
      let aT (B T : Finset (Finset (Fin n))) :=
        ∃ A ⊆ B ×ˢ B,
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card ∧
          ∀ e ∈ B, (A.filter (·.1 = e)).card + (T.filter fun f => (e ∩ f).Nonempty).card +
            (forb b U0 g c e).card < n
      let eO (T K : Finset (Finset (Fin n))) :=
        ∀ e ∈ K, ((K.erase e).filter fun f => (e ∩ f).Nonempty).card +
          (T.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card ≤ n
      let hl (T K : Finset (Finset (Fin n))) :=
        ∃ F : Finset (Finset (Finset (Fin n))), K ⊆ F.biUnion id ∧
          (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
          ∀ S ⊆ F, S.card + (T.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty).card ≤
            (S.biUnion fun I => Finset.univ \ I.biUnion fun v => forb b U0 g c v).card
      let vz (T K : Finset (Finset (Fin n))) :=
        (∀ e ∈ K, e.card = 2) ∧
        ∀ v : Fin n, (K.filter (v ∈ ·)).card + 1 + (K.biUnion fun e => forb b U0 g c e).card +
          (T.filter fun q => ∃ e ∈ K, (e ∩ q).Nonempty).card ≤ n
      let gv (T K : Finset (Finset (Fin n))) :=
        (∃ X : Finset (Fin n), ∀ e ∈ K, (e ∩ X).card = 1 ∧ e.card = 2) ∧
        ∀ e ∈ K, ∀ v : Fin n, (K.filter (v ∈ ·)).card +
          (T.filter fun f => (e ∩ f).Nonempty).card + (forb b U0 g c e).card ≤ n
      let ok (T K : Finset (Finset (Fin n))) :=
        hl T K ∨ aT K T ∨ vz T K ∨ gv T K ∨ (eO T K ∧ (sl T K ∨ ng K))
      (aT Q ∅ ∧ ∀ K, cp K → ok Q K) ∨
      ((∀ K, cp K → ok ∅ K ∨
        (eO ∅ K ∧ ∃ x ∈ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ forb b U0 g c y \ forb b U0 g c x ≠ ∅ ∧ ConnNe (K.erase x))) ∧ aT Q R)) :
    ∃ col : L → Fin n, ∀ X Y : L, X ≠ Y → (X.1 ∩ Y.1).Nonempty → col X ≠ col Y := by
  classical
  let W := (L.erase b) \ U0
  let R := P \ Q
  have hc0_ex : ∃ c0 : Finset (Fin n) → Fin n,
      (∀ e ∈ P, (e ∩ b).Nonempty → c0 e ≠ g) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x ∩ y).Nonempty → c0 x ≠ c0 y) ∧
      (∀ e ∈ P, ∀ a ∈ U0, (e ∩ a).Nonempty → c0 e ≠ c a) := by
    rcases hcore with ⟨⟨AQ, hAQsub, hAQcov, hAQEE, ha0⟩, hK1⟩ | ⟨hK2, ⟨AQ, hAQsub, hAQcov, hAQEE, haR⟩⟩
    · obtain ⟨cQ, hcQb, hcQp, _, hcQU⟩ :=
        color_Q_avoiding hn b U0 ∅ Q g c (fun _ => g) AQ hAQsub hAQcov hAQEE ha0
      obtain ⟨cR, hcRb, hcRp, hcRQ, hcRU⟩ :=
        color_R_avoiding hn b U0 Q R g c cQ (by
          intro K hKarg
          rcases hK1 K hKarg with hhall | hlocAT | hvz | hgv | ⟨heQ, hert⟩
          · left; exact hhall
          · right; left; exact hlocAT
          · right; right; left; exact hvz
          · right; right; right; left; exact hgv
          · right; right; right; right; refine ⟨heQ, ?_⟩
            rcases hert with hsl | hng
            · left; exact hsl
            · rcases hng with hch | hev
              · right; right; left; exact hch
              · right; right; right; exact hev)
      refine ⟨fun e => if e ∈ Q then cQ e else cR e, ?_, ?_, ?_⟩
      · intro e he hmb; dsimp only
        by_cases heQ' : e ∈ Q
        · rw [if_pos heQ']; exact hcQb e heQ' hmb
        · rw [if_neg heQ']; exact hcRb e (Finset.mem_sdiff.mpr ⟨he, heQ'⟩) hmb
      · intro x hx y hy hxy hmeet; dsimp only
        by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
        · rw [if_pos hxQ, if_pos hyQ]; exact hcQp x hxQ y hyQ hxy hmeet
        · rw [if_pos hxQ, if_neg hyQ]
          exact (hcRQ y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) x hxQ (by rw [Finset.inter_comm]; exact hmeet)).symm
        · rw [if_neg hxQ, if_pos hyQ]
          exact hcRQ x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) y hyQ hmeet
        · rw [if_neg hxQ, if_neg hyQ]
          exact hcRp x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) hxy hmeet
      · intro e he a ha hmeet; dsimp only
        by_cases heQ' : e ∈ Q
        · rw [if_pos heQ']; exact hcQU e heQ' a ha hmeet
        · rw [if_neg heQ']; exact hcRU e (Finset.mem_sdiff.mpr ⟨he, heQ'⟩) a ha hmeet
    · obtain ⟨cR, hcRb, hcRp, _, hcRU⟩ :=
        color_R_avoiding hn b U0 ∅ R g c (fun _ => g) (by
          intro K hKarg
          rcases hK2 K hKarg with (hhall | hlocAT | hvz | hgv | ⟨he0, hert⟩) | ⟨he0, hdiff⟩
          · left; exact hhall
          · right; left; exact hlocAT
          · right; right; left; exact hvz
          · right; right; right; left; exact hgv
          · right; right; right; right; refine ⟨he0, ?_⟩
            rcases hert with hsl | hng
            · left; exact hsl
            · rcases hng with hch | hev
              · right; right; left; exact hch
              · right; right; right; exact hev
          · right; right; right; right; exact ⟨he0, Or.inr (Or.inl ⟨rfl, hdiff⟩)⟩)
      obtain ⟨cQ, hcQb, hcQp, hcQR, hcQU⟩ :=
        color_Q_avoiding hn b U0 R Q g c cR AQ hAQsub hAQcov hAQEE haR
      refine ⟨fun e => if e ∈ Q then cQ e else cR e, ?_, ?_, ?_⟩
      · intro e he hmb; dsimp only
        by_cases heQ' : e ∈ Q
        · rw [if_pos heQ']; exact hcQb e heQ' hmb
        · rw [if_neg heQ']; exact hcRb e (Finset.mem_sdiff.mpr ⟨he, heQ'⟩) hmb
      · intro x hx y hy hxy hmeet; dsimp only
        by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
        · rw [if_pos hxQ, if_pos hyQ]; exact hcQp x hxQ y hyQ hxy hmeet
        · rw [if_pos hxQ, if_neg hyQ]
          exact hcQR x hxQ y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) hmeet
        · rw [if_neg hxQ, if_pos hyQ]
          exact (hcQR y hyQ x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) (by rw [Finset.inter_comm]; exact hmeet)).symm
        · rw [if_neg hxQ, if_neg hyQ]
          exact hcRp x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) hxy hmeet
      · intro e he a ha hmeet; dsimp only
        by_cases heQ' : e ∈ Q
        · rw [if_pos heQ']; exact hcQU e heQ' a ha hmeet
        · rw [if_neg heQ']; exact hcRU e (Finset.mem_sdiff.mpr ⟨he, heQ'⟩) a ha hmeet
  obtain ⟨c0, hc0_b, hc0_p, hc0_U0⟩ := hc0_ex
  obtain ⟨cW, hcW_b, hcW_p, hcW_U0⟩ := peel_W_onto_P b U0 P W hPW g c c0 hc0_b hc0_p hc0_U0 hpeel
  have hb_not_U0 : b ∉ U0 := fun hbU0 => (Finset.mem_erase.mp (hU0sub hbU0)).1 rfl
  refine ⟨fun X => if X.1 = b then g else if X.1 ∈ U0 then c X.1 else cW X.1, fun X Y hXY hmeet => ?_⟩
  have hXYv : X.1 ≠ Y.1 := fun h => hXY (Subtype.ext h)
  dsimp only
  by_cases hXb : X.1 = b <;> by_cases hYb : Y.1 = b
  · exact (hXYv (hXb.trans hYb.symm)).elim
  · rw [if_pos hXb, if_neg hYb]
    have hY_mt_b : (Y.1 ∩ b).Nonempty := by rw [Finset.inter_comm, ← hXb]; exact hmeet
    by_cases hYU0 : Y.1 ∈ U0
    · rw [if_pos hYU0]; exact (hc_b Y.1 hYU0 hY_mt_b).symm
    · rw [if_neg hYU0]
      have hYW : Y.1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hYb, Y.2⟩, hYU0⟩
      exact (hcW_b Y.1 hYW hY_mt_b).symm
  · rw [if_neg hXb, if_pos hYb]
    have hX_mt_b : (X.1 ∩ b).Nonempty := by rw [← hYb]; exact hmeet
    by_cases hXU0 : X.1 ∈ U0
    · rw [if_pos hXU0]; exact hc_b X.1 hXU0 hX_mt_b
    · rw [if_neg hXU0]
      have hXW : X.1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hXb, X.2⟩, hXU0⟩
      exact hcW_b X.1 hXW hX_mt_b
  · rw [if_neg hXb, if_neg hYb]
    by_cases hXU0 : X.1 ∈ U0 <;> by_cases hYU0 : Y.1 ∈ U0
    · rw [if_pos hXU0, if_pos hYU0]; exact hc_p X.1 hXU0 Y.1 hYU0 hXYv hmeet
    · rw [if_pos hXU0, if_neg hYU0]
      have hYW : Y.1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hYb, Y.2⟩, hYU0⟩
      exact (hcW_U0 Y.1 hYW X.1 hXU0 (by rw [Finset.inter_comm]; exact hmeet)).symm
    · rw [if_neg hXU0, if_pos hYU0]
      have hXW : X.1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hXb, X.2⟩, hXU0⟩
      exact hcW_U0 X.1 hXW Y.1 hYU0 hmeet
    · rw [if_neg hXU0, if_neg hYU0]
      have hXW : X.1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hXb, X.2⟩, hXU0⟩
      have hYW : Y.1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hYb, Y.2⟩, hYU0⟩
      exact hcW_p X.1 hXW Y.1 hYW hXYv hmeet

end E19TargetBWave19


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn ⟨b, hbL, g, c, U0, P, Q, hU0, hcb, hcp, hPW, hQP, hpeel, hcore⟩
  dsimp only at hU0 hcb hcp hPW hQP hpeel hcore
  exact E19TargetBWave19.color_of_unb_vizing_galvin_bidir_hall_localat_ert (by omega) L b hbL g c U0 P Q
    hU0 hcb hcp hPW hQP
    (by dsimp only [E19TargetBWave19.forb]; convert hpeel)
    (by dsimp only [E19TargetBWave19.forb, E19TargetBWave19.ConnNe]; simp only [← add_assoc] at hcore ⊢; convert hcore)

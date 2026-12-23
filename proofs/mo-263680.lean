import OMAStatements.S_mo_263680

namespace OMA.S_mo_263680
open Finset

/-- Vandermonde-type product `∏_{a<b} (x a - x b)`. -/
def vdm {N : ℕ} (x : Fin N → ℚ) : ℚ :=
  ∏ a : Fin N, ∏ b : Fin N, if a < b then x a - x b else 1

/-- normalising constant `∏_{i<N} (N-1-i)!`. -/
def Kc (N : ℕ) : ℚ := ∏ i : Fin N, ((N - 1 - (i : ℕ)).factorial : ℚ)

/-- shifted row lengths `l_i = λ_i + (N-1-i)` of a partition with at most `N` rows. -/
def lvec (N : ℕ) {m : ℕ} (p : Nat.Partition m) : Fin N → ℕ :=
  fun i => (diagram p).rowLen i + (N - 1 - (i : ℕ))

/-- strictly decreasing `N`-vectors of naturals with sum `m + N(N-1)/2`. -/
def Vset (N m : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ => range (m + N * (N - 1) / 2 + 1)).filter
    (fun l => StrictAnti l ∧ ∑ i, l i = m + N * (N - 1) / 2)

def lq {N : ℕ} (l : Fin N → ℕ) : Fin N → ℚ := fun i => (l i : ℚ)

def Aseq (N m : ℕ) : ℚ := ∑ l ∈ Vset N m, vdm (lq l)

noncomputable def aseq (t q : ℚ) (n : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n),
    t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
    (n.factorial : ℚ)

open Polynomial in
lemma vdm_split {N : ℕ} (x : Fin N → ℚ) (i : Fin N) :
    vdm x = (∏ j ∈ univ.erase i, (if i < j then x i - x j else x j - x i)) *
      ∏ a ∈ univ.erase i, ∏ b ∈ univ.erase i, (if a < b then x a - x b else 1) := by
  have hF : ∀ a : Fin N, (∏ b : Fin N, (if a < b then x a - x b else 1 : ℚ)) =
      (if a < i then x a - x i else 1) * ∏ b ∈ univ.erase i, (if a < b then x a - x b else 1) :=
    fun a => (mul_prod_erase univ (fun b => if a < b then x a - x b else (1:ℚ)) (mem_univ i)).symm
  unfold vdm
  simp only [hF]
  rw [← mul_prod_erase univ (fun a => (if a < i then x a - x i else (1:ℚ)) *
      ∏ b ∈ univ.erase i, (if a < b then x a - x b else 1)) (mem_univ i)]
  simp only [prod_mul_distrib, lt_irrefl, if_false, one_mul]
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := ne_of_mem_erase hj
  rcases lt_or_gt_of_ne hji with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

lemma vdm_shift {N : ℕ} (x : Fin N → ℚ) (i : Fin N) (c : ℚ) :
    vdm (x + Pi.single i c) * ∏ j ∈ univ.erase i, (x i - x j) =
      vdm x * ∏ j ∈ univ.erase i, (x i + c - x j) := by
  have h1 : ∀ j ∈ univ.erase i, (x + Pi.single i c : Fin N → ℚ) j = x j := by
    intro j hj; simp [ne_of_mem_erase hj]
  have h2 : (x + Pi.single i c : Fin N → ℚ) i = x i + c := by simp
  generalize (x + Pi.single i c : Fin N → ℚ) = y at h1 h2 ⊢
  rw [vdm_split x i, vdm_split y i]
  have hC : ∏ a ∈ univ.erase i, ∏ b ∈ univ.erase i,
      (if a < b then y a - y b else 1) =
      ∏ a ∈ univ.erase i, ∏ b ∈ univ.erase i, (if a < b then x a - x b else 1) := by
    apply prod_congr rfl; intro a ha; apply prod_congr rfl; intro b hb; rw [h1 a ha, h1 b hb]
  rw [hC]
  have hA : (∏ j ∈ univ.erase i, (if i < j then y i - y j
      else y j - y i)) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ univ.erase i, (if i < j then x i - x j else x j - x i)) *
        ∏ j ∈ univ.erase i, (x i + c - x j) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl; intro j hj
    rw [h1 j hj, h2]; split_ifs <;> ring
  rw [mul_right_comm, hA]; ring

open Polynomial in
lemma W_low {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℚ) (hv : Set.InjOn v s)
    (m : ℕ) (hs : #s = m + 1) (R : ℚ[X]) (hR : R.natDegree ≤ m) :
    ∑ i ∈ s, R.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) = R.coeff m := by
  have key : ∀ P : ℚ[X], P.degree = m →
      ∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) = P.coeff m := by
    intro P hP
    have := Lagrange.leadingCoeff_eq_sum hv (P := P) (by rw [hs, hP]; norm_cast)
    rw [← this, leadingCoeff, natDegree_eq_of_degree_eq_some hP]
  by_cases h : R.coeff m = 0
  · have hX : (X ^ m : ℚ[X]).degree = (m : WithBot ℕ) := degree_X_pow m
    have hRlt : R.degree < m := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rcases eq_or_lt_of_le hk with h' | h'
      · rw [← h']; exact h
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR h')
    have hRX : (R + X ^ m).degree = (m : WithBot ℕ) := by
      rw [add_comm, degree_add_eq_left_of_degree_lt (by rw [hX]; exact hRlt), hX]
    have e1 := key _ hRX
    have e2 := key _ hX
    have hc : (X ^ m : ℚ[X]).coeff m = 1 := by simp
    simp only [eval_add, add_div, sum_add_distrib, coeff_add, h, hc] at e1
    rw [hc] at e2
    rw [e2] at e1
    rw [h]; linarith
  · apply key
    have hne : R ≠ 0 := by rintro rfl; simp at h
    rw [degree_eq_natDegree hne, natDegree_eq_of_le_of_coeff_ne_zero hR h]

open Polynomial in
lemma Q_coeff_two {ι : Type*} [DecidableEq ι] (f : ι → ℚ) :
    ∀ (s : Finset ι) (m : ℕ), #s = m + 2 →
      (∏ j ∈ s, (X - C (f j))).coeff m = ((∑ j ∈ s, f j) ^ 2 - ∑ j ∈ s, f j ^ 2) / 2 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro m h; simp at h
  | insert a s ha ih =>
    intro m hm
    rw [card_insert_of_notMem ha] at hm
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    rcases m with _ | k
    · obtain ⟨b, rfl⟩ := card_eq_one.mp (by omega : #s = 1)
      simp only [prod_singleton, sum_singleton, mul_coeff_zero, coeff_sub, coeff_X_zero,
        coeff_C_zero]
      ring
    · have hk : #s = k + 2 := by omega
      have h1 := prod_X_sub_C_coeff_card_pred s f (by omega)
      rw [hk, show k + 2 - 1 = k + 1 by omega] at h1
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ih k hk, h1]
      ring

open Polynomial in
lemma Q_top {ι : Type*} [DecidableEq ι] (f : ι → ℚ) (s : Finset ι) (m : ℕ) (hs : #s = m + 2) :
    (∏ j ∈ s, (X - C (f j))).coeff (m + 3) = 0 ∧ (∏ j ∈ s, (X - C (f j))).coeff (m + 2) = 1 ∧
    (∏ j ∈ s, (X - C (f j))).coeff (m + 1) = -∑ j ∈ s, f j ∧
    (∏ j ∈ s, (X - C (f j))).coeff m = ((∑ j ∈ s, f j) ^ 2 - ∑ j ∈ s, f j ^ 2) / 2 := by
  have hdeg : (∏ j ∈ s, (X - C (f j))).natDegree = m + 2 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hs]
  refine ⟨coeff_eq_zero_of_natDegree_lt (by omega), ?_, ?_, Q_coeff_two f s m hs⟩
  · have := monic_prod_of_monic s _ (fun j _ => monic_X_sub_C (f j))
    rw [← hdeg]; exact this
  · have := prod_X_sub_C_coeff_card_pred s f (by omega)
    rw [hs, show m + 2 - 1 = m + 1 by omega] at this; exact this

open Polynomial in
lemma W_gen {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℚ) (hv : Set.InjOn v s)
    (m : ℕ) (hs : #s = m + 2) (P : ℚ[X]) (hP : P.natDegree ≤ m + 3) :
    ∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) =
      P.coeff (m + 1) + P.coeff (m + 2) * (∑ j ∈ s, v j) +
        P.coeff (m + 3) * ((∑ j ∈ s, v j) ^ 2 + ∑ j ∈ s, v j ^ 2) / 2 := by
  obtain ⟨hQ3, hQ2, hQ1, hQ0⟩ := Q_top v s m hs
  have hQ4 : ∀ k, m + 2 < k → (∏ j ∈ s, (X - C (v j))).coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_finsetProd_X_sub_C_eq_card, hs]; omega)
  obtain ⟨α, hα⟩ : ∃ α, α = P.coeff (m + 3) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = P.coeff (m + 2) + α * ∑ j ∈ s, v j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℚ[X], R = P - (C α * X + C β) * ∏ j ∈ s, (X - C (v j)) := ⟨_, rfl⟩
  have hcoef : ∀ k, R.coeff (k + 1) = P.coeff (k + 1) -
      (α * (∏ j ∈ s, (X - C (v j))).coeff k + β * (∏ j ∈ s, (X - C (v j))).coeff (k + 1)) := by
    intro k
    rw [hR, coeff_sub, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]
  have hRdeg : R.natDegree ≤ m + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hcoef]
    rcases (by omega : k' = m + 1 ∨ k' = m + 2 ∨ m + 2 < k') with h | h | h
    · subst h; rw [hQ1, hQ2, hβ]; ring
    · subst h; rw [hQ2, hQ3, hα]; ring
    · rw [hQ4 k' h, hQ4 (k' + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k' + 1)]; ring
  have hev : ∀ i ∈ s, R.eval (v i) = P.eval (v i) := by
    intro i hi
    have : (∏ j ∈ s, (X - C (v j))).eval (v i) = 0 := by
      rw [eval_prod]; exact prod_eq_zero hi (by simp)
    rw [hR, eval_sub, eval_mul, this, mul_zero, sub_zero]
  have hsum : ∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) =
      ∑ i ∈ s, R.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) :=
    sum_congr rfl (fun i hi => by rw [hev i hi])
  rw [hsum, W_low s v hv (m + 1) (by omega) R hRdeg, hcoef, hQ0, hQ1, hβ, ← hα]
  ring

theorem vdm_up {N : ℕ} (x : Fin N → ℚ) (hx : Function.Injective x) :
    ∑ i, (x i + 1) * vdm (x + Pi.single i 1) =
      (∑ i, x i + (N : ℚ) * ((N : ℚ) - 1) / 2 + N) * vdm x := by
  rcases N with _ | _ | m
  · simp
  · simp [vdm]
  · have hinj : Set.InjOn x (univ : Finset (Fin (m + 2))) := hx.injOn
    have hD : ∀ i, ∏ j ∈ univ.erase i, (x i - x j) ≠ 0 := by
      intro i; rw [prod_ne_zero_iff]; intro j hj
      exact sub_ne_zero.mpr (hx.ne (ne_of_mem_erase hj).symm)
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ,
        P = (Polynomial.X + Polynomial.C 1) * ∏ j, (Polynomial.X - Polynomial.C (x j - 1)) :=
      ⟨_, rfl⟩
    have hev : ∀ i, P.eval (x i) = (x i + 1) * ∏ j ∈ univ.erase i, (x i + 1 - x j) := by
      intro i
      rw [hP, Polynomial.eval_mul, Polynomial.eval_prod, ← mul_prod_erase univ _ (mem_univ i)]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub]
      rw [show x i - (x i - 1) = 1 by ring, one_mul]
      congr 1; apply prod_congr rfl; intro j _; ring
    have hterm : ∀ i, (x i + 1) * vdm (x + Pi.single i 1) =
        vdm x * (P.eval (x i) / ∏ j ∈ univ.erase i, (x i - x j)) := by
      intro i
      have h := vdm_shift x i 1
      rw [hev i, mul_div_assoc', eq_div_iff (hD i), mul_assoc, h]; ring
    have hdeg : P.natDegree ≤ m + 3 := by
      rw [hP]
      refine (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_add_C 1).le
        (by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin])).trans (by omega)
    have hPc : ∀ k, P.coeff (k + 1) =
        (∏ j, (Polynomial.X - Polynomial.C (x j - 1))).coeff k +
        (∏ j, (Polynomial.X - Polynomial.C (x j - 1))).coeff (k + 1) := by
      intro k
      rw [hP, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, one_mul]
    obtain ⟨q3, q2, q1, q0⟩ := Q_top (fun j => x j - 1) univ m (by simp)
    have s1 : ∑ j, (x j - 1) = ∑ j, x j - (m + 2) := by rw [sum_sub_distrib]; simp <;> ring
    have s2 : ∑ j, (x j - 1) ^ 2 = ∑ j, x j ^ 2 - 2 * ∑ j, x j + (m + 2) := by
      rw [show (∑ j, (x j - 1) ^ 2) = ∑ j, (x j ^ 2 - 2 * x j + 1) from
        sum_congr rfl (fun j _ => by ring), sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp <;> ring
    rw [sum_congr rfl (fun i _ => hterm i), ← mul_sum, W_gen univ x hinj m (by simp) P hdeg,
      hPc (m + 2), hPc (m + 1), hPc m, q3, q2, q1, q0, s1, s2]
    push_cast; ring

theorem vdm_down {N : ℕ} (x : Fin N → ℚ) (hx : Function.Injective x) :
    ∑ i, x i * vdm (x - Pi.single i 1) =
      (∑ i, x i - (N : ℚ) * ((N : ℚ) - 1) / 2) * vdm x := by
  rcases N with _ | _ | m
  · simp
  · simp [vdm]
  · have hinj : Set.InjOn x (univ : Finset (Fin (m + 2))) := hx.injOn
    have hD : ∀ i, ∏ j ∈ univ.erase i, (x i - x j) ≠ 0 := by
      intro i; rw [prod_ne_zero_iff]; intro j hj
      exact sub_ne_zero.mpr (hx.ne (ne_of_mem_erase hj).symm)
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ,
        P = Polynomial.C (-1) * (Polynomial.X * ∏ j, (Polynomial.X - Polynomial.C (x j + 1))) :=
      ⟨_, rfl⟩
    have hev : ∀ i, P.eval (x i) = x i * ∏ j ∈ univ.erase i, (x i + -1 - x j) := by
      intro i
      rw [hP, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
        ← mul_prod_erase univ _ (mem_univ i)]
      simp only [Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub]
      rw [show x i - (x i + 1) = -1 by ring]
      have : ∏ j ∈ univ.erase i, (x i - (x j + 1)) = ∏ j ∈ univ.erase i, (x i + -1 - x j) :=
        prod_congr rfl (fun j _ => by ring)
      rw [this]; ring
    have hterm : ∀ i, x i * vdm (x - Pi.single i 1) =
        vdm x * (P.eval (x i) / ∏ j ∈ univ.erase i, (x i - x j)) := by
      intro i
      have h := vdm_shift x i (-1)
      have hs : (x - Pi.single i 1 : Fin (m + 2) → ℚ) = x + Pi.single i (-1) := by
        rw [Pi.single_neg, sub_eq_add_neg]
      rw [hs, hev i, mul_div_assoc', eq_div_iff (hD i), mul_assoc, h]; ring
    have hdeg : P.natDegree ≤ m + 3 := by
      rw [hP]
      refine (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le
        (by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin])).trans (by omega))
    have hPc : ∀ k, P.coeff (k + 1) =
        -(∏ j, (Polynomial.X - Polynomial.C (x j + 1))).coeff k := by
      intro k
      rw [hP, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]; ring
    obtain ⟨q3, q2, q1, q0⟩ := Q_top (fun j => x j + 1) univ m (by simp)
    have s1 : ∑ j, (x j + 1) = ∑ j, x j + (m + 2) := by rw [sum_add_distrib]; simp <;> ring
    have s2 : ∑ j, (x j + 1) ^ 2 = ∑ j, x j ^ 2 + 2 * ∑ j, x j + (m + 2) := by
      rw [show (∑ j, (x j + 1) ^ 2) = ∑ j, (x j ^ 2 + 2 * x j + 1) from
        sum_congr rfl (fun j _ => by ring), sum_add_distrib, sum_add_distrib, ← mul_sum]
      simp <;> ring
    rw [sum_congr rfl (fun i _ => hterm i), ← mul_sum, W_gen univ x hinj m (by simp) P hdeg,
      hPc (m + 2), hPc (m + 1), hPc m, q2, q1, q0, s1, s2]
    push_cast; ring


lemma he_prod_sub_range (a : ℕ) : ∏ j ∈ range a, (a - j) = a.factorial := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    have : ∏ j ∈ range n, (n + 1 - (j + 1)) = ∏ j ∈ range n, (n - j) := by
      apply prod_congr rfl; intro j _; omega
    rw [this, ih, Nat.sub_zero, mul_comm]

lemma he_tele (x : ℕ) : ∀ B, B ≤ x + 1 →
    (∏ j ∈ range B, (x + 1 - j)) * (x + 1 - B) = (x + 1) * ∏ j ∈ range B, (x - j) := by
  intro B
  induction B with
  | zero => intro _; simp
  | succ B ih =>
    intro hB
    rw [prod_range_succ, prod_range_succ, ih (by omega)]
    have : x + 1 - (B + 1) = x - B := by omega
    rw [this]; ring

lemma he_row (a : ℕ) (b : ℕ → ℕ) (hb : Antitone b) (hba : b 0 ≤ a) : ∀ s : ℕ,
    (∏ j ∈ range a, (a - j + (filter (fun k => j < b k) (range s)).card)) *
      ∏ k ∈ range s, (a - b k + k + 1) = (a + s).factorial := by
  intro s
  induction s with
  | zero => simp [he_prod_sub_range]
  | succ s ih =>
    have hB : b s ≤ a := le_trans (hb (Nat.zero_le s)) hba
    have hA : ∏ j ∈ range a, (a - j + (filter (fun k => j < b k) (range (s + 1))).card)
        = (∏ j ∈ range (b s), (a + s + 1 - j)) *
          ∏ j ∈ Ico (b s) a, (a - j + (filter (fun k => j < b k) (range s)).card) := by
      rw [← prod_range_mul_prod_Ico _ hB]
      congr 1
      · apply prod_congr rfl; intro j hj
        rw [mem_range] at hj
        have : (filter (fun k => j < b k) (range (s + 1))).card = s + 1 := by
          rw [filter_true_of_mem, card_range]
          intro k hk; rw [mem_range] at hk
          exact lt_of_lt_of_le hj (hb (by omega))
        omega
      · apply prod_congr rfl; intro j hj
        rw [mem_Ico] at hj
        rw [range_add_one, filter_insert, if_neg (by omega)]
    have hA0 : ∏ j ∈ range a, (a - j + (filter (fun k => j < b k) (range s)).card)
        = (∏ j ∈ range (b s), (a + s - j)) *
          ∏ j ∈ Ico (b s) a, (a - j + (filter (fun k => j < b k) (range s)).card) := by
      rw [← prod_range_mul_prod_Ico _ hB]
      congr 1
      apply prod_congr rfl; intro j hj
      rw [mem_range] at hj
      have : (filter (fun k => j < b k) (range s)).card = s := by
        rw [filter_true_of_mem, card_range]
        intro k hk; rw [mem_range] at hk
        exact lt_of_lt_of_le hj (hb (by omega))
      omega
    rw [hA0] at ih
    rw [hA, prod_range_succ]
    have ht := he_tele (a + s) (b s) (by omega)
    have e : a - b s + s + 1 = a + s + 1 - b s := by omega
    rw [e, show a + (s + 1) = (a + s) + 1 by ring, Nat.factorial_succ, ← ih]
    generalize (∏ j ∈ range (b s), (a + s + 1 - j)) = X at ht ⊢
    generalize (∏ j ∈ range (b s), (a + s - j)) = Z at ht ⊢
    generalize (∏ j ∈ Ico (b s) a, (a - j + (filter (fun k => j < b k) (range s)).card)) = P
    generalize (∏ k ∈ range s, (a - b k + k + 1)) = G
    calc X * P * (G * (a + s + 1 - b s)) = (X * (a + s + 1 - b s)) * P * G := by ring
      _ = _ := by rw [ht]; ring

lemma he_content (n r : ℕ) : n.factorial * ∏ j ∈ range r, (n + 1 + j) = (n + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show n + (r + 1) = (n + r) + 1 by ring,
      Nat.factorial_succ]
    ring

lemma he_cells (μ : YoungDiagram) (N : ℕ) (hμ : μ.colLen 0 ≤ N) (f : ℕ × ℕ → ℚ) :
    ∏ c ∈ μ.cells, f c = ∏ i ∈ range N, ∏ j ∈ range (μ.rowLen i), f (i, j) := by
  apply prod_finset_product
  rintro ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_range]
  constructor
  · intro h
    refine ⟨?_, YoungDiagram.mem_iff_lt_rowLen.mp h⟩
    have := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) h)
    omega
  · rintro ⟨_, h⟩; exact YoungDiagram.mem_iff_lt_rowLen.mpr h

lemma he_hook (μ : YoungDiagram) (N : ℕ) (hμ : μ.colLen 0 ≤ N) (i j : ℕ)
    (hj : j < μ.rowLen i) :
    hookLength μ (i, j) = μ.rowLen i - j +
      (filter (fun k => j < μ.rowLen (i + 1 + k)) (range (N - 1 - i))).card := by
  unfold hookLength
  try simp only
  have hc : μ.colLen j ≤ N := le_trans (μ.colLen_anti 0 j (Nat.zero_le j)) hμ
  have hi : i < μ.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  have : filter (fun k => j < μ.rowLen (i + 1 + k)) (range (N - 1 - i))
      = range (μ.colLen j - (i + 1)) := by
    ext k
    simp only [mem_filter, mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen]
    omega
  rw [this, card_range]
  omega

lemma he_rowq (μ : YoungDiagram) (N : ℕ) (hμ : μ.colLen 0 ≤ N) (i : ℕ) (hi : i < N) :
    ∏ j ∈ range (μ.rowLen i), ((N : ℚ) + (j : ℚ) - (i : ℚ)) / (hookLength μ (i, j) : ℚ)
      = ((∏ k ∈ range (N - 1 - i), (μ.rowLen i - μ.rowLen (i + 1 + k) + k + 1) : ℕ) : ℚ)
        / ((N - 1 - i).factorial : ℚ) := by
  rw [prod_div_distrib]
  have hcont : ∏ j ∈ range (μ.rowLen i), ((N : ℚ) + (j : ℚ) - (i : ℚ))
      = ((∏ j ∈ range (μ.rowLen i), (N - 1 - i + 1 + j) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro j _
    have e : (N - 1 - i + 1 + j) + i = N + j := by omega
    have := congrArg (fun x : ℕ => (x : ℚ)) e
    push_cast at this ⊢
    linarith
  have hhook : ∏ j ∈ range (μ.rowLen i), (hookLength μ (i, j) : ℚ)
      = ((∏ j ∈ range (μ.rowLen i), (μ.rowLen i - j +
          (filter (fun k => j < μ.rowLen (i + 1 + k)) (range (N - 1 - i))).card) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    rw [he_hook μ N hμ i j (mem_range.mp hj)]
  have hrow := he_row (μ.rowLen i) (fun k => μ.rowLen (i + 1 + k))
    (fun x y hxy => μ.rowLen_anti _ _ (by omega)) (μ.rowLen_anti _ _ (by omega)) (N - 1 - i)
  try simp only at hrow
  have hc := he_content (N - 1 - i) (μ.rowLen i)
  rw [hcont, hhook]
  have hH : ((∏ j ∈ range (μ.rowLen i), (μ.rowLen i - j +
          (filter (fun k => j < μ.rowLen (i + 1 + k)) (range (N - 1 - i))).card) : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    intro h
    rw [h, zero_mul] at hrow
    exact Nat.factorial_ne_zero _ hrow.symm
  have hs : ((N - 1 - i).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [div_eq_div_iff hH hs]
  rw [show N - 1 - i + μ.rowLen i = μ.rowLen i + (N - 1 - i) by ring, ← hrow] at hc
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  congr 1
  linarith

lemma he_diag {m : ℕ} (p : Nat.Partition m) : (diagram p).colLen 0 ≤ m := by
  by_contra h
  push Not at h
  have hmem : (m, 0) ∈ diagram p := YoungDiagram.mem_iff_lt_colLen.mpr h
  unfold diagram at hmem
  rw [YoungDiagram.mem_ofRowLens] at hmem
  obtain ⟨hl, _⟩ := hmem
  simp only [Multiset.length_sort] at hl
  have : Multiset.card p.parts ≤ m := by
    have h1 := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
    rw [p.parts_sum] at h1
    simpa using h1
  omega

theorem term_eq (m N : ℕ) (hN : m ≤ N) (p : Nat.Partition m) :
    ∏ c ∈ (diagram p).cells, ((N : ℚ) + (c.2 : ℚ) - (c.1 : ℚ)) / (hookLength (diagram p) c : ℚ)
      = vdm (lq (lvec N p)) / Kc N := by
  have hμ : (diagram p).colLen 0 ≤ N := le_trans (he_diag p) hN
  have hv : vdm (lq (lvec N p)) = ∏ a ∈ range N, ∏ b ∈ range N,
      (if a < b then (((diagram p).rowLen a + (N - 1 - a) : ℕ) : ℚ)
        - (((diagram p).rowLen b + (N - 1 - b) : ℕ) : ℚ) else 1) := by
    unfold vdm
    rw [← Fin.prod_univ_eq_prod_range (fun a => ∏ b ∈ range N,
      (if a < b then (((diagram p).rowLen a + (N - 1 - a) : ℕ) : ℚ)
        - (((diagram p).rowLen b + (N - 1 - b) : ℕ) : ℚ) else 1)) N]
    apply prod_congr rfl
    intro a _
    rw [← Fin.prod_univ_eq_prod_range (fun b => (if (a : ℕ) < b then
      (((diagram p).rowLen a + (N - 1 - a) : ℕ) : ℚ)
        - (((diagram p).rowLen b + (N - 1 - b) : ℕ) : ℚ) else 1)) N]
    apply prod_congr rfl
    intro b _
    by_cases h : a < b
    · rw [if_pos h, if_pos (Fin.lt_def.mp h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (Fin.lt_def.mpr h'))]
  have hK : Kc N = ∏ i ∈ range N, ((N - 1 - i).factorial : ℚ) :=
    Fin.prod_univ_eq_prod_range (fun i => ((N - 1 - i).factorial : ℚ)) N
  calc ∏ c ∈ (diagram p).cells, ((N : ℚ) + (c.2 : ℚ) - (c.1 : ℚ)) / (hookLength (diagram p) c : ℚ)
      = ∏ i ∈ range N, ∏ j ∈ range ((diagram p).rowLen i),
          ((N : ℚ) + (j : ℚ) - (i : ℚ)) / (hookLength (diagram p) (i, j) : ℚ) :=
        he_cells (diagram p) N hμ
          (fun c => ((N : ℚ) + (c.2 : ℚ) - (c.1 : ℚ)) / (hookLength (diagram p) c : ℚ))
    _ = ∏ i ∈ range N, ((∏ k ∈ range (N - 1 - i), ((diagram p).rowLen i
          - (diagram p).rowLen (i + 1 + k) + k + 1) : ℕ) : ℚ) / ((N - 1 - i).factorial : ℚ) :=
        prod_congr rfl (fun i hi => he_rowq (diagram p) N hμ i (mem_range.mp hi))
    _ = vdm (lq (lvec N p)) / Kc N := by
        rw [prod_div_distrib, hv, hK]
        congr 1
        apply prod_congr rfl
        intro a ha
        rw [mem_range] at ha
        rw [← prod_filter]
        have hf : filter (fun b => a < b) (range N) = Ico (a + 1) N := by
          ext b; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [hf, prod_Ico_eq_prod_range, show N - (a + 1) = N - 1 - a by omega, Nat.cast_prod]
        apply prod_congr rfl
        intro k hk
        rw [mem_range] at hk
        have hr : (diagram p).rowLen (a + 1 + k) ≤ (diagram p).rowLen a :=
          (diagram p).rowLen_anti _ _ (by omega)
        have e : (diagram p).rowLen a + (N - 1 - a) =
            ((diagram p).rowLen a - (diagram p).rowLen (a + 1 + k) + k + 1) +
              ((diagram p).rowLen (a + 1 + k) + (N - 1 - (a + 1 + k))) := by omega
        rw [e]
        push_cast [Nat.cast_sub hr]
        ring



lemma rowLen_ofRowLens_getD (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem _ _ h]
    exact YoungDiagram.rowLen_ofRowLens ⟨i, h⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    by_contra hne
    have hmem : (i, 0) ∈ YoungDiagram.ofRowLens w hw :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    obtain ⟨h', _⟩ := YoungDiagram.mem_ofRowLens.mp hmem
    exact h h'

lemma diagram_rowLen {m : ℕ} (p : Nat.Partition m) (i : ℕ) :
    (diagram p).rowLen i = (p.parts.sort (· ≥ ·)).getD i 0 :=
  rowLen_ofRowLens_getD _ _ i

lemma card_parts_le {m : ℕ} (p : Nat.Partition m) : Multiset.card p.parts ≤ m := by
  have : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
  calc Multiset.card p.parts = (p.parts.map (fun _ => 1)).sum := by simp
    _ ≤ (p.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ this
    _ = m := by simpa using p.parts_sum

lemma sum_range_getD (w : List ℕ) (N : ℕ) (h : w.length ≤ N) :
    ∑ i ∈ range N, w.getD i 0 = w.sum := by
  induction w generalizing N with
  | nil => simp
  | cons a w ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih N' (by simp at h; omega)]
    ring

lemma sum_offset (N : ℕ) : ∑ i : Fin N, (N - 1 - (i : ℕ)) = N * (N - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, Finset.sum_range_reflect (fun i => i) N,
    Finset.sum_range_id]


lemma sum_sort_parts {m : ℕ} (p : Nat.Partition m) : (p.parts.sort (· ≥ ·)).sum = m := by
  rw [← Multiset.sum_coe, Multiset.sort_eq]; exact p.parts_sum

lemma length_sort_parts {m : ℕ} (p : Nat.Partition m) : (p.parts.sort (· ≥ ·)).length ≤ m := by
  rw [Multiset.length_sort]; exact card_parts_le p

lemma lvec_mem (m N : ℕ) (hN : m ≤ N) (p : Nat.Partition m) : lvec N p ∈ Vset N m := by
  have hsum : ∑ i, lvec N p i = m + N * (N - 1) / 2 := by
    unfold lvec
    rw [Finset.sum_add_distrib, sum_offset]
    congr 1
    simp only [diagram_rowLen]
    rw [Fin.sum_univ_eq_sum_range (fun i => (p.parts.sort (· ≥ ·)).getD i 0) N,
      sum_range_getD _ _ (le_trans (length_sort_parts p) hN), sum_sort_parts]
  simp only [Vset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun i => ?_, fun i j hij => ?_, hsum⟩
  · rw [← hsum]
    exact Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · unfold lvec
    have h1 := (diagram p).rowLen_anti i j (le_of_lt hij)
    have h2 : (i : ℕ) < j := hij
    have h3 := j.isLt
    omega

lemma lvec_inj (m N : ℕ) (hN : m ≤ N) (p q : Nat.Partition m) (h : lvec N p = lvec N q) :
    p = q := by
  have hrow : ∀ i, (diagram p).rowLen i = (diagram q).rowLen i := by
    intro i
    by_cases hi : i < N
    · have := congrFun h ⟨i, hi⟩
      unfold lvec at this
      simpa using this
    · rw [diagram_rowLen, diagram_rowLen,
        List.getD_eq_default _ _ (by have := length_sort_parts p; omega),
        List.getD_eq_default _ _ (by have := length_sort_parts q; omega)]
  have hd : diagram p = diagram q := by
    apply SetLike.ext
    rintro ⟨i, j⟩
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow]
  have hs : p.parts.sort (· ≥ ·) = q.parts.sort (· ≥ ·) := by
    have hp := YoungDiagram.rowLens_ofRowLens_eq_self (w := p.parts.sort (· ≥ ·))
      (hw := (Multiset.pairwise_sort _ _).sortedGE)
      (fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx))
    have hq := YoungDiagram.rowLens_ofRowLens_eq_self (w := q.parts.sort (· ≥ ·))
      (hw := (Multiset.pairwise_sort _ _).sortedGE)
      (fun x hx => q.parts_pos ((Multiset.mem_sort _).mp hx))
    rw [← hp, ← hq]
    exact congrArg YoungDiagram.rowLens hd
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·), hs]


lemma getD_filter_pos (L : List ℕ) (hL : L.Pairwise (· ≥ ·)) (i : ℕ) :
    (L.filter (fun x => 0 < x)).getD i 0 = L.getD i 0 := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases ha : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases i with
      | zero => simp
      | succ i => simp only [List.getD_cons_succ]; exact ih hL.2 i
    · have ha0 : a = 0 := by omega
      have hz : ∀ b ∈ L, b = 0 := fun b hb => by have := hL.1 b hb; omega
      rw [List.filter_cons_of_neg (by simpa using ha)]
      have hf : L.filter (fun x => 0 < x) = [] := by
        rw [List.filter_eq_nil_iff]; intro b hb; simp [hz b hb]
      rw [hf]
      cases i with
      | zero => simp [ha0]
      | succ i =>
        simp only [List.getD_nil, List.getD_cons_succ]
        by_cases hi : i < L.length
        · rw [List.getD_eq_getElem _ _ hi, hz _ (List.getElem_mem hi)]
        · rw [List.getD_eq_default _ _ (by omega)]

lemma sum_filter_pos (L : List ℕ) : (L.filter (fun x => 0 < x)).sum = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using ha)]; simp [ih]
    · rw [List.filter_cons_of_neg (by simpa using ha)]; simp [ih]; omega

lemma ge_offset (N : ℕ) (l : Fin N → ℕ) (hl : StrictAnti l) :
    ∀ k, ∀ i : Fin N, N - 1 - (i : ℕ) = k → k ≤ l i := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i hi
    have hlt : (i : ℕ) + 1 < N := by omega
    have h1 := ih ⟨i + 1, hlt⟩ (by simp; omega)
    have h2 : l ⟨i + 1, hlt⟩ < l i := hl (show i < ⟨i + 1, hlt⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega

lemma lvec_surj (m N : ℕ) (l : Fin N → ℕ) (hl : l ∈ Vset N m) :
    ∃ p : Nat.Partition m, lvec N p = l := by
  simp only [Vset, Finset.mem_filter] at hl
  obtain ⟨_, hanti, hsum⟩ := hl
  have hge : ∀ i : Fin N, N - 1 - (i : ℕ) ≤ l i := fun i => ge_offset N l hanti _ i rfl
  set lam : ℕ → ℕ := fun k => if h : k < N then l ⟨k, h⟩ - (N - 1 - k) else 0 with hlam
  have hlamA : Antitone lam := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [hlam]
    by_cases hk : k + 1 < N
    · rw [dif_pos hk, dif_pos (by omega)]
      have h2 : l ⟨k + 1, hk⟩ < l ⟨k, by omega⟩ :=
        hanti (Fin.mk_lt_mk.mpr (by omega))
      omega
    · rw [dif_neg hk]; exact Nat.zero_le _
  set L : List ℕ := (List.range N).map lam with hL
  have hLlen : L.length = N := by simp [hL]
  have hLpw : L.Pairwise (· ≥ ·) := by
    rw [hL, List.pairwise_map]
    exact (List.pairwise_lt_range (n := N)).imp (fun h => hlamA (le_of_lt h))
  have hLget : ∀ i, L.getD i 0 = lam i := by
    intro i
    by_cases hi : i < N
    · rw [List.getD_eq_getElem _ _ (by omega)]
      simp [hL]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [hlam, hi]
  have hLsum : L.sum = m := by
    rw [← sum_range_getD L N hLlen.le]
    simp only [hLget]
    have : ∑ i : Fin N, l i = ∑ i : Fin N, (lam i + (N - 1 - (i : ℕ))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hlam, dif_pos i.isLt, Fin.eta]
      have := hge i
      omega
    rw [this, Finset.sum_add_distrib, sum_offset,
      Fin.sum_univ_eq_sum_range lam N] at hsum
    omega
  set w := L.filter (fun x => 0 < x) with hw
  have hwpw : w.Pairwise (· ≥ ·) := hLpw.sublist List.filter_sublist
  let p : Nat.Partition m :=
    { parts := (w : Multiset ℕ)
      parts_pos := by
        intro i hi
        have : i ∈ w := by simpa using hi
        rw [hw, List.mem_filter] at this
        simpa using this.2
      parts_sum := by rw [Multiset.sum_coe, hw, sum_filter_pos, hLsum] }
  refine ⟨p, ?_⟩
  have hsort : (p.parts.sort (· ≥ ·)) = w := by
    show Multiset.sort (w : Multiset ℕ) (· ≥ ·) = w
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hwpw
  funext i
  unfold lvec
  rw [diagram_rowLen, hsort, hw, getD_filter_pos L hLpw, hLget]
  simp only [hlam, dif_pos i.isLt, Fin.eta]
  have := hge i
  omega

theorem sum_partition_eq (m N : ℕ) (hN : m ≤ N) (f : (Fin N → ℕ) → ℚ) :
    ∑ p : Nat.Partition m, f (lvec N p) = ∑ l ∈ Vset N m, f l := by
  refine Finset.sum_bij (fun p _ => lvec N p) (fun p _ => lvec_mem m N hN p)
    (fun p _ q _ h => lvec_inj m N hN p q h) (fun l hl => ?_) (fun p _ => rfl)
  obtain ⟨p, hp⟩ := lvec_surj m N l hl
  exact ⟨p, Finset.mem_univ _, hp⟩



def wt (t q : ℚ) (k : ℕ) : ℚ := if Odd k then t else q

noncomputable def cf (t q : ℚ) (M : Multiset ℕ) : ℚ :=
  (M.map (fun k => wt t q k / (k : ℚ))).prod / ∏ k ∈ M.toFinset, ((M.count k).factorial : ℚ)

noncomputable def Ssum (t q : ℚ) (m : ℕ) : ℚ := ∑ p : Nat.Partition m, cf t q p.parts

lemma weight_eq (t q : ℚ) (M : Multiset ℕ) :
    t ^ (M.filter Odd).card * q ^ (M.filter Even).card = (M.map (wt t q)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    by_cases h : Odd a
    · have h' : ¬ Even a := Nat.not_even_iff_odd.mpr h
      simp only [Multiset.filter_cons, h, h', if_true, if_false, Multiset.map_cons,
        Multiset.prod_cons, wt]
      simp only [Multiset.singleton_add, Multiset.card_cons, zero_add, pow_succ] at *
      rw [← ih]; ring
    · have h' : Even a := Nat.not_odd_iff_even.mp h
      simp only [Multiset.filter_cons, h, h', if_true, if_false, Multiset.map_cons,
        Multiset.prod_cons, wt]
      simp only [Multiset.singleton_add, Multiset.card_cons, zero_add, pow_succ] at *
      rw [← ih]; ring

lemma prod_fact_superset (M : Multiset ℕ) (S : Finset ℕ) (h : M.toFinset ⊆ S) :
    ∏ k ∈ S, ((M.count k).factorial : ℚ) = ∏ k ∈ M.toFinset, ((M.count k).factorial : ℚ) := by
  symm
  apply Finset.prod_subset h
  intro k _ hk
  rw [Multiset.mem_toFinset] at hk
  rw [Multiset.count_eq_zero.mpr hk]; simp

lemma part_decomp {n : ℕ} (p : Nat.Partition n) :
    p.parts = p.parts.filter (fun k => 2 ≤ k) +
      Multiset.replicate (n - (p.parts.filter (fun k => 2 ≤ k)).sum) 1 := by
  have hR : p.parts.filter (fun k => ¬ 2 ≤ k) =
      Multiset.replicate (Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k))) 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun b hb => ?_⟩
    rw [Multiset.mem_filter] at hb
    have := p.parts_pos hb.1
    omega
  have h2 : (p.parts.filter (fun k => ¬ 2 ≤ k)).sum =
      Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k)) := by
    conv_lhs => rw [hR]
    simp
  have hsum : n = (p.parts.filter (fun k => 2 ≤ k)).sum +
      Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k)) := by
    have h1 := Multiset.filter_add_not (fun k => 2 ≤ k) p.parts
    rw [← h2, ← Multiset.sum_add, h1, p.parts_sum]
  have : Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k)) =
      n - (p.parts.filter (fun k => 2 ≤ k)).sum := by omega
  rw [← this, ← hR]
  exact (Multiset.filter_add_not _ _).symm

lemma partition_eq_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (p : Nat.Partition (Fintype.card α)) :
    σ.partition = p ↔ σ.cycleType = p.parts.filter (fun k => 2 ≤ k) := by
  constructor
  · rintro rfl; exact Equiv.Perm.filter_parts_partition_eq_cycleType.symm
  · intro h
    apply Nat.Partition.ext
    rw [part_decomp σ.partition, part_decomp p, Equiv.Perm.filter_parts_partition_eq_cycleType, h]


lemma count_prod_split (A : Multiset ℕ) (h1 : 1 ∉ A) (r : ℕ) :
    ∏ k ∈ (A + Multiset.replicate r 1).toFinset,
        (((A + Multiset.replicate r 1).count k).factorial : ℚ) =
      (r.factorial : ℚ) * ∏ k ∈ A.toFinset, ((A.count k).factorial : ℚ) := by
  have hsub : (A + Multiset.replicate r 1).toFinset ⊆ insert 1 A.toFinset := by
    intro x hx
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate] at hx
    simp only [Finset.mem_insert, Multiset.mem_toFinset]
    tauto
  rw [← prod_fact_superset _ _ hsub]
  have h1' : 1 ∉ A.toFinset := by rwa [Multiset.mem_toFinset]
  rw [Finset.prod_insert h1']
  congr 1
  · rw [Multiset.count_add, Multiset.count_eq_zero.mpr h1, Multiset.count_replicate_self, zero_add]
  · apply Finset.prod_congr rfl
    intro k hk
    have hk1 : k ≠ 1 := by rintro rfl; exact h1' hk
    rw [Multiset.count_add, Multiset.count_replicate]
    simp [Ne.symm hk1]

lemma cf_split (t q : ℚ) (A : Multiset ℕ) (h1 : 1 ∉ A) (hpos : ∀ a ∈ A, 0 < a) (r : ℕ) :
    cf t q (A + Multiset.replicate r 1) *
      ((r.factorial : ℚ) * (A.prod : ℚ) * ∏ k ∈ A.toFinset, ((A.count k).factorial : ℚ)) =
      ((A + Multiset.replicate r 1).map (wt t q)).prod := by
  unfold cf
  rw [count_prod_split A h1 r, Multiset.prod_map_div]
  have hA : ((A + Multiset.replicate r 1).map (fun k : ℕ => (k : ℚ))).prod = (A.prod : ℚ) := by
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
      Nat.cast_multiset_prod]
    simp
  rw [hA]
  have hP : (∏ k ∈ A.toFinset, ((A.count k).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hAp : (A.prod : ℚ) ≠ 0 := by
    have : A.prod ≠ 0 := by
      rw [Ne, Multiset.prod_eq_zero_iff]
      intro h0; exact (lt_irrefl 0) (hpos 0 h0)
    exact_mod_cast this
  have hr : (r.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma perm_sum (t q : ℚ) (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ σ : Equiv.Perm α, t ^ (σ.partition.parts.filter Odd).card *
        q ^ (σ.partition.parts.filter Even).card =
      ((Fintype.card α).factorial : ℚ) * Ssum t q (Fintype.card α) := by
  simp_rw [weight_eq]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm α => σ.partition)
    (fun σ => (σ.partition.parts.map (wt t q)).prod)]
  unfold Ssum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_congr rfl (g := fun _ => (p.parts.map (wt t q)).prod)
    (by intro σ hσ; rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm α => σ.partition = p)) =
      Finset.univ.filter (fun σ : Equiv.Perm α =>
        σ.cycleType = p.parts.filter (fun k => 2 ≤ k)) :=
    Finset.filter_congr (fun σ _ => partition_eq_iff σ p)
  rw [hfilt]
  have hF2 : ∀ a ∈ p.parts.filter (fun k => 2 ≤ k), 2 ≤ a :=
    fun a ha => (Multiset.mem_filter.mp ha).2
  have hFs : (p.parts.filter (fun k => 2 ≤ k)).sum ≤ Fintype.card α := by
    have h1 := Multiset.filter_add_not (fun k => 2 ≤ k) p.parts
    have h2 := p.parts_sum
    rw [← h1, Multiset.sum_add] at h2
    omega
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (α := α) (p.parts.filter (fun k => 2 ≤ k))
  rw [if_pos ⟨hFs, hF2⟩] at hcard
  have hcardQ : (((Finset.univ.filter (fun σ : Equiv.Perm α =>
        σ.cycleType = p.parts.filter (fun k => 2 ≤ k))).card : ℕ) : ℚ) *
      (((Fintype.card α - (p.parts.filter (fun k => 2 ≤ k)).sum).factorial : ℚ) *
        ((p.parts.filter (fun k => 2 ≤ k)).prod : ℚ) *
        ∏ k ∈ (p.parts.filter (fun k => 2 ≤ k)).toFinset,
          (((p.parts.filter (fun k => 2 ≤ k)).count k).factorial : ℚ)) =
      ((Fintype.card α).factorial : ℚ) := by
    exact_mod_cast hcard
  have hc := cf_split t q (p.parts.filter (fun k => 2 ≤ k))
    (fun h => by have := hF2 1 h; omega)
    (fun a ha => by have := hF2 a ha; omega)
    (Fintype.card α - (p.parts.filter (fun k => 2 ≤ k)).sum)
  rw [← part_decomp p] at hc
  rw [← hc, ← hcardQ]
  ring


lemma cf_erase (t q : ℚ) (M : Multiset ℕ) (k : ℕ) (hk : k ∈ M) (hk0 : k ≠ 0) :
    (M.count k : ℚ) * k * cf t q M = wt t q k * cf t q (M.erase k) := by
  unfold cf
  have hS : (M.erase k).toFinset ⊆ M.toFinset := by
    intro x hx
    simp only [Multiset.mem_toFinset] at hx ⊢
    exact Multiset.mem_of_mem_erase hx
  rw [← prod_fact_superset (M.erase k) M.toFinset hS]
  have hkS : k ∈ M.toFinset := Multiset.mem_toFinset.mpr hk
  rw [← Finset.mul_prod_erase _ _ hkS, ← Finset.mul_prod_erase _ _ hkS]
  have hrest : ∏ x ∈ M.toFinset.erase k, ((M.count x).factorial : ℚ) =
      ∏ x ∈ M.toFinset.erase k, (((M.erase k).count x).factorial : ℚ) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Multiset.count_erase_self, ← Multiset.prod_map_erase hk]
  obtain ⟨c, hc⟩ : ∃ c, M.count k = c + 1 :=
    ⟨M.count k - 1, by have := Multiset.count_pos.mpr hk; omega⟩
  rw [hc, Nat.add_sub_cancel, Nat.factorial_succ]
  generalize (∏ x ∈ M.toFinset.erase k, (((M.erase k).count x).factorial : ℚ)) = P
  generalize ((M.erase k).map (fun k => wt t q k / (k : ℚ))).prod = Q
  by_cases hP : P = 0
  · subst hP; simp
  have hc' : (c.factorial : ℚ) ≠ 0 := by positivity
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  push_cast
  field_simp

lemma cf_sum (t q : ℚ) (M : Multiset ℕ) (hpos : ∀ k ∈ M, 0 < k) :
    (M.sum : ℚ) * cf t q M = ∑ k ∈ M.toFinset, wt t q k * cf t q (M.erase k) := by
  rw [Nat.cast_multiset_sum, Finset.sum_multiset_map_count, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Multiset.mem_toFinset] at hk
  rw [nsmul_eq_mul, ← cf_erase t q M k hk (hpos k hk).ne']

lemma inner_sum (t q : ℚ) (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition m => k ∈ p.parts),
        wt t q k * cf t q (p.parts.erase k) = wt t q k * Ssum t q (m - k) := by
  rw [Finset.sum_subtype _ (p := fun p : Nat.Partition m => k ∈ p.parts) (by simp)]
  unfold Ssum
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv hk1 hkm)
  intro x
  rw [Nat.Partition.partitionWithPartEquiv_apply_parts]

lemma Ssum_mul (t q : ℚ) (m : ℕ) :
    (m : ℚ) * Ssum t q m = ∑ k ∈ range (m + 1), if k = 0 then 0 else wt t q k * Ssum t q (m - k) := by
  unfold Ssum
  rw [Finset.mul_sum]
  have step1 : ∀ p : Nat.Partition m, (m : ℚ) * cf t q p.parts =
      ∑ k ∈ range (m + 1), if k ∈ p.parts.toFinset then wt t q k * cf t q (p.parts.erase k) else 0 := by
    intro p
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
    · have := cf_sum t q p.parts (fun k hk => p.parts_pos hk)
      rw [p.parts_sum] at this
      exact this
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [Finset.mem_range]
      have := Nat.Partition.le_of_mem_parts hx
      omega
  rw [Finset.sum_congr rfl (fun p _ => step1 p), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Finset.sum_filter]
  simp only [Multiset.mem_toFinset]
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro p hp
    exact absurd (p.parts_pos (Finset.mem_filter.mp hp).2) (lt_irrefl 0)
  · rw [if_neg hk0, inner_sum t q m k (by omega) (by omega)]
    simp only [Ssum, Finset.mul_sum]


lemma aseq_eq (t q : ℚ) (n : ℕ) : aseq t q n = Ssum t q n := by
  have h := perm_sum t q (Fin n)
  have h2 : ((Fintype.card (Fin n)).factorial : ℚ) * Ssum t q (Fintype.card (Fin n)) =
      (n.factorial : ℚ) * Ssum t q n := by rw [Fintype.card_fin]
  unfold aseq
  rw [h, h2]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma Ssum_succ (t q : ℚ) (m : ℕ) :
    ((m : ℚ) + 1) * Ssum t q (m + 1) = ∑ k ∈ range (m + 1), wt t q (k + 1) * Ssum t q (m - k) := by
  have h := Ssum_mul t q (m + 1)
  rw [Finset.sum_range_succ', if_pos rfl, add_zero] at h
  push_cast at h
  rw [h]

lemma Ssum_zero (t q : ℚ) : Ssum t q 0 = 1 := by
  unfold Ssum
  have h : ∀ p : Nat.Partition 0, cf t q p.parts = 1 := by
    intro p; rw [Nat.Partition.partition_zero_parts]; simp [cf]
  have hc : Fintype.card (Nat.Partition 0) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 0, fun p =>
      Nat.Partition.ext (by rw [Nat.Partition.partition_zero_parts, Nat.Partition.partition_zero_parts])⟩
  simp only [h, Finset.sum_const, Finset.card_univ, hc, one_smul]

lemma wt_one (t q : ℚ) : wt t q 1 = t := by unfold wt; rw [if_pos (by decide)]
lemma wt_two (t q : ℚ) : wt t q 2 = q := by unfold wt; rw [if_neg (by decide)]
lemma wt_add_two (t q : ℚ) (k : ℕ) : wt t q (k + 2) = wt t q k := by
  have : Odd (k + 2) ↔ Odd k := by simp only [Nat.odd_iff]; omega
  unfold wt
  by_cases h : Odd k
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

lemma Ssum_three (t q : ℚ) (n : ℕ) :
    ((n : ℚ) + 2) * Ssum t q (n + 2) =
      t * Ssum t q (n + 1) + ∑ k ∈ range (n + 1), wt t q (k + 2) * Ssum t q (n - k) := by
  have h := Ssum_succ t q (n + 1)
  rw [Finset.sum_range_succ'] at h
  push_cast at h
  rw [show (n : ℚ) + 2 = (n : ℚ) + 1 + 1 by ring, h, wt_one, add_comm]

theorem aseq_zero (t q : ℚ) : aseq t q 0 = 1 := by
  rw [aseq_eq, Ssum_zero]

theorem aseq_one (t q : ℚ) : aseq t q 1 = t := by
  have h := Ssum_succ t q 0
  rw [Finset.sum_range_one, zero_add, wt_one, Nat.sub_zero, Ssum_zero] at h
  rw [aseq_eq]
  simpa using h

theorem aseq_rec (t q : ℚ) (n : ℕ) :
    ((n : ℚ) + 2) * aseq t q (n + 2) = t * aseq t q (n + 1) + (q + n) * aseq t q n := by
  rw [aseq_eq, aseq_eq, aseq_eq, Ssum_three]
  congr 1
  cases n with
  | zero => simp [wt_two]
  | succ n =>
    rw [Finset.sum_range_succ', zero_add, wt_two, Nat.sub_zero]
    have : ∑ k ∈ range (n + 1), wt t q (k + 1 + 2) * Ssum t q (n + 1 - (k + 1)) =
        ∑ k ∈ range (n + 1), wt t q (k + 1) * Ssum t q (n - k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [wt_add_two, Nat.add_sub_add_right]
    rw [this, ← Ssum_succ t q n]
    push_cast
    ring


theorem vdm_eq_zero {N : ℕ} (x : Fin N → ℚ) (hx : ¬ Function.Injective x) : vdm x = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨a, b, hab, hne⟩ := hx
  rcases lt_or_gt_of_ne hne with h | h
  · unfold vdm
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [h, hab]
  · unfold vdm
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [h, hab]

theorem mem_Vset {N m : ℕ} (l : Fin N → ℕ) :
    l ∈ Vset N m ↔ StrictAnti l ∧ ∑ i, l i = m + N * (N - 1) / 2 := by
  unfold Vset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h1, h2⟩
    have := Finset.single_le_sum (f := l) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- `l i + 1` keeps the vector strictly decreasing. -/
def upc {N : ℕ} (l : Fin N → ℕ) (i : Fin N) : Prop := ∀ a, a < i → l i + 1 < l a
/-- `l i - 1` keeps the vector strictly decreasing (and nonnegative). -/
def dnc {N : ℕ} (l : Fin N → ℕ) (i : Fin N) : Prop := 1 ≤ l i ∧ ∀ b, i < b → l b + 1 < l i

instance {N : ℕ} (l : Fin N → ℕ) (i : Fin N) : Decidable (upc l i) := by
  unfold upc; infer_instance
instance {N : ℕ} (l : Fin N → ℕ) (i : Fin N) : Decidable (dnc l i) := by
  unfold dnc; infer_instance

theorem sa_add {N : ℕ} {l : Fin N → ℕ} (hl : StrictAnti l) {i : Fin N} (h : upc l i) :
    StrictAnti (l + Pi.single i 1) := by
  intro a b hab
  simp only [Pi.add_apply, Pi.single_apply]
  have := hl hab
  by_cases ha : a = i
  · subst ha; have : b ≠ a := ne_of_gt hab; simp [this]; omega
  · by_cases hb : b = i
    · subst hb; simp [ha]; exact h a hab
    · simp [ha, hb]; exact this

theorem sa_sub {N : ℕ} {l : Fin N → ℕ} (hl : StrictAnti l) {i : Fin N} (h : dnc l i) :
    StrictAnti (l - Pi.single i 1) := by
  intro a b hab
  simp only [Pi.sub_apply, Pi.single_apply]
  have := hl hab
  by_cases ha : a = i
  · subst ha; have : b ≠ a := ne_of_gt hab; simp [this]; have := h.2 b hab; omega
  · by_cases hb : b = i
    · subst hb; simp [ha]; omega
    · simp [ha, hb]; exact this


theorem lq_add {N : ℕ} (l : Fin N → ℕ) (i : Fin N) :
    lq (l + Pi.single i 1) = lq l + Pi.single i 1 := by
  funext j; simp only [lq, Pi.add_apply, Pi.single_apply]; split_ifs <;> simp

theorem lq_sub {N : ℕ} (l : Fin N → ℕ) (i : Fin N) (h : 1 ≤ l i) :
    lq (l - Pi.single i 1) = lq l - Pi.single i 1 := by
  funext j; simp only [lq, Pi.sub_apply, Pi.single_apply]
  split_ifs with hj
  · subst hj; push_cast [h]; ring
  · simp

theorem sum_add_single {N : ℕ} (l : Fin N → ℕ) (i : Fin N) :
    ∑ j, (l + Pi.single i 1 : Fin N → ℕ) j = ∑ j, l j + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]

theorem sub_add_single {N : ℕ} (l : Fin N → ℕ) (i : Fin N) (h : 1 ≤ l i) :
    l - Pi.single i 1 + Pi.single i 1 = l := by
  funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs with hj
  · subst hj; omega
  · simp

theorem add_sub_single {N : ℕ} (l : Fin N → ℕ) (i : Fin N) :
    l + Pi.single i 1 - Pi.single i 1 = l := by
  funext j; simp

theorem bij_sum {N m : ℕ} (i : Fin N) (φ : (Fin N → ℕ) → ℚ) :
    ∑ ν ∈ (Vset N m).filter (fun ν => upc ν i), φ (ν + Pi.single i 1) =
      ∑ μ ∈ (Vset N (m + 1)).filter (fun μ => dnc μ i), φ μ := by
  apply Finset.sum_nbij' (fun ν => ν + Pi.single i 1) (fun μ => μ - Pi.single i 1)
  · intro ν hν
    simp only [Finset.mem_filter, mem_Vset] at hν ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hν
    refine ⟨⟨sa_add h1 h3, by rw [sum_add_single, h2]; ring⟩, ?_, ?_⟩
    · simp
    · intro b hb
      have := h1 hb
      have hb' : b ≠ i := ne_of_gt hb
      simp [hb']; omega
  · intro μ hμ
    simp only [Finset.mem_filter, mem_Vset] at hμ ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hμ
    have hs := sum_add_single (μ - Pi.single i 1) i
    rw [sub_add_single μ i h3.1] at hs
    refine ⟨⟨sa_sub h1 h3, by omega⟩, ?_⟩
    intro a ha
    have := h1 ha
    have ha' : a ≠ i := ne_of_lt ha
    simp [ha']
    rw [Nat.sub_add_cancel h3.1]; exact this
  · intro ν _; exact add_sub_single ν i
  · intro μ hμ
    simp only [Finset.mem_filter] at hμ
    exact sub_add_single μ i hμ.2.1
  · intro ν _; rfl

theorem down_zero {N : ℕ} {μ : Fin N → ℕ} (hμ : StrictAnti μ) (i : Fin N) (h : ¬ dnc μ i) :
    (μ i : ℚ) * vdm (lq μ - Pi.single i 1) = 0 := by
  by_cases h0 : μ i = 0
  · simp [h0]
  · apply mul_eq_zero_of_right
    apply vdm_eq_zero
    unfold dnc at h
    push Not at h
    obtain ⟨b, hb, hb2⟩ := h (by omega)
    have := hμ hb
    intro hinj
    have := @hinj b i (by
      simp only [lq, Pi.sub_apply, Pi.single_apply, ne_of_gt hb, if_false, if_true]
      have : μ b = μ i - 1 := by omega
      rw [this]; push_cast [show 1 ≤ μ i by omega]; ring)
    exact absurd this (ne_of_gt hb)

theorem up_zero {N : ℕ} {ν : Fin N → ℕ} (hν : StrictAnti ν) (i : Fin N) (h : ¬ upc ν i) :
    vdm (lq ν + Pi.single i 1) = 0 := by
  apply vdm_eq_zero
  unfold upc at h
  push Not at h
  obtain ⟨a, ha, ha2⟩ := h
  have := hν ha
  intro hinj
  have := @hinj a i (by
    simp only [lq, Pi.add_apply, Pi.single_apply, ne_of_lt ha, if_false, if_true]
    have : ν a = ν i + 1 := by omega
    rw [this]; push_cast; ring)
  exact absurd this (ne_of_lt ha)

theorem cast_half (N : ℕ) : ((N * (N - 1) / 2 : ℕ) : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  rw [← Nat.choose_two_right, Nat.cast_choose_two]

theorem sum_lq {N k : ℕ} {l : Fin N → ℕ} (h : ∑ i, l i = k + N * (N - 1) / 2) :
    ∑ i, lq l i = (k : ℚ) + (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  unfold lq
  rw [← Nat.cast_sum, h]; push_cast [cast_half]; ring

theorem sa_lb {N : ℕ} {l : Fin N → ℕ} (hl : StrictAnti l) :
    ∀ k : ℕ, ∀ i j : Fin N, j.val = i.val + k → l j + k ≤ l i := by
  intro k
  induction k with
  | zero => intro i j h; rw [show j = i from Fin.ext (by omega)]; simp
  | succ k ih =>
    intro i j h
    have h1 := ih i ⟨i.val + k, by omega⟩ rfl
    have h2 : l j < l ⟨i.val + k, by omega⟩ := hl (by rw [Fin.lt_def]; simp; omega)
    omega

theorem sum_fin_rev (N : ℕ) : ∑ i : Fin N, (N - 1 - (i : ℕ)) = N * (N - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, Finset.sum_range_reflect (fun i => i) N,
    Finset.sum_range_id]

theorem last_zero {N m : ℕ} (hN : m + 1 ≤ N) {l : Fin N → ℕ} (hl : l ∈ Vset N m) :
    l ⟨N - 1, by omega⟩ = 0 := by
  rw [mem_Vset] at hl
  obtain ⟨h1, h2⟩ := hl
  have key : ∀ i : Fin N, l ⟨N - 1, by omega⟩ + (N - 1 - (i : ℕ)) ≤ l i := fun i =>
    sa_lb h1 _ i ⟨N - 1, by omega⟩ (by simp; omega)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_add_distrib, sum_fin_rev, h2] at hs
  simp at hs
  by_contra hne
  have : N ≤ N * l ⟨N - 1, by omega⟩ := Nat.le_mul_of_pos_right N (by omega)
  omega

theorem upc_succ {n : ℕ} {l : Fin (n + 1) → ℕ} (hl : StrictAnti l) (i : Fin n) :
    upc l i.succ ↔ l i.castSucc ≠ l i.succ + 1 := by
  constructor
  · intro h
    have := h i.castSucc (Fin.castSucc_lt_succ)
    omega
  · intro h a ha
    have h1 : l i.succ < l i.castSucc := hl Fin.castSucc_lt_succ
    have h2 : l i.castSucc ≤ l a := hl.antitone (by
      rw [Fin.lt_def] at ha; rw [Fin.le_iff_val_le_val]; simp at ha ⊢; omega)
    omega

theorem dnc_cs {n : ℕ} {l : Fin (n + 1) → ℕ} (hl : StrictAnti l) (i : Fin n) :
    dnc l i.castSucc ↔ l i.castSucc ≠ l i.succ + 1 := by
  have h1 : l i.succ < l i.castSucc := hl Fin.castSucc_lt_succ
  constructor
  · intro h
    have := h.2 i.succ Fin.castSucc_lt_succ
    omega
  · intro h
    refine ⟨by omega, fun b hb => ?_⟩
    have h2 : l b ≤ l i.succ := hl.antitone (by
      rw [Fin.lt_def] at hb; rw [Fin.le_iff_val_le_val]; simp at hb ⊢; omega)
    omega

theorem run_id {N m : ℕ} (hN : m + 1 ≤ N) {l : Fin N → ℕ} (hl : l ∈ Vset N m) :
    ∑ i ∈ Finset.univ.filter (fun i => upc l i), ((l i : ℚ) + 1) =
      N + ∑ i ∈ Finset.univ.filter (fun i => dnc l i), (l i : ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hlast := last_zero hN hl
  have hsa := ((mem_Vset l).1 hl).1
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : upc l 0 := fun a ha => absurd ha (Fin.not_lt_zero a)
  have hl' : l (Fin.last n) = 0 := by
    rw [← hlast]; congr 1
  rw [if_pos h0, hl']
  simp only [Nat.cast_zero, ite_self, add_zero]
  have key : ∀ i : Fin n, (if upc l i.succ then (l i.succ : ℚ) + 1 else 0) =
      (if dnc l i.castSucc then (l i.castSucc : ℚ) else 0) +
        ((l i.succ : ℚ) + 1 - l i.castSucc) := by
    intro i
    by_cases h : l i.castSucc ≠ l i.succ + 1
    · rw [if_pos ((upc_succ hsa i).2 h), if_pos ((dnc_cs hsa i).2 h)]; ring
    · rw [if_neg (fun h' => h ((upc_succ hsa i).1 h')), if_neg (fun h' => h ((dnc_cs hsa i).1 h'))]
      push Not at h; rw [h]; push_cast; ring
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib]
  have tel : ∑ i : Fin n, ((l i.succ : ℚ) + 1 - l i.castSucc) = n + l (Fin.last n) - l 0 := by
    let f : ℕ → ℚ := fun k => if h : k < n + 1 then (l ⟨k, h⟩ : ℚ) else 0
    have e : ∀ i : Fin n, ((l i.succ : ℚ) + 1 - l i.castSucc) = f (i + 1) + 1 - f i := by
      intro i; simp [f, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
    rw [Finset.sum_congr rfl (fun i _ => e i),
      Fin.sum_univ_eq_sum_range (fun k => f (k + 1) + 1 - f k) n]
    have : ∀ k ∈ Finset.range n, f (k + 1) + 1 - f k = (f (k + 1) + (k + 1 : ℕ)) - (f k + k) := by
      intro k _; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun k => f k + k)]
    simp [f, Fin.last]; ring
  rw [tel, hl']
  push_cast
  ring

def Eseq (N m : ℕ) : ℚ :=
  ∑ l ∈ Vset N m, vdm (lq l) * ∑ i ∈ Finset.univ.filter (fun i => dnc l i), (l i : ℚ)

theorem lq_inj {N : ℕ} {l : Fin N → ℕ} (hl : StrictAnti l) : Function.Injective (lq l) :=
  fun a b h => hl.injective (by simpa [lq] using h)

theorem A_rec1 {N m : ℕ} (hN : m + 1 ≤ N) :
    ((m : ℚ) + 1) * Aseq N (m + 1) = N * Aseq N m + Eseq N m := by
  have step1 : ∀ μ ∈ Vset N (m + 1), ((m : ℚ) + 1) * vdm (lq μ) =
      ∑ i, (if dnc μ i then (μ i : ℚ) * vdm (lq μ - Pi.single i 1) else 0) := by
    intro μ hμ
    have hm := (mem_Vset μ).1 hμ
    have h := vdm_down (lq μ) (lq_inj hm.1)
    rw [sum_lq hm.2] at h
    have e : ∀ i, (if dnc μ i then (μ i : ℚ) * vdm (lq μ - Pi.single i 1) else 0) =
        lq μ i * vdm (lq μ - Pi.single i 1) := by
      intro i
      split_ifs with hi
      · rfl
      · exact (down_zero hm.1 i hi).symm
    rw [Finset.sum_congr rfl (fun i _ => e i), h]; push_cast; ring
  have step2 : ∀ i : Fin N,
      ∑ μ ∈ Vset N (m + 1), (if dnc μ i then (μ i : ℚ) * vdm (lq μ - Pi.single i 1) else 0) =
      ∑ ν ∈ Vset N m, (if upc ν i then ((ν i : ℚ) + 1) * vdm (lq ν) else 0) := by
    intro i
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine (bij_sum (m := m) i (fun μ => (μ i : ℚ) * vdm (lq μ - Pi.single i 1))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro ν _
    rw [lq_add, add_sub_cancel_right]
    simp
  unfold Aseq Eseq
  rw [Finset.mul_sum, Finset.sum_congr rfl step1, Finset.sum_comm,
    Finset.sum_congr rfl (fun i _ => step2 i), Finset.sum_comm, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [← Finset.sum_filter, ← Finset.sum_mul, run_id hN hν]; ring

theorem E_succ {N m : ℕ} :
    Eseq N (m + 1) = ((N : ℚ) ^ 2 + m) * Aseq N m := by
  have step2 : ∀ i : Fin N,
      ∑ μ ∈ Vset N (m + 1), (if dnc μ i then (μ i : ℚ) * vdm (lq μ) else 0) =
      ∑ ν ∈ Vset N m, (if upc ν i then ((ν i : ℚ) + 1) * vdm (lq ν + Pi.single i 1) else 0) := by
    intro i
    rw [← Finset.sum_filter, ← Finset.sum_filter,
      ← bij_sum (m := m) i (fun μ => (μ i : ℚ) * vdm (lq μ))]
    apply Finset.sum_congr rfl
    intro ν _
    rw [lq_add]
    simp
  have step3 : ∀ ν ∈ Vset N m,
      ∑ i, (if upc ν i then ((ν i : ℚ) + 1) * vdm (lq ν + Pi.single i 1) else 0) =
      ((N : ℚ) ^ 2 + m) * vdm (lq ν) := by
    intro ν hν
    have hm := (mem_Vset ν).1 hν
    have h := vdm_up (lq ν) (lq_inj hm.1)
    rw [sum_lq hm.2] at h
    have e : ∀ i, (if upc ν i then ((ν i : ℚ) + 1) * vdm (lq ν + Pi.single i 1) else 0) =
        (lq ν i + 1) * vdm (lq ν + Pi.single i 1) := by
      intro i
      split_ifs with hi
      · rfl
      · rw [up_zero hm.1 i hi]; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), h]; ring
  unfold Eseq Aseq
  have e1 : ∀ μ ∈ Vset N (m + 1),
      vdm (lq μ) * ∑ i ∈ Finset.univ.filter (fun i => dnc μ i), (μ i : ℚ) =
      ∑ i, (if dnc μ i then (μ i : ℚ) * vdm (lq μ) else 0) := by
    intro μ _
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_congr rfl (fun i _ => step2 i),
    Finset.sum_comm, Finset.sum_congr rfl step3, Finset.mul_sum]

theorem E_zero {N : ℕ} : Eseq N 0 = 0 := by
  unfold Eseq
  apply Finset.sum_eq_zero
  intro l hl
  have hm := (mem_Vset l).1 hl
  rw [Finset.sum_eq_zero, mul_zero]
  intro i hi
  rw [Finset.mem_filter] at hi
  exfalso
  have hsa := sa_sub hm.1 hi.2
  have hs := sum_add_single (l - Pi.single i 1) i
  rw [sub_add_single l i hi.2.1] at hs
  have key : ∀ j : Fin N, (N - 1 - (j : ℕ)) ≤ (l - Pi.single i 1 : Fin N → ℕ) j := fun j =>
    le_trans (Nat.le_add_left _ _) (sa_lb hsa _ j ⟨N - 1, by have := j.isLt; omega⟩ (by simp; omega))
  have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => key j)
  rw [sum_fin_rev] at this
  omega

open Polynomial in
noncomputable def Hpoly (m : ℕ) : Polynomial ℚ :=
  ∑ p : Nat.Partition m, ∏ c ∈ (diagram p).cells,
    (X + C ((c.2 : ℚ) - (c.1 : ℚ))) * C (1 / (hookLength (diagram p) c : ℚ))

open Polynomial in
theorem eval_Hpoly (m : ℕ) (t : ℚ) : (Hpoly m).eval t = hookContentSum m t := by
  unfold Hpoly hookContentSum
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [eval_prod]
  apply Finset.prod_congr rfl; intro c _
  simp only [eval_mul, eval_add, eval_X, eval_C]
  ring

theorem H_at_N {m N : ℕ} (hN : m ≤ N) : hookContentSum m N = Aseq N m / Kc N := by
  unfold hookContentSum Aseq
  rw [Finset.sum_div, ← sum_partition_eq m N hN (fun l => vdm (lq l) / Kc N)]
  apply Finset.sum_congr rfl; intro p _
  exact term_eq m N hN p

theorem H_rec_N {m N : ℕ} (hN : m + 2 ≤ N) :
    ((m : ℚ) + 2) * hookContentSum (m + 2) N =
      N * hookContentSum (m + 1) N + ((N : ℚ) ^ 2 + m) * hookContentSum m N := by
  rw [H_at_N hN, H_at_N (by omega), H_at_N (by omega)]
  have h1 := A_rec1 (N := N) (m := m + 1) (by omega)
  rw [E_succ] at h1
  have key : ((m : ℚ) + 2) * Aseq N (m + 2) =
      N * Aseq N (m + 1) + ((N : ℚ) ^ 2 + m) * Aseq N m := by
    rw [show ((m : ℚ) + 2) = ((m + 1 : ℕ) : ℚ) + 1 by push_cast; ring, h1]
  rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, key]

theorem H_one_N {N : ℕ} (hN : 1 ≤ N) :
    hookContentSum 1 N = N * hookContentSum 0 N := by
  rw [H_at_N hN, H_at_N (by omega)]
  have h1 := A_rec1 (N := N) (m := 0) (by omega)
  rw [E_zero] at h1
  simp at h1
  rw [h1, mul_div_assoc']

open Polynomial in
theorem H_rec (m : ℕ) (t : ℚ) :
    ((m : ℚ) + 2) * hookContentSum (m + 2) t =
      t * hookContentSum (m + 1) t + (t ^ 2 + m) * hookContentSum m t := by
  set Q : Polynomial ℚ := C ((m : ℚ) + 2) * Hpoly (m + 2) - X * Hpoly (m + 1) -
    (X ^ 2 + C (m : ℚ)) * Hpoly m with hQdef
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + m + 2 : ℕ) : ℚ))
    · intro a b h; simp only [Nat.cast_inj] at h; omega
    · intro k
      simp only [Set.mem_setOf_eq, IsRoot.def, hQdef, eval_sub, eval_mul, eval_C, eval_X,
        eval_add, eval_pow, eval_Hpoly]
      rw [H_rec_N (N := k + m + 2) (by omega)]; ring
  have := congrArg (Polynomial.eval t) hQ
  simp only [hQdef, eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_pow, eval_Hpoly,
    eval_zero] at this
  linarith

theorem H_zero (t : ℚ) : hookContentSum 0 t = 1 := by
  unfold hookContentSum
  have hc : ∀ p : Nat.Partition 0, (diagram p).cells = ∅ := by
    intro p
    ext c
    simp only [diagram, Finset.notMem_empty, iff_false]
    intro hc
    have := (YoungDiagram.mem_ofRowLens).1 hc
    rw [Nat.Partition.partition_zero_parts p] at this
    simp at this
  simp only [hc, Finset.prod_empty, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : Fintype.card (Nat.Partition 0) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨Nat.Partition.indiscrete 0, fun y => ?_⟩
    apply Nat.Partition.ext
    rw [Nat.Partition.partition_zero_parts, Nat.Partition.partition_zero_parts]
  rw [this]; simp

open Polynomial in
theorem H_one (t : ℚ) : hookContentSum 1 t = t := by
  set Q : Polynomial ℚ := Hpoly 1 - X * Hpoly 0 with hQdef
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℚ))
    · intro a b h; simp only [Nat.cast_inj] at h; omega
    · intro k
      simp only [Set.mem_setOf_eq, IsRoot.def, hQdef, eval_sub, eval_mul, eval_X, eval_Hpoly]
      rw [H_one_N (N := k + 1) (by omega)]; ring
  have := congrArg (Polynomial.eval t) hQ
  simp only [hQdef, eval_sub, eval_mul, eval_X, eval_Hpoly, eval_zero, H_zero] at this
  linarith

theorem bc_zero (s : ℚ) : binomialCoefficient s 0 = 1 := by
  simp [binomialCoefficient]

theorem bc_succ (s : ℚ) (r : ℕ) :
    ((r : ℚ) + 1) * binomialCoefficient s (r + 1) = (s + r) * binomialCoefficient s r := by
  unfold binomialCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  have : (r.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

noncomputable def beta (s : ℚ) (i : ℕ) : ℚ :=
  if i % 2 = 0 then binomialCoefficient s (i / 2) else 0

theorem beta_rec (s : ℚ) (i : ℕ) :
    ((i : ℚ) + 2) * beta s (i + 2) = (2 * s + i) * beta s i := by
  unfold beta
  have h1 : (i + 2) % 2 = i % 2 := by omega
  have h2 : (i + 2) / 2 = i / 2 + 1 := by omega
  rw [h1, h2]
  split_ifs with h
  · have := bc_succ s (i / 2)
    have h3 : (i : ℚ) = 2 * ((i / 2 : ℕ) : ℚ) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul]; congr 1; omega
    rw [h3]; linear_combination 2 * this
  · ring

theorem beta_zero (s : ℚ) : beta s 0 = 1 := by simp [beta, bc_zero]
theorem beta_one (s : ℚ) : beta s 1 = 0 := by simp [beta]

noncomputable def Rs (t q : ℚ) (n : ℕ) : ℚ :=
  ∑ p ∈ antidiagonal n, beta ((q - t ^ 2) / 2) p.1 * hookContentSum p.2 t

theorem Rs_rec (t q : ℚ) (n : ℕ) :
    ((n : ℚ) + 2) * Rs t q (n + 2) = t * Rs t q (n + 1) + (q + n) * Rs t q n := by
  set s := (q - t ^ 2) / 2 with hs
  unfold Rs
  rw [← hs]
  have e0 : ((n : ℚ) + 2) * ∑ p ∈ antidiagonal (n + 2), beta s p.1 * hookContentSum p.2 t
      = ∑ p ∈ antidiagonal (n + 2), (p.1 : ℚ) * (beta s p.1 * hookContentSum p.2 t)
        + ∑ p ∈ antidiagonal (n + 2), (p.2 : ℚ) * (beta s p.1 * hookContentSum p.2 t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have : (n : ℚ) + 2 = p.1 + p.2 := by
      rw [show (n : ℚ) + 2 = ((n + 2 : ℕ) : ℚ) by push_cast; ring, ← hp]; push_cast; ring
    rw [this]; ring
  have hA : ∑ p ∈ antidiagonal (n + 2), (p.1 : ℚ) * (beta s p.1 * hookContentSum p.2 t)
      = ∑ p ∈ antidiagonal n, (2 * s + p.1) * (beta s p.1 * hookContentSum p.2 t) := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, zero_add, beta_one, mul_zero]
    apply Finset.sum_congr rfl
    intro p _
    have := beta_rec s p.1
    push_cast
    linear_combination (hookContentSum p.2 t) * this
  have hB : ∑ p ∈ antidiagonal (n + 2), (p.2 : ℚ) * (beta s p.1 * hookContentSum p.2 t)
      = beta s (n + 1) * t + ∑ p ∈ antidiagonal n,
          beta s p.1 * (t * hookContentSum (p.2 + 1) t + (t ^ 2 + p.2) * hookContentSum p.2 t) := by
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, zero_add, H_one]
    congr 1
    · push_cast; ring
    · apply Finset.sum_congr rfl
      intro p _
      have := H_rec p.2 t
      push_cast
      linear_combination (beta s p.1) * this
  have hC : t * ∑ p ∈ antidiagonal (n + 1), beta s p.1 * hookContentSum p.2 t
      = beta s (n + 1) * t + ∑ p ∈ antidiagonal n,
          beta s p.1 * (t * hookContentSum (p.2 + 1) t) := by
    rw [Finset.Nat.sum_antidiagonal_succ', mul_add, Finset.mul_sum, H_zero]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro p _; ring
  have hD : (q + n) * ∑ p ∈ antidiagonal n, beta s p.1 * hookContentSum p.2 t
      = ∑ p ∈ antidiagonal n, (2 * s + t ^ 2 + p.1 + p.2) *
          (beta s p.1 * hookContentSum p.2 t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have : (n : ℚ) = p.1 + p.2 := by rw [← hp]; push_cast; ring
    rw [this, hs]; ring
  rw [e0, hA, hB, hC, hD, add_comm, add_assoc, ← Finset.sum_add_distrib, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _; ring

theorem Rs_zero (t q : ℚ) : Rs t q 0 = 1 := by
  simp [Rs, beta_zero, H_zero]

theorem Rs_one (t q : ℚ) : Rs t q 1 = t := by
  simp [Rs, Finset.Nat.antidiagonal_succ, beta_zero, beta_one, H_one, H_zero]

theorem aseq_eq_Rs (t q : ℚ) : ∀ n, aseq t q n = Rs t q n ∧ aseq t q (n + 1) = Rs t q (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨by rw [aseq_zero, Rs_zero], by rw [aseq_one, Rs_one]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := aseq_rec t q n
    have h2 := Rs_rec t q n
    rw [ih.1, ih.2] at h1
    have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [h1, h2]

theorem Rs_eq (t q : ℚ) (n : ℕ) :
    ∑ r ∈ Finset.range (n / 2 + 1),
      binomialCoefficient ((q - t ^ 2) / 2) r * hookContentSum (n - 2 * r) t = Rs t q n := by
  unfold Rs
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hinj : Set.InjOn (fun r : ℕ => 2 * r) (Finset.range (n / 2 + 1) : Set ℕ) := by
    intro a _ b _ h; simp only at h; omega
  have hsub : (Finset.range (n / 2 + 1)).image (fun r => 2 * r) ⊆ Finset.range n.succ := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · apply Finset.sum_congr rfl
    intro r _
    simp [beta]
  · intro k _ hk
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk
    have : k % 2 = 1 := by
      by_contra h
      have hk2 := hk (k / 2)
      rcases Nat.lt_or_ge (k / 2) (n / 2 + 1) with h1 | h1
      · exact hk2 h1 (by omega)
      · simp only [Finset.mem_range] at *; omega
    simp [beta, this]

end OMA.S_mo_263680

theorem OMA.solution : type_of% @OMA.S_mo_263680.main := by
  intro n t q
  rw [OMA.S_mo_263680.Rs_eq]
  exact (OMA.S_mo_263680.aseq_eq_Rs t q n).1

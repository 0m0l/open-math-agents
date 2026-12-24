import OMAReductions.R_arxiv_2605_12793_R1_H4_R1

/-!
The walk operator A in the rational group algebra is symmetric. The return
coefficients are the coefficients of the identity in its powers.
A shortest word of each length distinguishes the successive powers.
The Hankel form is the sum of the squares of the coefficients of a
nonzero linear combination of those powers.
-/

open OMA.S_arxiv_2605_12793 MonoidAlgebra Finset

variable {G : Type} [Group G] {a : ℕ}

private noncomputable def walkOp (p : FreeGroup (Fin a) →* G) : MonoidAlgebra ℚ G :=
  ∑ l : Fin a × Bool, MonoidAlgebra.single (letterValue p l) 1

private lemma first_letter (p : FreeGroup (Fin a) →* G) (n : ℕ) (g : G) :
    (walkOp p ^ (n + 1)).coeff g =
      ∑ l : Fin a × Bool, (walkOp p ^ n).coeff ((letterValue p l)⁻¹ * g) := by
  rw [pow_succ']
  nth_rw 1 [walkOp]
  simp only [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    coeff_single_mul_apply, one_mul]

private lemma symmetry (p : FreeGroup (Fin a) →* G) (n : ℕ) (g : G) :
    (walkOp p ^ n).coeff g⁻¹ = (walkOp p ^ n).coeff g := by
  classical
  induction n generalizing g with
  | zero =>
    rw [pow_zero]
    by_cases h : g = 1 <;> simp [h, MonoidAlgebra.one_def]
  | succ n ih =>
    rw [first_letter, pow_succ]
    conv => rhs; enter [1, 1, 2]; rw [walkOp]
    simp only [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      coeff_mul_single_apply, mul_one]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, letterValue, if_true, Bool.false_eq_true, if_false, inv_inv]
    rw [← mul_inv_rev, ih, add_comm]
    have he := ih (g * (p (FreeGroup.of i))⁻¹)
    rw [mul_inv_rev, inv_inv] at he
    rw [he]

private lemma walk_count [DecidableEq G] (p : FreeGroup (Fin a) →* G) (n : ℕ) (g : G) :
    (walkOp p ^ n).coeff g =
      ∑ w : Fin n → Fin a × Bool,
        if (List.ofFn fun i => letterValue p (w i)).prod = g then 1 else 0 := by
  induction n generalizing g with
  | zero =>
    rw [Fintype.sum_unique, pow_zero]
    by_cases h : 1 = g <;> simp [h, MonoidAlgebra.one_def]
  | succ n ih =>
    rw [first_letter]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (n := n) (fun _ => Fin a × Bool)) _ _ ?_
    rintro ⟨l,w⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, List.prod_cons, eq_inv_mul_iff_mul_eq]

private lemma returns (p : FreeGroup (Fin a) →* G) (n : ℕ) :
    (walkOp p ^ n).coeff 1 = PowerSeries.coeff n (cogrowthSeries p) := by
  classical
  rw [walk_count, cogrowthSeries, PowerSeries.coeff_mk, Finset.sum_boole]

private lemma positive_step (p : FreeGroup (Fin a) →* G) {n : ℕ} {g : G}
    (h : (walkOp p ^ n).coeff g ≠ 0) (l : Fin a × Bool) :
    (walkOp p ^ (n+1)).coeff (letterValue p l * g) ≠ 0 := by
  classical
  have pos (v : G) : 0 ≤ (walkOp p ^ n).coeff v := by
    rw [walk_count, Finset.sum_boole]
    positivity
  rw [first_letter]
  apply ne_of_gt
  apply Finset.sum_pos' (fun i _ => pos _)
  exact ⟨l, mem_univ _, by rw [inv_mul_cancel_left]; exact lt_of_le_of_ne (pos g) (Ne.symm h)⟩

private lemma fresh [Infinite G] (p : FreeGroup (Fin a) →* G)
    (hp : Function.Surjective p) (n : ℕ) :
    ∃ g : G, (walkOp p ^ n).coeff g ≠ 0 ∧
      ∀ j < n, (walkOp p ^ j).coeff g = 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by simp, by simp⟩
  let S := (Finset.range n).biUnion fun i => (walkOp p ^ i).coeff.support
  have mem (g : G) : g ∈ S ↔ ∃ j < n, (walkOp p ^ j).coeff g ≠ 0 := by
    simp [S, Finsupp.mem_support_iff]
  by_contra! h
  have base : (1 : G) ∈ S :=
    (mem 1).2 ⟨0, by omega, by simp⟩
  have closed (l : Fin a × Bool) (g : G) (hg : g ∈ S) : letterValue p l * g ∈ S := by
    obtain ⟨i, hi, hi'⟩ := (mem g).1 hg
    have e := positive_step p hi' l
    apply (mem _).2
    by_cases hlt : i + 1 < n
    · exact ⟨i+1, hlt, e⟩
    rw [show i+1 = n by omega] at e
    exact h _ e
  have all (w : FreeGroup (Fin a)) : ∀ g ∈ S, p w * g ∈ S := by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => simpa [letterValue] using closed (i,true)
    | inv_of i _ => simpa [letterValue] using closed (i,false)
    | mul x y hx hy =>
      intro g hg
      rw [map_mul, mul_assoc]
      exact hx _ (hy g hg)
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset S
  obtain ⟨w, rfl⟩ := hp g
  exact hg (by simpa using all w 1 base)

private lemma nonzero [Infinite G] (p : FreeGroup (Fin a) →* G)
    (hp : Function.Surjective p) (m : ℕ) (d : ℕ → ℚ) (hd : ∃ i ≤ m, d i ≠ 0) :
    ∃ g : G, (∑ i ∈ range (m+1), d i • walkOp p ^ (m-i)).coeff g ≠ 0 := by
  classical
  let u := Nat.find hd
  obtain ⟨hu, hne⟩ : u ≤ m ∧ d u ≠ 0 := Nat.find_spec hd
  obtain ⟨g, hg, prev⟩ := fresh p hp (m-u)
  refine ⟨g, ?_⟩
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single u]
  · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hne hg
  · intro j hj ne
    rw [mem_range] at hj
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : d j = 0
    · simp [h]
    have lt : u ≤ j := Nat.find_min' hd ⟨by omega, h⟩
    rw [prev (m-j) (by omega), mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma sq_trace (T : MonoidAlgebra ℚ G)
    (hs : ∀ g, T.coeff g⁻¹ = T.coeff g) (h : ∃ g, T.coeff g ≠ 0) :
    0 < (T * T).coeff 1 := by
  obtain ⟨g, hg⟩ := h
  rw [coeff_mul_apply_left, Finsupp.sum]
  simp only [mul_one, hs]
  apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
  exact ⟨g, Finsupp.mem_support_iff.mpr hg, mul_self_pos.mpr hg⟩

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1_H4_R1.H1 := by
  intro G inst inf a p hp m d hd
  let T := ∑ i ∈ range (m+1), d i • walkOp p ^ (m-i)
  have sym (g : G) : T.coeff g⁻¹ = T.coeff g := by
    simp only [T, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, symmetry]
  have pos := sq_trace T sym (nonzero p hp m d hd)
  have expand : T * T = ∑ j ∈ range (m+1), d j •
      (∑ i ∈ range (m+1), d i • walkOp p ^ (m-i+(m-j))) := by
    conv => lhs; rhs; rw [show T = ∑ i ∈ range (m+1), d i • walkOp p ^ (m-i) from rfl]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm]
    simp only [T, Finset.sum_mul, smul_mul_assoc, pow_add]
  rw [expand] at pos
  simpa only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, returns] using pos

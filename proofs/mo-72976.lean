import OMAStatements.S_mo_72976
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum

section Part1Section

/-!
# Part 1 of `mo-72976`: Schur–Weyl Commutation & Group Homomorphism Foundations

Establishes the fundamental representation-theoretic properties of `permAction` and
`diagAction` on `(ℝ^k)^{⊗ n}`:
1. `permAction k n` is an orthogonal group homomorphism from `Equiv.Perm (Fin n)`.
2. `diagAction k n` is a multiplicative monoid homomorphism from `Matrix (Fin k) (Fin k) ℝ`.
3. Schur–Weyl commutation: `diagAction k n g` and `permAction k n σ` commute for all `g` and `σ`.
-/

namespace OMA.S_mo_72976.Part1

open scoped Matrix

private lemma fun_comp_perm_iff {k n : ℕ} (σ : Equiv.Perm (Fin n)) (I J : Fin n → Fin k) :
    (I = fun m => J (σ m)) ↔ (J = fun m => I (σ⁻¹ m)) := by
  constructor
  · intro h
    funext m
    rw [h]
    simp
  · intro h
    funext m
    rw [h]
    simp

private lemma permAction_one (k n : ℕ) : permAction k n 1 = 1 := by
  ext I J
  simp [permAction, Matrix.one_apply, eq_comm]

private lemma permAction_mul (k n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAction k n (σ * τ) = permAction k n σ * permAction k n τ := by
  ext I K
  simp only [permAction, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.Perm.mul_apply]
  rfl

private lemma permAction_transpose (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ = permAction k n σ⁻¹ := by
  ext I J
  simp only [Matrix.transpose_apply, permAction, Matrix.of_apply, fun_comp_perm_iff σ I J]

private lemma permAction_transpose_mul (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ * permAction k n σ = 1 := by
  rw [permAction_transpose, ← permAction_mul, inv_mul_cancel, permAction_one]

private lemma diagAction_one (k n : ℕ) : diagAction k n 1 = 1 := by
  ext I J
  simp only [diagAction, Matrix.of_apply, Matrix.one_apply]
  by_cases h : I = J
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ m : Fin n, I m ≠ J m := by
      by_contra hall
      apply h
      funext m
      by_contra hne
      exact hall ⟨m, hne⟩
    rcases hex with ⟨m, hm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ m) (if_neg hm)

private lemma diagAction_mul (k n : ℕ) (g h : Matrix (Fin k) (Fin k) ℝ) :
    diagAction k n (g * h) = diagAction k n g * diagAction k n h := by
  ext I K
  simp only [diagAction, Matrix.mul_apply, Matrix.of_apply]
  calc ∏ m : Fin n, ∑ j : Fin k, g (I m) j * h j (K m)
      = ∑ J : Fin n → Fin k, ∏ m : Fin n, (g (I m) (J m) * h (J m) (K m)) :=
          Fintype.prod_sum (fun m j => g (I m) j * h j (K m))
    _ = ∑ J : Fin n → Fin k, (∏ m : Fin n, g (I m) (J m)) * (∏ m : Fin n, h (J m) (K m)) := by
          refine Finset.sum_congr rfl fun J _ => Finset.prod_mul_distrib

private lemma diagAction_permAction_comm (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    diagAction k n g * permAction k n σ = permAction k n σ * diagAction k n g := by
  ext I K
  simp only [diagAction, permAction, Matrix.mul_apply, Matrix.of_apply]
  have hLHS :
      ∑ J : Fin n → Fin k,
          (∏ m : Fin n, g (I m) (J m)) * (if K = fun m => J (σ m) then (1 : ℝ) else 0) =
        ∏ m : Fin n, g (I m) (K (σ⁻¹ m)) := by
    calc ∑ J : Fin n → Fin k,
            (∏ m : Fin n, g (I m) (J m)) * (if K = fun m => J (σ m) then (1 : ℝ) else 0)
        = ∑ J : Fin n → Fin k,
            if J = fun m => K (σ⁻¹ m) then ∏ m : Fin n, g (I m) (J m) else 0 := by
            refine Finset.sum_congr rfl fun J _ => ?_
            simp only [fun_comp_perm_iff σ K J, mul_ite, mul_one, mul_zero]
      _ = ∏ m : Fin n, g (I m) (K (σ⁻¹ m)) := by
            simp
  have hRHS :
      ∑ J : Fin n → Fin k,
          (if J = fun m => I (σ m) then (1 : ℝ) else 0) * (∏ m : Fin n, g (J m) (K m)) =
        ∏ m : Fin n, g (I (σ m)) (K m) := by
    simp [ite_mul]
  rw [hLHS, hRHS]
  have hreindex := Equiv.prod_comp σ (fun m : Fin n => g (I m) (K (σ⁻¹ m)))
  simpa using hreindex.symm

theorem schur_weyl_commutation_foundations :
    ∀ (k n : ℕ),
      permAction k n 1 = 1 ∧
      (∀ σ τ : Equiv.Perm (Fin n),
        permAction k n (σ * τ) = permAction k n σ * permAction k n τ) ∧
      (∀ σ : Equiv.Perm (Fin n), (permAction k n σ)ᵀ * permAction k n σ = 1) ∧
      diagAction k n 1 = 1 ∧
      (∀ g h : Matrix (Fin k) (Fin k) ℝ,
        diagAction k n (g * h) = diagAction k n g * diagAction k n h) ∧
      (∀ (g : Matrix (Fin k) (Fin k) ℝ) (σ : Equiv.Perm (Fin n)),
        diagAction k n g * permAction k n σ = permAction k n σ * diagAction k n g) := by
  intro k n
  exact ⟨permAction_one k n,
    permAction_mul k n,
    permAction_transpose_mul k n,
    diagAction_one k n,
    diagAction_mul k n,
    diagAction_permAction_comm k n⟩

end OMA.S_mo_72976.Part1

end Part1Section

section Part2Section

/-!
# Flagship `mo-72976` — Part 2: Jucys–Murphy Commuting Algebra

Standalone module proving `jucys_murphy_commuting_algebra`:
- symmetry `(jucysMurphy k n a)ᵀ = jucysMurphy k n a`;
- commutation with `diagAction k n g`;
- mutual commutativity `jucysMurphy k n a * jucysMurphy k n b = jucysMurphy k n b * jucysMurphy k n a`.
-/

namespace OMA.S_mo_72976.Part2

open scoped Matrix
open OMA.S_mo_72976

private lemma permAction_mul (k n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAction k n (σ * τ) = permAction k n σ * permAction k n τ := by
  ext I K
  simp only [permAction, Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ J : Fin n → Fin k,
      (if J = fun m => I (σ m) then (1 : ℝ) else 0) *
      (if K = fun m => J (τ m) then (1 : ℝ) else 0) =
      if J = fun m => I (σ m) then (if K = fun m => J (τ m) then (1 : ℝ) else 0) else 0 := by
    intro J
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

private lemma permAction_transpose (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ = permAction k n σ⁻¹ := by
  ext I J
  simp only [permAction, Matrix.transpose_apply, Matrix.of_apply]
  have hiff : (I = fun m => J (σ m)) ↔ (J = fun m => I (σ⁻¹ m)) := by
    constructor
    · intro h
      funext m
      have hm := congrFun h (σ⁻¹ m)
      simpa using hm.symm
    · intro h
      funext m
      have hm := congrFun h (σ m)
      simpa using hm.symm
  by_cases hc : I = fun m => J (σ m)
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

private lemma permAction_diagAction_comm (k n : ℕ) (σ : Equiv.Perm (Fin n))
    (g : Matrix (Fin k) (Fin k) ℝ) :
    permAction k n σ * diagAction k n g = diagAction k n g * permAction k n σ := by
  ext I K
  simp only [permAction, diagAction, Matrix.mul_apply, Matrix.of_apply]
  have hL : ∑ J : Fin n → Fin k,
      (if J = fun m => I (σ m) then (1 : ℝ) else 0) * (∏ m : Fin n, g (J m) (K m)) =
      ∏ m : Fin n, g (I (σ m)) (K m) := by
    have hterm : ∀ J : Fin n → Fin k,
        (if J = fun m => I (σ m) then (1 : ℝ) else 0) * (∏ m : Fin n, g (J m) (K m)) =
        if J = fun m => I (σ m) then (∏ m : Fin n, g (J m) (K m)) else 0 := by
      intro J
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hR : ∑ J : Fin n → Fin k,
      (∏ m : Fin n, g (I m) (J m)) * (if K = fun m => J (σ m) then (1 : ℝ) else 0) =
      ∏ m : Fin n, g (I m) (K (σ⁻¹ m)) := by
    have hiff : ∀ J : Fin n → Fin k, (K = fun m => J (σ m)) ↔ (J = fun m => K (σ⁻¹ m)) := by
      intro J
      constructor
      · intro h
        funext m
        have hm := congrFun h (σ⁻¹ m)
        simpa using hm.symm
      · intro h
        funext m
        have hm := congrFun h (σ m)
        simpa using hm.symm
    have hterm : ∀ J : Fin n → Fin k,
        (∏ m : Fin n, g (I m) (J m)) * (if K = fun m => J (σ m) then (1 : ℝ) else 0) =
        if J = fun m => K (σ⁻¹ m) then (∏ m : Fin n, g (I m) (J m)) else 0 := by
      intro J
      by_cases hc : K = fun m => J (σ m)
      · rw [if_pos hc, if_pos ((hiff J).mp hc), mul_one]
      · rw [if_neg hc, if_neg (mt (hiff J).mpr hc), mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hL, hR]
  symm
  exact Fintype.prod_equiv σ.symm (fun m => g (I m) (K (σ⁻¹ m))) (fun m => g (I (σ m)) (K m))
    (fun m => by simp)

private lemma perm_mul_swap_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) (j b : Fin n) :
    σ * Equiv.swap j b = Equiv.swap (σ j) (σ b) * σ := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  by_cases h1 : x = j
  · subst h1
    simp
  · by_cases h2 : x = b
    · subst h2
      simp [h1, σ.injective.ne h1]
    · simp [h1, h2, σ.injective.ne h1, σ.injective.ne h2]

private lemma swap_comm_jucysMurphy_of_lt (k n : ℕ) {i a b : Fin n}
    (hia : i < a) (hab : a < b) :
    permAction k n (Equiv.swap i a) * jucysMurphy k n b =
      jucysMurphy k n b * permAction k n (Equiv.swap i a) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i a
  have hib : i < b := lt_trans hia hab
  have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hib) (ne_of_gt hab)
  have hσ_lt : ∀ j : Fin n, j < b → σ j < b := by
    intro j hj
    dsimp only [σ]
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hab
    · exact hib
    · exact hj
  have hσ_inv : ∀ j : Fin n, σ (σ j) = j := fun j => Equiv.swap_apply_self i a j
  simp only [jucysMurphy, Finset.mul_sum, Finset.sum_mul, ← permAction_mul]
  refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hσ_lt j hj.2⟩
  · intro j₁ _ j₂ _ h
    exact σ.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_lt j hj.2⟩, hσ_inv j⟩
  · intro j _
    rw [perm_mul_swap_eq n σ j b, hσb]

private lemma jucysMurphy_comm_of_lt (k n : ℕ) {a b : Fin n} (hab : a < b) :
    jucysMurphy k n a * jucysMurphy k n b = jucysMurphy k n b * jucysMurphy k n a := by
  conv_lhs => arg 1; rw [jucysMurphy]
  conv_rhs => arg 2; rw [jucysMurphy]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact swap_comm_jucysMurphy_of_lt k n (Finset.mem_filter.mp hi).2 hab

/-- Symmetry, `GL_k`-commutation, and mutual commutativity of the Jucys–Murphy elements. -/
theorem jucys_murphy_commuting_algebra :
    ∀ (k n : ℕ) (a b : Fin n) (g : Matrix (Fin k) (Fin k) ℝ),
      (jucysMurphy k n a)ᵀ = jucysMurphy k n a ∧
      jucysMurphy k n a * diagAction k n g = diagAction k n g * jucysMurphy k n a ∧
      jucysMurphy k n a * jucysMurphy k n b = jucysMurphy k n b * jucysMurphy k n a := by
  intro k n a b g
  refine ⟨?_, ?_, ?_⟩
  · simp only [jucysMurphy, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [permAction_transpose, Equiv.swap_inv]
  · simp only [jucysMurphy, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => permAction_diagAction_comm k n (Equiv.swap j a) g
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact jucysMurphy_comm_of_lt k n hab
    · rfl
    · exact (jucysMurphy_comm_of_lt k n hba).symm

end OMA.S_mo_72976.Part2

end Part2Section

section Part3Section

namespace OMA.S_mo_72976.Part3

open OMA.S_mo_72976
open scoped Matrix

private lemma card_sym_and_alt (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 ≤ p.2} = k * (k + 1) / 2 ∧
    Fintype.card {p : Fin k × Fin k // p.2 < p.1} = k * k - k * (k + 1) / 2 := by
  have hsum :
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)).card +
      (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card = k * k := by
    have hunion :
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2) ∪
        Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1) =
        (Finset.univ : Finset (Fin k × Fin k)) := by
      ext p
      simp [le_or_gt]
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2))
        (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ hle hgt
      exact not_lt_of_ge hle hgt
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hlt_eq :
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card =
      (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hdiag :
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k := by
    have hbij :
        (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro a _
        exact ⟨(a, a), by simp, rfl⟩
    simpa [Finset.card_univ, Fintype.card_fin] using hbij
  have hle_split :
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2)).card =
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card + k := by
    have hunion :
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2) =
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2) := by
      ext p
      simp [le_iff_lt_or_eq]
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) := by
      rw [Finset.disjoint_filter]
      intro p _ hlt heq
      exact ne_of_lt hlt heq
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag]
  have hkk : k * (k + 1) = k * k + k := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [Fintype.card_subtype, Fintype.card_subtype]
  omega

private noncomputable def pairEquiv (k : ℕ) : Fin (k * k) ≃ Fin k × Fin k :=
  let h := card_sym_and_alt k
  let m := k * (k + 1) / 2
  have hm : m ≤ k * k := by
    have h2 : k * (k + 1) ≤ 2 * (k * k) := by
      have : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
      have hk : k ≤ k * k := Nat.le_mul_self k
      omega
    omega
  have hsum : m + (k * k - m) = k * k := by omega
  let eSym : Fin m ≃ {p : Fin k × Fin k // p.1 ≤ p.2} :=
    (Fintype.equivFinOfCardEq h.1).symm
  let eAlt : Fin (k * k - m) ≃ {p : Fin k × Fin k // p.2 < p.1} :=
    (Fintype.equivFinOfCardEq h.2).symm
  let eJoin : {p : Fin k × Fin k // p.1 ≤ p.2} ⊕ {p : Fin k × Fin k // p.2 < p.1} ≃
      Fin k × Fin k :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun p => if hp : p.1 ≤ p.2 then Sum.inl ⟨p, hp⟩ else Sum.inr ⟨p, not_le.mp hp⟩
      left_inv := fun x => by
        cases x with
        | inl x => simp [x.2]
        | inr x => simp [not_le.mpr x.2]
      right_inv := fun p => by
        by_cases hp : p.1 ≤ p.2 <;> simp [hp] }
  ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans ((Equiv.sumCongr eSym eAlt).trans eJoin)

private lemma pairEquiv_le_iff (k : ℕ) (c : Fin (k * k)) :
    (pairEquiv k c).1 ≤ (pairEquiv k c).2 ↔ c.val < k * (k + 1) / 2 := by
  unfold pairEquiv
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  set m := k * (k + 1) / 2
  have hm : m ≤ k * k := by
    have h2 : k * (k + 1) ≤ 2 * (k * k) := by
      have : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
      have hk : k ≤ k * k := Nat.le_mul_self k
      omega
    omega
  have hsum : m + (k * k - m) = k * k := by omega
  by_cases hc : c.val < m
  · have hcast : finCongr hsum.symm c = Fin.castAdd (k * k - m) ⟨c.val, hc⟩ := by
      apply Fin.ext
      rfl
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
    exact iff_of_true
      ((Fintype.equivFinOfCardEq (card_sym_and_alt k).1).symm ⟨c.val, hc⟩).2 hc
  · have hnat : finCongr hsum.symm c = Fin.natAdd m ⟨c.val - m, by omega⟩ := by
      apply Fin.ext
      change c.val = m + (c.val - m)
      omega
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    exact iff_of_false
      (not_le.mpr
        ((Fintype.equivFinOfCardEq (card_sym_and_alt k).2).symm ⟨c.val - m, by omega⟩).2) hc

private def finTwoPair {k : ℕ} : (Fin 2 → Fin k) ≃ Fin k × Fin k where
  toFun I := (I 0, I 1)
  invFun p m := if m = 0 then p.1 else p.2
  left_inv I := by
    funext m
    fin_cases m <;> rfl
  right_inv _ := rfl

private noncomputable def entryPair {k : ℕ} (q p : Fin k × Fin k) : ℝ :=
  if p.1 = p.2 then
    if q = (p.1, p.1) then 1 else 0
  else if p.1 < p.2 then
    if q = (p.1, p.2) ∨ q = (p.2, p.1) then 1 / Real.sqrt 2 else 0
  else
    if q = (p.1, p.2) then 1 / Real.sqrt 2
    else if q = (p.2, p.1) then -(1 / Real.sqrt 2)
    else 0

private lemma inv_sqrt2_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

private lemma entryPair_expand_col {k : ℕ} (q p : Fin k × Fin k) (hne : p.1 ≠ p.2) :
    entryPair q p =
      (if q = p then 1 / Real.sqrt 2 else 0) +
      (if q = p.swap then (if p.1 < p.2 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)) else 0) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨x, y⟩
  simp only [Prod.swap] at hne ⊢
  have hsw : (a, b) ≠ (b, a) := fun h => hne (congrArg Prod.fst h)
  unfold entryPair
  simp only [if_neg hne]
  by_cases hlt : a < b
  · simp only [if_pos hlt]
    by_cases h1 : (x, y) = (a, b)
    · rw [h1]; simp [hsw]
    · by_cases h2 : (x, y) = (b, a)
      · rw [h2]; simp [hsw.symm]
      · simp [h1, h2]
  · simp only [if_neg hlt]
    by_cases h1 : (x, y) = (a, b)
    · rw [h1]; simp [hsw]
    · by_cases h2 : (x, y) = (b, a)
      · rw [h2]; simp [hsw.symm]
      · simp [h1, h2]

private lemma entryPair_expand_row {k : ℕ} (q p : Fin k × Fin k) (hne : q.1 ≠ q.2) :
    entryPair q p =
      (if p = q then 1 / Real.sqrt 2 else 0) +
      (if p = q.swap then (if q.2 < q.1 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)) else 0) := by
  rcases q with ⟨x, y⟩
  rcases p with ⟨a, b⟩
  simp only [Prod.swap] at hne ⊢
  have hsw : (x, y) ≠ (y, x) := fun h => hne (congrArg Prod.fst h)
  by_cases h1 : (a, b) = (x, y)
  · rw [h1, if_pos rfl, if_neg hsw, add_zero]
    unfold entryPair
    simp only [if_neg hne]
    by_cases hlt : x < y <;> simp [hlt]
  · by_cases h2 : (a, b) = (y, x)
    · rw [h2, if_neg hsw.symm, if_pos rfl, zero_add]
      unfold entryPair
      simp only [if_neg hne.symm]
      by_cases hlt : y < x
      · simp [hlt]
      · simp [hlt, hsw]
    · rw [if_neg h1, if_neg h2, add_zero]
      unfold entryPair
      by_cases hp : a = b
      · subst hp
        rw [if_pos rfl]
        have hq : ¬ ((x, y) = (a, a)) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact hne rfl
        rw [if_neg hq]
      · rw [if_neg hp]
        have hq1 : ¬ ((x, y) = (a, b)) := fun h => h1 h.symm
        have hq2 : ¬ ((x, y) = (b, a)) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact h2 rfl
        by_cases hlt : a < b <;> simp [hlt, hq1, hq2]

private lemma entryPair_col_ortho {k : ℕ} (p₁ p₂ : Fin k × Fin k) :
    ∑ q : Fin k × Fin k, entryPair q p₁ * entryPair q p₂ = if p₁ = p₂ then 1 else 0 := by
  by_cases h1 : p₁.1 = p₁.2
  · rcases p₁ with ⟨a, b⟩
    dsimp only at h1
    subst h1
    have hcol : ∀ q, entryPair q (a, a) = if q = (a, a) then 1 else 0 := by
      intro q
      unfold entryPair
      simp
    simp_rw [hcol, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (a, a)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rcases p₂ with ⟨c, d⟩
    by_cases heq : (a, a) = (c, d)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      unfold entryPair
      simp
    · rw [if_neg heq]
      unfold entryPair
      by_cases h2 : c = d
      · subst h2
        simp [heq]
      · have hne1 : ¬ ((a, a) = (c, d)) := heq
        have hne2 : ¬ ((a, a) = (d, c)) := fun h => by
          rcases Prod.mk.inj h with ⟨h1', h2'⟩
          exact h2 (h2'.symm.trans h1')
        by_cases hlt : c < d <;> simp [h2, hlt, hne1, hne2]
  · simp_rw [entryPair_expand_col _ p₁ h1, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq' Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsq := inv_sqrt2_sq
    by_cases heq : p₁ = p₂
    · subst heq
      rw [if_pos rfl]
      rw [entryPair_expand_col p₁ p₁ h1, entryPair_expand_col p₁.swap p₁ h1]
      have hsw : p₁ ≠ p₁.swap := fun h => h1 (congrArg Prod.fst h)
      simp only [↓reduceIte, hsw, hsw.symm, add_zero, zero_add]
      by_cases hlt : p₁.1 < p₁.2 <;> simp [hlt] <;> linarith
    · rw [if_neg heq]
      by_cases hsw : p₂ = p₁.swap
      · subst hsw
        have h1' : p₁.swap.1 ≠ p₁.swap.2 := Ne.symm h1
        rw [entryPair_expand_col p₁ p₁.swap h1', entryPair_expand_col p₁.swap p₁.swap h1']
        have hne_sw : p₁ ≠ p₁.swap := fun h => h1 (congrArg Prod.fst h)
        simp only [Prod.swap_swap, hne_sw, hne_sw.symm, ↓reduceIte, zero_add, add_zero,
          Prod.fst_swap, Prod.snd_swap]
        by_cases hlt : p₁.1 < p₁.2
        · have hnot : ¬ p₁.2 < p₁.1 := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hnot]
        · have hgt : p₁.2 < p₁.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
          simp [hlt, hgt]
      · have hne_p1 : p₁ ≠ p₂ := heq
        have hne_p1s : p₁ ≠ p₂.swap := fun h => hsw (by rw [h, Prod.swap_swap])
        have hne_s1 : p₁.swap ≠ p₂ := Ne.symm hsw
        have hne_s1s : p₁.swap ≠ p₂.swap := fun h =>
          heq (by rw [← Prod.swap_swap p₁, h, Prod.swap_swap])
        by_cases h2 : p₂.1 = p₂.2
        · rcases p₂ with ⟨c, d⟩
          dsimp only at h2
          subst h2
          have hz1 : entryPair p₁ (c, c) = 0 := by
            unfold entryPair
            simp only [↓reduceIte]
            rw [if_neg hne_p1]
          have hz2 : entryPair p₁.swap (c, c) = 0 := by
            unfold entryPair
            simp only [↓reduceIte]
            rw [if_neg hne_s1]
          rw [hz1, hz2]
          simp
        · rw [entryPair_expand_col p₁ p₂ h2, entryPair_expand_col p₁.swap p₂ h2]
          simp [hne_p1, hne_p1s, hne_s1, hne_s1s]

private lemma entryPair_row_ortho {k : ℕ} (q₁ q₂ : Fin k × Fin k) :
    ∑ p : Fin k × Fin k, entryPair q₁ p * entryPair q₂ p = if q₁ = q₂ then 1 else 0 := by
  by_cases h1 : q₁.1 = q₁.2
  · rcases q₁ with ⟨a, b⟩
    dsimp only at h1
    subst h1
    have hrow : ∀ p, entryPair (a, a) p = if p = (a, a) then 1 else 0 := by
      rintro ⟨c, d⟩
      by_cases hp : (c, d) = (a, a)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        unfold entryPair
        simp
      · rw [if_neg hp]
        unfold entryPair
        by_cases hcd : c = d
        · subst hcd
          simp [Ne.symm hp]
        · have hne1 : ¬ ((a, a) = (c, d)) := Ne.symm hp
          have hne2 : ¬ ((a, a) = (d, c)) := fun h => by
            rcases Prod.mk.inj h with ⟨h1', h2'⟩
            exact hcd (h2'.symm.trans h1')
          by_cases hlt : c < d <;> simp [hcd, hlt, hne1, hne2]
    simp_rw [hrow, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (a, a)]
    simp only [Finset.mem_univ, ↓reduceIte]
    unfold entryPair
    by_cases heq : (a, a) = q₂
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  · simp_rw [entryPair_expand_row q₁ _ h1, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq' Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsq := inv_sqrt2_sq
    by_cases heq : q₁ = q₂
    · subst heq
      rw [if_pos rfl]
      rw [entryPair_expand_row q₁ q₁ h1, entryPair_expand_row q₁ q₁.swap h1]
      have hsw : q₁ ≠ q₁.swap := fun h => h1 (congrArg Prod.fst h)
      simp only [↓reduceIte, hsw, hsw.symm, add_zero, zero_add]
      by_cases hlt : q₁.2 < q₁.1 <;> simp [hlt] <;> linarith
    · rw [if_neg heq]
      by_cases hsw : q₂ = q₁.swap
      · subst hsw
        have h1' : q₁.swap.1 ≠ q₁.swap.2 := Ne.symm h1
        rw [entryPair_expand_row q₁.swap q₁ h1', entryPair_expand_row q₁.swap q₁.swap h1']
        have hne_sw : q₁ ≠ q₁.swap := fun h => h1 (congrArg Prod.fst h)
        simp only [Prod.swap_swap, hne_sw, hne_sw.symm, ↓reduceIte, zero_add, add_zero,
          Prod.fst_swap, Prod.snd_swap]
        by_cases hlt : q₁.2 < q₁.1
        · have hnot : ¬ q₁.1 < q₁.2 := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hnot]
        · have hgt : q₁.1 < q₁.2 := lt_of_le_of_ne (not_lt.mp hlt) h1
          simp [hlt, hgt]
      · have hne_q1 : q₁ ≠ q₂ := heq
        have hne_q1s : q₁ ≠ q₂.swap := fun h => hsw (by rw [h, Prod.swap_swap])
        have hne_s1 : q₁.swap ≠ q₂ := Ne.symm hsw
        have hne_s1s : q₁.swap ≠ q₂.swap := fun h =>
          heq (by rw [← Prod.swap_swap q₁, h, Prod.swap_swap])
        by_cases h2 : q₂.1 = q₂.2
        · have hz1 : entryPair q₂ q₁ = 0 := by
            unfold entryPair
            rw [if_neg h1]
            have hne1 : ¬ (q₂ = (q₁.1, q₁.2)) := Ne.symm hne_q1
            have hne2 : ¬ (q₂ = (q₁.2, q₁.1)) := Ne.symm hne_s1
            by_cases hlt : q₁.1 < q₁.2 <;> simp [hlt, hne1, hne2]
          have hz2 : entryPair q₂ q₁.swap = 0 := by
            unfold entryPair
            simp only [Prod.fst_swap, Prod.snd_swap]
            rw [if_neg (Ne.symm h1)]
            have hne1 : ¬ (q₂ = (q₁.2, q₁.1)) := Ne.symm hne_s1
            have hne2 : ¬ (q₂ = (q₁.1, q₁.2)) := Ne.symm hne_q1
            by_cases hlt : q₁.2 < q₁.1 <;> simp [hlt, hne1, hne2]
          rw [hz1, hz2]
          simp
        · rw [entryPair_expand_row q₂ q₁ h2, entryPair_expand_row q₂ q₁.swap h2]
          simp [hne_q1, hne_q1s, hne_s1, hne_s1s]

private lemma entryPair_swap {k : ℕ} (q p : Fin k × Fin k) :
    entryPair q.swap p = (if p.1 ≤ p.2 then 1 else -1) * entryPair q p := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨x, y⟩
  unfold entryPair
  simp only [Prod.swap]
  by_cases h1 : a = b
  · subst h1
    simp only [↓reduceIte, le_refl, one_mul]
    have hiff : (y, x) = (a, a) ↔ (x, y) = (a, a) := by
      constructor <;> intro h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> rfl
    exact if_congr hiff rfl rfl
  · simp only [if_neg h1]
    by_cases hlt : a < b
    · simp only [if_pos hlt, if_pos (le_of_lt hlt), one_mul]
      have hiff : ((y, x) = (a, b) ∨ (y, x) = (b, a)) ↔ ((x, y) = (a, b) ∨ (x, y) = (b, a)) := by
        constructor
        · rintro (h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro (h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
      exact if_congr hiff rfl rfl
    · have hnotle : ¬ a ≤ b := fun hle => hlt (lt_of_le_of_ne hle h1)
      simp only [if_neg hlt, if_neg hnotle]
      by_cases hq1 : (x, y) = (a, b)
      · rcases Prod.mk.inj hq1 with ⟨rfl, rfl⟩
        have hne : ¬ ((y, x) = (x, y)) := fun h => h1 (congrArg Prod.fst h).symm
        simp [hne]
      · by_cases hq2 : (x, y) = (b, a)
        · rcases Prod.mk.inj hq2 with ⟨rfl, rfl⟩
          simp [hq1]
        · have hs1 : ¬ ((y, x) = (a, b)) := fun h => by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact hq2 rfl
          have hs2 : ¬ ((y, x) = (b, a)) := fun h => by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact hq1 rfl
          simp [hq1, hq2, hs1, hs2]

private noncomputable def schurU (k : ℕ) : Matrix (Fin 2 → Fin k) (Fin (k * k)) ℝ :=
  Matrix.of fun I c => entryPair (finTwoPair I) (pairEquiv k c)

private lemma schurU_transpose_mul (k : ℕ) : (schurU k)ᵀ * schurU k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, schurU, Matrix.of_apply]
  rw [← Equiv.sum_comp finTwoPair.symm]
  simp only [Equiv.apply_symm_apply]
  rw [entryPair_col_ortho]
  simp

private lemma schurU_mul_transpose (k : ℕ) : schurU k * (schurU k)ᵀ = 1 := by
  ext I J
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, schurU, Matrix.of_apply]
  rw [← Equiv.sum_comp (pairEquiv k).symm]
  simp only [Equiv.apply_symm_apply]
  rw [entryPair_row_ortho]
  simp

private def swap01 : Equiv.Perm (Fin 2) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

private lemma finTwoPair_comp_swap01 {k : ℕ} (I : Fin 2 → Fin k) :
    finTwoPair (fun m => I (swap01 m)) = (finTwoPair I).swap := by
  rfl

private lemma permAction_mul_schurU (k : ℕ) (I : Fin 2 → Fin k) (c : Fin (k * k)) :
    (permAction k 2 swap01 * schurU k) I c =
      (if c.val < k * (k + 1) / 2 then 1 else -1) * schurU k I c := by
  rw [Matrix.mul_apply]
  simp only [permAction, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (fun m => I (swap01 m))]
  simp only [Finset.mem_univ, ↓reduceIte, schurU, Matrix.of_apply]
  rw [finTwoPair_comp_swap01, entryPair_swap]
  simp only [pairEquiv_le_iff, ite_mul, one_mul]

private lemma schurU_diag_permAction (k : ℕ) (i j : Fin (k * k)) :
    ((schurU k)ᵀ * permAction k 2 swap01 * schurU k) i j =
      if i = j then (if i.val < k * (k + 1) / 2 then 1 else -1) else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [permAction_mul_schurU]
  have hpull :
      ∑ I : Fin 2 → Fin k,
        (schurU k)ᵀ i I * ((if j.val < k * (k + 1) / 2 then (1 : ℝ) else -1) * schurU k I j) =
      (if j.val < k * (k + 1) / 2 then (1 : ℝ) else -1) *
        ∑ I : Fin 2 → Fin k, (schurU k)ᵀ i I * schurU k I j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [hpull, ← Matrix.mul_apply, schurU_transpose_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma diagAction_comm_swap01 (k : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    diagAction k 2 g * permAction k 2 swap01 = permAction k 2 swap01 * diagAction k 2 g := by
  ext I J
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [permAction, diagAction, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul]
  have hiff : ∀ K : Fin 2 → Fin k, (J = fun m => K (swap01 m)) ↔ K = fun m => J (swap01 m) := by
    intro K
    constructor
    · intro h
      funext m
      have hm := congrFun h (swap01 m)
      simp only [swap01, Equiv.swap_apply_self] at hm
      exact hm.symm
    · intro h
      funext m
      rw [h]
      simp [swap01]
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (fun m => J (swap01 m)),
    Finset.sum_ite_eq' Finset.univ (fun m => I (swap01 m))]
  simp only [Finset.mem_univ, ↓reduceIte, Fin.prod_univ_two]
  have h0 : swap01 0 = 1 := rfl
  have h1 : swap01 1 = 0 := rfl
  rw [h0, h1, mul_comm]

theorem schur_weyl_n2_explicit :
    ∀ k : ℕ, 1 ≤ k →
      ∃ U : Matrix (Fin 2 → Fin k) (Fin (k * k)) ℝ,
        Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
        (∀ i j : Fin (k * k),
          (Uᵀ * permAction k 2 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * U) i j =
            if i = j then (if i.val < k * (k + 1) / 2 then 1 else -1) else 0) ∧
        (∀ (g : Matrix (Fin k) (Fin k) ℝ) (i j : Fin (k * k)),
          (i.val < k * (k + 1) / 2 ∧ k * (k + 1) / 2 ≤ j.val) ∨
          (k * (k + 1) / 2 ≤ i.val ∧ j.val < k * (k + 1) / 2) →
          (Uᵀ * diagAction k 2 g * U) i j = 0) := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    refine ⟨schurU (m + 1), schurU_transpose_mul (m + 1), schurU_mul_transpose (m + 1), ?_, ?_⟩
    · intro i j
      exact schurU_diag_permAction (m + 1) i j
    · intro g i j hblock
      let U := schurU (m + 1)
      let P := permAction (m + 1) 2 swap01
      let D := diagAction (m + 1) 2 g
      let M := Uᵀ * D * U
      let Λ := Uᵀ * P * U
      have hcomm : M * Λ = Λ * M := by
        have h1 : M * Λ = Uᵀ * (D * P) * U := by
          calc
            (Uᵀ * D * U) * (Uᵀ * P * U)
                = Uᵀ * (D * ((U * Uᵀ) * P)) * U := by simp only [Matrix.mul_assoc]
            _ = Uᵀ * (D * ((1 : Matrix (Fin 2 → Fin (m + 1)) (Fin 2 → Fin (m + 1)) ℝ) * P)) * U := by
                  rw [schurU_mul_transpose (m + 1)]
            _ = Uᵀ * (D * P) * U := by simp only [Matrix.one_mul]
        have h2 : Λ * M = Uᵀ * (P * D) * U := by
          calc
            (Uᵀ * P * U) * (Uᵀ * D * U)
                = Uᵀ * (P * ((U * Uᵀ) * D)) * U := by simp only [Matrix.mul_assoc]
            _ = Uᵀ * (P * ((1 : Matrix (Fin 2 → Fin (m + 1)) (Fin 2 → Fin (m + 1)) ℝ) * D)) * U := by
                  rw [schurU_mul_transpose (m + 1)]
            _ = Uᵀ * (P * D) * U := by simp only [Matrix.one_mul]
        rw [h1, h2, diagAction_comm_swap01 (m + 1) g]
      have hentry : (M * Λ) i j = (Λ * M) i j := congrFun (congrFun hcomm i) j
      have hlhs : (M * Λ) i j =
          M i j * (if j.val < (m + 1) * (m + 1 + 1) / 2 then 1 else -1) := by
        rw [Matrix.mul_apply]
        have hΛ : ∀ r, Λ r j =
            if r = j then (if r.val < (m + 1) * (m + 1 + 1) / 2 then 1 else -1) else 0 :=
          fun r => schurU_diag_permAction (m + 1) r j
        simp_rw [hΛ, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ j]
        simp
      have hrhs : (Λ * M) i j =
          (if i.val < (m + 1) * (m + 1 + 1) / 2 then 1 else -1) * M i j := by
        rw [Matrix.mul_apply]
        have hΛ : ∀ r, Λ i r =
            if i = r then (if i.val < (m + 1) * (m + 1 + 1) / 2 then 1 else -1) else 0 :=
          fun r => schurU_diag_permAction (m + 1) i r
        simp_rw [hΛ, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq Finset.univ i]
        simp
      rw [hlhs, hrhs] at hentry
      rcases hblock with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hj' : ¬ j.val < (m + 1) * (m + 1 + 1) / 2 := not_lt.mpr hj
        rw [if_pos hi, if_neg hj'] at hentry
        linarith
      · have hi' : ¬ i.val < (m + 1) * (m + 1 + 1) / 2 := not_lt.mpr hi
        rw [if_neg hi', if_pos hj] at hentry
        linarith

end OMA.S_mo_72976.Part3

end Part3Section

section Part4Section

/-!
# Part 4 of `mo-72976`: Explicit `8 × 8` Schur–Weyl Matrix for `n = 3, k = 2`

We verify that `schurWeylMatrix32` is real orthogonal (`Uᵀ * U = 1` and `U * Uᵀ = 1`),
conjugates the adjacent transpositions `(0 1)` and `(1 2)` of `S_3` into Young's
orthogonal form, and diagonalizes the Jucys–Murphy element `X_2 = (0 2) + (1 2)`.
-/

namespace OMA.S_mo_72976.Part4

open OMA.S_mo_72976
open scoped Matrix

private def toWord (k : Fin 8) : Fin 3 → Fin 2 := fun m =>
  match m.val with
  | 0 => ⟨k.val / 4, by omega⟩
  | 1 => ⟨(k.val / 2) % 2, by omega⟩
  | _ => ⟨k.val % 2, by omega⟩

private def fromWord (I : Fin 3 → Fin 2) : Fin 8 :=
  ⟨4 * (I ⟨0, by omega⟩).val + 2 * (I ⟨1, by omega⟩).val + (I ⟨2, by omega⟩).val,
    by
      have h0 := (I ⟨0, by omega⟩).isLt
      have h1 := (I ⟨1, by omega⟩).isLt
      have h2 := (I ⟨2, by omega⟩).isLt
      omega⟩

private def wordEquiv : (Fin 3 → Fin 2) ≃ Fin 8 where
  toFun := fromWord
  invFun := toWord
  left_inv I := by
    funext m
    have h0 := (I ⟨0, by omega⟩).isLt
    have h1 := (I ⟨1, by omega⟩).isLt
    have h2 := (I ⟨2, by omega⟩).isLt
    fin_cases m <;> ext <;> simp only [toWord, fromWord] <;> omega
  right_inv k := by
    ext
    simp only [fromWord, toWord]
    omega

private lemma sum_words (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ I : Fin 3 → Fin 2, f I =
      f (toWord ⟨0, by omega⟩) + f (toWord ⟨1, by omega⟩) +
      f (toWord ⟨2, by omega⟩) + f (toWord ⟨3, by omega⟩) +
      f (toWord ⟨4, by omega⟩) + f (toWord ⟨5, by omega⟩) +
      f (toWord ⟨6, by omega⟩) + f (toWord ⟨7, by omega⟩) := by
  rw [← Equiv.sum_comp wordEquiv.symm]
  exact Fin.sum_univ_eight (fun k => f (toWord k))

private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma sqrt3_div2_mul_inv_sqrt2 :
    Real.sqrt 3 / 2 * (1 / Real.sqrt 2) = 3 / (2 * Real.sqrt 6) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [sqrt6_eq]
  field_simp [hs2, hs3]
  linarith [h3]

private lemma sqrt3_div2_mul_inv_sqrt6 :
    Real.sqrt 3 / 2 * (1 / Real.sqrt 6) = 1 / (2 * Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [sqrt6_eq]
  field_simp [hs2, hs3]

private lemma schurWeyl32_transpose_mul_self :
    schurWeylMatrix32ᵀ * schurWeylMatrix32 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_words]
  simp only [Matrix.transpose_apply, schurWeylMatrix32, Matrix.of_apply, toWord]
  fin_cases i <;> fin_cases j <;> simp <;>
    first | rfl | (ring_nf; try norm_num [Real.sq_sqrt])

private lemma schurWeyl32_mul_transpose_self :
    schurWeylMatrix32 * schurWeylMatrix32ᵀ = 1 := by
  ext I J
  obtain ⟨a, rfl⟩ := wordEquiv.symm.surjective I
  obtain ⟨b, rfl⟩ := wordEquiv.symm.surjective J
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]
  have hiff : (wordEquiv.symm a = wordEquiv.symm b) ↔ (a = b) :=
    wordEquiv.symm.injective.eq_iff
  simp only [hiff]
  simp only [wordEquiv, Equiv.coe_fn_symm_mk, Matrix.transpose_apply, schurWeylMatrix32,
    Matrix.of_apply, toWord]
  fin_cases a <;> fin_cases b <;> simp <;>
    first | rfl | (ring_nf; try norm_num [Real.sq_sqrt])

private lemma permAction_mul_apply (σ : Equiv.Perm (Fin 3))
    (M : Matrix (Fin 3 → Fin 2) (Fin 8) ℝ) (I : Fin 3 → Fin 2) (c : Fin 8) :
    (permAction 2 3 σ * M) I c = M (fun m => I (σ m)) c := by
  rw [Matrix.mul_apply]
  simp only [permAction, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma permAction_mul_permAction (σ τ : Equiv.Perm (Fin 3)) :
    permAction 2 3 (σ * τ) = permAction 2 3 σ * permAction 2 3 τ := by
  ext I K
  rw [Matrix.mul_apply]
  simp only [permAction, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private def s01 : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
private def s12 : Equiv.Perm (Fin 3) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩

private lemma s01_0 : s01 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by decide
private lemma s01_1 : s01 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by decide
private lemma s01_2 : s01 ⟨2, by omega⟩ = ⟨2, by omega⟩ := by decide

private lemma s12_0 : s12 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by decide
private lemma s12_1 : s12 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by decide
private lemma s12_2 : s12 ⟨2, by omega⟩ = ⟨1, by omega⟩ := by decide

private def matS01 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => if i = j then (if i.val = 5 ∨ i.val = 7 then -1 else 1) else 0

private noncomputable def matS12 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      (if i.val < 4 then 1 else if i.val = 4 ∨ i.val = 6 then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
    else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
            (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then
      Real.sqrt 3 / 2
    else 0

private lemma permAction_s01_mul_U :
    permAction 2 3 s01 * schurWeylMatrix32 = schurWeylMatrix32 * matS01 := by
  ext I c
  rw [permAction_mul_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  obtain ⟨k, rfl⟩ := wordEquiv.symm.surjective I
  simp only [wordEquiv, Equiv.coe_fn_symm_mk, matS01, schurWeylMatrix32,
    Matrix.of_apply, s01_0, s01_1, s01_2, toWord]
  fin_cases k <;> fin_cases c <;> simp <;> first | rfl | ring

private lemma permAction_s12_mul_U :
    permAction 2 3 s12 * schurWeylMatrix32 = schurWeylMatrix32 * matS12 := by
  have h1 : Real.sqrt 3 / 2 * (1 / Real.sqrt 2) = 3 / (2 * Real.sqrt 6) :=
    sqrt3_div2_mul_inv_sqrt2
  have h2 : Real.sqrt 3 / 2 * (1 / Real.sqrt 6) = 1 / (2 * Real.sqrt 2) :=
    sqrt3_div2_mul_inv_sqrt6
  have h1' : (Real.sqrt 2)⁻¹ * (Real.sqrt 3 / 2) = 3 / (2 * Real.sqrt 6) := by
    rw [mul_comm, one_div] at h1; exact h1
  have h2' : (Real.sqrt 6)⁻¹ * (Real.sqrt 3 / 2) = 1 / (2 * Real.sqrt 2) := by
    rw [mul_comm, one_div] at h2; exact h2
  have h3 : (-1 / Real.sqrt 2) * (Real.sqrt 3 / 2) = -(3 / (2 * Real.sqrt 6)) := by
    rw [neg_div, neg_mul, one_div, h1']
  have h4 : (-2 / Real.sqrt 6) * (Real.sqrt 3 / 2) = -(Real.sqrt 2)⁻¹ := by
    have : (-2 / Real.sqrt 6) * (Real.sqrt 3 / 2) = -2 * ((Real.sqrt 6)⁻¹ * (Real.sqrt 3 / 2)) := by
      ring
    rw [this, h2']; ring
  have h5 : (2 / Real.sqrt 6) * (Real.sqrt 3 / 2) = (Real.sqrt 2)⁻¹ := by
    have : (2 / Real.sqrt 6) * (Real.sqrt 3 / 2) = 2 * ((Real.sqrt 6)⁻¹ * (Real.sqrt 3 / 2)) := by
      ring
    rw [this, h2']; ring
  have h6 : (-1 / Real.sqrt 6) * (Real.sqrt 3 / 2) = -(1 / (2 * Real.sqrt 2)) := by
    rw [neg_div, neg_mul, one_div, h2']
  ext I c
  rw [permAction_mul_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  obtain ⟨k, rfl⟩ := wordEquiv.symm.surjective I
  simp only [wordEquiv, Equiv.coe_fn_symm_mk, matS12, schurWeylMatrix32,
    Matrix.of_apply, s12_0, s12_1, s12_2, toWord]
  fin_cases k <;> fin_cases c <;> simp <;>
    first
    | rfl
    | (ring_nf at *; try linarith [h1', h2', h3, h4, h5, h6])

private lemma conj_s01 :
    schurWeylMatrix32ᵀ * permAction 2 3 s01 * schurWeylMatrix32 = matS01 := by
  rw [Matrix.mul_assoc, permAction_s01_mul_U, ← Matrix.mul_assoc,
    schurWeyl32_transpose_mul_self, Matrix.one_mul]

private lemma conj_s12 :
    schurWeylMatrix32ᵀ * permAction 2 3 s12 * schurWeylMatrix32 = matS12 := by
  rw [Matrix.mul_assoc, permAction_s12_mul_U, ← Matrix.mul_assoc,
    schurWeyl32_transpose_mul_self, Matrix.one_mul]

private lemma conj_jucysMurphy_2 :
    ∀ i j : Fin 8,
      (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) i j =
        if i = j then
          (if i.val < 4 then 2 else if i.val = 4 ∨ i.val = 6 then -1 else 1)
        else 0 := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 => j < ⟨2, by omega⟩) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    decide
  have hswap02 : Equiv.swap (⟨0, by omega⟩ : Fin 3) ⟨2, by omega⟩ = s01 * s12 * s01 := by
    decide
  have hJM : jucysMurphy 2 3 ⟨2, by omega⟩ =
      permAction 2 3 s01 * permAction 2 3 s12 * permAction 2 3 s01 + permAction 2 3 s12 := by
    unfold jucysMurphy
    rw [hfilt, Finset.sum_pair (by decide), hswap02,
      permAction_mul_permAction, permAction_mul_permAction]
    rfl
  have hconj : schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32 =
      matS01 * matS12 * matS01 + matS12 := by
    rw [hJM, Matrix.mul_add, Matrix.add_mul, conj_s12]
    congr 1
    have h1 : schurWeylMatrix32ᵀ * (permAction 2 3 s01 * permAction 2 3 s12 * permAction 2 3 s01) *
        schurWeylMatrix32 =
        (schurWeylMatrix32ᵀ * permAction 2 3 s01 * schurWeylMatrix32) *
        (schurWeylMatrix32ᵀ * permAction 2 3 s12 * schurWeylMatrix32) *
        (schurWeylMatrix32ᵀ * permAction 2 3 s01 * schurWeylMatrix32) := by
      simp only [Matrix.mul_assoc]
      have hU : schurWeylMatrix32 * schurWeylMatrix32ᵀ = 1 := schurWeyl32_mul_transpose_self
      rw [← Matrix.mul_assoc schurWeylMatrix32 schurWeylMatrix32ᵀ, hU, Matrix.one_mul]
      rw [← Matrix.mul_assoc schurWeylMatrix32 schurWeylMatrix32ᵀ, hU, Matrix.one_mul]
    rw [h1, conj_s01, conj_s12]
  have hL : ∀ a b : Fin 8, (matS01 * matS12) a b =
      (if a.val = 5 ∨ a.val = 7 then (-1 : ℝ) else 1) * matS12 a b := by
    intro a b
    rw [Matrix.mul_apply]
    simp only [matS01, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  intro i j
  rw [hconj, Matrix.add_apply]
  have hdiag : (matS01 * matS12 * matS01) i j =
      (if i.val = 5 ∨ i.val = 7 then (-1 : ℝ) else 1) * matS12 i j *
      (if j.val = 5 ∨ j.val = 7 then (-1 : ℝ) else 1) := by
    rw [Matrix.mul_apply]
    simp_rw [hL]
    simp only [matS01, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hdiag]
  simp only [matS12, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem schur_weyl_32_orthogonal_and_sn :
    schurWeylMatrix32ᵀ * schurWeylMatrix32 = 1 ∧
    schurWeylMatrix32 * schurWeylMatrix32ᵀ = 1 ∧
    (∀ i j : Fin 8,
      (schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) *
          schurWeylMatrix32) i j =
        if i = j then (if i.val = 5 ∨ i.val = 7 then -1 else 1) else 0) ∧
    (∀ i j : Fin 8,
      (schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
          schurWeylMatrix32) i j =
        if i = j then
          (if i.val < 4 then 1 else if i.val = 4 ∨ i.val = 6 then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
        else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
                (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then
          Real.sqrt 3 / 2
        else 0) ∧
    (∀ i j : Fin 8,
      (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) i j =
        if i = j then
          (if i.val < 4 then 2 else if i.val = 4 ∨ i.val = 6 then -1 else 1)
        else 0) :=
  ⟨schurWeyl32_transpose_mul_self,
   schurWeyl32_mul_transpose_self,
   fun i j => by simpa only [s01, matS01, Matrix.of_apply] using congrFun (congrFun conj_s01 i) j,
   fun i j => by simpa only [s12, matS12, Matrix.of_apply] using congrFun (congrFun conj_s12 i) j,
   conj_jucysMurphy_2⟩

end OMA.S_mo_72976.Part4

end Part4Section

section Part5Section

namespace OMA.S_mo_72976.Part5

open OMA.S_mo_72976
open scoped Matrix

private def word (a b c : Fin 2) : Fin 3 → Fin 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def equivTriple : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun I := (I ⟨0, by omega⟩, I ⟨1, by omega⟩, I ⟨2, by omega⟩)
  invFun t := word t.1 t.2.1 t.2.2
  left_inv I := by
    funext m
    match m with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    rfl

private lemma sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ I : Fin 3 → Fin 2, f I =
      f (word 0 0 0) + f (word 0 0 1) + f (word 0 1 0) + f (word 0 1 1) +
      f (word 1 0 0) + f (word 1 0 1) + f (word 1 1 0) + f (word 1 1 1) := by
  rw [Fintype.sum_equiv equivTriple f (fun t => f (word t.1 t.2.1 t.2.2))
    (fun I => congrArg f (equivTriple.left_inv I).symm)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma forall_word (P : (Fin 3 → Fin 2) → Prop)
    (h000 : P (word 0 0 0)) (h001 : P (word 0 0 1))
    (h010 : P (word 0 1 0)) (h011 : P (word 0 1 1))
    (h100 : P (word 1 0 0)) (h101 : P (word 1 0 1))
    (h110 : P (word 1 1 0)) (h111 : P (word 1 1 1)) :
    ∀ I : Fin 3 → Fin 2, P I := by
  intro I
  rw [← equivTriple.left_inv I]
  dsimp only [equivTriple]
  match I ⟨0, by omega⟩, I ⟨1, by omega⟩, I ⟨2, by omega⟩ with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact h000
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact h001
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact h010
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact h011
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact h100
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact h101
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact h110
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact h111

private lemma diagAction_apply_3 (g : Matrix (Fin 2) (Fin 2) ℝ) (I J : Fin 3 → Fin 2) :
    diagAction 2 3 g I J =
      g (I ⟨0, by omega⟩) (J ⟨0, by omega⟩) *
      g (I ⟨1, by omega⟩) (J ⟨1, by omega⟩) *
      g (I ⟨2, by omega⟩) (J ⟨2, by omega⟩) := by
  simp only [diagAction, Matrix.of_apply, Fin.prod_univ_three]
  rfl

private lemma diagAction_transpose (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (diagAction 2 3 g)ᵀ = diagAction 2 3 gᵀ := by
  ext I J
  simp only [Matrix.transpose_apply, diagAction, Matrix.of_apply]

private lemma sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma sqrt6_sq : Real.sqrt 6 * Real.sqrt 6 = 6 :=
  Real.mul_self_sqrt (by norm_num)

private lemma mul_col_4 (g : Matrix (Fin 2) (Fin 2) ℝ) (I : Fin 3 → Fin 2) :
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨4, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨4, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨6, by omega⟩ := by
  refine forall_word (fun I =>
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨4, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨4, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨6, by omega⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ I
  all_goals
    rw [Matrix.mul_apply, sum_fin3_fin2]
    simp only [diagAction_apply_3, schurWeylMatrix32, Matrix.of_apply, word, Matrix.det_fin_two]
    norm_num
    ring

private lemma mul_col_6 (g : Matrix (Fin 2) (Fin 2) ℝ) (I : Fin 3 → Fin 2) :
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨6, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨4, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨6, by omega⟩ := by
  refine forall_word (fun I =>
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨6, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨4, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨6, by omega⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ I
  all_goals
    rw [Matrix.mul_apply, sum_fin3_fin2]
    simp only [diagAction_apply_3, schurWeylMatrix32, Matrix.of_apply, word, Matrix.det_fin_two]
    norm_num
    ring

private lemma mul_col_5 (g : Matrix (Fin 2) (Fin 2) ℝ) (I : Fin 3 → Fin 2) :
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨5, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨5, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨7, by omega⟩ := by
  refine forall_word (fun I =>
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨5, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨5, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) * schurWeylMatrix32 I ⟨7, by omega⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ I
  all_goals
    rw [Matrix.mul_apply, sum_fin3_fin2]
    simp only [diagAction_apply_3, schurWeylMatrix32, Matrix.of_apply, word, Matrix.det_fin_two]
    norm_num
    ring

private lemma mul_col_7 (g : Matrix (Fin 2) (Fin 2) ℝ) (I : Fin 3 → Fin 2) :
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨7, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨5, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨7, by omega⟩ := by
  refine forall_word (fun I =>
    (diagAction 2 3 g * schurWeylMatrix32) I ⟨7, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨5, by omega⟩ +
      (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) * schurWeylMatrix32 I ⟨7, by omega⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ I
  all_goals
    rw [Matrix.mul_apply, sum_fin3_fin2]
    simp only [diagAction_apply_3, schurWeylMatrix32, Matrix.of_apply, word, Matrix.det_fin_two]
    norm_num
    ring

private lemma col_dot_4 (i : Fin 8) :
    ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨4, by omega⟩ =
      if i = ⟨4, by omega⟩ then 1 else 0 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word]
    norm_num
    try ring
  | ⟨4, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word, ↓reduceIte]
    norm_num
    have h6 : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [h6]
    linarith [sqrt6_sq]

private lemma col_dot_5 (i : Fin 8) :
    ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨5, by omega⟩ =
      if i = ⟨5, by omega⟩ then 1 else 0 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word]
    norm_num
    try ring
  | ⟨5, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word, ↓reduceIte]
    norm_num
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    linarith [sqrt2_sq]

private lemma col_dot_6 (i : Fin 8) :
    ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨6, by omega⟩ =
      if i = ⟨6, by omega⟩ then 1 else 0 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word]
    norm_num
    try ring
  | ⟨6, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word, ↓reduceIte]
    norm_num
    have h6 : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [h6]
    linarith [sqrt6_sq]

private lemma col_dot_7 (i : Fin 8) :
    ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨7, by omega⟩ =
      if i = ⟨7, by omega⟩ then 1 else 0 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word]
    norm_num
    try ring
  | ⟨7, _⟩ =>
    rw [sum_fin3_fin2]
    simp only [schurWeylMatrix32, Matrix.of_apply, word, ↓reduceIte]
    norm_num
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    linarith [sqrt2_sq]

private lemma M_apply_eq (g : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 8) :
    (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) i j =
      ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * (diagAction 2 3 g * schurWeylMatrix32) I j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

private lemma M_col_4 (g : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 8) :
    (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) i ⟨4, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) * (if i = ⟨4, by omega⟩ then 1 else 0) +
      (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) * (if i = ⟨6, by omega⟩ then 1 else 0) := by
  rw [M_apply_eq]
  have hsum :
      ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i *
          (diagAction 2 3 g * schurWeylMatrix32) I ⟨4, by omega⟩ =
        (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨4, by omega⟩) +
        (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨6, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_col_4]
    ring
  rw [hsum, col_dot_4, col_dot_6]

private lemma M_col_6 (g : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 8) :
    (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) i ⟨6, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) * (if i = ⟨4, by omega⟩ then 1 else 0) +
      (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) * (if i = ⟨6, by omega⟩ then 1 else 0) := by
  rw [M_apply_eq]
  have hsum :
      ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i *
          (diagAction 2 3 g * schurWeylMatrix32) I ⟨6, by omega⟩ =
        (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨4, by omega⟩) +
        (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨6, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_col_6]
    ring
  rw [hsum, col_dot_4, col_dot_6]

private lemma M_col_5 (g : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 8) :
    (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) i ⟨5, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) * (if i = ⟨5, by omega⟩ then 1 else 0) +
      (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) * (if i = ⟨7, by omega⟩ then 1 else 0) := by
  rw [M_apply_eq]
  have hsum :
      ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i *
          (diagAction 2 3 g * schurWeylMatrix32) I ⟨5, by omega⟩ =
        (g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨5, by omega⟩) +
        (g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨7, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_col_5]
    ring
  rw [hsum, col_dot_5, col_dot_7]

private lemma M_col_7 (g : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 8) :
    (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) i ⟨7, by omega⟩ =
      (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) * (if i = ⟨5, by omega⟩ then 1 else 0) +
      (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) * (if i = ⟨7, by omega⟩ then 1 else 0) := by
  rw [M_apply_eq]
  have hsum :
      ∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i *
          (diagAction 2 3 g * schurWeylMatrix32) I ⟨7, by omega⟩ =
        (g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨5, by omega⟩) +
        (g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) *
          (∑ I : Fin 3 → Fin 2, schurWeylMatrix32 I i * schurWeylMatrix32 I ⟨7, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_col_7]
    ring
  rw [hsum, col_dot_5, col_dot_7]

private lemma M_transpose_entry (g : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 8) :
    (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32) i j =
      (schurWeylMatrix32ᵀ * diagAction 2 3 gᵀ * schurWeylMatrix32) j i := by
  have ht : (schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32)ᵀ =
      schurWeylMatrix32ᵀ * diagAction 2 3 gᵀ * schurWeylMatrix32 := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      diagAction_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun ht j) i

theorem schur_weyl_32_gl2_intertwining :
    ∀ g : Matrix (Fin 2) (Fin 2) ℝ,
      let M := schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32
      (∀ i j : Fin 8,
        ((i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) ∨
         ((i.val = 4 ∨ i.val = 6) ∧ (j.val = 5 ∨ j.val = 7)) ∨
         ((i.val = 5 ∨ i.val = 7) ∧ (j.val = 4 ∨ j.val = 6))) →
        M i j = 0) ∧
      M ⟨4, by omega⟩ ⟨4, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨4, by omega⟩ ⟨6, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      M ⟨6, by omega⟩ ⟨4, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨6, by omega⟩ ⟨6, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩ ∧
      M ⟨5, by omega⟩ ⟨5, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨5, by omega⟩ ⟨7, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      M ⟨7, by omega⟩ ⟨5, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨7, by omega⟩ ⟨7, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  intro g
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have hcol46 : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 8),
        (c.val = 4 ∨ c.val = 6) → r.val ≠ 4 → r.val ≠ 6 →
        (schurWeylMatrix32ᵀ * diagAction 2 3 A * schurWeylMatrix32) r c = 0 := by
      intro A r c hc hr4 hr6
      have hr4' : r ≠ ⟨4, by omega⟩ := fun heq => hr4 (congrArg Fin.val heq)
      have hr6' : r ≠ ⟨6, by omega⟩ := fun heq => hr6 (congrArg Fin.val heq)
      rcases hc with hc4 | hc6
      · have hc' : c = ⟨4, by omega⟩ := Fin.ext hc4
        rw [hc', M_col_4, if_neg hr4', if_neg hr6']
        ring
      · have hc' : c = ⟨6, by omega⟩ := Fin.ext hc6
        rw [hc', M_col_6, if_neg hr4', if_neg hr6']
        ring
    have hcol57 : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 8),
        (c.val = 5 ∨ c.val = 7) → r.val ≠ 5 → r.val ≠ 7 →
        (schurWeylMatrix32ᵀ * diagAction 2 3 A * schurWeylMatrix32) r c = 0 := by
      intro A r c hc hr5 hr7
      have hr5' : r ≠ ⟨5, by omega⟩ := fun heq => hr5 (congrArg Fin.val heq)
      have hr7' : r ≠ ⟨7, by omega⟩ := fun heq => hr7 (congrArg Fin.val heq)
      rcases hc with hc5 | hc7
      · have hc' : c = ⟨5, by omega⟩ := Fin.ext hc5
        rw [hc', M_col_5, if_neg hr5', if_neg hr7']
        ring
      · have hc' : c = ⟨7, by omega⟩ := Fin.ext hc7
        rw [hc', M_col_7, if_neg hr5', if_neg hr7']
        ring
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hj_cases : (j.val = 4 ∨ j.val = 6) ∨ (j.val = 5 ∨ j.val = 7) := by omega
      rcases hj_cases with hj46 | hj57
      · exact hcol46 g i j hj46 (by omega) (by omega)
      · exact hcol57 g i j hj57 (by omega) (by omega)
    · rw [M_transpose_entry]
      have hi_cases : (i.val = 4 ∨ i.val = 6) ∨ (i.val = 5 ∨ i.val = 7) := by omega
      rcases hi_cases with hi46 | hi57
      · exact hcol46 gᵀ j i hi46 (by omega) (by omega)
      · exact hcol57 gᵀ j i hi57 (by omega) (by omega)
    · exact hcol57 g i j hj (by omega) (by omega)
    · exact hcol46 g i j hj (by omega) (by omega)
  · rw [M_col_4]; norm_num
  · rw [M_col_6]; norm_num
  · rw [M_col_4]; norm_num
  · rw [M_col_6]; norm_num
  · rw [M_col_5]; norm_num
  · rw [M_col_7]; norm_num
  · rw [M_col_5]; norm_num
  · rw [M_col_7]; norm_num

end OMA.S_mo_72976.Part5

end Part5Section

section Part6Section

/-!
# Flagship `mo-72976` — Part 6: Explicit Young Isotypic Projectors for `n = 3`, All `k`

This standalone module proves `young_projectors_n3_all_k`: for every `k : ℕ` and
`g : Matrix (Fin k) (Fin k) ℝ`, the Young isotypic projector `proj21 k` on `(ℝ^k)^{⊗ 3}`
is symmetric, idempotent, orthogonal to `symProjector k 3` and `altProjector k 3`, commutes
with `diagAction k 3 g`, and the three projectors have exact dimension traces
`k(k+1)(k+2)/6`, `2k(k^2-1)/3`, and `k(k-1)(k-2)/6`.
-/

namespace OMA.S_mo_72976.Part6

open scoped Matrix
open OMA.S_mo_72976

private lemma permAction_mul (k n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAction k n (σ * τ) = permAction k n σ * permAction k n τ := by
  ext I K
  simp only [permAction, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun m => I (σ m))]
  · simp only [↓reduceIte, one_mul, Equiv.Perm.mul_apply]
    by_cases h : K = fun m => I (σ (τ m)) <;> simp [h]
  · intro J _ hJ
    simp [hJ]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma permAction_transpose (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ = permAction k n σ⁻¹ := by
  ext I J
  simp only [permAction, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · funext m
    have hm := congrFun h (σ⁻¹ m)
    simpa using hm.symm
  · funext m
    have hm := congrFun h (σ m)
    simpa using hm.symm

private lemma diagAction_permAction_comm (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    diagAction k n g * permAction k n σ = permAction k n σ * diagAction k n g := by
  ext I K
  simp only [diagAction, permAction, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun m => K (σ⁻¹ m))]
  · rw [Finset.sum_eq_single (fun m => I (σ m))]
    · have hK : K = fun m => K (σ⁻¹ (σ m)) := funext fun m => by simp
      rw [if_pos hK, if_pos rfl, mul_one, one_mul]
      refine (Equiv.prod_comp σ (fun m => g (I m) (K (σ⁻¹ m)))).symm.trans ?_
      refine Finset.prod_congr rfl fun m _ => ?_
      simp
    · intro J _ hJ
      simp [hJ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro J _ hJ
    have hne : K ≠ fun m => J (σ m) := by
      intro heq
      apply hJ
      funext m
      have hm := congrFun heq (σ⁻¹ m)
      simpa using hm.symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma symProjector_transpose (k : ℕ) : (symProjector k 3)ᵀ = symProjector k 3 := by
  unfold symProjector
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  calc ∑ σ : Equiv.Perm (Fin 3), (permAction k 3 σ)ᵀ
      = ∑ σ : Equiv.Perm (Fin 3), permAction k 3 σ⁻¹ :=
        Finset.sum_congr rfl fun σ _ => permAction_transpose k 3 σ
    _ = ∑ σ : Equiv.Perm (Fin 3), permAction k 3 σ :=
        Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3))) (fun σ => permAction k 3 σ)

private lemma altProjector_transpose (k : ℕ) : (altProjector k 3)ᵀ = altProjector k 3 := by
  unfold altProjector
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  calc ∑ σ : Equiv.Perm (Fin 3), (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k 3 σ)ᵀ
      = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) • permAction k 3 σ⁻¹ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Matrix.transpose_smul, permAction_transpose, Equiv.Perm.sign_inv]
    _ = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k 3 σ :=
        Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3)))
          (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k 3 σ)

private lemma symProjector_mul_symProjector (k : ℕ) :
    symProjector k 3 * symProjector k 3 = symProjector k 3 := by
  unfold symProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin 3),
      permAction k 3 σ * ∑ τ : Equiv.Perm (Fin 3), permAction k 3 τ =
        ∑ ρ : Equiv.Perm (Fin 3), permAction k 3 ρ := by
    intro σ
    rw [Finset.mul_sum]
    calc ∑ τ : Equiv.Perm (Fin 3), permAction k 3 σ * permAction k 3 τ
        = ∑ τ : Equiv.Perm (Fin 3), permAction k 3 (σ * τ) :=
          Finset.sum_congr rfl fun τ _ => (permAction_mul k 3 σ τ).symm
      _ = ∑ ρ : Equiv.Perm (Fin 3), permAction k 3 ρ :=
          Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => permAction k 3 ρ)
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) ≠ 0 := by norm_num [Nat.factorial]
  have hscalar : ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ * ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ *
      ((Nat.factorial 3 : ℕ) : ℝ) = ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hfac, mul_one]
  rw [hscalar]

private lemma altProjector_mul_altProjector (k : ℕ) :
    altProjector k 3 * altProjector k 3 = altProjector k 3 := by
  unfold altProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin 3),
      (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k 3 σ) *
        (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k 3 τ) =
        ∑ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k 3 ρ := by
    intro σ
    rw [Finset.mul_sum]
    calc ∑ τ : Equiv.Perm (Fin 3),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k 3 σ) *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k 3 τ)
        = ∑ τ : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k 3 (σ * τ) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← permAction_mul, map_mul,
            Units.val_mul, Int.cast_mul]
      _ = ∑ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k 3 ρ :=
          Equiv.sum_comp (Equiv.mulLeft σ)
            (fun ρ => ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k 3 ρ)
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) ≠ 0 := by norm_num [Nat.factorial]
  have hscalar : ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ * ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ *
      ((Nat.factorial 3 : ℕ) : ℝ) = ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hfac, mul_one]
  rw [hscalar]

private lemma sum_sign_fin3 :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) = 0 := by
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hs01 : ((Equiv.Perm.sign s01 : ℤ) : ℝ) = -1 := by
    simp [s01]
  have hneg : ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) =
      -(∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ)) := by
    calc ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ)
        = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign (s01 * σ) : ℤ) : ℝ) :=
          (Equiv.sum_comp (Equiv.mulLeft s01) (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ))).symm
      _ = ∑ σ : Equiv.Perm (Fin 3), -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [map_mul, Units.val_mul, Int.cast_mul, hs01, neg_one_mul]
      _ = -(∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ)) :=
          Finset.sum_neg_distrib (f := fun σ : Equiv.Perm (Fin 3) => ((Equiv.Perm.sign σ : ℤ) : ℝ))
  linarith

private lemma symProjector_mul_altProjector (k : ℕ) :
    symProjector k 3 * altProjector k 3 = 0 := by
  unfold symProjector altProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin 3),
      permAction k 3 σ *
        (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k 3 τ) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k 3 ρ := by
    intro σ
    rw [Finset.mul_sum, Finset.smul_sum]
    calc ∑ τ : Equiv.Perm (Fin 3),
          permAction k 3 σ * (((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k 3 τ)
        = ∑ τ : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) •
              (((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k 3 (σ * τ)) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Matrix.mul_smul, ← permAction_mul, smul_smul, map_mul, Units.val_mul, Int.cast_mul,
            ← mul_assoc]
          have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsq, one_mul]
      _ = ∑ ρ : Equiv.Perm (Fin 3),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) •
              (((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k 3 ρ) :=
          Equiv.sum_comp (Equiv.mulLeft σ)
            (fun ρ => ((Equiv.Perm.sign σ : ℤ) : ℝ) •
              (((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k 3 ρ))
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, ← Finset.sum_smul, sum_sign_fin3, zero_smul,
    smul_zero]

private lemma altProjector_mul_symProjector (k : ℕ) :
    altProjector k 3 * symProjector k 3 = 0 := by
  have h := congrArg Matrix.transpose (symProjector_mul_altProjector k)
  rw [Matrix.transpose_mul, symProjector_transpose, altProjector_transpose, Matrix.transpose_zero] at h
  exact h

private lemma symProjector_comm_diagAction (k : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    symProjector k 3 * diagAction k 3 g = diagAction k 3 g * symProjector k 3 := by
  unfold symProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => (diagAction_permAction_comm k 3 g σ).symm

private lemma altProjector_comm_diagAction (k : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    altProjector k 3 * diagAction k 3 g = diagAction k 3 g * altProjector k 3 := by
  unfold altProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, diagAction_permAction_comm]

private lemma trace_permAction (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix.trace (permAction k n σ) =
      ((Finset.univ.filter (fun I : Fin n → Fin k => ∀ m, I (σ m) = I m)).card : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, permAction, Matrix.of_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hiff : (I = fun m => I (σ m)) ↔ ∀ m, I (σ m) = I m :=
    ⟨fun h m => (congrFun h m).symm, fun h => funext fun m => (h m).symm⟩
  by_cases h : ∀ m, I (σ m) = I m
  · rw [if_pos (hiff.mpr h), if_pos h, Nat.cast_one]
  · rw [if_neg (fun heq => h (hiff.mp heq)), if_neg h, Nat.cast_zero]

private lemma trace_permAction_one (k : ℕ) :
    Matrix.trace (permAction k 3 1) = (k : ℝ) ^ 3 := by
  rw [trace_permAction]
  have hfilt : Finset.univ.filter (fun I : Fin 3 → Fin k => ∀ m, I ((1 : Equiv.Perm (Fin 3)) m) = I m) =
      Finset.univ := by
    ext I; simp
  rw [hfilt, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

private lemma trace_permAction_swap (k : ℕ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Matrix.trace (permAction k 3 (Equiv.swap a b)) = (k : ℝ) ^ 2 := by
  rw [trace_permAction]
  have hcard : (Finset.univ.filter (fun I : Fin 3 → Fin k =>
      ∀ m, I (Equiv.swap a b m) = I m)).card = k * k := by
    trans (Finset.univ : Finset (Fin k × Fin k)).card
    · refine Finset.card_bij (fun I _ => (I a, I c)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro I₁ hI₁ I₂ hI₂ hpair
        have h1 := (Finset.mem_filter.mp hI₁).2
        have h2 := (Finset.mem_filter.mp hI₂).2
        have ha : I₁ a = I₂ a := congrArg Prod.fst hpair
        have hc : I₁ c = I₂ c := congrArg Prod.snd hpair
        have hb : I₁ b = I₂ b := by
          have hb1 : I₁ a = I₁ b := by simpa [Equiv.swap_apply_right] using h1 b
          have hb2 : I₂ a = I₂ b := by simpa [Equiv.swap_apply_right] using h2 b
          rw [← hb1, ← hb2, ha]
        funext m
        have hm : m = a ∨ m = b ∨ m = c := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;> simp_all
        rcases hm with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      · intro p _
        refine ⟨fun m => if m = c then p.2 else p.1, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun m => ?_⟩
          have hm : m = a ∨ m = b ∨ m = c := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl
          · simp [Equiv.swap_apply_left, hac, hbc]
          · simp [Equiv.swap_apply_right, hac, hbc]
          · simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · simp [hac]
    · simp [Fintype.card_prod]
  rw [hcard, Nat.cast_mul, sq]

private lemma trace_permAction_cycle (k : ℕ) (σ : Equiv.Perm (Fin 3))
    (hcyc : (σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨2, by omega⟩) ∨
            (σ ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧ σ ⟨2, by omega⟩ = ⟨1, by omega⟩)) :
    Matrix.trace (permAction k 3 σ) = (k : ℝ) := by
  rw [trace_permAction]
  have hcard : (Finset.univ.filter (fun I : Fin 3 → Fin k => ∀ m, I (σ m) = I m)).card = k := by
    trans (Finset.univ : Finset (Fin k)).card
    · refine Finset.card_bij (fun I _ => I ⟨0, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro I₁ hI₁ I₂ hI₂ h0
        have h1 := (Finset.mem_filter.mp hI₁).2
        have h2 := (Finset.mem_filter.mp hI₂).2
        have hconst : ∀ I : Fin 3 → Fin k, (∀ m, I (σ m) = I m) →
            ∀ m : Fin 3, I m = I ⟨0, by omega⟩ := by
          intro I hI m
          rcases hcyc with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hi1 : I ⟨1, by omega⟩ = I ⟨0, by omega⟩ := by
              have := hI ⟨0, by omega⟩; rw [ha] at this; exact this
            have hi2 : I ⟨2, by omega⟩ = I ⟨0, by omega⟩ := by
              have := hI ⟨1, by omega⟩; rw [hb, hi1] at this; exact this
            fin_cases m
            · rfl
            · exact hi1
            · exact hi2
          · have hi2 : I ⟨2, by omega⟩ = I ⟨0, by omega⟩ := by
              have := hI ⟨0, by omega⟩; rw [ha] at this; exact this
            have hi1 : I ⟨1, by omega⟩ = I ⟨0, by omega⟩ := by
              have := hI ⟨2, by omega⟩; rw [hb, hi2] at this; exact this
            fin_cases m
            · rfl
            · exact hi1
            · exact hi2
        funext m
        rw [hconst I₁ h1 m, hconst I₂ h2 m, h0]
      · intro a _
        exact ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩
    · simp
  rw [hcard]

private lemma sum_perm_fin3 {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 +
      f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) +
      f (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) +
      f (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) +
      f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) +
      f (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  let c1 : Equiv.Perm (Fin 3) := s01 * s12
  let c2 : Equiv.Perm (Fin 3) := s12 * s01
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, s01, s02, s12, c1, c2} := by
    decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc, s01, s02, s12, c1, c2]

theorem young_projectors_n3_all_k :
    ∀ (k : ℕ) (g : Matrix (Fin k) (Fin k) ℝ),
      (proj21 k)ᵀ = proj21 k ∧
      proj21 k * proj21 k = proj21 k ∧
      proj21 k * symProjector k 3 = 0 ∧
      proj21 k * altProjector k 3 = 0 ∧
      proj21 k * diagAction k 3 g = diagAction k 3 g * proj21 k ∧
      6 * Matrix.trace (symProjector k 3) = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) ∧
      3 * Matrix.trace (proj21 k) = 2 * (k : ℝ) * ((k : ℝ) ^ 2 - 1) ∧
      6 * Matrix.trace (altProjector k 3) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  intro k g
  have hST := symProjector_transpose k
  have hAT := altProjector_transpose k
  have hSS := symProjector_mul_symProjector k
  have hAA := altProjector_mul_altProjector k
  have hSA := symProjector_mul_altProjector k
  have hAS := altProjector_mul_symProjector k
  have hScomm := symProjector_comm_diagAction k g
  have hAcomm := altProjector_comm_diagAction k g
  have hPS : proj21 k * symProjector k 3 = 0 := by
    unfold proj21
    rw [sub_mul, sub_mul, one_mul, hSS, hAS, sub_self, zero_sub, neg_zero]
  have hPA : proj21 k * altProjector k 3 = 0 := by
    unfold proj21
    rw [sub_mul, sub_mul, one_mul, hSA, hAA, sub_zero, sub_self]
  have hPP : proj21 k * proj21 k = proj21 k := by
    conv_rhs => rw [← mul_one (proj21 k)]
    have h1 : proj21 k * (1 - symProjector k 3 - altProjector k 3) = proj21 k * 1 := by
      rw [mul_sub, mul_sub, hPS, hPA, sub_zero, sub_zero]
    exact h1
  have hPT : (proj21 k)ᵀ = proj21 k := by
    unfold proj21
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one, hST, hAT]
  have hPcomm : proj21 k * diagAction k 3 g = diagAction k 3 g * proj21 k := by
    unfold proj21
    rw [sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hScomm, hAcomm]
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  let c1 : Equiv.Perm (Fin 3) := s01 * s12
  let c2 : Equiv.Perm (Fin 3) := s12 * s01
  have ht1 : Matrix.trace (permAction k 3 1) = (k : ℝ) ^ 3 := trace_permAction_one k
  have hts01 : Matrix.trace (permAction k 3 s01) = (k : ℝ) ^ 2 :=
    trace_permAction_swap k ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by decide) (by decide) (by decide)
  have hts02 : Matrix.trace (permAction k 3 s02) = (k : ℝ) ^ 2 :=
    trace_permAction_swap k ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩
      (by decide) (by decide) (by decide)
  have hts12 : Matrix.trace (permAction k 3 s12) = (k : ℝ) ^ 2 :=
    trace_permAction_swap k ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
      (by decide) (by decide) (by decide)
  have htc1 : Matrix.trace (permAction k 3 c1) = (k : ℝ) :=
    trace_permAction_cycle k c1 (by decide)
  have htc2 : Matrix.trace (permAction k 3 c2) = (k : ℝ) :=
    trace_permAction_cycle k c2 (by decide)
  have htrS : 6 * Matrix.trace (symProjector k 3) = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    unfold symProjector
    rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    have h6 : (6 : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ = 1 := by norm_num [Nat.factorial]
    rw [h6, one_mul, Matrix.trace_sum, sum_perm_fin3]
    change Matrix.trace (permAction k 3 1) + Matrix.trace (permAction k 3 s01) +
      Matrix.trace (permAction k 3 s02) + Matrix.trace (permAction k 3 s12) +
      Matrix.trace (permAction k 3 c1) + Matrix.trace (permAction k 3 c2) = _
    rw [ht1, hts01, hts02, hts12, htc1, htc2]
    ring
  have htrA : 6 * Matrix.trace (altProjector k 3) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    unfold altProjector
    rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    have h6 : (6 : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ = 1 := by norm_num [Nat.factorial]
    rw [h6, one_mul, Matrix.trace_sum, sum_perm_fin3]
    have hs1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) : ℝ) = 1 := by simp
    have hss01 : ((Equiv.Perm.sign s01 : ℤ) : ℝ) = -1 := by
      simp [s01]
    have hss02 : ((Equiv.Perm.sign s02 : ℤ) : ℝ) = -1 := by
      simp [s02]
    have hss12 : ((Equiv.Perm.sign s12 : ℤ) : ℝ) = -1 := by
      simp [s12]
    have hsc1 : ((Equiv.Perm.sign c1 : ℤ) : ℝ) = 1 := by
      simp [c1, map_mul, Units.val_mul, Int.cast_mul, hss01, hss12]
    have hsc2 : ((Equiv.Perm.sign c2 : ℤ) : ℝ) = 1 := by
      simp [c2, map_mul, Units.val_mul, Int.cast_mul, hss01, hss12]
    simp only [Matrix.trace_smul, smul_eq_mul]
    change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) : ℝ) * Matrix.trace (permAction k 3 1) +
      ((Equiv.Perm.sign s01 : ℤ) : ℝ) * Matrix.trace (permAction k 3 s01) +
      ((Equiv.Perm.sign s02 : ℤ) : ℝ) * Matrix.trace (permAction k 3 s02) +
      ((Equiv.Perm.sign s12 : ℤ) : ℝ) * Matrix.trace (permAction k 3 s12) +
      ((Equiv.Perm.sign c1 : ℤ) : ℝ) * Matrix.trace (permAction k 3 c1) +
      ((Equiv.Perm.sign c2 : ℤ) : ℝ) * Matrix.trace (permAction k 3 c2) = _
    rw [hs1, hss01, hss02, hss12, hsc1, hsc2, ht1, hts01, hts02, hts12, htc1, htc2]
    ring
  have htrP : 3 * Matrix.trace (proj21 k) = 2 * (k : ℝ) * ((k : ℝ) ^ 2 - 1) := by
    unfold proj21
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    linarith
  exact ⟨hPT, hPP, hPS, hPA, hPcomm, htrS, htrP, htrA⟩

end OMA.S_mo_72976.Part6

end Part6Section

section Part7Section

namespace OMA.S_mo_72976.Part7

open scoped Matrix

/-!
## Part 7: General `n, k` Complete Symmetrizer and Antisymmetrizer Projectors
-/

/-! ### Section 1: Basic Representation Properties of `permAction` and `diagAction` -/

private lemma permAction_mul (k n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAction k n (σ * τ) = permAction k n σ * permAction k n τ := by
  ext I K
  simp only [permAction, Matrix.mul_apply, Matrix.of_apply]
  have h : ∑ J : Fin n → Fin k,
      (if J = fun m => I (σ m) then (1 : ℝ) else 0) *
      (if K = fun m => J (τ m) then (1 : ℝ) else 0) =
      ∑ J : Fin n → Fin k,
      if J = fun m => I (σ m) then (if K = fun m => J (τ m) then (1 : ℝ) else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro J _
    split_ifs <;> simp
  rw [h, Finset.sum_ite_eq' Finset.univ (fun m => I (σ m))]
  simp [Equiv.Perm.mul_apply]
  rfl

private lemma permAction_transpose (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction k n σ)ᵀ = permAction k n σ⁻¹ := by
  ext I J
  simp only [Matrix.transpose_apply, permAction, Matrix.of_apply]
  have hiff : (I = fun m => J (σ m)) ↔ (J = fun m => I (σ⁻¹ m)) := by
    constructor
    · intro h
      funext m
      rw [h]
      simp
    · intro h
      funext m
      rw [h]
      simp
  simp [hiff]

private lemma diagAction_permAction_comm (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    permAction k n σ * diagAction k n g = diagAction k n g * permAction k n σ := by
  ext I K
  simp only [permAction, diagAction, Matrix.mul_apply, Matrix.of_apply]
  have hlhs : ∑ J : Fin n → Fin k,
      (if J = fun m => I (σ m) then (1 : ℝ) else 0) * ∏ m : Fin n, g (J m) (K m) =
      ∏ m : Fin n, g (I (σ m)) (K m) := by
    have h1 : ∑ J : Fin n → Fin k,
        (if J = fun m => I (σ m) then (1 : ℝ) else 0) * ∏ m : Fin n, g (J m) (K m) =
        ∑ J : Fin n → Fin k,
        if J = fun m => I (σ m) then ∏ m : Fin n, g (J m) (K m) else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_eq' Finset.univ (fun m => I (σ m))]
    simp
  have hrhs : ∑ J : Fin n → Fin k,
      (∏ m : Fin n, g (I m) (J m)) * (if K = fun m => J (σ m) then (1 : ℝ) else 0) =
      ∏ m : Fin n, g (I m) (K (σ⁻¹ m)) := by
    have hiff : ∀ J : Fin n → Fin k, (K = fun m => J (σ m)) ↔ (J = fun m => K (σ⁻¹ m)) := by
      intro J
      constructor
      · intro h
        funext m
        rw [h]
        simp
      · intro h
        funext m
        rw [h]
        simp
    have h1 : ∑ J : Fin n → Fin k,
        (∏ m : Fin n, g (I m) (J m)) * (if K = fun m => J (σ m) then (1 : ℝ) else 0) =
        ∑ J : Fin n → Fin k,
        if J = fun m => K (σ⁻¹ m) then ∏ m : Fin n, g (I m) (J m) else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      simp [hiff J]
    rw [h1, Finset.sum_ite_eq' Finset.univ (fun m => K (σ⁻¹ m))]
    simp
  rw [hlhs, hrhs]
  exact Fintype.prod_equiv σ (fun m => g (I (σ m)) (K m))
    (fun m => g (I m) (K (σ⁻¹ m))) (fun m => by simp)

/-! ### Section 2: Algebraic Properties of `symProjector` and `altProjector` -/

private lemma factorial_real_ne_zero (n : ℕ) : (Nat.factorial n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma card_perm_fin (n : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma sign_real_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  rw [map_mul, Units.val_mul, Int.cast_mul]

private lemma sign_real_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  rw [map_inv]
  have h : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h1 => rw [h1]; rfl
    | inr h1 => rw [h1]; rfl
  rw [h]

private lemma symProjector_transpose (k n : ℕ) :
    (symProjector k n)ᵀ = symProjector k n := by
  simp only [symProjector, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  simp_rw [permAction_transpose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ => permAction k n σ⁻¹) (fun σ => permAction k n σ) (fun _ => rfl)

private lemma symProjector_idemp (k n : ℕ) :
    symProjector k n * symProjector k n = symProjector k n := by
  simp only [symProjector, smul_mul_smul_comm]
  have hsum : (∑ σ : Equiv.Perm (Fin n), permAction k n σ) *
      (∑ τ : Equiv.Perm (Fin n), permAction k n τ) =
      (Nat.factorial n : ℝ) • ∑ ρ : Equiv.Perm (Fin n), permAction k n ρ := by
    rw [Finset.sum_mul]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        permAction k n σ * (∑ τ : Equiv.Perm (Fin n), permAction k n τ) =
        ∑ ρ : Equiv.Perm (Fin n), permAction k n ρ := by
      intro σ
      rw [Finset.mul_sum]
      simp_rw [← permAction_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft σ)
        (fun τ => permAction k n (σ * τ)) (fun ρ => permAction k n ρ) (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, card_perm_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_smul]
  congr 1
  have hne := factorial_real_ne_zero n
  field_simp [hne]

private lemma symProjector_comm_diagAction (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    symProjector k n * diagAction k n g = diagAction k n g * symProjector k n := by
  simp only [symProjector, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact diagAction_permAction_comm k n g σ

private lemma altProjector_transpose (k n : ℕ) :
    (altProjector k n)ᵀ = altProjector k n := by
  simp only [altProjector, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  simp_rw [permAction_transpose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ⁻¹)
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ)
    (fun σ => by simp only [Equiv.inv_apply, sign_real_inv])

private lemma altProjector_idemp (k n : ℕ) :
    altProjector k n * altProjector k n = altProjector k n := by
  simp only [altProjector, smul_mul_smul_comm]
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ) *
      (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
      (Nat.factorial n : ℝ) •
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k n ρ := by
    rw [Finset.sum_mul]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ) *
        (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k n ρ := by
      intro σ
      rw [Finset.mul_sum]
      have hterm : ∀ τ : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ) *
          (((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
          ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k n (σ * τ) := by
        intro τ
        rw [smul_mul_smul_comm, ← sign_real_mul, ← permAction_mul]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulLeft σ)
        (fun τ => ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k n (σ * τ))
        (fun ρ => ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k n ρ) (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, card_perm_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_smul]
  congr 1
  have hne := factorial_real_ne_zero n
  field_simp [hne]

private lemma altProjector_comm_diagAction (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    altProjector k n * diagAction k n g = diagAction k n g * altProjector k n := by
  simp only [altProjector, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [diagAction_permAction_comm]

private lemma sum_sign_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) = 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hsgn : ((Equiv.Perm.sign s : ℤ) : ℝ) = -1 := by
    simp [s, Equiv.Perm.sign_swap hab]
  have hshift : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (s * σ) : ℤ) : ℝ) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) :=
    Fintype.sum_equiv (Equiv.mulLeft s)
      (fun σ => ((Equiv.Perm.sign (s * σ) : ℤ) : ℝ))
      (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ)) (fun _ => rfl)
  have hneg : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (s * σ) : ℤ) : ℝ) =
      -(∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [sign_real_mul, hsgn]
    ring
  linarith

private lemma symProjector_mul_altProjector {k n : ℕ} (hn : 2 ≤ n) :
    symProjector k n * altProjector k n = 0 := by
  simp only [symProjector, altProjector, smul_mul_smul_comm]
  have hsum : (∑ σ : Equiv.Perm (Fin n), permAction k n σ) *
      (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) = 0 := by
    rw [Finset.sum_mul]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        permAction k n σ *
        (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k n ρ := by
      intro σ
      rw [Finset.mul_sum, Finset.smul_sum]
      have hterm : ∀ τ : Equiv.Perm (Fin n),
          permAction k n σ * (((Equiv.Perm.sign τ : ℤ) : ℝ) • permAction k n τ) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            (((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k n (σ * τ)) := by
        intro τ
        rw [mul_smul_comm, ← permAction_mul, smul_smul, sign_real_mul, ← mul_assoc]
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
          | inl h1 => rw [h1]; norm_num
          | inr h1 => rw [h1]; norm_num
        rw [hsq, one_mul]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulLeft σ)
        (fun τ => ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          (((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) • permAction k n (σ * τ)))
        (fun ρ => ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          (((Equiv.Perm.sign ρ : ℤ) : ℝ) • permAction k n ρ)) (fun _ => rfl)
    simp_rw [hinner]
    rw [← Finset.sum_smul, sum_sign_eq_zero hn, zero_smul]
  rw [hsum, smul_zero]

/-! ### Section 3: Trace of `altProjector k n` -/

private lemma alt_inner_sum_of_not_injective {k n : ℕ} {I : Fin n → Fin k}
    (hni : ¬ Function.Injective I) :
    ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0) = 0 := by
  have hex : ∃ a b : Fin n, a ≠ b ∧ I a = I b := by
    by_contra hall
    push Not at hall
    apply hni
    intro a b hab
    by_contra hne
    exact hall a b hne hab
  obtain ⟨a, b, hab, hIab⟩ := hex
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hIs : ∀ x : Fin n, I (s x) = I x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp [s, hIab]
    · by_cases hxb : x = b
      · subst hxb
        simp [s, hIab]
      · simp [s, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hsgn : ((Equiv.Perm.sign s : ℤ) : ℝ) = -1 := by
    simp [s, Equiv.Perm.sign_swap hab]
  have hshift :
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign (s * σ) : ℤ) : ℝ) *
          (if I = fun m => I ((s * σ) m) then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.mulLeft s)
      (fun σ => ((Equiv.Perm.sign (s * σ) : ℤ) : ℝ) *
        (if I = fun m => I ((s * σ) m) then (1 : ℝ) else 0))
      (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0))
      (fun _ => rfl)
  have hneg :
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign (s * σ) : ℤ) : ℝ) *
          (if I = fun m => I ((s * σ) m) then (1 : ℝ) else 0) =
      -(∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have hfun : (fun m => I ((s * σ) m)) = (fun m => I (σ m)) := by
      funext m
      exact hIs (σ m)
    rw [hfun, sign_real_mul, hsgn]
    ring
  linarith

private lemma alt_inner_sum_of_injective {k n : ℕ} {I : Fin n → Fin k}
    (hinj : Function.Injective I) :
    ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0) = 1 := by
  have hiff : ∀ σ : Equiv.Perm (Fin n), (I = fun m => I (σ m)) ↔ σ = 1 := by
    intro σ
    constructor
    · intro h
      apply Equiv.ext
      intro m
      exact hinj (congrFun h m).symm
    · rintro rfl
      rfl
  have h1 : ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin n),
        if σ = 1 then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro σ _
    simp [hiff σ]
  rw [h1, Finset.sum_ite_eq' Finset.univ (1 : Equiv.Perm (Fin n))]
  simp

private lemma trace_altProjector (k n : ℕ) :
    Matrix.trace (altProjector k n) = (Nat.choose k n : ℝ) := by
  simp only [altProjector, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.sum_apply,
    permAction, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hinner : ∀ I : Fin n → Fin k,
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if I = fun m => I (σ m) then (1 : ℝ) else 0) =
      if Function.Injective I then (1 : ℝ) else 0 := by
    intro I
    by_cases hI : Function.Injective I
    · rw [alt_inner_sum_of_injective hI, if_pos hI]
    · rw [alt_inner_sum_of_not_injective hI, if_neg hI]
  simp_rw [hinner]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun I : Fin n → Fin k => Function.Injective I)).card =
      k.descFactorial n := by
    have heq : (Finset.univ.filter (fun I : Fin n → Fin k => Function.Injective I)).card =
        Fintype.card (Fin n ↪ Fin k) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun f => ⟨f.1, f.2⟩
          invFun := fun e => ⟨e.1, e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hne := factorial_real_ne_zero n
  field_simp [hne]

/-! ### Section 4: Trace of `symProjector k n` via Subset Partition and Hockey-Stick -/

private lemma hockey_stick (m n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), Nat.choose (m + r) r = Nat.choose (m + n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + (n + 1) + 1 = (m + n + 1) + 1 := by omega
    have h2 : m + (n + 1) = m + n + 1 := by omega
    rw [h1, Nat.choose_succ_succ, ← h2, add_comm]

private def stabCard (k n : ℕ) : ℕ :=
  ∑ I : Fin n → Fin k,
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m))).card

private lemma stabCard_one (n : ℕ) : stabCard 1 n = Nat.factorial n := by
  simp only [stabCard]
  have huniq : ∀ I : Fin n → Fin 1,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m))).card =
      Nat.factorial n := by
    intro I
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m)) =
        Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext m
      exact Subsingleton.elim _ _
    rw [hfilt, card_perm_fin]
  simp_rw [huniq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    one_pow, one_smul]

private lemma stabCard_fiber {k n : ℕ} (S : Finset (Fin n)) :
    ∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin (k + 1) =>
        Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m))).card =
    Nat.factorial S.card * stabCard k (n - S.card) := by
  let eC : {m : Fin n // m ∉ S} ≃ Fin (n - S.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hle : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      simp [Fintype.card_coe])
  let eS : {m : Fin n // m ∈ S} ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (by simp)
  -- Equivalence between functions `I` with preimage of `Fin.last k` equal to `S`
  -- and functions `J : Fin (n - S.card) → Fin k`
  let toJ (I : {I : Fin n → Fin (k + 1) //
      Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S}) :
      Fin (n - S.card) → Fin k := fun r =>
    let m := eC.symm r
    ⟨(I.1 m.1).val, by
      have hm : m.1 ∉ S := m.2
      have hne : I.1 m.1 ≠ Fin.last k := by
        intro heq
        have hmem : m.1 ∈ Finset.univ.filter (fun x : Fin n => I.1 x = Fin.last k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [I.2] at hmem
        exact hm hmem
      have hlt : (I.1 m.1).val < k + 1 := (I.1 m.1).isLt
      have hval : (I.1 m.1).val ≠ k := fun h => hne (Fin.ext h)
      omega⟩
  let ofJ (J : Fin (n - S.card) → Fin k) :
      {I : Fin n → Fin (k + 1) //
        Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S} :=
    ⟨fun m => if hm : m ∈ S then Fin.last k else (J (eC ⟨m, hm⟩)).castSucc, by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : m ∈ S
      · simp [hm]
      · simp only [hm, ↓reduceDIte, iff_false]
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact absurd hv (Nat.ne_of_lt (J (eC ⟨m, hm⟩)).isLt)⟩
  let eI : {I : Fin n → Fin (k + 1) //
      Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S} ≃
      (Fin (n - S.card) → Fin k) :=
    { toFun := toJ
      invFun := ofJ
      left_inv := by
        intro I
        apply Subtype.ext
        funext m
        by_cases hm : m ∈ S
        · have hlast : I.1 m = Fin.last k := by
            have hmem : m ∈ Finset.univ.filter (fun x : Fin n => I.1 x = Fin.last k) := by
              rw [I.2]; exact hm
            exact (Finset.mem_filter.mp hmem).2
          simp [ofJ, hm, hlast]
        · apply Fin.ext
          simp [ofJ, toJ, hm]
      right_inv := by
        intro J
        funext r
        apply Fin.ext
        have hm : (eC.symm r).1 ∉ S := (eC.symm r).2
        simp [toJ, ofJ, hm] }
  -- For each `I` in the fiber, stabilizer of `I` bijects with
  -- `Equiv.Perm (Fin S.card) × {τ : Equiv.Perm (Fin (n - S.card)) // toJ I = fun r => toJ I (τ r)}`
  have hstab_eq : ∀ I : {I : Fin n → Fin (k + 1) //
      Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S},
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.1 = fun m => I.1 (σ m))).card =
      Nat.factorial S.card *
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - S.card)) =>
          toJ I = fun r => toJ I (τ r))).card := by
    intro I
    have hmemS : ∀ m : Fin n, m ∈ S ↔ I.1 m = Fin.last k := by
      intro m
      have h : m ∈ Finset.univ.filter (fun x : Fin n => I.1 x = Fin.last k) ↔ m ∈ S := by
        rw [I.2]
      simpa using h.symm
    have hpres : ∀ σ : Equiv.Perm (Fin n), (I.1 = fun m => I.1 (σ m)) →
        ∀ m : Fin n, σ m ∈ S ↔ m ∈ S := by
      intro σ hσ m
      rw [hmemS, hmemS, ← congrFun hσ m]
    have hcard_lhs :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.1 = fun m => I.1 (σ m))).card =
        Fintype.card {σ : Equiv.Perm (Fin n) // I.1 = fun m => I.1 (σ m)} := by
      rw [Fintype.card_subtype]
    have hcard_rhs :
        Nat.factorial S.card *
          (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - S.card)) =>
            toJ I = fun r => toJ I (τ r))).card =
        Fintype.card (Equiv.Perm (Fin S.card) ×
          {τ : Equiv.Perm (Fin (n - S.card)) // toJ I = fun r => toJ I (τ r)}) := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype]
    rw [hcard_lhs, hcard_rhs]
    refine Fintype.card_congr ?_
    let splitPerm (σ : {σ : Equiv.Perm (Fin n) // I.1 = fun m => I.1 (σ m)}) :
        Equiv.Perm (Fin S.card) ×
        {τ : Equiv.Perm (Fin (n - S.card)) // toJ I = fun r => toJ I (τ r)} :=
      let pS : Equiv.Perm {m : Fin n // m ∈ S} :=
        { toFun := fun m => ⟨σ.1 m.1, (hpres σ.1 σ.2 m.1).mpr m.2⟩
          invFun := fun m => ⟨σ.1⁻¹ m.1, by
            have h := (hpres σ.1 σ.2 (σ.1⁻¹ m.1)).mp
            have hinv : σ.1 (σ.1⁻¹ m.1) = m.1 := σ.1.apply_symm_apply m.1
            rw [hinv] at h
            exact h m.2⟩
          left_inv := fun m => Subtype.ext (σ.1.symm_apply_apply m.1)
          right_inv := fun m => Subtype.ext (σ.1.apply_symm_apply m.1) }
      let pC : Equiv.Perm {m : Fin n // m ∉ S} :=
        { toFun := fun m => ⟨σ.1 m.1, fun h => m.2 ((hpres σ.1 σ.2 m.1).mp h)⟩
          invFun := fun m => ⟨σ.1⁻¹ m.1, fun h => m.2 (by
            have h' := hpres σ.1 σ.2 (σ.1⁻¹ m.1)
            simpa using h'.mpr h)⟩
          left_inv := fun m => Subtype.ext (σ.1.symm_apply_apply m.1)
          right_inv := fun m => Subtype.ext (σ.1.apply_symm_apply m.1) }
      (eS.symm.trans (pS.trans eS),
       ⟨eC.symm.trans (pC.trans eC), by
         funext r
         apply Fin.ext
         have h := congrFun σ.2 (eC.symm r).1
         simpa [toJ, pC] using congrArg Fin.val h⟩)
    let joinPerm (pair : Equiv.Perm (Fin S.card) ×
        {τ : Equiv.Perm (Fin (n - S.card)) // toJ I = fun r => toJ I (τ r)}) :
        {σ : Equiv.Perm (Fin n) // I.1 = fun m => I.1 (σ m)} :=
      let qS : Equiv.Perm {m : Fin n // m ∈ S} := eS.trans (pair.1.trans eS.symm)
      let qC : Equiv.Perm {m : Fin n // m ∉ S} := eC.trans (pair.2.1.trans eC.symm)
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun m => if hm : m ∈ S then (qS ⟨m, hm⟩).1 else (qC ⟨m, hm⟩).1
          invFun := fun m => if hm : m ∈ S then (qS.symm ⟨m, hm⟩).1 else (qC.symm ⟨m, hm⟩).1
          left_inv := fun m => by
            by_cases hm : m ∈ S
            · have h2 : (qS ⟨m, hm⟩).1 ∈ S := (qS ⟨m, hm⟩).2
              simp [hm, h2]
            · have h2 : (qC ⟨m, hm⟩).1 ∉ S := (qC ⟨m, hm⟩).2
              simp [hm, h2]
          right_inv := fun m => by
            by_cases hm : m ∈ S
            · have h2 : (qS.symm ⟨m, hm⟩).1 ∈ S := (qS.symm ⟨m, hm⟩).2
              simp [hm, h2]
            · have h2 : (qC.symm ⟨m, hm⟩).1 ∉ S := (qC.symm ⟨m, hm⟩).2
              simp [hm, h2] }
      ⟨σ, by
        funext m
        by_cases hm : m ∈ S
        · have h1 : I.1 m = Fin.last k := (hmemS m).mp hm
          have h2 : (qS ⟨m, hm⟩).1 ∈ S := (qS ⟨m, hm⟩).2
          have h3 : I.1 (qS ⟨m, hm⟩).1 = Fin.last k := (hmemS _).mp h2
          simp [σ, hm, h1, h3]
        · apply Fin.ext
          have h := congrArg Fin.val (congrFun pair.2.2 (eC ⟨m, hm⟩))
          simpa [σ, toJ, qC, hm] using h⟩
    exact
      { toFun := splitPerm
        invFun := joinPerm
        left_inv := by
          intro σ
          apply Subtype.ext
          ext m
          by_cases hm : m ∈ S
          · simp [splitPerm, joinPerm]
          · simp [splitPerm, joinPerm]
        right_inv := by
          rintro ⟨ρ, τ⟩
          apply Prod.ext
          · ext r
            simp [splitPerm, joinPerm]
          · apply Subtype.ext
            ext r
            have hm : (eC.symm r).1 ∉ S := (eC.symm r).2
            simp [splitPerm, joinPerm, hm] }
  have hsub :
      ∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin (k + 1) =>
          Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m))).card =
      ∑ I : {I : Fin n → Fin (k + 1) //
          Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S},
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.1 = fun m => I.1 (σ m))).card :=
    Finset.sum_subtype (Finset.univ.filter (fun I : Fin n → Fin (k + 1) =>
        Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S))
      (fun _ => by simp)
      (fun I => (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m))).card)
  rw [hsub]
  simp_rw [hstab_eq]
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv eI
    (fun I => (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - S.card)) =>
      toJ I = fun r => toJ I (τ r))).card)
    (fun J => (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - S.card)) =>
      J = fun r => J (τ r))).card)
    (fun _ => rfl)

private lemma stabCard_eq (k n : ℕ) (hk : 1 ≤ k) :
    stabCard k n = Nat.factorial n * Nat.choose (k + n - 1) n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [stabCard_one]
    · have hk1 : 1 ≤ k := by omega
      have hpart : stabCard (k + 1) n =
          ∑ S : Finset (Fin n),
            ∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin (k + 1) =>
              Finset.univ.filter (fun m : Fin n => I m = Fin.last k) = S),
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I = fun m => I (σ m))).card := by
        simp only [stabCard]
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hpart]
      simp_rw [stabCard_fiber, ih _ hk1]
      have hgroup :
          ∑ S : Finset (Fin n),
            Nat.factorial S.card * (Nat.factorial (n - S.card) *
              Nat.choose (k + (n - S.card) - 1) (n - S.card)) =
          ∑ j ∈ Finset.range (n + 1),
            ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
              Nat.factorial S.card * (Nat.factorial (n - S.card) *
                Nat.choose (k + (n - S.card) - 1) (n - S.card)) := by
        have hfib := (Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Finset (Fin n))))
          (t := Finset.range (n + 1))
          (g := fun S : Finset (Fin n) => S.card)
          (fun S _ => Finset.mem_range.mpr (by
            have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
            omega))
          (fun S => Nat.factorial S.card * (Nat.factorial (n - S.card) *
            Nat.choose (k + (n - S.card) - 1) (n - S.card)))).symm
        rw [hfib]
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        ext S
        simp [Finset.mem_powersetCard]
      rw [hgroup]
      have hstep : ∀ j ∈ Finset.range (n + 1),
          ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            Nat.factorial S.card * (Nat.factorial (n - S.card) *
              Nat.choose (k + (n - S.card) - 1) (n - S.card)) =
          Nat.factorial n * Nat.choose (k + (n - j) - 1) (n - j) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hconst : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            Nat.factorial S.card * (Nat.factorial (n - S.card) *
              Nat.choose (k + (n - S.card) - 1) (n - S.card)) =
            Nat.factorial j * (Nat.factorial (n - j) *
              Nat.choose (k + (n - j) - 1) (n - j)) := by
          intro S hS
          rw [(Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hfac := Nat.choose_mul_factorial_mul_factorial hjn
        calc Nat.choose n j * (Nat.factorial j * (Nat.factorial (n - j) *
                Nat.choose (k + (n - j) - 1) (n - j)))
            = (Nat.choose n j * Nat.factorial j * Nat.factorial (n - j)) *
                Nat.choose (k + (n - j) - 1) (n - j) := by ring
          _ = Nat.factorial n * Nat.choose (k + (n - j) - 1) (n - j) := by rw [hfac]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      congr 1
      have hrefl :
          ∑ j ∈ Finset.range (n + 1), Nat.choose (k + (n - j) - 1) (n - j) =
          ∑ r ∈ Finset.range (n + 1), Nat.choose (k - 1 + r) r := by
        have h1 := Finset.sum_range_reflect (fun r => Nat.choose (k - 1 + r) r) (n + 1)
        rw [← h1]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have ha : n + 1 - 1 - j = n - j := by omega
        have hb : k + (n - j) - 1 = k - 1 + (n - j) := by omega
        rw [ha, hb]
      rw [hrefl, hockey_stick]
      have harg : k - 1 + n + 1 = k + 1 + n - 1 := by omega
      rw [harg]

private lemma trace_symProjector (k n : ℕ) (hk : 1 ≤ k) :
    Matrix.trace (symProjector k n) = (Nat.choose (k + n - 1) n : ℝ) := by
  simp only [symProjector, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.sum_apply,
    permAction, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hsum : (∑ I : Fin n → Fin k,
      ∑ σ : Equiv.Perm (Fin n), if I = fun m => I (σ m) then (1 : ℝ) else 0) =
      (stabCard k n : ℝ) := by
    simp only [stabCard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.sum_boole]
  rw [hsum, stabCard_eq k n hk]
  push_cast
  have hne := factorial_real_ne_zero n
  field_simp [hne]

/-! ### Section 5: Public Exported Theorem -/

theorem general_sym_alt_projectors :
    ∀ (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ),
      (symProjector k n)ᵀ = symProjector k n ∧
      symProjector k n * symProjector k n = symProjector k n ∧
      symProjector k n * diagAction k n g = diagAction k n g * symProjector k n ∧
      (altProjector k n)ᵀ = altProjector k n ∧
      altProjector k n * altProjector k n = altProjector k n ∧
      altProjector k n * diagAction k n g = diagAction k n g * altProjector k n ∧
      (2 ≤ n → symProjector k n * altProjector k n = 0) ∧
      (1 ≤ k → Matrix.trace (symProjector k n) = (Nat.choose (k + n - 1) n : ℝ)) ∧
      Matrix.trace (altProjector k n) = (Nat.choose k n : ℝ) := by
  intro k n g
  exact ⟨symProjector_transpose k n,
    symProjector_idemp k n,
    symProjector_comm_diagAction k n g,
    altProjector_transpose k n,
    altProjector_idemp k n,
    altProjector_comm_diagAction k n g,
    fun hn => symProjector_mul_altProjector hn,
    fun hk => trace_symProjector k n hk,
    trace_altProjector k n⟩

end OMA.S_mo_72976.Part7

end Part7Section

section Part8Section

namespace OMA.S_mo_72976.Part8

open scoped Matrix

/-! ### Part 8.1: General `k = 2` Schur-Weyl Dimension Identity -/

private lemma choose_pred_le {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n) :
    Nat.choose n (j - 1) ≤ Nat.choose n j := by
  have hmul : Nat.choose n j * j = Nat.choose n (j - 1) * (n - (j - 1)) := by
    have h := Nat.choose_succ_right_eq n (j - 1)
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at h
    exact h
  have hle : j ≤ n - (j - 1) := by omega
  have h1 : Nat.choose n (j - 1) * j ≤ Nat.choose n j * j := by
    rw [hmul]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

private lemma schur_weyl_dim_partial_sum (n : ℕ) :
    ∀ m : ℕ, 2 * m ≤ n →
      ∑ j ∈ Finset.range (m + 1),
        (n - 2 * j + 1) * (Nat.choose n j - if j = 0 then 0 else Nat.choose n (j - 1)) =
      2 * (∑ j ∈ Finset.range m, Nat.choose n j) + (n - 2 * m + 1) * Nat.choose n m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have hm' : 2 * m ≤ n := by omega
    rw [Finset.sum_range_succ, ih hm', Finset.sum_range_succ]
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have hle : Nat.choose n m ≤ Nat.choose n (m + 1) :=
      choose_pred_le (by omega) hm
    have hsub : n - 2 * m = 2 + (n - 2 * (m + 1)) := by omega
    zify [hle]
    have hsub_z : ((n - 2 * m : ℕ) : ℤ) = 2 + ((n - 2 * (m + 1) : ℕ) : ℤ) := by
      exact_mod_cast hsub
    rw [hsub_z]
    ring

private lemma sum_choose_upper_half (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.range (n - m), Nat.choose n (m + 1 + j) =
      ∑ j ∈ Finset.range (n - m), Nat.choose n j := by
  have hsymm :
      ∀ j ∈ Finset.range (n - m),
        Nat.choose n (m + 1 + j) = Nat.choose n (n - m - 1 - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : m + 1 + j ≤ n := by omega
    have harg : n - (m + 1 + j) = n - m - 1 - j := by omega
    rw [← Nat.choose_symm hle, harg]
  rw [Finset.sum_congr rfl hsymm]
  exact Finset.sum_range_reflect (fun j => Nat.choose n j) (n - m)

private lemma su2_schur_weyl_dimension (n : ℕ) :
    ∑ j ∈ Finset.range (n / 2 + 1),
      (n - 2 * j + 1) * (Nat.choose n j - if j = 0 then 0 else Nat.choose n (j - 1)) = 2 ^ n := by
  set m := n / 2 with hm_def
  have h2m : 2 * m ≤ n := Nat.mul_div_le n 2
  rw [schur_weyl_dim_partial_sum n m h2m]
  have htotal : ∑ j ∈ Finset.range (n + 1), Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hsplit : n + 1 = (m + 1) + (n - m) := by omega
  have hsum :
      ∑ j ∈ Finset.range (n + 1), Nat.choose n j =
        (∑ j ∈ Finset.range m, Nat.choose n j) + Nat.choose n m +
          ∑ j ∈ Finset.range (n - m), Nat.choose n j := by
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, sum_choose_upper_half n m (by omega)]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmk : m = k := by omega
    have hnm : 2 * k - m = k := by omega
    have hcoef : 2 * k - 2 * m + 1 = 1 := by omega
    rw [hcoef, one_mul, ← htotal, hsum, hnm, hmk]
    ring
  · have hmk : m = k := by omega
    have hnm : 2 * k + 1 - m = k + 1 := by omega
    have hcoef : 2 * k + 1 - 2 * m + 1 = 2 := by omega
    rw [hcoef, ← htotal, hsum, hnm, Finset.sum_range_succ, hmk]
    ring

/-! ### Part 8.2: Explicit Recursive Clebsch-Gordan Orthogonal Matrix -/

private noncomputable def cgMat (d : ℕ) :
    Matrix (Fin (d + 2) × Fin 2) (Fin (d + 3) ⊕ Fin (d + 1)) ℝ :=
  Matrix.of fun p y =>
    match y with
    | Sum.inl j =>
      if p.2.val = 0 then
        if p.1.val = j.val then
          Real.sqrt (((d + 2 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0
      else
        if p.1.val + 1 = j.val then
          Real.sqrt ((j.val : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0
    | Sum.inr j =>
      if p.2.val = 0 then
        if p.1.val = j.val + 1 then
          -Real.sqrt (((j.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0
      else
        if p.1.val = j.val then
          Real.sqrt (((d + 1 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0

private lemma cgMat_zero_inl (d : ℕ) (m : Fin (d + 2)) (j : Fin (d + 3)) :
    cgMat d (m, (0 : Fin 2)) (Sum.inl j) =
      if m.val = j.val then
        Real.sqrt (((d + 2 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
      else 0 := by
  simp [cgMat]

private lemma cgMat_one_inl (d : ℕ) (m : Fin (d + 2)) (j : Fin (d + 3)) :
    cgMat d (m, (1 : Fin 2)) (Sum.inl j) =
      if m.val + 1 = j.val then
        Real.sqrt ((j.val : ℝ) / ((d + 2 : ℕ) : ℝ))
      else 0 := by
  simp [cgMat]

private lemma cgMat_zero_inr (d : ℕ) (m : Fin (d + 2)) (j : Fin (d + 1)) :
    cgMat d (m, (0 : Fin 2)) (Sum.inr j) =
      if m.val = j.val + 1 then
        -Real.sqrt (((j.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
      else 0 := by
  simp [cgMat]

private lemma cgMat_one_inr (d : ℕ) (m : Fin (d + 2)) (j : Fin (d + 1)) :
    cgMat d (m, (1 : Fin 2)) (Sum.inr j) =
      if m.val = j.val then
        Real.sqrt (((d + 1 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
      else 0 := by
  simp [cgMat]

private lemma sum_prod_fin2 {n : ℕ} (f : Fin n × Fin 2 → ℝ) :
    ∑ p : Fin n × Fin 2, f p =
      (∑ m : Fin n, f (m, (0 : Fin 2))) + (∑ m : Fin n, f (m, (1 : Fin 2))) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]

private lemma sum_fin_ite_val {n : ℕ} (k : ℕ) (f : Fin n → ℝ) :
    (∑ m : Fin n, if m.val = k then f m else 0) =
      if h : k < n then f ⟨k, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have hne : b.val ≠ k := fun heq => hb (Fin.ext heq)
      simp [hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · apply Finset.sum_eq_zero
    intro m _
    have hne : m.val ≠ k := by omega
    simp [hne]

private lemma sum_fin_ite_val_add_one {n : ℕ} (k : ℕ) (f : Fin n → ℝ) :
    (∑ m : Fin n, if m.val + 1 = k then f m else 0) =
      if h : 1 ≤ k ∧ k - 1 < n then f ⟨k - 1, h.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k - 1, h.2⟩]
    · have hk : k - 1 + 1 = k := by omega
      simp [hk]
    · intro b _ hb
      have hne : b.val + 1 ≠ k := by
        intro heq
        have hb' : b.val = k - 1 := by omega
        exact hb (Fin.ext hb')
      simp [hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · apply Finset.sum_eq_zero
    intro m _
    have hne : m.val + 1 ≠ k := by omega
    simp [hne]

private lemma sum_fin_mul_eq_eq {n : ℕ} (a b : ℕ) (f g : Fin n → ℝ) :
    (∑ m : Fin n, (if m.val = a then f m else 0) * (if m.val = b then g m else 0)) =
      if h : a < n ∧ a = b then f ⟨a, h.1⟩ * g ⟨a, h.1⟩ else 0 := by
  have hrew :
      (∑ m : Fin n, (if m.val = a then f m else 0) * (if m.val = b then g m else 0)) =
      ∑ m : Fin n, if m.val = a then (if m.val = b then f m * g m else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> ring
  rw [hrew, sum_fin_ite_val]
  by_cases h1 : a < n
  · by_cases h2 : a = b
    · rw [dif_pos h1, if_pos h2, dif_pos ⟨h1, h2⟩]
    · rw [dif_pos h1, if_neg h2, dif_neg (fun h => h2 h.2)]
  · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]

private lemma sum_fin_mul_succ_succ {n : ℕ} (a b : ℕ) (f g : Fin n → ℝ) :
    (∑ m : Fin n, (if m.val + 1 = a then f m else 0) * (if m.val + 1 = b then g m else 0)) =
      if h : 1 ≤ a ∧ a - 1 < n ∧ a = b then f ⟨a - 1, h.2.1⟩ * g ⟨a - 1, h.2.1⟩ else 0 := by
  have hrew :
      (∑ m : Fin n, (if m.val + 1 = a then f m else 0) * (if m.val + 1 = b then g m else 0)) =
      ∑ m : Fin n, if m.val + 1 = a then (if m.val + 1 = b then f m * g m else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> ring
  rw [hrew, sum_fin_ite_val_add_one]
  by_cases h1 : 1 ≤ a ∧ a - 1 < n
  · by_cases h2 : a = b
    · have hsub : a - 1 + 1 = b := by omega
      rw [dif_pos h1, if_pos hsub, dif_pos ⟨h1.1, h1.2, h2⟩]
    · have hsub : a - 1 + 1 ≠ b := by omega
      rw [dif_pos h1, if_neg hsub, dif_neg (fun h => h2 h.2.2)]
  · rw [dif_neg h1, dif_neg (fun h => h1 ⟨h.1, h.2.1⟩)]

private lemma sum_fin_mul_succ_eq {n : ℕ} (a b : ℕ) (f g : Fin n → ℝ) :
    (∑ m : Fin n, (if m.val + 1 = a then f m else 0) * (if m.val = b then g m else 0)) =
      if h : b < n ∧ b + 1 = a then f ⟨b, h.1⟩ * g ⟨b, h.1⟩ else 0 := by
  have hrew :
      (∑ m : Fin n, (if m.val + 1 = a then f m else 0) * (if m.val = b then g m else 0)) =
      ∑ m : Fin n, if m.val = b then (if m.val + 1 = a then f m * g m else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> ring
  rw [hrew, sum_fin_ite_val]
  by_cases h1 : b < n
  · by_cases h2 : b + 1 = a
    · rw [dif_pos h1, if_pos h2, dif_pos ⟨h1, h2⟩]
    · rw [dif_pos h1, if_neg h2, dif_neg (fun h => h2 h.2)]
  · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]

private lemma sum_fin_mul_eq_succ {n : ℕ} (a b : ℕ) (f g : Fin n → ℝ) :
    (∑ m : Fin n, (if m.val = a then f m else 0) * (if m.val + 1 = b then g m else 0)) =
      if h : a < n ∧ a + 1 = b then f ⟨a, h.1⟩ * g ⟨a, h.1⟩ else 0 := by
  have hrew :
      (∑ m : Fin n, (if m.val = a then f m else 0) * (if m.val + 1 = b then g m else 0)) =
      ∑ m : Fin n, if m.val = a then (if m.val + 1 = b then f m * g m else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> ring
  rw [hrew, sum_fin_ite_val]
  by_cases h1 : a < n
  · by_cases h2 : a + 1 = b
    · rw [dif_pos h1, if_pos h2, dif_pos ⟨h1, h2⟩]
    · rw [dif_pos h1, if_neg h2, dif_neg (fun h => h2 h.2)]
  · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]

private lemma cgMat_transpose_mul_self (d : ℕ) :
    (cgMat d)ᵀ * cgMat d = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  rw [sum_prod_fin2]
  have hd_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have hd_ne : ((d + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd_pos
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [cgMat_zero_inl, cgMat_one_inl, Sum.inl.injEq]
      rw [sum_fin_mul_eq_eq, sum_fin_mul_succ_succ]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have h0 :
            (if h : i.val < d + 2 ∧ i.val = i.val then
              Real.sqrt (((d + 2 - i.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
              Real.sqrt (((d + 2 - i.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
            else 0) =
            ((d + 2 - i.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) := by
          split_ifs with h
          · exact Real.mul_self_sqrt (by positivity)
          · have hi : i.val = d + 2 := by omega
            simp [hi]
        have h1 :
            (if h : 1 ≤ i.val ∧ i.val - 1 < d + 2 ∧ i.val = i.val then
              Real.sqrt ((i.val : ℝ) / ((d + 2 : ℕ) : ℝ)) *
              Real.sqrt ((i.val : ℝ) / ((d + 2 : ℕ) : ℝ))
            else 0) =
            (i.val : ℝ) / ((d + 2 : ℕ) : ℝ) := by
          split_ifs with h
          · exact Real.mul_self_sqrt (by positivity)
          · have hi : i.val = 0 := by omega
            simp [hi]
        rw [h0, h1]
        have hcast : ((d + 2 - i.val : ℕ) : ℝ) + (i.val : ℝ) = ((d + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : i.val ≤ d + 2)
        rw [← add_div, hcast, div_self hd_ne]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    | inr j =>
      simp only [cgMat_zero_inl, cgMat_one_inl, cgMat_zero_inr, cgMat_one_inr,
        reduceCtorEq, ↓reduceIte]
      rw [sum_fin_mul_eq_eq, sum_fin_mul_succ_eq]
      by_cases hij : i.val = j.val + 1
      · have hc1 : i.val < d + 2 ∧ i.val = j.val + 1 := ⟨by omega, hij⟩
        have hc2 : j.val < d + 2 ∧ j.val + 1 = i.val := ⟨by omega, hij.symm⟩
        rw [dif_pos hc1, dif_pos hc2]
        have hsub : d + 2 - i.val = d + 1 - j.val := by omega
        have hcast : (i.val : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast hij
        rw [hsub, hcast]
        ring
      · have hc1 : ¬(i.val < d + 2 ∧ i.val = j.val + 1) := by omega
        have hc2 : ¬(j.val < d + 2 ∧ j.val + 1 = i.val) := by omega
        rw [dif_neg hc1, dif_neg hc2, add_zero]
  | inr i =>
    cases y with
    | inl j =>
      simp only [cgMat_zero_inl, cgMat_one_inl, cgMat_zero_inr, cgMat_one_inr,
        reduceCtorEq, ↓reduceIte]
      rw [sum_fin_mul_eq_eq, sum_fin_mul_eq_succ]
      by_cases hij : i.val + 1 = j.val
      · have hc1 : i.val + 1 < d + 2 ∧ i.val + 1 = j.val := ⟨by omega, hij⟩
        have hc2 : i.val < d + 2 ∧ i.val + 1 = j.val := ⟨by omega, hij⟩
        rw [dif_pos hc1, dif_pos hc2]
        have hsub : d + 2 - j.val = d + 1 - i.val := by omega
        have hcast : (j.val : ℝ) = ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast hij.symm
        rw [hsub, hcast]
        ring
      · have hc1 : ¬(i.val + 1 < d + 2 ∧ i.val + 1 = j.val) := by omega
        have hc2 : ¬(i.val < d + 2 ∧ i.val + 1 = j.val) := by omega
        rw [dif_neg hc1, dif_neg hc2, add_zero]
    | inr j =>
      simp only [cgMat_zero_inr, cgMat_one_inr, Sum.inr.injEq]
      rw [sum_fin_mul_eq_eq, sum_fin_mul_eq_eq]
      by_cases hij : i = j
      · subst hij
        have hc1 : i.val + 1 < d + 2 ∧ i.val + 1 = i.val + 1 := ⟨by omega, rfl⟩
        have hc2 : i.val < d + 2 ∧ i.val = i.val := ⟨by omega, rfl⟩
        rw [dif_pos hc1, dif_pos hc2, if_pos rfl, neg_mul_neg]
        rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
        have hnat : (i.val + 1) + (d + 1 - i.val) = d + 2 := by omega
        have hcast : ((i.val + 1 : ℕ) : ℝ) + ((d + 1 - i.val : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [← add_div, hcast, div_self hd_ne]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hc1 : ¬(i.val + 1 < d + 2 ∧ i.val + 1 = j.val + 1) := by omega
        have hc2 : ¬(i.val < d + 2 ∧ i.val = j.val) := by omega
        rw [dif_neg hc1, dif_neg hc2, if_neg hij, add_zero]

private lemma cgMat_mul_transpose (d : ℕ) :
    cgMat d * (cgMat d)ᵀ = 1 := by
  ext ⟨m, b⟩ ⟨m', b'⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply]
  have hd_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have hd_ne : ((d + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd_pos
  fin_cases b <;> fin_cases b'
  · simp only [Fin.zero_eta, Fin.isValue, cgMat_zero_inl, cgMat_zero_inr, Prod.mk.injEq, and_true]
    have hL :
        (∑ x : Fin (d + 3),
          (if m.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if m = m' then ((d + 2 - m.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) else 0 := by
      have hcomm :
          (∑ x : Fin (d + 3),
            (if m.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 3),
            (if x.val = m.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val = m'.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_eq_eq]
      by_cases hmm : m = m'
      · subst hmm
        rw [dif_pos ⟨by omega, rfl⟩, if_pos rfl]
        exact Real.mul_self_sqrt (by positivity)
      · have hne : m.val ≠ m'.val := fun h => hmm (Fin.ext h)
        rw [dif_neg (by omega), if_neg hmm]
    have hR :
        (∑ x : Fin (d + 1),
          (if m.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if m = m' then (m.val : ℝ) / ((d + 2 : ℕ) : ℝ) else 0 := by
      have hcomm :
          (∑ x : Fin (d + 1),
            (if m.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 1),
            (if x.val + 1 = m.val then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val + 1 = m'.val then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_succ_succ]
      by_cases hmm : m = m'
      · subst hmm
        rw [if_pos rfl]
        split_ifs with h
        · rw [neg_mul_neg]
          have hsub : m.val - 1 + 1 = m.val := by omega
          simp only [hsub]
          exact Real.mul_self_sqrt (by positivity)
        · have hm0 : m.val = 0 := by omega
          simp [hm0]
      · have hne : m.val ≠ m'.val := fun h => hmm (Fin.ext h)
        rw [dif_neg (by omega), if_neg hmm]
    rw [hL, hR]
    split_ifs with hmm
    · have hcast : ((d + 2 - m.val : ℕ) : ℝ) + (m.val : ℝ) = ((d + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : m.val ≤ d + 2)
      rw [← add_div, hcast, div_self hd_ne]
    · simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cgMat_zero_inl, cgMat_one_inl,
      cgMat_zero_inr, cgMat_one_inr, Prod.mk.injEq]
    have h01 : ¬(m = m' ∧ (0 : Fin 2) = (1 : Fin 2)) := by
      intro h; exact absurd h.2 (by decide)
    rw [if_neg h01]
    have hL :
        (∑ x : Fin (d + 3),
          (if m.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if h : m.val < d + 3 ∧ m.val = m'.val + 1 then
          Real.sqrt (((d + 2 - m.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
          Real.sqrt ((m.val : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0 := by
      have hcomm :
          (∑ x : Fin (d + 3),
            (if m.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 3),
            (if x.val = m.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val = m'.val + 1 then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_eq_eq]
    have hR :
        (∑ x : Fin (d + 1),
          (if m.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if h : m'.val < d + 1 ∧ m'.val + 1 = m.val then
          -Real.sqrt (((m'.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
          Real.sqrt (((d + 1 - m'.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0 := by
      have hcomm :
          (∑ x : Fin (d + 1),
            (if m.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 1),
            (if x.val + 1 = m.val then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val = m'.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_succ_eq]
    rw [hL, hR]
    by_cases h : m.val = m'.val + 1
    · rw [dif_pos ⟨by omega, h⟩, dif_pos ⟨by omega, h.symm⟩]
      have hsub : d + 1 - m'.val = d + 2 - m.val := by omega
      have hcast : ((m'.val + 1 : ℕ) : ℝ) = (m.val : ℝ) := by exact_mod_cast h.symm
      rw [hsub, hcast]
      ring
    · rw [dif_neg (by omega), dif_neg (by omega), add_zero]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cgMat_zero_inl, cgMat_one_inl,
      cgMat_zero_inr, cgMat_one_inr, Prod.mk.injEq]
    have h10 : ¬(m = m' ∧ (1 : Fin 2) = (0 : Fin 2)) := by
      intro h; exact absurd h.2 (by decide)
    rw [if_neg h10]
    have hL :
        (∑ x : Fin (d + 3),
          (if m.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if h : m.val + 1 < d + 3 ∧ m.val + 1 = m'.val then
          Real.sqrt (((m.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
          Real.sqrt (((d + 2 - (m.val + 1) : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0 := by
      have hcomm :
          (∑ x : Fin (d + 3),
            (if m.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val = x.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 3),
            (if x.val = m.val + 1 then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val = m'.val then Real.sqrt (((d + 2 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_eq_eq]
    have hR :
        (∑ x : Fin (d + 1),
          (if m.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if h : m.val < d + 1 ∧ m.val + 1 = m'.val then
          Real.sqrt (((d + 1 - m.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
          -Real.sqrt (((m.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ))
        else 0 := by
      have hcomm :
          (∑ x : Fin (d + 1),
            (if m.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val = x.val + 1 then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 1),
            (if x.val = m.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val + 1 = m'.val then -Real.sqrt (((x.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_eq_succ]
    rw [hL, hR]
    by_cases h : m.val + 1 = m'.val
    · rw [dif_pos ⟨by omega, h⟩, dif_pos ⟨by omega, h⟩]
      have hsub : d + 2 - (m.val + 1) = d + 1 - m.val := by omega
      rw [hsub]
      ring
    · rw [dif_neg (by omega), dif_neg (by omega), add_zero]
  · simp only [Fin.mk_one, Fin.isValue, cgMat_one_inl, cgMat_one_inr, Prod.mk.injEq, and_true]
    have hL :
        (∑ x : Fin (d + 3),
          (if m.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if m = m' then ((m.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) else 0 := by
      have hcomm :
          (∑ x : Fin (d + 3),
            (if m.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val + 1 = x.val then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 3),
            (if x.val = m.val + 1 then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val = m'.val + 1 then Real.sqrt ((x.val : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_eq_eq]
      by_cases hmm : m = m'
      · subst hmm
        rw [dif_pos ⟨by omega, rfl⟩, if_pos rfl]
        exact Real.mul_self_sqrt (by positivity)
      · have hne : m.val ≠ m'.val := fun h => hmm (Fin.ext h)
        rw [dif_neg (by omega), if_neg hmm]
    have hR :
        (∑ x : Fin (d + 1),
          (if m.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
          (if m'.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
        if m = m' then ((d + 1 - m.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) else 0 := by
      have hcomm :
          (∑ x : Fin (d + 1),
            (if m.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if m'.val = x.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0)) =
          ∑ x : Fin (d + 1),
            (if x.val = m.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) *
            (if x.val = m'.val then Real.sqrt (((d + 1 - x.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [eq_comm]
      rw [hcomm, sum_fin_mul_eq_eq]
      by_cases hmm : m = m'
      · subst hmm
        rw [if_pos rfl]
        split_ifs with h
        · exact Real.mul_self_sqrt (by positivity)
        · have hm : m.val = d + 1 := by omega
          simp [hm]
      · have hne : m.val ≠ m'.val := fun h => hmm (Fin.ext h)
        rw [dif_neg (by omega), if_neg hmm]
    rw [hL, hR]
    split_ifs with hmm
    · have hnat : (m.val + 1) + (d + 1 - m.val) = d + 2 := by omega
      have hcast : ((m.val + 1 : ℕ) : ℝ) + ((d + 1 - m.val : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [← add_div, hcast, div_self hd_ne]
    · simp

private lemma tensorAdd_sl2H_mul_cgMat (d : ℕ) :
    tensorAdd (sl2H (d + 1)) (sl2H 1) * cgMat d =
      cgMat d * directSumMat (sl2H (d + 2)) (sl2H d) := by
  ext ⟨m, b⟩ y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL :
      (∑ q : Fin (d + 2) × Fin 2,
        tensorAdd (sl2H (d + 1)) (sl2H 1) (m, b) q * cgMat d q y) =
      (((d + 1 : ℕ) : ℝ) - 2 * (m.val : ℝ) + ((1 : ℝ) - 2 * (b.val : ℝ))) * cgMat d (m, b) y := by
    rw [Finset.sum_eq_single (m, b)]
    · simp [tensorAdd, sl2H]
    · intro q _ hq
      have hzero : tensorAdd (sl2H (d + 1)) (sl2H 1) (m, b) q = 0 := by
        rcases q with ⟨m', b'⟩
        simp only [tensorAdd, sl2H, Matrix.of_apply]
        by_cases h1 : m = m'
        · subst h1
          have h2 : b ≠ b' := fun hb => hq (by rw [hb])
          simp [h2]
        · by_cases h2 : b = b'
          · subst h2
            simp [h1]
          · simp [h1, h2]
      rw [hzero, zero_mul]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  rw [hL, Fintype.sum_sum_type]
  cases y with
  | inl j =>
    have hR :
        (∑ x : Fin (d + 3), cgMat d (m, b) (Sum.inl x) *
          directSumMat (sl2H (d + 2)) (sl2H d) (Sum.inl x) (Sum.inl j)) +
        (∑ x : Fin (d + 1), cgMat d (m, b) (Sum.inr x) *
          directSumMat (sl2H (d + 2)) (sl2H d) (Sum.inr x) (Sum.inl j)) =
        cgMat d (m, b) (Sum.inl j) * (((d + 2 : ℕ) : ℝ) - 2 * (j.val : ℝ)) := by
      have hR2 :
          (∑ x : Fin (d + 1), cgMat d (m, b) (Sum.inr x) *
            directSumMat (sl2H (d + 2)) (sl2H d) (Sum.inr x) (Sum.inl j)) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [directSumMat]
      rw [hR2, add_zero, Finset.sum_eq_single j]
      · simp [directSumMat, sl2H]
      · intro x _ hxj
        simp [directSumMat, sl2H, hxj]
      · intro habs
        exact False.elim (habs (Finset.mem_univ _))
    rw [hR]
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, cgMat_zero_inl]
      split_ifs with hmj
      · have hcast : (m.val : ℝ) = (j.val : ℝ) := by exact_mod_cast hmj
        rw [hcast]
        push_cast
        ring
      · ring
    · simp only [Fin.mk_one, Fin.isValue, cgMat_one_inl]
      split_ifs with hmj
      · have hcast : (m.val : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast hmj
        have hcoef :
            ((d + 1 : ℕ) : ℝ) - 2 * (m.val : ℝ) + ((1 : ℝ) - 2 * (1 : ℝ)) =
            ((d + 2 : ℕ) : ℝ) - 2 * (j.val : ℝ) := by
          push_cast
          linarith
        push_cast at hcoef ⊢
        rw [hcoef, mul_comm]
      · ring
  | inr j =>
    have hR :
        (∑ x : Fin (d + 3), cgMat d (m, b) (Sum.inl x) *
          directSumMat (sl2H (d + 2)) (sl2H d) (Sum.inl x) (Sum.inr j)) +
        (∑ x : Fin (d + 1), cgMat d (m, b) (Sum.inr x) *
          directSumMat (sl2H (d + 2)) (sl2H d) (Sum.inr x) (Sum.inr j)) =
        cgMat d (m, b) (Sum.inr j) * ((d : ℝ) - 2 * (j.val : ℝ)) := by
      have hR1 :
          (∑ x : Fin (d + 3), cgMat d (m, b) (Sum.inl x) *
            directSumMat (sl2H (d + 2)) (sl2H d) (Sum.inl x) (Sum.inr j)) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [directSumMat]
      rw [hR1, zero_add, Finset.sum_eq_single j]
      · simp [directSumMat, sl2H]
      · intro x _ hxj
        simp [directSumMat, sl2H, hxj]
      · intro habs
        exact False.elim (habs (Finset.mem_univ _))
    rw [hR]
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, cgMat_zero_inr]
      split_ifs with hmj
      · have hcast : (m.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hmj
        rw [hcast]
        push_cast
        ring
      · ring
    · simp only [Fin.mk_one, Fin.isValue, cgMat_one_inr]
      split_ifs with hmj
      · have hcast : (m.val : ℝ) = (j.val : ℝ) := by exact_mod_cast hmj
        rw [hcast]
        push_cast
        ring
      · ring

private lemma sl2E_one_apply (b b' : Fin 2) :
    sl2E 1 b b' = if b.val = 0 ∧ b'.val = 1 then 1 else 0 := by
  fin_cases b <;> fin_cases b' <;> simp [sl2E]
  norm_num

private lemma tensorAdd_sl2E_mul_cgMat_apply (d : ℕ) (m : Fin (d + 2)) (b : Fin 2)
    (y : Fin (d + 3) ⊕ Fin (d + 1)) :
    (tensorAdd (sl2E (d + 1)) (sl2E 1) * cgMat d) (m, b) y =
      (if h : m.val + 1 < d + 2 then
        Real.sqrt (((m.val + 1 : ℕ) : ℝ) * ((d + 1 - m.val : ℕ) : ℝ)) *
          cgMat d (⟨m.val + 1, h⟩, b) y
      else 0) +
      (if b.val = 0 then cgMat d (m, (1 : Fin 2)) y else 0) := by
  rw [Matrix.mul_apply, sum_prod_fin2]
  simp only [tensorAdd, Matrix.of_apply, sl2E_one_apply]
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, Fin.val_one,
      ↓reduceIte, zero_ne_one, and_false, and_true, ite_self, add_zero, zero_add]
    have h0 :
        (∑ m' : Fin (d + 2), sl2E (d + 1) m m' * cgMat d (m', (0 : Fin 2)) y) =
        if h : m.val + 1 < d + 2 then
          Real.sqrt (((m.val + 1 : ℕ) : ℝ) * ((d + 1 - m.val : ℕ) : ℝ)) *
            cgMat d (⟨m.val + 1, h⟩, (0 : Fin 2)) y
        else 0 := by
      simp only [sl2E, Matrix.of_apply, ite_mul, zero_mul]
      have hcomm :
          (∑ m' : Fin (d + 2),
            if m.val + 1 = m'.val then
              Real.sqrt ((m'.val : ℝ) * ((d + 1 + 1 - m'.val : ℕ) : ℝ)) *
                cgMat d (m', (0 : Fin 2)) y
            else 0) =
          ∑ m' : Fin (d + 2),
            if m'.val = m.val + 1 then
              Real.sqrt ((m'.val : ℝ) * ((d + 1 + 1 - m'.val : ℕ) : ℝ)) *
                cgMat d (m', (0 : Fin 2)) y
            else 0 := by
        apply Finset.sum_congr rfl
        intro m' _
        simp only [eq_comm]
      rw [hcomm, sum_fin_ite_val]
      split_ifs with hlt
      · have hsub : d + 1 + 1 - (m.val + 1) = d + 1 - m.val := by omega
        simp [hsub]
      · rfl
    have h1 :
        (∑ m' : Fin (d + 2),
          (if m = m' then (1 : ℝ) else 0) * cgMat d (m', (1 : Fin 2)) y) =
        cgMat d (m, (1 : Fin 2)) y := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'
        have hne : m ≠ m' := fun h => hm' h.symm
        simp [hne]
      · intro habs
        exact False.elim (habs (Finset.mem_univ _))
    rw [h0, h1]
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, Fin.val_zero,
      one_ne_zero, false_and, ↓reduceIte, ite_self, zero_add, add_zero,
      zero_mul, Finset.sum_const_zero]
    simp only [sl2E, Matrix.of_apply, ite_mul, zero_mul]
    have hcomm :
        (∑ m' : Fin (d + 2),
          if m.val + 1 = m'.val then
            Real.sqrt ((m'.val : ℝ) * ((d + 1 + 1 - m'.val : ℕ) : ℝ)) *
              cgMat d (m', (1 : Fin 2)) y
          else 0) =
        ∑ m' : Fin (d + 2),
          if m'.val = m.val + 1 then
            Real.sqrt ((m'.val : ℝ) * ((d + 1 + 1 - m'.val : ℕ) : ℝ)) *
              cgMat d (m', (1 : Fin 2)) y
          else 0 := by
      apply Finset.sum_congr rfl
      intro m' _
      simp only [eq_comm]
    rw [hcomm, sum_fin_ite_val]
    split_ifs with hlt
    · have hsub : d + 1 + 1 - (m.val + 1) = d + 1 - m.val := by omega
      simp [hsub]
    · rfl

private lemma cgMat_mul_directSumMat_sl2E_apply (d : ℕ) (m : Fin (d + 2)) (b : Fin 2)
    (y : Fin (d + 3) ⊕ Fin (d + 1)) :
    (cgMat d * directSumMat (sl2E (d + 2)) (sl2E d)) (m, b) y =
      match y with
      | Sum.inl j =>
        if h : 1 ≤ j.val then
          cgMat d (m, b) (Sum.inl ⟨j.val - 1, by omega⟩) *
            Real.sqrt ((j.val : ℝ) * ((d + 3 - j.val : ℕ) : ℝ))
        else 0
      | Sum.inr j =>
        if h : 1 ≤ j.val then
          cgMat d (m, b) (Sum.inr ⟨j.val - 1, by omega⟩) *
            Real.sqrt ((j.val : ℝ) * ((d + 1 - j.val : ℕ) : ℝ))
        else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases y with
  | inl j =>
    have hR2 :
        (∑ x : Fin (d + 1), cgMat d (m, b) (Sum.inr x) *
          directSumMat (sl2E (d + 2)) (sl2E d) (Sum.inr x) (Sum.inl j)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [directSumMat]
    rw [hR2, add_zero]
    simp only [directSumMat, sl2E, Matrix.of_apply, mul_ite, mul_zero]
    rw [sum_fin_ite_val_add_one]
    split_ifs with h1 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  | inr j =>
    have hR1 :
        (∑ x : Fin (d + 3), cgMat d (m, b) (Sum.inl x) *
          directSumMat (sl2E (d + 2)) (sl2E d) (Sum.inl x) (Sum.inr j)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [directSumMat]
    rw [hR1, zero_add]
    simp only [directSumMat, sl2E, Matrix.of_apply, mul_ite, mul_zero]
    rw [sum_fin_ite_val_add_one]
    split_ifs with h1 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl

private lemma sqrt_mul_sqrt_div (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) * Real.sqrt (b / c) = b * Real.sqrt (a / c) := by
  rw [Real.sqrt_mul ha b, Real.sqrt_div hb c, Real.sqrt_div ha c]
  have hb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  calc
    Real.sqrt a * Real.sqrt b * (Real.sqrt b / Real.sqrt c)
        = (Real.sqrt b * Real.sqrt b) * (Real.sqrt a / Real.sqrt c) := by ring
    _ = b * (Real.sqrt a / Real.sqrt c) := by rw [hb2]

private lemma sqrt_mul_sqrt_div_comm (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Real.sqrt (a * b) * Real.sqrt (c / d) = Real.sqrt (a / d) * Real.sqrt (c * b) := by
  rw [Real.sqrt_mul ha b, Real.sqrt_div hc d, Real.sqrt_div ha d, Real.sqrt_mul hc b]
  ring

private lemma tensorAdd_sl2E_mul_cgMat (d : ℕ) :
    tensorAdd (sl2E (d + 1)) (sl2E 1) * cgMat d =
      cgMat d * directSumMat (sl2E (d + 2)) (sl2E d) := by
  ext ⟨m, b⟩ y
  rw [tensorAdd_sl2E_mul_cgMat_apply, cgMat_mul_directSumMat_sl2E_apply]
  cases y with
  | inl j =>
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, cgMat_zero_inl, cgMat_one_inl]
      by_cases hmj : m.val + 1 = j.val
      · have hj1 : 1 ≤ j.val := by omega
        have hm_eq : m.val = j.val - 1 := by omega
        rw [dif_pos hj1, if_pos hmj, if_pos hm_eq]
        have hsub1 : d + 2 - (j.val - 1) = d + 3 - j.val := by omega
        rw [hsub1]
        have hR :
            Real.sqrt (((d + 3 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
              Real.sqrt ((j.val : ℝ) * ((d + 3 - j.val : ℕ) : ℝ)) =
            ((d + 3 - j.val : ℕ) : ℝ) * Real.sqrt ((j.val : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
          rw [mul_comm]
          exact sqrt_mul_sqrt_div _ _ _ (by positivity) (by positivity)
        rw [hR]
        by_cases hlt : m.val + 1 < d + 2
        · rw [dif_pos hlt, if_pos hmj]
          have hsub2 : d + 1 - m.val = d + 2 - j.val := by omega
          have hcast_j : ((m.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by exact_mod_cast hmj
          rw [hsub2, hcast_j]
          rw [sqrt_mul_sqrt_div _ _ _ (by positivity) (by positivity)]
          have hnat : (d + 2 - j.val) + 1 = d + 3 - j.val := by omega
          have hcast : ((d + 2 - j.val : ℕ) : ℝ) + 1 = ((d + 3 - j.val : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [← hcast]
          ring
        · rw [dif_neg hlt, zero_add]
          have hsub3 : d + 3 - j.val = 1 := by omega
          rw [hsub3]
          simp
      · rw [if_neg hmj, add_zero]
        by_cases hlt : m.val + 1 < d + 2
        · rw [dif_pos hlt, if_neg hmj, mul_zero]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
        · rw [dif_neg hlt]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, add_zero, cgMat_one_inl]
      by_cases hmj : m.val + 2 = j.val
      · have hlt : m.val + 1 < d + 2 := by omega
        have hj1 : 1 ≤ j.val := by omega
        have hm1 : m.val + 1 = j.val - 1 := by omega
        rw [dif_pos hlt, if_pos hmj, dif_pos hj1, if_pos hm1]
        have hsub : d + 1 - m.val = d + 3 - j.val := by omega
        have hcast : ((m.val + 1 : ℕ) : ℝ) = ((j.val - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
        rw [hsub, hcast]
        exact sqrt_mul_sqrt_div_comm _ _ _ _ (by positivity) (by positivity)
      · by_cases hlt : m.val + 1 < d + 2
        · rw [dif_pos hlt, if_neg (by omega), mul_zero]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
        · rw [dif_neg hlt]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
  | inr j =>
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, cgMat_zero_inr, cgMat_one_inr]
      by_cases hmj : m.val = j.val
      · have hlt : m.val + 1 < d + 2 := by omega
        have hmj1 : m.val + 1 = j.val + 1 := by omega
        rw [dif_pos hlt, if_pos hmj1, if_pos hmj, mul_neg]
        have hsub : d + 1 - m.val = d + 1 - j.val := by omega
        have hcast : ((m.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast hmj1
        rw [hsub, hcast]
        have hL1 :
            Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((d + 1 - j.val : ℕ) : ℝ)) *
              Real.sqrt (((j.val + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) =
            ((j.val + 1 : ℕ) : ℝ) *
              Real.sqrt (((d + 1 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
          rw [mul_comm (((j.val + 1 : ℕ) : ℝ))]
          exact sqrt_mul_sqrt_div _ _ _ (by positivity) (by positivity)
        rw [hL1]
        by_cases hj1 : 1 ≤ j.val
        · have hmeq : m.val = j.val - 1 + 1 := by omega
          rw [dif_pos hj1, if_pos hmeq, neg_mul]
          have hsubj : j.val - 1 + 1 = j.val := by omega
          rw [hsubj]
          have hR :
              Real.sqrt ((j.val : ℝ) / ((d + 2 : ℕ) : ℝ)) *
                Real.sqrt ((j.val : ℝ) * ((d + 1 - j.val : ℕ) : ℝ)) =
              (j.val : ℝ) * Real.sqrt (((d + 1 - j.val : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
            rw [mul_comm, mul_comm (j.val : ℝ)]
            exact sqrt_mul_sqrt_div _ _ _ (by positivity) (by positivity)
          rw [hR]
          push_cast
          ring
        · rw [dif_neg hj1]
          have hj0 : j.val = 0 := by omega
          simp [hj0]
      · rw [if_neg hmj, add_zero]
        by_cases hlt : m.val + 1 < d + 2
        · rw [dif_pos hlt, if_neg (by omega), mul_zero]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
        · rw [dif_neg hlt]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, add_zero, cgMat_one_inr]
      by_cases hmj : m.val + 1 = j.val
      · have hlt : m.val + 1 < d + 2 := by omega
        have hj1 : 1 ≤ j.val := by omega
        have hm_eq : m.val = j.val - 1 := by omega
        rw [dif_pos hlt, if_pos hmj, dif_pos hj1, if_pos hm_eq]
        have hsub1 : d + 1 - m.val = d + 2 - j.val := by omega
        have hsub2 : d + 1 - (j.val - 1) = d + 2 - j.val := by omega
        have hcast : ((m.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by exact_mod_cast hmj
        rw [hsub1, hsub2, hcast, mul_comm (j.val : ℝ) ((d + 2 - j.val : ℕ) : ℝ)]
        rw [sqrt_mul_sqrt_div_comm _ _ _ _ (by positivity) (by positivity)]
        rw [mul_comm (j.val : ℝ)]
      · by_cases hlt : m.val + 1 < d + 2
        · rw [dif_pos hlt, if_neg hmj, mul_zero]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]
        · rw [dif_neg hlt]
          by_cases hj1 : 1 ≤ j.val
          · rw [dif_pos hj1, if_neg (by omega), zero_mul]
          · rw [dif_neg hj1]

private lemma tensorAdd_transpose {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    (tensorAdd A B)ᵀ = tensorAdd Aᵀ Bᵀ := by
  ext p q
  simp only [Matrix.transpose_apply, tensorAdd, Matrix.of_apply, eq_comm]

private lemma directSumMat_transpose {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    (directSumMat A B)ᵀ = directSumMat Aᵀ Bᵀ := by
  ext x y
  cases x <;> cases y <;> simp [directSumMat]

theorem su2_schur_weyl_dimension_and_clebsch_gordan :
    (∀ n : ℕ,
      ∑ j ∈ Finset.range (n / 2 + 1),
        (n - 2 * j + 1) * (Nat.choose n j - if j = 0 then 0 else Nat.choose n (j - 1)) = 2 ^ n) ∧
    (∀ d : ℕ,
      ∃ C : Matrix (Fin (d + 2) × Fin 2) (Fin (d + 3) ⊕ Fin (d + 1)) ℝ,
        Cᵀ * C = 1 ∧ C * Cᵀ = 1 ∧
        Cᵀ * tensorAdd (sl2H (d + 1)) (sl2H 1) * C =
          directSumMat (sl2H (d + 2)) (sl2H d) ∧
        Cᵀ * tensorAdd (sl2E (d + 1)) (sl2E 1) * C =
          directSumMat (sl2E (d + 2)) (sl2E d) ∧
        Cᵀ * tensorAdd (sl2F (d + 1)) (sl2F 1) * C =
          directSumMat (sl2F (d + 2)) (sl2F d)) := by
  refine ⟨su2_schur_weyl_dimension, ?_⟩
  intro d
  have hE :
      (cgMat d)ᵀ * tensorAdd (sl2E (d + 1)) (sl2E 1) * cgMat d =
        directSumMat (sl2E (d + 2)) (sl2E d) := by
    calc
      (cgMat d)ᵀ * tensorAdd (sl2E (d + 1)) (sl2E 1) * cgMat d
          = (cgMat d)ᵀ * (tensorAdd (sl2E (d + 1)) (sl2E 1) * cgMat d) := by
            rw [Matrix.mul_assoc]
      _ = (cgMat d)ᵀ * (cgMat d * directSumMat (sl2E (d + 2)) (sl2E d)) := by
            rw [tensorAdd_sl2E_mul_cgMat]
      _ = ((cgMat d)ᵀ * cgMat d) * directSumMat (sl2E (d + 2)) (sl2E d) := by
            rw [Matrix.mul_assoc]
      _ = directSumMat (sl2E (d + 2)) (sl2E d) := by
            rw [cgMat_transpose_mul_self, Matrix.one_mul]
  refine ⟨cgMat d, cgMat_transpose_mul_self d, cgMat_mul_transpose d, ?_, hE, ?_⟩
  · calc
      (cgMat d)ᵀ * tensorAdd (sl2H (d + 1)) (sl2H 1) * cgMat d
          = (cgMat d)ᵀ * (tensorAdd (sl2H (d + 1)) (sl2H 1) * cgMat d) := by
            rw [Matrix.mul_assoc]
      _ = (cgMat d)ᵀ * (cgMat d * directSumMat (sl2H (d + 2)) (sl2H d)) := by
            rw [tensorAdd_sl2H_mul_cgMat]
      _ = ((cgMat d)ᵀ * cgMat d) * directSumMat (sl2H (d + 2)) (sl2H d) := by
            rw [Matrix.mul_assoc]
      _ = directSumMat (sl2H (d + 2)) (sl2H d) := by
            rw [cgMat_transpose_mul_self, Matrix.one_mul]
  · have hT := congrArg Matrix.transpose hE
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      tensorAdd_transpose, directSumMat_transpose, Matrix.mul_assoc] at hT
    simpa only [sl2F, Matrix.mul_assoc] using hT

end OMA.S_mo_72976.Part8

end Part8Section

theorem OMA.solution : type_of% @OMA.S_mo_72976.main := by
  exact ⟨OMA.S_mo_72976.Part1.schur_weyl_commutation_foundations,
         OMA.S_mo_72976.Part2.jucys_murphy_commuting_algebra,
         OMA.S_mo_72976.Part3.schur_weyl_n2_explicit,
         OMA.S_mo_72976.Part4.schur_weyl_32_orthogonal_and_sn,
         OMA.S_mo_72976.Part5.schur_weyl_32_gl2_intertwining,
         OMA.S_mo_72976.Part6.young_projectors_n3_all_k,
         OMA.S_mo_72976.Part7.general_sym_alt_projectors,
         OMA.S_mo_72976.Part8.su2_schur_weyl_dimension_and_clebsch_gordan⟩

import OMAStatements.S_mo_19982
import Mathlib

open scoped Matrix
open MvPolynomial

namespace OMA.MO19982Helper

private lemma det_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    M.det.natAbs ≤ ∑ σ : Equiv.Perm ι, ∏ i : ι, (M (σ i) i).natAbs ∧
    (∑ σ : Equiv.Perm ι, ∏ i : ι, (M (σ i) i).natAbs) ≤
      ∏ i : ι, ∑ j : ι, (M j i).natAbs := by
  classical
  constructor
  · rw [Matrix.det_apply']
    refine (Int.natAbs_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
    exact map_prod Int.natAbsHom (fun i => M (σ i) i) Finset.univ
  · rw [Fintype.prod_sum]
    let f : (ι → ι) → ℕ := fun g => ∏ i, (M (g i) i).natAbs
    let e : Equiv.Perm ι → (ι → ι) := fun σ => σ
    have h : Function.Injective e := fun _ _ he => Equiv.ext (congrFun he)
    have hle : ∑ g ∈ Finset.univ.image e, f g ≤ ∑ g, f g :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_image h.injOn] at hle
    exact hle

private abbrev Exp := Fin 3 →₀ ℕ

private abbrev Monom (k : ℕ) := {m : Exp // m 0 + m 1 + m 2 = k}

private noncomputable def monomEquiv (k : ℕ) :
    Monom k ≃ Σ a : Fin (k + 1), Fin (k + 1 - a.1) where
  toFun m := ⟨⟨m.1 0, by have := m.2; omega⟩, ⟨m.1 1, by dsimp; have := m.2; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.1.1, p.2.1, k - p.1.1 - p.2.1], by
      simp
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
    have := m.2
    omega
  right_inv p := by
    ext <;> simp

private noncomputable instance (k : ℕ) : Fintype (Monom k) :=
  Fintype.ofEquiv _ (monomEquiv k).symm

private lemma card_monom (k : ℕ) : Fintype.card (Monom k) = (k + 2).choose 2 := by
  rw [Fintype.card_congr (monomEquiv k), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    simpa using (Nat.choose_succ_succ (k + 2) 1).symm

private lemma deriv_degree {d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    (v : Fin 3) (k : Exp) (hk : k ∈ (pderiv v F).support) :
    k + Finsupp.single v 1 ∈ F.support ∧ k 0 + k 1 + k 2 = d - 1 ∧ k v + 1 ≤ d := by
  rw [mem_support_iff, coeff_pderiv] at hk
  have hm := mem_support_iff.mpr (left_ne_zero_of_mul hk)
  have he := hF _ hm
  refine ⟨hm, ?_⟩
  fin_cases v <;> simp at he ⊢ <;> omega

private lemma minor {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Row]
    (M : Matrix Row Col ℤ)
    (hspan : Submodule.span ℚ (Set.range (M.map (Int.castRingHom ℚ)).col) = ⊤) :
    ∃ j : Row → Col, (M.submatrix id j).det ≠ 0 := by
  classical
  let A := M.map (Int.castRingHom ℚ)
  obtain ⟨s, f, hf, hsp, hli⟩ := exists_linearIndependent' ℚ A.col
  let := Fintype.ofInjective f hf
  have hb : Module.Basis s ℚ (Row → ℚ) := Module.Basis.mk hli (by
    rw [← hspan]
    exact hsp.ge)
  have hcard : Fintype.card s = Fintype.card Row := by
    rw [← Module.finrank_eq_card_basis hb, Module.finrank_pi]
  let e := Fintype.equivOfCardEq hcard.symm
  let j : Row → Col := fun r => f (e r)
  refine ⟨j, ?_⟩
  have hli' : LinearIndependent ℚ (A.submatrix id j).col := hli.comp e e.injective
  have hu := Matrix.linearIndependent_cols_iff_isUnit.mp hli'
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  intro hz
  apply hn
  exact ((Int.castRingHom ℚ).map_det (M.submatrix id j)).symm.trans (by rw [hz, map_zero])

private noncomputable def shift (F : MvPolynomial (Fin 3) ℤ) (v : Fin 3) (n : Exp) :=
  monomial n 1 * pderiv v F

private lemma shift_mem {F : MvPolynomial (Fin 3) ℤ} {v : Fin 3} {n m : Exp}
    (hm : m ∈ (shift F v n).support) :
    n ≤ m ∧ m - n ∈ (pderiv v F).support := by
  rw [mem_support_iff, shift, coeff_monomial_mul'] at hm
  split_ifs at hm with h
  · rw [one_mul] at hm
    exact ⟨h, mem_support_iff.mpr hm⟩
  · exact (hm rfl).elim

private lemma shift_degree {d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    {v : Fin 3} {n m : Exp} (hm : m ∈ (shift F v n).support) :
    m 0 + m 1 + m 2 = n 0 + n 1 + n 2 + (d - 1) := by
  obtain ⟨hle, hk⟩ := shift_mem hm
  have he := (deriv_degree hF v _ hk).2.1
  have hm' := tsub_add_cancel_of_le hle
  conv_lhs => rw [← hm']
  simp only [Finsupp.add_apply]
  omega

private lemma sum_degree {D : ℕ} {P : MvPolynomial (Fin 3) ℤ}
    (hP : ∀ m ∈ P.support, m 0 + m 1 + m 2 = D)
    {R : Type} [AddCommMonoid R] (f : Exp → R) (hf : ∀ m, P.coeff m = 0 → f m = 0) :
    ∑ r : Monom D, f r.1 = ∑ m ∈ P.support, f m := by
  let e : Monom D → Exp := Subtype.val
  have hi : Function.Injective e := Subtype.val_injective
  have hs : P.support ⊆ Finset.univ.image e := by
    intro m hm
    exact Finset.mem_image.mpr ⟨⟨m, hP m hm⟩, Finset.mem_univ _, rfl⟩
  have he := Finset.sum_subset (f := f) hs (fun m _ h => hf m (notMem_support_iff.mp h))
  rw [Finset.sum_image hi.injOn] at he
  exact he.symm

private lemma col_bound {d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) (v : Fin 3) (n : Exp) :
    ∑ m ∈ (shift F v n).support, ((shift F v n).coeff m).natAbs ≤
      d * ∑ m ∈ F.support, (F.coeff m).natAbs := by
  let S := (shift F v n).support
  let e : Exp → Exp := fun m => m - n + Finsupp.single v 1
  have hi : Set.InjOn e ↑S := by
    intro a ha b hb hab
    have he : a - n = b - n := add_right_cancel hab
    simpa only [tsub_add_cancel_of_le (shift_mem ha).1, tsub_add_cancel_of_le (shift_mem hb).1]
      using congrArg (· + n) he
  have hs : S.image e ⊆ F.support := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact (deriv_degree hF v _ (shift_mem ha).2).1
  calc
    _ ≤ ∑ m ∈ S, d * (F.coeff (e m)).natAbs := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hle, hk⟩ := shift_mem hm
      rw [shift, coeff_monomial_mul', if_pos hle, one_mul, coeff_pderiv, Int.natAbs_mul,
        mul_comm d]
      have h := (deriv_degree hF v _ hk).2.2
      apply Nat.mul_le_mul_left
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
      exact h
    _ = d * ∑ m ∈ S.image e, (F.coeff m).natAbs := by
      rw [Finset.sum_image hi, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hs)

private noncomputable def project (D : ℕ) :
    MvPolynomial (Fin 3) ℚ →ₗ[ℚ] (Monom D → ℚ) where
  toFun P r := P.coeff r.1
  map_add' P Q := by ext r; exact coeff_add _ _ _
  map_smul' a P := by ext r; exact coeff_smul _ _ _

private noncomputable def macaulay (F : MvPolynomial (Fin 3) ℤ) (D E : ℕ) :
    Matrix (Monom D) (Fin 3 × Monom E) ℤ :=
  Matrix.of fun r c => (shift F c.1 c.2.1).coeff r.1

private lemma product_mem {d D E : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    (hE : E + (d - 1) = D) (v : Fin 3) (Q : MvPolynomial (Fin 3) ℚ) :
    project D (Q * (pderiv v F).map (Int.castRingHom ℚ)) ∈
      Submodule.span ℚ (Set.range ((macaulay F D E).map (Int.castRingHom ℚ)).col) := by
  let S := Submodule.span ℚ (Set.range ((macaulay F D E).map (Int.castRingHom ℚ)).col)
  rw [Q.as_sum, Finset.sum_mul, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hmul : monomial n (Q.coeff n) * (pderiv v F).map (Int.castRingHom ℚ) =
      Q.coeff n • (shift F v n).map (Int.castRingHom ℚ) := by
    rw [shift, map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc,
      C_mul_monomial, mul_one]
  rw [hmul, map_smul]
  apply S.smul_mem
  by_cases hn : n 0 + n 1 + n 2 = E
  · apply Submodule.subset_span
    refine ⟨(v, ⟨n, hn⟩), ?_⟩
    funext r
    exact (coeff_map (Int.castRingHom ℚ) (shift F v n) r.1).symm
  · suffices project D ((shift F v n).map (Int.castRingHom ℚ)) = 0 by
      rw [this]
      exact S.zero_mem
    funext r
    change coeff r.1 ((shift F v n).map (Int.castRingHom ℚ)) = 0
    have hz : r.1 ∉ (shift F v n).support := by
      intro hm
      have := shift_degree hF hm
      have := r.2
      omega
    rw [coeff_map, notMem_support_iff.mp hz, map_zero]

private lemma span_top {d D E : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    (hE : E + (d - 1) = D)
    (hgen : ∀ g : MvPolynomial (Fin 3) ℚ,
        (∀ m ∈ g.support, m 0 + m 1 + m 2 = D) →
        ∃ A B C : MvPolynomial (Fin 3) ℚ,
          g = A * (pderiv 0 F).map (Int.castRingHom ℚ) +
              B * (pderiv 1 F).map (Int.castRingHom ℚ) +
              C * (pderiv 2 F).map (Int.castRingHom ℚ)) :
    Submodule.span ℚ (Set.range ((macaulay F D E).map (Int.castRingHom ℚ)).col) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro y _
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun r _ => ?_
  let g := monomial r.1 (y r)
  have hg : ∀ m ∈ g.support, m 0 + m 1 + m 2 = D := by
    intro m hm
    have h : m = r.1 := Finset.mem_singleton.mp (support_monomial_subset hm)
    rw [h]
    exact r.2
  obtain ⟨A, B, C, he⟩ := hgen g hg
  have hp : Pi.single r (y r) = project D g := by
    funext s
    change (Pi.single r (y r) : Monom D → ℚ) s = coeff s.1 (monomial r.1 (y r))
    rw [Pi.single_apply, coeff_monomial]
    simp [Subtype.ext_iff, eq_comm]
  rw [hp, he, map_add, map_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (product_mem hF hE 0 A)
    (product_mem hF hE 1 B)) (product_mem hF hE 2 C)

private lemma shifted_homogeneous {d D E : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    (hE : E + (d - 1) = D) (c : Fin 3 × Monom E) :
    ∀ m ∈ (shift F c.1 c.2.1).support, m 0 + m 1 + m 2 = D := by
  intro m hm
  rw [shift_degree hF hm, c.2.2, hE]

private lemma bad_det {d D E : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    (hE : E + (d - 1) = D) (j : Monom D → Fin 3 × Monom E)
    (p : ℕ) {K : Type} [Field K] [CharP K p] (x : Fin 3 → K) (hx : x ≠ 0)
    (hgrad : ∀ v : Fin 3, eval x ((pderiv v F).map (Int.castRingHom K)) = 0) :
    (p : ℤ) ∣ ((macaulay F D E).submatrix id j).det := by
  let M := (macaulay F D E).submatrix id j
  let φ := Int.castRingHom K
  rw [← CharP.intCast_eq_zero_iff K p]
  change φ M.det = 0
  rw [RingHom.map_det]
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  let w : Exp → K := fun m => ∏ i ∈ m.support, x i ^ m i
  refine ⟨fun r => w r.1, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    let r : Monom D := ⟨Finsupp.single i D, by fin_cases i <;> simp⟩
    intro hz
    have hw : w r.1 = 0 := congrFun hz r
    change (Finsupp.single i D).prod (fun t a => x t ^ a) = 0 at hw
    rw [Finsupp.prod_single_index (h := fun t (a : ℕ) => x t ^ a) (pow_zero (x i))] at hw
    exact pow_ne_zero D hi hw
  · funext c
    let P := shift F (j c).1 (j c).2.1
    change ∑ r : Monom D, w r.1 * φ (P.coeff r.1) = 0
    have he : eval₂ φ x P = 0 := by
      rw [eval₂_eq_eval_map]
      unfold P shift
      rw [map_mul, map_mul, hgrad, mul_zero]
    rw [eval₂_eq] at he
    rw [sum_degree (shifted_homogeneous hF hE (j c))
      (fun m => w m * φ (P.coeff m)) (by intro m hm; simp [P, hm])]
    exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans he

private lemma prime_bound {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hp : (p : ℤ) ∣ a) :
    p ≤ a.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr hp)

end OMA.MO19982Helper

open OMA.MO19982Helper

theorem OMA.solution : type_of% @OMA.S_mo_19982.main := by
  constructor
  · intro d D F hF hdD hgen
    let E := D - (d - 1)
    have hE : E + (d - 1) = D := Nat.sub_add_cancel hdD
    obtain ⟨j, hj⟩ := minor (macaulay F D E) (span_top hF hE hgen)
    let M := (macaulay F D E).submatrix id j
    let b := d * ∑ m ∈ F.support, (F.coeff m).natAbs
    have hb : M.det.natAbs ≤ b ^ ((D + 2).choose 2) := by
      obtain ⟨h₁, h₂⟩ := det_bounds M
      refine (h₁.trans h₂).trans ?_
      calc
        _ ≤ ∏ _c : Monom D, b := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun c _ => ?_
          let P := shift F (j c).1 (j c).2.1
          change ∑ r : Monom D, (P.coeff r.1).natAbs ≤ b
          rw [sum_degree (shifted_homogeneous hF hE (j c))
            (fun m => (P.coeff m).natAbs) (by intro m hm; simp [P, hm])]
          exact col_bound hF _ _
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, card_monom]
    refine ⟨M.det, hj, hb, ?_⟩
    intro p _ K _ _ x hx hgrad
    have hp := bad_det hF hE j p x hx hgrad
    exact ⟨hp, (prime_bound hj hp).trans hb⟩
  · intro n M p hdet hdvd
    exact ⟨prime_bound hdet hdvd, det_bounds M⟩

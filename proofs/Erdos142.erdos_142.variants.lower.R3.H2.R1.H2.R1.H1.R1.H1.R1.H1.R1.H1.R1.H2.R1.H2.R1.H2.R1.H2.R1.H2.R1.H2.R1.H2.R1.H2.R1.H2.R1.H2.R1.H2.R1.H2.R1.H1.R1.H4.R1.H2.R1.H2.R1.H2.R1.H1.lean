import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.S31m
open Real MvPolynomial
open scoped BigOperators NNReal

theorem tri_unique (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (z z' : Fin d → ℤ)
    (hz : φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))) ≠ 0)
    (hz' : φ (fun i => (z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))) ≠ 0) : z = z' := by
  have key : ∀ m : ℕ, ∀ i : Fin d, i.val < m → z i = z' i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      have pre : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
          (fun j : Fin i.val => z' (j.castLE i.isLt.le)) := by
        funext j
        apply ih
        have := j.isLt
        simp only [Fin.val_castLE]
        omega
      have h1 : |(z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz i
      have h2 : |(z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz' i
      rw [pre] at h1
      rw [abs_le] at h1 h2
      have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
      have h5 := Int.abs_lt_one_iff.mp h4
      omega
  funext i
  exact key (i.val + 1) i (Nat.lt_succ_self _)


theorem tri_summable (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) :
    Summable (fun z : Fin d → ℤ => ‖φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le)))‖) := by
  apply summable_of_hasFiniteSupport
  apply Set.Subsingleton.finite
  intro z hz z' hz'
  rw [Function.mem_support, norm_ne_zero_iff] at hz hz'
  exact tri_unique d Pf φ hs z z' hz hz'

section
variable {d1 d2 : ℕ} (w1 : Fin d1 → ℕ) (w2 : Fin d2 → ℕ)

/-- sorting key on the disjoint union of the two families of slots -/
def key : Fin d1 ⊕ Fin d2 → ℕ ×ₗ ℕ :=
  Sum.elim (fun i => toLex (w1 i, i.val)) (fun j => toLex (w2 j, d1 + j.val))

theorem key_inj : Function.Injective (key w1 w2) := by
  rintro (i | j) (i' | j') h
  · have := congrArg (fun x => (ofLex x).2) h
    simp only [key, Sum.elim_inl, ofLex_toLex] at this
    exact congrArg Sum.inl (Fin.ext this)
  · have := congrArg (fun x => (ofLex x).2) h
    simp only [key, Sum.elim_inl, Sum.elim_inr, ofLex_toLex] at this
    have := i.isLt
    omega
  · have := congrArg (fun x => (ofLex x).2) h
    simp only [key, Sum.elim_inl, Sum.elim_inr, ofLex_toLex] at this
    have := i'.isLt
    omega
  · have := congrArg (fun x => (ofLex x).2) h
    simp only [key, Sum.elim_inr, ofLex_toLex] at this
    exact congrArg Sum.inr (Fin.ext (by omega))

end


set_option maxHeartbeats 3200000 in
theorem chart_mul (s : ℕ) (y : ℝ)
    (d1 : ℕ) (w1 : Fin d1 → ℕ) (P1 : (i : Fin d1) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b1 : (Fin d1 → ℝ) → ℝ) (L1 : ℝ≥0) (hm1 : Monotone w1) (hw1 : ∀ i, w1 i ∈ Set.Icc 1 s)
    (hP1 : ∀ i, P1 i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w1 (j.castLE i.isLt.le))) m ≤ w1 i})
    (hb1 : ∀ z, b1 z ∈ Set.Icc (0:ℝ) 1) (hs1 : ∀ z, b1 z ≠ 0 → ∀ i, |z i| ≤ 1/4) (hl1 : LipschitzWith L1 b1)
    (hc1 : d1 + log (2 + L1) ≤ y)
    (d2 : ℕ) (w2 : Fin d2 → ℕ) (P2 : (i : Fin d2) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b2 : (Fin d2 → ℝ) → ℝ) (L2 : ℝ≥0) (hm2 : Monotone w2) (hw2 : ∀ i, w2 i ∈ Set.Icc 1 (s + 1))
    (hP2 : ∀ i, P2 i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w2 (j.castLE i.isLt.le))) m ≤ w2 i})
    (hb2 : ∀ z, b2 z ∈ Set.Icc (0:ℝ) 1) (hs2 : ∀ z, b2 z ≠ 0 → ∀ i, |z i| ≤ 1/4) (hl2 : LipschitzWith L2 b2)
    (hc2 : d2 + log (2 + L2) ≤ y) :
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Set.Icc 1 (s + 1)) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, b z ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
      d + log (2 + L) ≤ 2 * y ∧
      ∀ t : ℝ,
        (∑' z : Fin d1 → ℤ, b1 (fun i => (z i:ℝ) - aeval (Sum.elim (fun _ => t) (fun j : Fin i => (z (j.castLE i.isLt.le):ℝ))) (P1 i))) *
        (∑' z : Fin d2 → ℤ, b2 (fun i => (z i:ℝ) - aeval (Sum.elim (fun _ => t) (fun j : Fin i => (z (j.castLE i.isLt.le):ℝ))) (P2 i))) =
        ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ) - aeval (Sum.elim (fun _ => t) (fun j : Fin i => (z (j.castLE i.isLt.le):ℝ))) (P i)) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin (d1 + d2) ≃ (Fin d1 ⊕ Fin d2),
      ∀ t t', t ≤ t' ↔ key w1 w2 (e t) ≤ key w1 w2 (e t') := by
    let lo : LinearOrder (Fin d1 ⊕ Fin d2) := LinearOrder.lift' (key w1 w2) (key_inj w1 w2)
    let e0 := @Fintype.orderIsoFinOfCardEq (Fin d1 ⊕ Fin d2) lo _ (d1 + d2)
      (show Fintype.card (Fin d1 ⊕ Fin d2) = d1 + d2 by simp)
    exact ⟨e0.toEquiv, fun t t' => (e0.map_rel_iff' (a := t) (b := t')).symm⟩
  have helt : ∀ t t', t < t' ↔ key w1 w2 (e t) < key w1 w2 (e t') := by
    intro t t'
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, he, he]
  have hl_lt : ∀ i j : Fin d1, j < i → e.symm (Sum.inl j) < e.symm (Sum.inl i) := by
    intro i j hji
    rw [helt, e.apply_symm_apply, e.apply_symm_apply]
    simp only [key, Sum.elim_inl]
    rw [Prod.Lex.toLex_lt_toLex]
    rcases (hm1 hji.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hji⟩
  have hr_lt : ∀ i j : Fin d2, j < i → e.symm (Sum.inr j) < e.symm (Sum.inr i) := by
    intro i j hji
    rw [helt, e.apply_symm_apply, e.apply_symm_apply]
    simp only [key, Sum.elim_inr]
    rw [Prod.Lex.toLex_lt_toLex]
    rcases (hm2 hji.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by have : j.val < i.val := hji; omega⟩
  let w : Fin (d1 + d2) → ℕ := fun t => Sum.elim w1 w2 (e t)
  have hkey1 : ∀ a : Fin d1 ⊕ Fin d2, (ofLex (key w1 w2 a)).1 = Sum.elim w1 w2 a := by
    rintro (i | j) <;> rfl
  have hwm : Monotone w := by
    intro t t' htt
    have h1 := (he t t').mp htt
    have h2 := Prod.Lex.monotone_fst _ _ h1
    simp only [w]
    rw [← hkey1, ← hkey1]
    exact h2
  -- variable maps
  let ρ1 : (i : Fin d1) → Unit ⊕ Fin i → Unit ⊕ Fin (e.symm (Sum.inl i)) := fun i =>
    Sum.map id (fun j => ⟨(e.symm (Sum.inl (j.castLE i.isLt.le))).val,
      hl_lt i (j.castLE i.isLt.le) j.isLt⟩)
  let ρ2 : (i : Fin d2) → Unit ⊕ Fin i → Unit ⊕ Fin (e.symm (Sum.inr i)) := fun i =>
    Sum.map id (fun j => ⟨(e.symm (Sum.inr (j.castLE i.isLt.le))).val,
      hr_lt i (j.castLE i.isLt.le) j.isLt⟩)
  let Paux : (a : Fin d1 ⊕ Fin d2) → MvPolynomial (Unit ⊕ Fin (e.symm a)) ℝ := fun a =>
    match a with
    | Sum.inl i => rename (ρ1 i) (P1 i)
    | Sum.inr i => rename (ρ2 i) (P2 i)
  have hcast : ∀ t : Fin (d1 + d2), e.symm (e t) = t := fun t => e.symm_apply_apply t
  let P : (t : Fin (d1 + d2)) → MvPolynomial (Unit ⊕ Fin t) ℝ := fun t =>
    (hcast t) ▸ Paux (e t)
  have hPe : ∀ a : Fin d1 ⊕ Fin d2, P (e.symm a) = Paux a := by
    intro a
    simp only [P]
    have : e (e.symm a) = a := e.apply_symm_apply a
    generalize hcast (e.symm a) = hh
    revert hh
    rw [this]
    intro hh
    rfl
  let b : (Fin (d1 + d2) → ℝ) → ℝ := fun v =>
    b1 (fun i => v (e.symm (Sum.inl i))) * b2 (fun j => v (e.symm (Sum.inr j)))
  refine ⟨d1 + d2, w, P, b, L1 + L2, hwm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [w]
    rcases e t with i | j
    · exact ⟨(hw1 i).1, (hw1 i).2.trans (Nat.le_succ s)⟩
    · exact hw2 j
  · have hw_l : ∀ i : Fin d1, w (e.symm (Sum.inl i)) = w1 i := fun i => by simp [w]
    have hw_r : ∀ i : Fin d2, w (e.symm (Sum.inr i)) = w2 i := fun i => by simp [w]
    have key2 : ∀ a : Fin d1 ⊕ Fin d2, P (e.symm a) ∈ restrictSupport ℝ
        {m | Finsupp.weight (Sum.elim 1 (fun j : Fin (e.symm a) => w (j.castLE (e.symm a).isLt.le))) m ≤ w (e.symm a)} := by
      intro a
      rw [hPe a, mem_restrictSupport_iff]
      intro m hm
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff] at hm
      rcases a with i | i
      · obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero (ρ1 i) (P1 i) m hm
        have h0 := hP1 i
        rw [mem_restrictSupport_iff] at h0
        have h1 := h0 (Finset.mem_coe.mpr (MvPolynomial.mem_support_iff.mpr hu))
        change Finsupp.weight _ (Finsupp.mapDomain (ρ1 i) u) ≤ w (e.symm (Sum.inl i))
        rw [hw_l, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
        rw [Set.mem_setOf_eq, Finsupp.weight_apply] at h1
        refine le_of_eq_of_le (Finsupp.sum_congr fun v _ => ?_) h1
        congr 1
        rcases v with _ | j
        · rfl
        · change w _ = w1 _
          rw [← hw_l]
          congr 1
      · obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero (ρ2 i) (P2 i) m hm
        have h0 := hP2 i
        rw [mem_restrictSupport_iff] at h0
        have h1 := h0 (Finset.mem_coe.mpr (MvPolynomial.mem_support_iff.mpr hu))
        change Finsupp.weight _ (Finsupp.mapDomain (ρ2 i) u) ≤ w (e.symm (Sum.inr i))
        rw [hw_r, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
        rw [Set.mem_setOf_eq, Finsupp.weight_apply] at h1
        refine le_of_eq_of_le (Finsupp.sum_congr fun v _ => ?_) h1
        congr 1
        rcases v with _ | j
        · rfl
        · change w _ = w2 _
          rw [← hw_r]
          congr 1
    intro t
    have := key2 (e t)
    rw [hcast t] at this
    exact this
  · intro v
    exact ⟨mul_nonneg (hb1 _).1 (hb2 _).1, mul_le_one₀ (hb1 _).2 (hb2 _).1 (hb2 _).2⟩
  · intro v hv t
    have h1 := left_ne_zero_of_mul hv
    have h2 := right_ne_zero_of_mul hv
    rw [← hcast t]
    rcases e t with i | j
    · exact hs1 _ h1 i
    · exact hs2 _ h2 j
  · apply LipschitzWith.of_dist_le_mul
    intro v v'
    rw [Real.dist_eq, NNReal.coe_add]
    have g1 := hl1.dist_le_mul (fun i => v (e.symm (Sum.inl i))) (fun i => v' (e.symm (Sum.inl i)))
    have g2 := hl2.dist_le_mul (fun j => v (e.symm (Sum.inr j))) (fun j => v' (e.symm (Sum.inr j)))
    rw [Real.dist_eq] at g1 g2
    have k1 : dist (fun i : Fin d1 => v (e.symm (Sum.inl i))) (fun i => v' (e.symm (Sum.inl i))) ≤ dist v v' :=
      (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist v v' _
    have k2 : dist (fun j : Fin d2 => v (e.symm (Sum.inr j))) (fun j => v' (e.symm (Sum.inr j))) ≤ dist v v' :=
      (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist v v' _
    have q1 := hb1 (fun i => v' (e.symm (Sum.inl i)))
    have q2 := hb2 (fun j => v (e.symm (Sum.inr j)))
    have hd0 : 0 ≤ dist v v' := dist_nonneg
    have g1' := g1.trans (mul_le_mul_of_nonneg_left k1 L1.coe_nonneg)
    have g2' := g2.trans (mul_le_mul_of_nonneg_left k2 L2.coe_nonneg)
    change |b1 (fun i => v (e.symm (Sum.inl i))) * b2 (fun j => v (e.symm (Sum.inr j))) -
      b1 (fun i => v' (e.symm (Sum.inl i))) * b2 (fun j => v' (e.symm (Sum.inr j)))| ≤ _
    have e2 : b1 (fun i => v (e.symm (Sum.inl i))) * b2 (fun j => v (e.symm (Sum.inr j))) -
        b1 (fun i => v' (e.symm (Sum.inl i))) * b2 (fun j => v' (e.symm (Sum.inr j))) =
        (b1 (fun i => v (e.symm (Sum.inl i))) - b1 (fun i => v' (e.symm (Sum.inl i)))) *
          b2 (fun j => v (e.symm (Sum.inr j))) +
        b1 (fun i => v' (e.symm (Sum.inl i))) *
          (b2 (fun j => v (e.symm (Sum.inr j))) - b2 (fun j => v' (e.symm (Sum.inr j)))) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg q2.1, abs_of_nonneg q1.1]
    have t1 := mul_le_mul g1' q2.2 q2.1 (mul_nonneg L1.coe_nonneg hd0)
    have t2 := mul_le_mul q1.2 g2' (abs_nonneg _) zero_le_one
    linarith
  · have hL1 := L1.coe_nonneg
    have hL2 := L2.coe_nonneg
    have h1 : log (2 + ((L1 + L2 : ℝ≥0) : ℝ)) ≤ log (2 + (L1:ℝ)) + log (2 + (L2:ℝ)) := by
      rw [← log_mul (by linarith) (by linarith)]
      apply log_le_log (by push_cast; linarith)
      push_cast
      nlinarith
    push_cast at h1 ⊢
    linarith
  · intro t
    have hclaim : ∀ z : Fin (d1 + d2) → ℤ,
        b (fun k => (z k:ℝ) - aeval (Sum.elim (fun _ => t) (fun j : Fin k => (z (j.castLE k.isLt.le):ℝ))) (P k)) =
        b1 (fun i => ((z (e.symm (Sum.inl i)) : ℤ):ℝ) - aeval (Sum.elim (fun _ => t)
          (fun j : Fin i => ((z (e.symm (Sum.inl (j.castLE i.isLt.le))) : ℤ):ℝ))) (P1 i)) *
        b2 (fun i => ((z (e.symm (Sum.inr i)) : ℤ):ℝ) - aeval (Sum.elim (fun _ => t)
          (fun j : Fin i => ((z (e.symm (Sum.inr (j.castLE i.isLt.le))) : ℤ):ℝ))) (P2 i)) := by
      intro z
      change b1 (fun i => (z (e.symm (Sum.inl i)):ℝ) - aeval (Sum.elim (fun _ => t)
          (fun j : Fin (e.symm (Sum.inl i)) => (z (j.castLE (e.symm (Sum.inl i)).isLt.le):ℝ))) (P (e.symm (Sum.inl i)))) *
        b2 (fun i => (z (e.symm (Sum.inr i)):ℝ) - aeval (Sum.elim (fun _ => t)
          (fun j : Fin (e.symm (Sum.inr i)) => (z (j.castLE (e.symm (Sum.inr i)).isLt.le):ℝ))) (P (e.symm (Sum.inr i)))) = _
      congr 1
      · congr 1
        funext i
        congr 1
        rw [hPe (Sum.inl i)]
        change aeval _ (rename (ρ1 i) (P1 i)) = _
        rw [aeval_rename]
        congr 1
        congr 1
        funext v
        rcases v with _ | j
        · rfl
        · rfl
      · congr 1
        funext i
        congr 1
        rw [hPe (Sum.inr i)]
        change aeval _ (rename (ρ2 i) (P2 i)) = _
        rw [aeval_rename]
        congr 1
        congr 1
        funext v
        rcases v with _ | j
        · rfl
        · rfl
    let Φ : (Fin (d1 + d2) → ℤ) ≃ (Fin d1 → ℤ) × (Fin d2 → ℤ) :=
      (Equiv.arrowCongr e (Equiv.refl ℤ)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
    have s1 := tri_summable d1 (fun i zz => aeval (Sum.elim (fun _ => t) (fun j => (zz j : ℝ))) (P1 i)) b1 hs1
    have s2 := tri_summable d2 (fun i zz => aeval (Sum.elim (fun _ => t) (fun j => (zz j : ℝ))) (P2 i)) b2 hs2
    rw [tsum_mul_tsum_of_summable_norm s1 s2]
    rw [← Φ.tsum_eq]
    apply tsum_congr
    intro z
    rw [hclaim z]
    rfl

end OMA.S31m

open Real Set MvPolynomial Module OMA.S31m in
open scoped BigOperators NNReal Pointwise Finset Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1
  intro A n s y g h hg hh
  obtain ⟨d1, w1, P1, b1, L1, hm1, hw1, hP1, hb1, hs1, hl1, hc1, hv1⟩ := hg
  obtain ⟨d2, w2, P2, b2, L2, hm2, hw2, hP2, hb2, hs2, hl2, hc2, hv2⟩ := hh
  obtain ⟨d, w, P, b, L, hm, hw, hP, hb, hs, hl, hc, hv⟩ :=
    chart_mul s y d1 w1 P1 b1 L1 hm1 hw1 hP1 hb1 hs1 hl1 hc1 d2 w2 P2 b2 L2 hm2 hw2 hP2 hb2 hs2 hl2 hc2
  refine ⟨d, w, P, b, L, hm, hw, hP, hb, hs, hl, hc, ?_⟩
  intro u
  beta_reduce
  rw [hv1 u, hv2 u, ← Complex.ofReal_mul, hv (u.val : ℝ)]

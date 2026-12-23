import OMAStatements.S_mo_129573
import Mathlib

-- Credit: @pankajarm
-- Proof written from scratch: explicit L-infinity homotopy transfer via subset sums.

open scoped BigOperators


namespace OMA.S_mo_129573

theorem x346_delta_sq (A : CosimplicialDGLA) (n : ℕ) (x : A.G n) :
    cosimpDiff A (n + 1) (cosimpDiff A n x) = 0 := by
  unfold cosimpDiff
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [← Finset.sum_product']
  let f : Fin (n + 3) × Fin (n + 2) → A.G (n + 2) :=
    fun p => ((-1 : ℚ) ^ p.1.val) • ((-1 : ℚ) ^ p.2.val)  • A.coface p.1 (A.coface p.2 x)
  have hf : f = fun p => ((-1 : ℚ) ^ p.1.val) • ((-1 : ℚ) ^ p.2.val) • A.coface p.1 (A.coface p.2 x) := rfl
  show ∑ p ∈ Finset.univ ×ˢ Finset.univ, f p = 0
  have key : ∀ p ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))), p.2.val < p.1.val →
      f p = - f (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩) := by
    intro p _ h
    simp only [hf]
    rw [A.coface_coface p.2 p.1 h]
    rw [smul_smul, smul_smul, ← neg_smul]
    congr 1
    have hj : p.1.val = (p.1.val - 1) + 1 := by omega
    rw [hj, pow_succ]; simp only [Nat.add_sub_cancel]
    ring
  refine Finset.sum_involution
    (fun p _ => if h : p.2.val < p.1.val then (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
      else (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)) ?_ ?_ ?_ ?_
  · intro p hp
    by_cases h : p.2.val < p.1.val
    · simp only [h, dite_true]
      rw [key p (Finset.mem_univ _) h, neg_add_cancel]
    · simp only [h, dite_false]
      have h2 : (⟨p.2.val + 1, by omega⟩ : Fin (n + 3)).val >
          (⟨p.1.val, by omega⟩ : Fin (n + 2)).val := by simp; omega
      rw [key (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩) (Finset.mem_univ _) h2]
      have : ((⟨(⟨p.1.val, by omega⟩ : Fin (n + 2)).val, by omega⟩ : Fin (n + 3)),
          (⟨(⟨p.2.val + 1, by omega⟩ : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 2))) = p := by
        ext <;> simp
      rw [this, add_neg_cancel]
  · intro p _ hne
    by_cases h : p.2.val < p.1.val
    · simp only [h, dite_true]; intro he
      have := congrArg (fun q => q.1.val) he; simp at this; omega
    · simp only [h, dite_false]; intro he
      have := congrArg (fun q => q.1.val) he; simp at this; omega
  · intro p _; exact Finset.mem_univ _
  · intro p _
    by_cases h : p.2.val < p.1.val
    · simp only [h, dite_true]
      have h' : ¬ (p.1.val - 1 < p.2.val) := by omega
      simp only [h', dite_false]
      ext <;> simp; omega
    · simp only [h, dite_false]
      have h' : p.1.val < p.2.val + 1 := by omega
      simp only [h', dite_true]
      ext <;> simp

end OMA.S_mo_129573

namespace OMA.S_mo_129573

theorem x346_norm (A : CosimplicialDGLA) (n : ℕ) (x : A.G n) (hx : IsNormalized A n x) :
    IsNormalized A (n + 1) (cosimpDiff A n x) := by
  intro j
  unfold cosimpDiff
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_add_of_mem (⟨j.val, by omega⟩ : Fin (n + 2)) ⟨j.val + 1, by omega⟩
    (Finset.mem_univ _) (Finset.mem_univ _) (by simp)]
  · rw [A.codeg_coface_eq, A.codeg_coface_succ, pow_succ, mul_neg_one, neg_smul,
      add_neg_cancel]
  · intro c _ hc
    rcases n with _ | m
    · exfalso; obtain ⟨c, hc'⟩ := c; obtain ⟨j, hj⟩ := j
      simp [Fin.ext_iff] at hc; omega
    · have hc1 : c.val ≠ j.val := fun h => hc.1 (Fin.ext h)
      have hc2 : c.val ≠ j.val + 1 := fun h => hc.2 (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hc1 with h | h
      · rw [A.codeg_coface_lt c j h, hx, map_zero, smul_zero]
      · rw [A.codeg_coface_gt c j (by omega), hx, map_zero, smul_zero]

end OMA.S_mo_129573

namespace OMA.S_mo_129573

theorem x346_parSign_comm (a b : ℤ) : parSign a b = parSign b a := by
  unfold parSign; rw [mul_comm]

theorem x346_parSign_sq (a b : ℤ) : parSign a b * parSign a b = 1 := by
  unfold parSign; split_ifs <;> norm_num

/-- Koszul sign as a product over all pairs `a < b` of the original indices that get inverted. -/
theorem x346_koszul_alt {n : ℕ} (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) :
    koszulSign ds τ = ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (if τ p.2 < τ p.1 then parSign (ds (τ p.1)) (ds (τ p.2)) else 1) := by
  unfold koszulSign
  rw [Finset.prod_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h1 : p.1 < p.2 <;> by_cases h2 : τ p.2 < τ p.1 <;> simp [h1, h2]

/-- Reindexing a symmetric product over pairs `a < b` by a permutation. -/
theorem x346_prod_pairs_perm {n : ℕ} (g : Fin n → Fin n → ℚ) (hg : ∀ a b, g a b = g b a)
    (τ : Equiv.Perm (Fin n)) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g (τ p.1) (τ p.2) =
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.1 p.2 := by
  refine Finset.prod_nbij' (fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
    (fun p => if τ.symm p.1 < τ.symm p.2 then (τ.symm p.1, τ.symm p.2)
      else (τ.symm p.2, τ.symm p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : τ p.1 ≠ τ p.2 := fun h => absurd (τ.injective h) (ne_of_lt hp)
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : τ.symm p.1 ≠ τ.symm p.2 := fun h => absurd (τ.symm.injective h) (ne_of_lt hp)
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h : τ p.1 < τ p.2
    · simp [h, hp]
    · simp [h, not_lt.mpr hp.le]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h : τ.symm p.1 < τ.symm p.2
    · simp [h, hp]
    · simp [h, not_lt.mpr hp.le]
  · intro p _
    by_cases h : τ p.1 < τ p.2
    · simp [h]
    · simp [h, hg]

theorem x346_koszul_mul {n : ℕ} (ds : Fin n → ℤ) (σ τ : Equiv.Perm (Fin n)) :
    koszulSign ds (σ * τ) = koszulSign ds σ * koszulSign (ds ∘ σ) τ := by
  rw [x346_koszul_alt, x346_koszul_alt, x346_koszul_alt]
  -- reindex the σ-product by τ
  have hσ := x346_prod_pairs_perm
    (fun a b => if a < b then (if σ b < σ a then parSign (ds (σ a)) (ds (σ b)) else 1)
      else if b < a then (if σ a < σ b then parSign (ds (σ b)) (ds (σ a)) else 1) else 1)
    (by intro a b; rcases lt_trichotomy a b with h | h | h
        · simp [h, not_lt.mpr h.le]
        · subst h; simp
        · simp [h, not_lt.mpr h.le]) τ
  have e1 : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (if σ p.2 < σ p.1 then parSign (ds (σ p.1)) (ds (σ p.2)) else 1)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (if τ p.1 < τ p.2 then if σ (τ p.2) < σ (τ p.1) then parSign (ds (σ (τ p.1))) (ds (σ (τ p.2))) else 1
      else
        if τ p.2 < τ p.1 then if σ (τ p.1) < σ (τ p.2) then parSign (ds (σ (τ p.2))) (ds (σ (τ p.1))) else 1 else 1) := by
    rw [hσ]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp]
  rw [e1]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : τ p.1 ≠ τ p.2 := fun h => absurd (τ.injective h) (ne_of_lt hp)
  have hne2 : σ (τ p.1) ≠ σ (τ p.2) := fun h => hne (σ.injective h)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
    simp [h, h2, not_lt.mpr h.le, not_lt.mpr h2.le, x346_parSign_sq, x346_parSign_comm (ds (σ (τ p.2)))]

end OMA.S_mo_129573

namespace OMA.S_mo_129573

variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x346_pair_succ_succ (C : Contraction DL DV) (k : ℕ) (ds : Fin (k + 2) → ℤ)
    (x : Fin (k + 2) → V) :
    httPair C (k + 2) ds x = (httMu C (k + 2) ds x, -(C.h (httMu C (k + 2) ds x))) := by
  unfold httMu
  rw [httPair]

theorem x346_mu_eq (C : Contraction DL DV) (k : ℕ) (ds : Fin (k + 2) → ℤ)
    (x : Fin (k + 2) → V) :
    httMu C (k + 2) ds x = (1 / 2 : ℚ) • ∑ r : Fin (k + 1),
      ∑ τ ∈ Finset.univ.filter (IsUnshuffle (r.val + 1) ((k + 2) - (r.val + 1))),
        koszulSign (ds ∘ Fin.cast (by omega)) τ •
          DL.b (httF C (r.val + 1) (fun a => ds (Fin.cast (by omega) (τ (Fin.castAdd _ a))))
                  (fun a => x (Fin.cast (by omega) (τ (Fin.castAdd _ a)))))
               (httF C ((k + 2) - (r.val + 1))
                  (fun b => ds (Fin.cast (by omega) (τ (Fin.natAdd _ b))))
                  (fun b => x (Fin.cast (by omega) (τ (Fin.natAdd _ b))))) := by
  unfold httMu httF
  rw [httPair]
  rfl

theorem x346_F_succ_succ (C : Contraction DL DV) (k : ℕ) (ds : Fin (k + 2) → ℤ)
    (x : Fin (k + 2) → V) :
    httF C (k + 2) ds x = -(C.h (httMu C (k + 2) ds x)) := by
  unfold httF; rw [x346_pair_succ_succ]

theorem x346_Q_succ_succ (C : Contraction DL DV) (k : ℕ) (ds : Fin (k + 2) → ℤ)
    (x : Fin (k + 2) → V) :
    httQ C (k + 2) ds x = C.p (httMu C (k + 2) ds x) := by
  rw [httQ]

theorem x346_F_one (C : Contraction DL DV) (ds : Fin 1 → ℤ) (x : Fin 1 → V) :
    httF C 1 ds x = C.i (x 0) := by
  unfold httF; rw [httPair]

theorem x346_mu_one (C : Contraction DL DV) (ds : Fin 1 → ℤ) (x : Fin 1 → V) :
    httMu C 1 ds x = 0 := by
  unfold httMu; rw [httPair]

theorem x346_F_zero (C : Contraction DL DV) (ds : Fin 0 → ℤ) (x : Fin 0 → V) :
    httF C 0 ds x = 0 := by
  unfold httF; rw [httPair]


theorem x346_gv_sum {W : Type} [AddCommGroup W] [Module ℚ W] (G : GradedVec W) {ι : Type}
    (s : Finset ι) (f : ι → W) (d : ℤ) (h : ∀ i ∈ s, G.IsDeg d (f i)) :
    G.IsDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.zero_mem d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact G.add_mem (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem x346_sum_split {n r s : ℕ} (hsum : r + s = n) (ds : Fin n → ℤ)
    (τ : Equiv.Perm (Fin (r + s))) :
    (∑ a : Fin r, ds (Fin.cast hsum (τ (Fin.castAdd s a)))) +
      (∑ b : Fin s, ds (Fin.cast hsum (τ (Fin.natAdd r b)))) = ∑ a, ds a := by
  rw [← Fin.sum_univ_add (f := fun i => ds (Fin.cast hsum (τ i)))]
  rw [Equiv.sum_comp τ (fun i => ds (Fin.cast hsum i))]
  exact Equiv.sum_comp (finCongr hsum) ds

theorem x346_deg (C : Contraction DL DV) (k : ℕ) : ∀ (ds : Fin k → ℤ) (x : Fin k → V),
    (∀ a, DV.IsDeg (ds a) (x a)) →
    DL.IsDeg (∑ a, ds a) (httF C k ds x) ∧ DL.IsDeg (1 + ∑ a, ds a) (httMu C k ds x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ds x hx
  match k, ih, ds, x, hx with
  | 0, _, ds, x, _ =>
    refine ⟨by rw [x346_F_zero]; exact DL.zero_mem _, ?_⟩
    unfold httMu; rw [httPair]; exact DL.zero_mem _
  | 1, _, ds, x, hx =>
    refine ⟨?_, by rw [x346_mu_one]; exact DL.zero_mem _⟩
    rw [x346_F_one]; simpa using C.i_deg (hx 0)
  | k + 2, ih, ds, x, hx =>
    have hmu : DL.IsDeg (1 + ∑ a, ds a) (httMu C (k + 2) ds x) := by
      rw [x346_mu_eq]
      refine DL.smul_mem _ (x346_gv_sum DL.toGradedVec _ _ _ fun r _ => ?_)
      refine x346_gv_sum DL.toGradedVec _ _ _ fun τ _ => DL.smul_mem _ ?_
      have h1 := (ih (r.val + 1) (by omega)
        (fun a => ds (Fin.cast (by omega) (τ (Fin.castAdd _ a))))
        (fun a => x (Fin.cast (by omega) (τ (Fin.castAdd _ a)))) (fun a => hx _)).1
      have h2 := (ih ((k + 2) - (r.val + 1)) (by omega)
        (fun b => ds (Fin.cast (by omega) (τ (Fin.natAdd _ b))))
        (fun b => x (Fin.cast (by omega) (τ (Fin.natAdd _ b)))) (fun a => hx _)).1
      have := DL.b_deg h1 h2
      rw [x346_sum_split (by omega) ds τ] at this
      rw [add_comm]; exact this
    refine ⟨?_, hmu⟩
    rw [x346_F_succ_succ]
    have := C.h_deg hmu
    simp only [add_sub_cancel_left] at this
    exact DL.neg_mem this

theorem x346_degQ (C : Contraction DL DV) (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) : DV.IsDeg (1 + ∑ a, ds a) (httQ C k ds x) := by
  match k, ds, x, hx with
  | 0, _, _, _ => rw [httQ]; exact DV.zero_mem _
  | 1, ds, x, hx => rw [httQ]; have := DV.d_deg (hx 0); simpa [add_comm] using this
  | k + 2, ds, x, hx => rw [httQ]; exact C.p_deg (x346_deg C (k + 2) ds x hx).2

end OMA.S_mo_129573

namespace OMA.S_mo_129573

variable {G : Type} [AddCommGroup G] [Module ℚ G]

/-- Convolution of polynomials with coefficients in `G` along a bilinear map. -/
noncomputable def x346_conv (B : G →ₗ[ℚ] G →ₗ[ℚ] G) : (ℕ →₀ G) →ₗ[ℚ] (ℕ →₀ G) →ₗ[ℚ] (ℕ →₀ G) :=
  Finsupp.lsum ℚ fun i => LinearMap.flip (Finsupp.lsum ℚ fun j =>
    (B.flip.compr₂ (Finsupp.lsingle (i + j))))

theorem x346_conv_single (B : G →ₗ[ℚ] G →ₗ[ℚ] G) (i j : ℕ) (a b : G) :
    x346_conv B (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i + j) (B a b) := by
  simp [x346_conv]

/-- polynomial with coefficients mapped by a linear map -/
noncomputable def x346_pm (f : G →ₗ[ℚ] G) : (ℕ →₀ G) →ₗ[ℚ] (ℕ →₀ G) :=
  Finsupp.mapRange.linearMap f

theorem x346_pm_single (f : G →ₗ[ℚ] G) (i : ℕ) (a : G) :
    x346_pm f (Finsupp.single i a) = Finsupp.single i (f a) := by
  simp [x346_pm]

/-- formal derivative -/
noncomputable def x346_der : (ℕ →₀ G) →ₗ[ℚ] (ℕ →₀ G) :=
  Finsupp.lsum ℚ fun i => ((i : ℚ) • Finsupp.lsingle (i - 1))

theorem x346_der_single (i : ℕ) (a : G) :
    x346_der (Finsupp.single i a) = Finsupp.single (i - 1) ((i : ℚ) • a) := by
  simp [x346_der]

/-- antiderivative vanishing at 0 -/
noncomputable def x346_int : (ℕ →₀ G) →ₗ[ℚ] (ℕ →₀ G) :=
  Finsupp.lsum ℚ fun i => ((1 / ((i : ℚ) + 1)) • Finsupp.lsingle (i + 1))

theorem x346_int_single (i : ℕ) (a : G) :
    x346_int (Finsupp.single i a) = Finsupp.single (i + 1) ((1 / ((i : ℚ) + 1)) • a) := by
  simp [x346_int]

/-- evaluation at 1 -/
noncomputable def x346_ev1 : (ℕ →₀ G) →ₗ[ℚ] G :=
  Finsupp.lsum ℚ fun _ => LinearMap.id

theorem x346_ev1_single (i : ℕ) (a : G) : x346_ev1 (Finsupp.single i a) = a := by
  simp [x346_ev1]

theorem x346_ev1_eq (p : ℕ →₀ G) : x346_ev1 p = polyEval1 p := by
  simp [x346_ev1, polyEval1, Finsupp.lsum_apply]
  rfl

theorem x346_der_conv (B : G →ₗ[ℚ] G →ₗ[ℚ] G) (p q : ℕ →₀ G) :
    x346_der (x346_conv B p q) = x346_conv B (x346_der p) q + x346_conv B p (x346_der q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p1 p2 h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]; abel
  | single i a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q1 q2 h1 h2 => simp only [map_add, h1, h2]; abel
    | single j b =>
      simp only [x346_conv_single, x346_der_single, map_smul, LinearMap.smul_apply]
      rcases i with _ | i <;> rcases j with _ | j
      · simp
      · simp
      · simp
      · simp only [Nat.add_sub_cancel, show i + 1 + (j + 1) - 1 = i + 1 + j by omega,
          show i + (j + 1) = i + 1 + j by omega]
        rw [← Finsupp.single_add, ← add_smul]
        congr 2; push_cast; ring


theorem x346_hom_ind (GV : GradedVec G) (k : ℤ) (P : (ℕ →₀ G) → Prop) (h0 : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q))
    (hs : ∀ n a, GV.IsDeg k a → P (Finsupp.single n a)) (α : ℕ →₀ G)
    (hα : ∀ n, GV.IsDeg k (α n)) : P α := by
  classical
  rw [← Finsupp.sum_single α]
  unfold Finsupp.sum
  induction α.support using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hs _ _ (hα a)) ih

theorem x346_conv_coeff_deg (GV : GradedVec G) (B : G →ₗ[ℚ] G →ₗ[ℚ] G) {k l m : ℤ}
    (hB : ∀ {x y}, GV.IsDeg k x → GV.IsDeg l y → GV.IsDeg m (B x y))
    (α β : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) (hβ : ∀ n, GV.IsDeg l (β n)) :
    ∀ n, GV.IsDeg m (x346_conv B α β n) := by
  refine x346_hom_ind GV k (fun α => ∀ n, GV.IsDeg m (x346_conv B α β n)) ?_ ?_ ?_ α hα
  · intro n; simpa using GV.zero_mem m
  · intro p q hp hq n; simpa using GV.add_mem (hp n) (hq n)
  · intro i a ha
    refine x346_hom_ind GV l (fun β => ∀ n, GV.IsDeg m (x346_conv B (Finsupp.single i a) β n))
      ?_ ?_ ?_ β hβ
    · intro n; simpa using GV.zero_mem m
    · intro p q hp hq n; simpa using GV.add_mem (hp n) (hq n)
    · intro j b hb n
      rw [x346_conv_single, Finsupp.single_apply]
      split_ifs
      · exact hB ha hb
      · exact GV.zero_mem m


theorem x346_pm_hom (GV : GradedVec G) (f : G →ₗ[ℚ] G) (c : ℚ) {k : ℤ}
    (hf : ∀ {x}, GV.IsDeg k x → f x = c • x) (α : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) :
    x346_pm f α = c • α := by
  ext n; simp [x346_pm, hf (hα n)]

theorem x346_der_pm (f : G →ₗ[ℚ] G) (α : ℕ →₀ G) :
    x346_der (x346_pm f α) = x346_pm f (x346_der α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single i a => simp [x346_pm_single, x346_der_single]

theorem x346_conv_skew (GV : GradedVec G) (B : G →ₗ[ℚ] G →ₗ[ℚ] G) {k l : ℤ} (c : ℚ)
    (hB : ∀ {x y}, GV.IsDeg k x → GV.IsDeg l y → B y x = c • B x y)
    (α β : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) (hβ : ∀ n, GV.IsDeg l (β n)) :
    x346_conv B β α = c • x346_conv B α β := by
  refine x346_hom_ind GV k (fun α => x346_conv B β α = c • x346_conv B α β) ?_ ?_ ?_ α hα
  · simp
  · intro p q hp hq; simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]
  · intro i a ha
    refine x346_hom_ind GV l (fun β => x346_conv B β (Finsupp.single i a) =
      c • x346_conv B (Finsupp.single i a) β) ?_ ?_ ?_ β hβ
    · simp
    · intro p q hp hq; simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]
    · intro j b hb
      rw [x346_conv_single, x346_conv_single, hB ha hb, add_comm, Finsupp.smul_single]

theorem x346_conv_leib (GV : GradedVec G) (B : G →ₗ[ℚ] G →ₗ[ℚ] G) (f : G →ₗ[ℚ] G) {k : ℤ}
    (c : ℚ) (hB : ∀ {x} y, GV.IsDeg k x → f (B x y) = B (f x) y + c • B x (f y))
    (α β : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) :
    x346_pm f (x346_conv B α β) = x346_conv B (x346_pm f α) β + c • x346_conv B α (x346_pm f β) := by
  refine x346_hom_ind GV k (fun α => x346_pm f (x346_conv B α β) =
    x346_conv B (x346_pm f α) β + c • x346_conv B α (x346_pm f β)) ?_ ?_ ?_ α hα
  · simp
  · intro p q hp hq; simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]; abel
  · intro i a ha
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]; abel
    | single j b =>
      simp only [x346_conv_single, x346_pm_single, hB b ha, Finsupp.single_add,
        Finsupp.smul_single]

theorem x346_conv_jac (GV : GradedVec G) (B : G →ₗ[ℚ] G →ₗ[ℚ] G) {k l m : ℤ} (c : ℚ)
    (hB : ∀ {x y z}, GV.IsDeg k x → GV.IsDeg l y → GV.IsDeg m z →
      B x (B y z) = B (B x y) z + c • B y (B x z))
    (α β γ : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) (hβ : ∀ n, GV.IsDeg l (β n))
    (hγ : ∀ n, GV.IsDeg m (γ n)) :
    x346_conv B α (x346_conv B β γ) = x346_conv B (x346_conv B α β) γ +
      c • x346_conv B β (x346_conv B α γ) := by
  refine x346_hom_ind GV k (fun α => x346_conv B α (x346_conv B β γ) =
    x346_conv B (x346_conv B α β) γ + c • x346_conv B β (x346_conv B α γ)) ?_ ?_ ?_ α hα
  · simp
  · intro p q hp hq; simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]; abel
  · intro i a ha
    refine x346_hom_ind GV l (fun β => x346_conv B (Finsupp.single i a) (x346_conv B β γ) =
      x346_conv B (x346_conv B (Finsupp.single i a) β) γ +
      c • x346_conv B β (x346_conv B (Finsupp.single i a) γ)) ?_ ?_ ?_ β hβ
    · simp
    · intro p q hp hq; simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]; abel
    · intro j b hb
      refine x346_hom_ind GV m (fun γ => x346_conv B (Finsupp.single i a)
        (x346_conv B (Finsupp.single j b) γ) =
        x346_conv B (x346_conv B (Finsupp.single i a) (Finsupp.single j b)) γ +
        c • x346_conv B (Finsupp.single j b) (x346_conv B (Finsupp.single i a) γ)) ?_ ?_ ?_ γ hγ
      · simp
      · intro p q hp hq; simp only [map_add, hp, hq, smul_add]; abel
      · intro m' z hz
        simp only [x346_conv_single, hB ha hb hz, Finsupp.single_add, Finsupp.smul_single]
        rw [show i + (j + m') = i + j + m' by ring, show j + (i + m') = i + j + m' by ring]

theorem x346_ps' (a b : ℤ) : parSign a b = if Even a ∨ Even b then 1 else -1 := by
  unfold parSign
  have : (a * b) % 2 = 0 ↔ Even (a * b) := Int.even_iff.symm
  by_cases h : Even (a * b)
  · rw [if_pos (this.mpr h), if_pos (Int.even_mul.mp h)]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg (fun h' => h (Int.even_mul.mpr h'))]

noncomputable def x346_pbr (DG : DGLA G) :
    ((ℕ →₀ G) × (ℕ →₀ G)) →ₗ[ℚ] ((ℕ →₀ G) × (ℕ →₀ G)) →ₗ[ℚ] ((ℕ →₀ G) × (ℕ →₀ G)) :=
  LinearMap.mk₂ ℚ (fun u v => (x346_conv DG.br u.1 v.1,
      x346_conv DG.br (x346_pm DG.σ u.1) v.2 + x346_conv DG.br u.2 v.1))
    (by intro u u' v; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        ext n <;> simp <;> abel)
    (by intro c u v; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply]
        ext n <;> simp)
    (by intro u v v'; simp only [Prod.fst_add, Prod.snd_add, map_add]
        ext n <;> simp <;> abel)
    (by intro c u v; simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
        ext n <;> simp)

theorem x346_pbr_apply (DG : DGLA G) (u v : (ℕ →₀ G) × (ℕ →₀ G)) :
    x346_pbr DG u v = (x346_conv DG.br u.1 v.1,
      x346_conv DG.br (x346_pm DG.σ u.1) v.2 + x346_conv DG.br u.2 v.1) := rfl

noncomputable def x346_pd (DG : DGLA G) :
    ((ℕ →₀ G) × (ℕ →₀ G)) →ₗ[ℚ] ((ℕ →₀ G) × (ℕ →₀ G)) :=
  LinearMap.prod (x346_pm DG.d ∘ₗ LinearMap.fst ℚ _ _)
    (x346_der ∘ₗ LinearMap.fst ℚ _ _ - x346_pm DG.d ∘ₗ LinearMap.snd ℚ _ _)

theorem x346_pd_apply (DG : DGLA G) (u : (ℕ →₀ G) × (ℕ →₀ G)) :
    x346_pd DG u = (x346_pm DG.d u.1, x346_der u.1 - x346_pm DG.d u.2) := rfl

noncomputable def x346_psig (DG : DGLA G) :
    ((ℕ →₀ G) × (ℕ →₀ G)) →ₗ[ℚ] ((ℕ →₀ G) × (ℕ →₀ G)) :=
  LinearMap.prod (x346_pm DG.σ ∘ₗ LinearMap.fst ℚ _ _) (-(x346_pm DG.σ ∘ₗ LinearMap.snd ℚ _ _))

theorem x346_psig_apply (DG : DGLA G) (u : (ℕ →₀ G) × (ℕ →₀ G)) :
    x346_psig DG u = (x346_pm DG.σ u.1, -x346_pm DG.σ u.2) := rfl

theorem x346_pm_pm (f g : G →ₗ[ℚ] G) (α : ℕ →₀ G) :
    x346_pm f (x346_pm g α) = x346_pm (f ∘ₗ g) α := by
  ext n; simp [x346_pm]


/-- polynomial de Rham forms on Δ^1 with coefficients in a DGLA (Ω ⊗ g convention) -/
noncomputable def x346_polyDGLA (DG : DGLA G) : DGLA ((ℕ →₀ G) × (ℕ →₀ G)) where
  IsDeg m u := (∀ n, DG.IsDeg m (u.1 n)) ∧ (∀ n, DG.IsDeg (m - 1) (u.2 n))
  zero_mem d := ⟨fun n => by simpa using DG.zero_mem d, fun n => by simpa using DG.zero_mem _⟩
  add_mem hx hy := ⟨fun n => by simpa using DG.add_mem (hx.1 n) (hy.1 n),
    fun n => by simpa using DG.add_mem (hx.2 n) (hy.2 n)⟩
  neg_mem hx := ⟨fun n => by simpa using DG.neg_mem (hx.1 n),
    fun n => by simpa using DG.neg_mem (hx.2 n)⟩
  smul_mem q hx := ⟨fun n => by simpa using DG.smul_mem q (hx.1 n),
    fun n => by simpa using DG.smul_mem q (hx.2 n)⟩
  d := x346_pd DG
  d_deg {k x} hx := by
    rw [x346_pd_apply]
    refine ⟨fun n => by simpa [x346_pm] using DG.d_deg (hx.1 n), fun n => ?_⟩
    simp only [Finsupp.sub_apply]
    refine DG.add_mem ?_ (DG.neg_mem ?_) |> fun h => by rwa [← sub_eq_add_neg] at h
    · have : ∀ n, DG.IsDeg k (x346_der x.1 n) := by
        refine x346_hom_ind DG.toGradedVec k (fun α => ∀ n, DG.IsDeg k (x346_der α n))
          (by intro n; simpa using DG.zero_mem k)
          (by intro p q hp hq n; simpa using DG.add_mem (hp n) (hq n)) ?_ x.1 hx.1
        intro i a ha n
        rw [x346_der_single, Finsupp.single_apply]
        split_ifs
        · exact DG.smul_mem _ ha
        · exact DG.zero_mem _
      simpa using this n
    · simpa [x346_pm] using DG.d_deg (hx.2 n)
  d_sq x := by
    rw [x346_pd_apply, x346_pd_apply]
    ext n
    · simp [x346_pm, DG.d_sq]
    · simp only [map_sub, x346_der_pm, x346_pm_pm, Finsupp.sub_apply]
      simp [x346_pm, DG.d_sq]
  br := x346_pbr DG
  br_deg {k l x y} hx hy := by
    rw [x346_pbr_apply]
    have hσ : ∀ n, DG.IsDeg k (x346_pm DG.σ x.1 n) := fun n => by
      simpa [x346_pm, DG.σ_deg (hx.1 n)] using DG.smul_mem _ (hx.1 n)
    refine ⟨x346_conv_coeff_deg DG.toGradedVec DG.br (fun h1 h2 => DG.br_deg h1 h2) _ _ hx.1 hy.1,
      fun n => ?_⟩
    simp only [Finsupp.add_apply]
    refine DG.add_mem ?_ ?_
    · have := x346_conv_coeff_deg DG.toGradedVec DG.br (fun h1 h2 => DG.br_deg h1 h2) _ _ hσ hy.2 n
      rwa [show k + (l - 1) = k + l - 1 by ring] at this
    · have := x346_conv_coeff_deg DG.toGradedVec DG.br (fun h1 h2 => DG.br_deg h1 h2) _ _ hx.2 hy.1 n
      rwa [show k - 1 + l = k + l - 1 by ring] at this
  br_skew {k l x y} hx hy := by
    rw [x346_pbr_apply, x346_pbr_apply]
    rw [x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) x.1 hx.1,
      x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) y.1 hy.1]
    simp only [map_smul, LinearMap.smul_apply]
    rw [x346_conv_skew DG.toGradedVec DG.br _ (fun h1 h2 => by rw [DG.br_skew h1 h2, ← neg_smul]) _ _ hx.1 hy.1,
      x346_conv_skew DG.toGradedVec DG.br _ (fun h1 h2 => by rw [DG.br_skew h1 h2, ← neg_smul]) _ _ hx.2 hy.1,
      x346_conv_skew DG.toGradedVec DG.br _ (fun h1 h2 => by rw [DG.br_skew h1 h2, ← neg_smul]) _ _ hx.1 hy.2]
    simp only [map_smul, LinearMap.smul_apply, Prod.smul_mk, Prod.neg_mk]
    congr 1
    · module
    · rcases em (Even k) with hK | hK <;> rcases em (Even l) with hL | hL <;>
        simp only [x346_ps', Int.not_even_one, Int.even_sub, Int.even_add, Int.even_add_one,
          iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true,
          true_or, or_true, false_or, or_false, ite_true, ite_false, hK, hL] <;> module
  br_leibniz {k x y} hx := by
    show x346_pd DG (x346_pbr DG x y) = x346_pbr DG (x346_pd DG x) y +
      parSign k 1 • x346_pbr DG x (x346_pd DG y)
    have hdα : ∀ n, DG.IsDeg (k + 1) (x346_pm DG.d x.1 n) := fun n => by
      simpa [x346_pm] using DG.d_deg (hx.1 n)
    simp only [x346_pbr_apply, x346_pd_apply]
    rw [x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) x.1 hx.1,
      x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) _ hdα]
    simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, x346_der_conv]
    rw [x346_conv_leib DG.toGradedVec DG.br DG.d _ (fun y h => DG.br_leibniz h) _ _ hx.1,
      x346_conv_leib DG.toGradedVec DG.br DG.d _ (fun y h => DG.br_leibniz h) _ _ hx.1,
      x346_conv_leib DG.toGradedVec DG.br DG.d _ (fun y h => DG.br_leibniz h) _ _ hx.2]
    ext n
    · simp only [Prod.fst_add, Prod.smul_fst, Finsupp.add_apply, Finsupp.smul_apply]
    · simp only [Prod.snd_add, Prod.smul_snd]
      rcases em (Even k) with hK | hK <;>
        simp only [x346_ps', Int.not_even_one, Int.even_sub, Int.even_add, Int.even_add_one,
          iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true,
          true_or, or_true, false_or, or_false, ite_true, ite_false, hK] <;>
        simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, one_smul, neg_smul,
          Finsupp.neg_apply] <;> abel
  br_jacobi {k l m x y z} hx hy hz := by
    show x346_pbr DG x (x346_pbr DG y z) = x346_pbr DG (x346_pbr DG x y) z +
      parSign k l • x346_pbr DG y (x346_pbr DG x z)
    have hc : ∀ n, DG.IsDeg (k + l) (x346_conv DG.br x.1 y.1 n) :=
      x346_conv_coeff_deg DG.toGradedVec DG.br (fun h1 h2 => DG.br_deg h1 h2) _ _ hx.1 hy.1
    simp only [x346_pbr_apply]
    rw [x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) x.1 hx.1,
      x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) y.1 hy.1,
      x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) _ hc]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
    have J0 := x346_conv_jac DG.toGradedVec DG.br (parSign k l)
      (fun h1 h2 h3 => DG.br_jacobi h1 h2 h3) _ _ _ hx.1 hy.1 hz.1
    have J1 := x346_conv_jac DG.toGradedVec DG.br (parSign k l)
      (fun h1 h2 h3 => DG.br_jacobi h1 h2 h3) _ _ _ hx.1 hy.1 hz.2
    have J2 := x346_conv_jac DG.toGradedVec DG.br (parSign k (l - 1))
      (fun h1 h2 h3 => DG.br_jacobi h1 h2 h3) _ _ _ hx.1 hy.2 hz.1
    have J3 := x346_conv_jac DG.toGradedVec DG.br (parSign (k - 1) l)
      (fun h1 h2 h3 => DG.br_jacobi h1 h2 h3) _ _ _ hx.2 hy.1 hz.1
    ext1
    · simpa using J0
    · simp only [Prod.snd_add, Prod.smul_snd]
      rcases em (Even k) with hK | hK <;> rcases em (Even l) with hL | hL <;>
        simp only [x346_ps', Int.not_even_one, Int.even_sub, Int.even_add, Int.even_add_one,
          iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true,
          true_or, or_true, false_or, or_false, ite_true, ite_false, hK, hL] at J1 J2 J3 ⊢ <;>
        first
        | linear_combination (norm := module) J1 + J2 + J3
        | linear_combination (norm := module) J1 - J2 + J3
        | linear_combination (norm := module) -J1 + J2 + J3
        | linear_combination (norm := module) -J1 - J2 + J3
  σ := x346_psig DG
  σ_deg {k x} hx := by
    rw [x346_psig_apply, x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) x.1 hx.1,
      x346_pm_hom DG.toGradedVec DG.σ _ (fun h => DG.σ_deg h) x.2 hx.2]
    ext n
    · simp
    · rcases em (Even k) with hK | hK <;>
        simp [x346_ps', Int.even_sub, hK, ← Int.not_even_iff_odd]


/-- product of DGLAs -/
noncomputable def x346_prodDGLA {G H : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup H]
    [Module ℚ H] (D1 : DGLA G) (D2 : DGLA H) : DGLA (G × H) where
  IsDeg k u := D1.IsDeg k u.1 ∧ D2.IsDeg k u.2
  zero_mem d := ⟨D1.zero_mem d, D2.zero_mem d⟩
  add_mem hx hy := ⟨D1.add_mem hx.1 hy.1, D2.add_mem hx.2 hy.2⟩
  neg_mem hx := ⟨D1.neg_mem hx.1, D2.neg_mem hx.2⟩
  smul_mem q hx := ⟨D1.smul_mem q hx.1, D2.smul_mem q hx.2⟩
  d := LinearMap.prodMap D1.d D2.d
  d_deg hx := ⟨D1.d_deg hx.1, D2.d_deg hx.2⟩
  d_sq x := by ext <;> simp [D1.d_sq, D2.d_sq]
  br := LinearMap.mk₂ ℚ (fun u v => (D1.br u.1 v.1, D2.br u.2 v.2))
    (by intros; ext <;> simp) (by intros; ext <;> simp) (by intros; ext <;> simp)
    (by intros; ext <;> simp)
  br_deg hx hy := ⟨D1.br_deg hx.1 hy.1, D2.br_deg hx.2 hy.2⟩
  br_skew hx hy := by
    ext
    · simp [D1.br_skew hx.1 hy.1]
    · simp [D2.br_skew hx.2 hy.2]
  br_leibniz hx := by
    ext
    · simp [D1.br_leibniz hx.1]
    · simp [D2.br_leibniz hx.2]
  br_jacobi hx hy hz := by
    ext
    · simp [D1.br_jacobi hx.1 hy.1 hz.1]
    · simp [D2.br_jacobi hx.2 hy.2 hz.2]
  σ := LinearMap.prodMap D1.σ D2.σ
  σ_deg hx := by ext <;> simp [D1.σ_deg hx.1, D2.σ_deg hx.2]

/-- sub-DGLA on a submodule closed under `d`, `br`, `σ` -/
noncomputable def x346_subDGLA {M : Type} [AddCommGroup M] [Module ℚ M] (D : DGLA M)
    (S : Submodule ℚ M) (hd : ∀ x ∈ S, D.d x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, D.br x y ∈ S)
    (hσ : ∀ x ∈ S, D.σ x ∈ S) : DGLA S where
  IsDeg k u := D.IsDeg k (u : M)
  zero_mem d := D.zero_mem d
  add_mem hx hy := D.add_mem hx hy
  neg_mem hx := D.neg_mem hx
  smul_mem q hx := D.smul_mem q hx
  d := (D.d.restrict hd)
  d_deg hx := D.d_deg hx
  d_sq x := Subtype.ext (D.d_sq x)
  br := LinearMap.mk₂ ℚ (fun u v => ⟨D.br u v, hb u u.2 v v.2⟩)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp)
  br_deg hx hy := D.br_deg hx hy
  br_skew hx hy := Subtype.ext (by simpa using D.br_skew hx hy)
  br_leibniz hx := Subtype.ext (by simpa [LinearMap.restrict_apply] using D.br_leibniz hx)
  br_jacobi hx hy hz := Subtype.ext (by simpa using D.br_jacobi hx hy hz)
  σ := D.σ.restrict hσ
  σ_deg hx := Subtype.ext (by simpa [LinearMap.restrict_apply] using D.σ_deg hx)


section TW
variable {G : Type} [AddCommGroup G] [Module ℚ G]

theorem x346_conv_zero (B : G →ₗ[ℚ] G →ₗ[ℚ] G) (α β : ℕ →₀ G) :
    x346_conv B α β 0 = B (α 0) (β 0) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i a =>
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single j b =>
      rw [x346_conv_single]
      rcases i with _ | i <;> rcases j with _ | j <;> simp [Finsupp.single_apply] <;> omega

theorem x346_ev1_conv (B : G →ₗ[ℚ] G →ₗ[ℚ] G) (α β : ℕ →₀ G) :
    x346_ev1 (x346_conv B α β) = B (x346_ev1 α) (x346_ev1 β) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i a =>
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single j b => simp [x346_conv_single, x346_ev1_single]

theorem x346_ev1_pm (f : G →ₗ[ℚ] G) (α : ℕ →₀ G) : x346_ev1 (x346_pm f α) = f (x346_ev1 α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i a => simp [x346_pm_single, x346_ev1_single]

theorem x346_int_der (α : ℕ →₀ G) : x346_int (x346_der α) = α - Finsupp.single 0 (α 0) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, Finsupp.add_apply, Finsupp.single_add]; abel
  | single i a =>
    rcases i with _ | i
    · simp [x346_der_single]
    · rw [x346_der_single, x346_int_single]
      simp only [Nat.add_sub_cancel, smul_smul, Finsupp.single_apply]
      simp only [show (i + 1 = 0) = False by simp, if_false, Finsupp.single_zero, sub_zero]
      congr 1
      rw [show (1 / ((i : ℚ) + 1)) * ((i + 1 : ℕ) : ℚ) = 1 by push_cast; field_simp, one_smul]

theorem x346_der_int (α : ℕ →₀ G) : x346_der (x346_int α) = α := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single i a =>
    rw [x346_int_single, x346_der_single, Nat.add_sub_cancel, smul_smul]
    rw [show ((i + 1 : ℕ) : ℚ) * (1 / ((i : ℚ) + 1)) = 1 by push_cast; field_simp, one_smul]

theorem x346_int_zero (α : ℕ →₀ G) : x346_int α 0 = 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i a => simp [x346_int_single, Finsupp.single_apply]

theorem x346_int_pm (f : G →ₗ[ℚ] G) (α : ℕ →₀ G) :
    x346_int (x346_pm f α) = x346_pm f (x346_int α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single i a => simp [x346_pm_single, x346_int_single]

theorem x346_ev1_int_der (α : ℕ →₀ G) : x346_ev1 (x346_int (x346_der α)) = x346_ev1 α - α 0 := by
  rw [x346_int_der, map_sub, x346_ev1_single]

end TW


section ESec


theorem x346_ps (a b : ℤ) : parSign a b = if Even a ∨ Even b then 1 else -1 := by
  unfold parSign
  have : (a * b) % 2 = 0 ↔ Even (a * b) := Int.even_iff.symm
  by_cases h : Even (a * b)
  · rw [if_pos (this.mpr h), if_pos (Int.even_mul.mp h)]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg (fun h' => h (Int.even_mul.mpr h'))]

variable {G : Type} [AddCommGroup G] [Module ℚ G]

theorem x346_dgla_cyc (DG : DGLA G) {K L M : ℤ} {x y z : G} (hx : DG.IsDeg K x)
    (hy : DG.IsDeg L y) (hz : DG.IsDeg M z) :
    DG.br (DG.br x y) z + parSign K (L + M) • DG.br (DG.br y z) x +
      parSign M (K + L) • DG.br (DG.br z x) y = 0 := by
  have j := DG.br_jacobi hx hy hz
  have s1 := DG.br_skew hx (DG.br_deg hy hz)
  have s2 := DG.br_skew hy (DG.br_deg hx hz)
  have s3 := DG.br_skew hx hz
  rw [s1, s3]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
  rw [s2, j]
  set T1 := DG.br (DG.br x y) z
  set T2 := DG.br y (DG.br x z)
  rcases em (Even K) with hK | hK <;> rcases em (Even L) with hL | hL <;>
    rcases em (Even M) with hM | hM <;>
    simp only [x346_ps, Int.not_even_one, Int.even_add, Int.even_add_one, Int.even_mul, iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, and_true, true_and, and_false, false_and, ite_true, ite_false, if_true, if_false, hK, hL, hM] <;>
    module

/-- Décalage: a DGLA gives a shifted DGLA with `b x y = [σ x, y]`. -/
def x346_shift (DG : DGLA G) : ShiftedDGLA G where
  IsDeg k x := DG.IsDeg (k + 1) x
  zero_mem d := DG.zero_mem _
  add_mem hx hy := DG.add_mem hx hy
  neg_mem hx := DG.neg_mem hx
  smul_mem q hx := DG.smul_mem q hx
  d := DG.d
  d_deg {k x} hx := by have := DG.d_deg hx; rwa [add_right_comm] at this
  d_sq := DG.d_sq
  b := DG.br.comp DG.σ
  b_deg {k l x y} hx hy := by
    show DG.IsDeg (k + l + 1 + 1) (DG.br (DG.σ x) y)
    rw [DG.σ_deg hx, map_smul, LinearMap.smul_apply]
    refine DG.smul_mem _ ?_
    have := DG.br_deg hx hy
    rwa [show k + 1 + (l + 1) = k + l + 1 + 1 by ring] at this
  b_symm {k l x y} hx hy := by
    show DG.br (DG.σ y) x = parSign k l • DG.br (DG.σ x) y
    rw [DG.σ_deg hx, DG.σ_deg hy, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, DG.br_skew hx hy]
    rcases em (Even k) with hK | hK <;> rcases em (Even l) with hL | hL <;>
      simp only [x346_ps, Int.not_even_one, Int.even_add, Int.even_add_one, Int.even_mul, iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, and_true, true_and, and_false, false_and, ite_true, ite_false, if_true, if_false, hK, hL] <;> module
  b_leibniz {k x y} hx := by
    show DG.d (DG.br (DG.σ x) y) + DG.br (DG.σ (DG.d x)) y +
      parSign k 1 • DG.br (DG.σ x) (DG.d y) = 0
    have hdx := DG.d_deg hx
    rw [DG.σ_deg hx, DG.σ_deg hdx]
    simp only [map_smul, LinearMap.smul_apply]
    rw [DG.br_leibniz hx]
    simp only [smul_add]
    rcases em (Even k) with hK | hK <;>
      simp only [x346_ps, Int.not_even_one, Int.even_add, Int.even_add_one, Int.even_mul, iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, and_true, true_and, and_false, false_and, ite_true, ite_false, if_true, if_false, hK] <;> module
  b_jacobi {k l m x y z} hx hy hz := by
    show DG.br (DG.σ (DG.br (DG.σ x) y)) z + parSign k (l + m) • DG.br (DG.σ (DG.br (DG.σ y) z)) x +
      parSign m (k + l) • DG.br (DG.σ (DG.br (DG.σ z) x)) y = 0
    have c := x346_dgla_cyc DG hx hy hz
    rw [DG.σ_deg hx, DG.σ_deg hy, DG.σ_deg hz]
    simp only [map_smul, LinearMap.smul_apply]
    rw [DG.σ_deg (DG.br_deg hx hy), DG.σ_deg (DG.br_deg hy hz), DG.σ_deg (DG.br_deg hz hx)]
    simp only [map_smul, LinearMap.smul_apply]
    set T1 := DG.br (DG.br x y) z
    set T2 := DG.br (DG.br y z) x
    set T3 := DG.br (DG.br z x) y
    rcases em (Even k) with hK | hK <;> rcases em (Even l) with hL | hL <;>
      rcases em (Even m) with hM | hM <;>
      simp only [x346_ps, Int.not_even_one, Int.even_add, Int.even_add_one, Int.even_mul, iff_true, iff_false, true_iff, false_iff, not_not, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, and_true, true_and, and_false, false_and, ite_true, ite_false, if_true, if_false, hK, hL, hM] at c ⊢ <;>
      first | linear_combination (norm := module) c | linear_combination (norm := module) (-1 : ℚ) • c


end ESec

section TW2
variable (A : CosimplicialDGLA)

abbrev x346_M : Type := A.G 0 × ((ℕ →₀ A.G 1) × (ℕ →₀ A.G 1))

noncomputable def x346_D : DGLA (x346_M A) := x346_prodDGLA (A.dgla 0) (x346_polyDGLA (A.dgla 1))

def x346_S : Submodule ℚ (x346_M A) where
  carrier := {u | u.2.1 0 = A.coface 1 u.1 ∧ x346_ev1 u.2.1 = A.coface 0 u.1}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · simp [h1, h3]
    · simp [map_add, h2, h4]
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp [h1]
    · simp [map_smul, h2]

theorem x346_S_d : ∀ x ∈ x346_S A, (x346_D A).d x ∈ x346_S A := by
  rintro ⟨x0, α, β⟩ ⟨h1, h2⟩
  simp only at h1 h2
  refine ⟨?_, ?_⟩
  · show (x346_pm (A.dgla 1).d α) 0 = A.coface 1 ((A.dgla 0).d x0)
    simp [x346_pm, h1, A.coface_d]
  · show x346_ev1 (x346_pm (A.dgla 1).d α) = A.coface 0 ((A.dgla 0).d x0)
    rw [x346_ev1_pm, h2, A.coface_d]

theorem x346_S_br : ∀ x ∈ x346_S A, ∀ y ∈ x346_S A, (x346_D A).br x y ∈ x346_S A := by
  rintro ⟨x0, α, β⟩ ⟨h1, h2⟩ ⟨y0, α', β'⟩ ⟨h3, h4⟩
  simp only at h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · show x346_conv (A.dgla 1).br α α' 0 = A.coface 1 ((A.dgla 0).br x0 y0)
    rw [x346_conv_zero, h1, h3, A.coface_br]
  · show x346_ev1 (x346_conv (A.dgla 1).br α α') = A.coface 0 ((A.dgla 0).br x0 y0)
    rw [x346_ev1_conv, h2, h4, A.coface_br]

theorem x346_S_σ : ∀ x ∈ x346_S A, (x346_D A).σ x ∈ x346_S A := by
  rintro ⟨x0, α, β⟩ ⟨h1, h2⟩
  simp only at h1 h2
  refine ⟨?_, ?_⟩
  · show (x346_pm (A.dgla 1).σ α) 0 = A.coface 1 ((A.dgla 0).σ x0)
    simp [x346_pm, h1, A.coface_σ]
  · show x346_ev1 (x346_pm (A.dgla 1).σ α) = A.coface 0 ((A.dgla 0).σ x0)
    rw [x346_ev1_pm, h2, A.coface_σ]

noncomputable def x346_DS : DGLA (x346_S A) :=
  x346_subDGLA (x346_D A) (x346_S A) (x346_S_d A) (x346_S_br A) (x346_S_σ A)

noncomputable def x346_DL : ShiftedDGLA (x346_S A) := x346_shift (x346_DS A)

end TW2


section TW3
variable (A : CosimplicialDGLA)

noncomputable def x346_iM : Tot1 A →ₗ[ℚ] x346_M A where
  toFun v := (v.1, (Finsupp.single 0 (A.coface 1 v.1) +
    Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1), Finsupp.single 0 v.2))
  map_add' x y := by
    ext <;> simp [Finsupp.single_add] <;> abel
  map_smul' c x := by
    ext <;> simp [Finsupp.smul_single, smul_sub]

theorem x346_iM_mem (v : Tot1 A) : x346_iM A v ∈ x346_S A := by
  refine ⟨?_, ?_⟩
  · simp [x346_iM]
  · show x346_ev1 (Finsupp.single 0 (A.coface 1 v.1) +
      Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1)) = A.coface 0 v.1
    rw [map_add, x346_ev1_single, x346_ev1_single]; abel

noncomputable def x346_i : Tot1 A →ₗ[ℚ] x346_S A :=
  LinearMap.codRestrict (x346_S A) (x346_iM A) (x346_iM_mem A)

noncomputable def x346_p : x346_S A →ₗ[ℚ] Tot1 A :=
  LinearMap.prod (LinearMap.fst ℚ _ _ ∘ₗ (x346_S A).subtype)
    (x346_ev1 ∘ₗ x346_int ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ (x346_S A).subtype)

theorem x346_p_apply (u : x346_S A) :
    x346_p A u = ((u : x346_M A).1, x346_ev1 (x346_int (u : x346_M A).2.2)) := rfl

noncomputable def x346_hM : x346_M A →ₗ[ℚ] x346_M A where
  toFun u := (0, (x346_int u.2.2 - Finsupp.single 1 (x346_ev1 (x346_int u.2.2)), 0))
  map_add' x y := by
    ext <;> simp [Finsupp.single_add] <;> abel
  map_smul' c x := by
    ext <;> simp [Finsupp.smul_single, smul_sub]

theorem x346_hM_mem (u : x346_M A) : x346_hM A u ∈ x346_S A := by
  refine ⟨?_, ?_⟩
  · simp [x346_hM, x346_int_zero]
  · show x346_ev1 (x346_int u.2.2 - Finsupp.single 1 (x346_ev1 (x346_int u.2.2))) =
      A.coface 0 0
    rw [map_sub, x346_ev1_single, sub_self, map_zero]

noncomputable def x346_h : x346_S A →ₗ[ℚ] x346_S A :=
  LinearMap.codRestrict (x346_S A) (x346_hM A ∘ₗ (x346_S A).subtype) (fun u => x346_hM_mem A u)

end TW3


section TW4
variable (A : CosimplicialDGLA)

theorem x346_DL_d (u : x346_S A) : ((x346_DL A).d u : x346_M A) =
    ((A.dgla 0).d (u : x346_M A).1, (x346_pm (A.dgla 1).d (u : x346_M A).2.1,
      x346_der (u : x346_M A).2.1 - x346_pm (A.dgla 1).d (u : x346_M A).2.2)) := rfl

theorem x346_i_chain (x : Tot1 A) :
    (x346_DL A).d (x346_i A x) = x346_i A ((tot1Complex A).d x) := by
  apply Subtype.ext
  rw [x346_DL_d]
  show _ = x346_iM A (tot1Diff A x)
  simp only [x346_i, LinearMap.codRestrict_apply, x346_iM, tot1Diff, LinearMap.coe_mk,
    AddHom.coe_mk]
  ext n
  · rfl
  · simp [x346_pm_single, A.coface_d, map_sub]
  · simp [x346_der_single, x346_pm_single, Finsupp.single_apply]

theorem x346_p_chain (u : x346_S A) :
    (tot1Complex A).d (x346_p A u) = x346_p A ((x346_DL A).d u) := by
  obtain ⟨⟨x0, α, β⟩, h1, h2⟩ := u
  simp only at h1 h2
  show tot1Diff A _ = _
  rw [x346_p_apply, x346_p_apply, x346_DL_d]
  simp only [tot1Diff, LinearMap.coe_mk, AddHom.coe_mk]
  ext
  · rfl
  · simp only [map_sub, x346_int_pm, x346_ev1_pm, x346_ev1_int_der, h1, h2]

theorem x346_homotopy (u : x346_S A) :
    (x346_DL A).d (x346_h A u) + x346_h A ((x346_DL A).d u) = u - x346_i A (x346_p A u) := by
  obtain ⟨⟨x0, α, β⟩, h1, h2⟩ := u
  simp only at h1 h2
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_sub]
  rw [x346_DL_d]
  simp only [x346_h, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    x346_i, x346_p_apply, x346_DL_d, x346_hM, x346_iM, LinearMap.coe_mk, AddHom.coe_mk]
  ext n
  · simp
  · simp only [map_sub, x346_int_pm, x346_ev1_pm, x346_ev1_int_der, x346_int_der, h1, h2,
      x346_pm_single, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, map_zero]
    simp [Finsupp.single_apply, x346_pm, h1]
    simp only [x346_ev1_single]
    rcases n with _ | _ | n <;> simp <;> abel
  · simp only [map_sub, x346_der_int, x346_der_single, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, map_zero]
    simp [Finsupp.single_apply]

end TW4


section TW5
variable {G : Type} [AddCommGroup G] [Module ℚ G]

theorem x346_int_deg (GV : GradedVec G) {k : ℤ} (α : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) :
    ∀ n, GV.IsDeg k (x346_int α n) := by
  refine x346_hom_ind GV k (fun α => ∀ n, GV.IsDeg k (x346_int α n))
    (by intro n; simpa using GV.zero_mem k)
    (by intro p q hp hq n; simpa using GV.add_mem (hp n) (hq n)) ?_ α hα
  intro i a ha n
  rw [x346_int_single, Finsupp.single_apply]
  split_ifs
  · exact GV.smul_mem _ ha
  · exact GV.zero_mem _

theorem x346_ev1_deg (GV : GradedVec G) {k : ℤ} (α : ℕ →₀ G) (hα : ∀ n, GV.IsDeg k (α n)) :
    GV.IsDeg k (x346_ev1 α) := by
  refine x346_hom_ind GV k (fun α => GV.IsDeg k (x346_ev1 α))
    (by simpa using GV.zero_mem k)
    (by intro p q hp hq; simpa using GV.add_mem hp hq) ?_ α hα
  intro i a ha
  rwa [x346_ev1_single]

theorem x346_single_deg (GV : GradedVec G) {k : ℤ} (i : ℕ) (a : G) (ha : GV.IsDeg k a) :
    ∀ n, GV.IsDeg k (Finsupp.single i a n) := by
  intro n; rw [Finsupp.single_apply]; split_ifs
  · exact ha
  · exact GV.zero_mem _

end TW5

section TW6
variable (A : CosimplicialDGLA)

noncomputable def x346_C : Contraction (x346_DL A) (tot1Complex A) where
  i := x346_i A
  p := x346_p A
  h := x346_h A
  i_deg {k x} hx := by
    obtain ⟨h1, h2⟩ := hx
    refine ⟨h1, fun n => ?_, fun n => ?_⟩
    · show (A.dgla 1).IsDeg (k + 1) ((Finsupp.single 0 (A.coface 1 x.1) +
        Finsupp.single 1 (A.coface 0 x.1 - A.coface 1 x.1) : ℕ →₀ A.G 1) n)
      rw [Finsupp.add_apply]
      refine (A.dgla 1).add_mem (x346_single_deg _ _ _ (A.coface_deg 1 h1) n)
        (x346_single_deg _ _ _ ?_ n)
      rw [sub_eq_add_neg]
      exact (A.dgla 1).add_mem (A.coface_deg 0 h1) ((A.dgla 1).neg_mem (A.coface_deg 1 h1))
    · show (A.dgla 1).IsDeg (k + 1 - 1) (Finsupp.single 0 x.2 n)
      rw [add_sub_cancel_right]
      exact x346_single_deg _ _ _ h2 n
  p_deg {k x} hx := by
    obtain ⟨h1, -, h3⟩ := hx
    refine ⟨h1, ?_⟩
    show (A.dgla 1).IsDeg k (x346_ev1 (x346_int (x : x346_M A).2.2))
    have h3' : ∀ n, (A.dgla 1).IsDeg k ((x : x346_M A).2.2 n) := by
      intro n; have := h3 n; rwa [add_sub_cancel_right] at this
    exact x346_ev1_deg _ _ (x346_int_deg _ _ h3')
  h_deg {k x} hx := by
    obtain ⟨-, -, h3⟩ := hx
    have h3' : ∀ n, (A.dgla 1).IsDeg k ((x : x346_M A).2.2 n) := by
      intro n; have := h3 n; rwa [add_sub_cancel_right] at this
    refine ⟨(A.dgla 0).zero_mem _, fun n => ?_, fun n => (A.dgla 1).zero_mem _⟩
    show (A.dgla 1).IsDeg (k - 1 + 1) ((x346_int (x : x346_M A).2.2 -
      Finsupp.single 1 (x346_ev1 (x346_int (x : x346_M A).2.2)) : ℕ →₀ A.G 1) n)
    rw [sub_add_cancel, Finsupp.sub_apply, sub_eq_add_neg]
    exact (A.dgla 1).add_mem (x346_int_deg _ _ h3' n)
      ((A.dgla 1).neg_mem (x346_single_deg _ _ _ (x346_ev1_deg _ _ (x346_int_deg _ _ h3')) n))
  i_chain := x346_i_chain A
  p_chain := x346_p_chain A
  homotopy := x346_homotopy A

theorem x346_pi (v : Tot1 A) : (x346_C A).p ((x346_C A).i v) = v := by
  show x346_p A (x346_i A v) = v
  rw [x346_p_apply]
  simp only [x346_i, LinearMap.codRestrict_apply, x346_iM, LinearMap.coe_mk, AddHom.coe_mk]
  ext
  · rfl
  · simp [x346_int_single, x346_ev1_single]

end TW6


/-- the Thom–Whitney type is in bijection with the submodule `x346_S A` -/
def x346_twEquiv (A : CosimplicialDGLA) : TW1 A ≃ x346_S A where
  toFun t := ⟨(t.x0, (t.α, t.β)), t.eval0_eq, by rw [x346_ev1_eq]; exact t.eval1_eq⟩
  invFun u := ⟨(u : x346_M A).1, (u : x346_M A).2.1, (u : x346_M A).2.2, u.2.1,
    by rw [← x346_ev1_eq]; exact u.2.2⟩
  left_inv t := rfl
  right_inv u := rfl

end OMA.S_mo_129573

-- ===== X347 part b =====

namespace OMA.S_mo_129573

section Pull
variable {L L' V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup L'] [Module ℚ L']
  [AddCommGroup V] [Module ℚ V]

def x347_pullDL (e : L ≃ₗ[ℚ] L') (D : ShiftedDGLA L') : ShiftedDGLA L where
  IsDeg k x := D.IsDeg k (e x)
  zero_mem d := by simpa using D.zero_mem d
  add_mem hx hy := by simpa using D.add_mem hx hy
  neg_mem hx := by simpa using D.neg_mem hx
  smul_mem q hx := by simpa using D.smul_mem q hx
  d := e.symm.toLinearMap ∘ₗ D.d ∘ₗ e.toLinearMap
  d_deg hx := by simpa using D.d_deg hx
  d_sq x := by simp [D.d_sq]
  b := (D.b.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap
  b_deg hx hy := by simpa using D.b_deg hx hy
  b_symm hx hy := by simp [D.b_symm hx hy]
  b_leibniz hx := by apply e.injective; simpa using D.b_leibniz hx
  b_jacobi hx hy hz := by apply e.injective; simpa using D.b_jacobi hx hy hz

def x347_pullC (e : L ≃ₗ[ℚ] L') {D : ShiftedDGLA L'} {DV : CochainComplex V}
    (C : Contraction D DV) : Contraction (x347_pullDL e D) DV where
  i := e.symm.toLinearMap ∘ₗ C.i
  p := C.p ∘ₗ e.toLinearMap
  h := e.symm.toLinearMap ∘ₗ C.h ∘ₗ e.toLinearMap
  i_deg hx := by simpa [x347_pullDL] using C.i_deg hx
  p_deg hx := C.p_deg hx
  h_deg hx := by simpa [x347_pullDL] using C.h_deg hx
  i_chain x := by simp [x347_pullDL, C.i_chain]
  p_chain x := by simp [x347_pullDL, C.p_chain]
  homotopy x := by apply e.injective; simpa [x347_pullDL] using C.homotopy (e x)

theorem x347_pull_pair (e : L ≃ₗ[ℚ] L') {D : ShiftedDGLA L'} {DV : CochainComplex V}
    (C : Contraction D DV) (k : ℕ) : ∀ (ds : Fin k → ℤ) (x : Fin k → V),
    httMu (x347_pullC e C) k ds x = e.symm (httMu C k ds x) ∧
    httF (x347_pullC e C) k ds x = e.symm (httF C k ds x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ds x
  match k, ih, ds, x with
  | 0, _, ds, x => unfold httMu httF; rw [httPair, httPair]; simp
  | 1, _, ds, x =>
    rw [x346_mu_one, x346_mu_one, x346_F_one, x346_F_one]; simp [x347_pullC]
  | k + 2, ih, ds, x =>
    have hmu : httMu (x347_pullC e C) (k + 2) ds x = e.symm (httMu C (k + 2) ds x) := by
      rw [x346_mu_eq, x346_mu_eq]
      simp only [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [(ih (r.val + 1) (by omega) _ _).2, (ih ((k + 2) - (r.val + 1)) (by omega) _ _).2]
      simp [x347_pullDL]
    refine ⟨hmu, ?_⟩
    rw [x346_F_succ_succ, x346_F_succ_succ, hmu]
    simp [x347_pullC]

theorem x347_pull_Q (e : L ≃ₗ[ℚ] L') {D : ShiftedDGLA L'} {DV : CochainComplex V}
    (C : Contraction D DV) (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V) :
    httQ (x347_pullC e C) k ds x = httQ C k ds x := by
  match k with
  | 0 => rw [httQ, httQ]
  | 1 => rw [httQ, httQ]
  | k + 2 =>
    rw [x346_Q_succ_succ, x346_Q_succ_succ, (x347_pull_pair e C (k + 2) ds x).1]
    simp [x347_pullC]

end Pull

end OMA.S_mo_129573

-- ===== X347 part c =====

namespace OMA.S_mo_129573

theorem x347_unsh11 : Finset.univ.filter (IsUnshuffle 1 1) = {1, Equiv.swap 0 1} := by decide
theorem x347_unsh12 : Finset.univ.filter (IsUnshuffle 1 2) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 1 2} := by decide
theorem x347_unsh21 : Finset.univ.filter (IsUnshuffle 2 1) =
    {1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} := by decide

theorem x347_koszul_one {n : ℕ} (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin n))
    (h : ∀ a b, parSign (ds a) (ds b) = 1) : koszulSign ds τ = 1 :=
  Finset.prod_eq_one fun p _ => h _ _

end OMA.S_mo_129573

-- ===== X347 part d =====

namespace OMA.S_mo_129573
variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x347_ks2_id (ds : Fin 2 → ℤ) : koszulSign ds 1 = 1 := by
  unfold koszulSign
  rw [show Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2 ∧ (1 : Equiv.Perm (Fin 2)) p.2 < (1 : Equiv.Perm (Fin 2)) p.1) = ∅ by decide]
  rfl

theorem x347_ks2_swap (ds : Fin 2 → ℤ) : koszulSign ds (Equiv.swap 0 1) = parSign (ds 1) (ds 0) := by
  unfold koszulSign
  rw [show Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2 ∧ (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) p.2 < (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) p.1) = {(0, 1)} by decide]
  simp

theorem x347_mu2 (C : Contraction DL DV) (ds : Fin 2 → ℤ) (x : Fin 2 → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    httMu C 2 ds x = DL.b (C.i (x 0)) (C.i (x 1)) := by
  rw [x346_mu_eq (k := 0), Fin.sum_univ_one]
  erw [x347_unsh11]
  rw [Finset.sum_pair (by decide)]
  show (1/2:ℚ) • (koszulSign _ 1 • DL.b (httF C 1 _ _) (httF C 1 _ _) +
    koszulSign _ (Equiv.swap 0 1) • DL.b (httF C 1 _ _) (httF C 1 _ _)) = _
  simp only [x346_F_one]
  rw [x347_ks2_id, x347_ks2_swap]
  simp [Fin.ext_iff]
  rw [DL.b_symm (C.i_deg (hx 0)) (C.i_deg (hx 1)), x346_parSign_comm (ds 1), smul_smul, smul_smul,
    mul_assoc, x346_parSign_sq, ← add_smul]
  norm_num

theorem x347_F1' (C : Contraction DL DV) (m : ℕ) (hm : m = 1) (ds : Fin m → ℤ) (x : Fin m → V) :
    httF C m ds x = C.i (x ⟨0, by omega⟩) := by
  subst hm; exact x346_F_one C ds x

theorem x347_F2' (C : Contraction DL DV) (m : ℕ) (hm : m = 2) (ds : Fin m → ℤ) (x : Fin m → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    httF C m ds x = -(C.h (DL.b (C.i (x ⟨0, by omega⟩)) (C.i (x ⟨1, by omega⟩)))) := by
  subst hm; rw [x346_F_succ_succ, x347_mu2 C ds x hx]; rfl

theorem x347_ps_add (a b c : ℤ) : parSign (a + b) c = parSign a c * parSign b c := by
  rcases em (Even a) with ha | ha <;> rcases em (Even b) with hb | hb <;>
    rcases em (Even c) with hc | hc <;>
    simp [x346_ps, Int.even_add, ha, hb, hc]

theorem x347_koszul_cast {n m : ℕ} (h : m = n) (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin m))
    (hs : ∀ a b, a ≠ b → parSign (ds a) (ds b) = 1) : koszulSign (ds ∘ Fin.cast h) τ = 1 :=
  Finset.prod_eq_one fun p hp => hs _ _ ((Fin.cast_injective h).ne
    (τ.injective.ne (ne_of_lt (Finset.mem_filter.1 hp).2.1)))

theorem x347_mu3 (C : Contraction DL DV) (ds : Fin 3 → ℤ) (x : Fin 3 → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) (hs : ∀ a b, a ≠ b → parSign (ds a) (ds b) = 1) :
    httMu C 3 ds x = DL.b (C.i (x 0)) (-(C.h (DL.b (C.i (x 1)) (C.i (x 2))))) +
      DL.b (C.i (x 1)) (-(C.h (DL.b (C.i (x 0)) (C.i (x 2))))) +
      DL.b (C.i (x 2)) (-(C.h (DL.b (C.i (x 0)) (C.i (x 1))))) := by
  rw [x346_mu_eq (k := 1), Fin.sum_univ_two]
  erw [x347_unsh12, x347_unsh21]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [x347_koszul_cast _ ds _ hs, one_smul]
  simp only [x347_F1' C ((0 : Fin 2).val + 1) rfl, x347_F1' C (1 + 2 - ((1 : Fin 2).val + 1)) rfl]
  simp (disch := exact fun a => hx _) only [x347_F2' C ((1 : Fin 2).val + 1) rfl,
    x347_F2' C (1 + 2 - ((0 : Fin 2).val + 1)) rfl]
  simp [Fin.ext_iff, Equiv.swap_apply_of_ne_of_ne]
  have S : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      DL.b (C.h (DL.b (C.i (x a)) (C.i (x b)))) (C.i (x c)) =
      DL.b (C.i (x c)) (C.h (DL.b (C.i (x a)) (C.i (x b)))) := by
    intro a b c hab hac hbc
    rw [DL.b_symm (C.i_deg (hx c)) (C.h_deg (DL.b_deg (C.i_deg (hx a)) (C.i_deg (hx b)))),
      show ds a + ds b + 1 - 1 = ds a + ds b by ring, x346_parSign_comm, x347_ps_add,
      hs _ _ hac, hs _ _ hbc, mul_one, one_smul]
  rw [S 0 1 2 (by decide) (by decide) (by decide), S 0 2 1 (by decide) (by decide) (by decide),
    S 1 2 0 (by decide) (by decide) (by decide)]
  module

end OMA.S_mo_129573

-- ===== X347 part e =====

namespace OMA.S_mo_129573

noncomputable instance x347_tAG (A : CosimplicialDGLA) : AddCommGroup (TW1 A) :=
  (x346_twEquiv A).addCommGroup
noncomputable instance x347_tMod (A : CosimplicialDGLA) : Module ℚ (TW1 A) :=
  (x346_twEquiv A).module ℚ
noncomputable def x347_e (A : CosimplicialDGLA) : TW1 A ≃ₗ[ℚ] x346_S A :=
  (x346_twEquiv A).linearEquiv ℚ

section Calc
variable (A : CosimplicialDGLA)

theorem x347_b_coe (u v : x346_S A) : (((x346_DL A).b u v : x346_S A) : x346_M A) =
    (x346_D A).br ((x346_D A).σ u) v := rfl

theorem x347_Dbr (a a' : A.G 0) (α β α' β' : ℕ →₀ A.G 1) :
    (x346_D A).br (a, (α, β)) (a', (α', β')) = ((A.dgla 0).br a a',
      (x346_conv (A.dgla 1).br α α',
       x346_conv (A.dgla 1).br (x346_pm (A.dgla 1).σ α) β' + x346_conv (A.dgla 1).br β α')) := rfl

theorem x347_Dσ (a : A.G 0) (α β : ℕ →₀ A.G 1) :
    (x346_D A).σ (a, (α, β)) = ((A.dgla 0).σ a, (x346_pm (A.dgla 1).σ α, -x346_pm (A.dgla 1).σ β)) := rfl

theorem x347_i_coe (v : Tot1 A) : ((x346_i A v : x346_S A) : x346_M A) =
    (v.1, (Finsupp.single 0 (A.coface 1 v.1) +
    Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1), Finsupp.single 0 v.2)) := rfl

theorem x347_h_coe (u : x346_S A) : ((x346_h A u : x346_S A) : x346_M A) =
    (0, (x346_int (u : x346_M A).2.2 - Finsupp.single 1 (x346_ev1 (x346_int (u : x346_M A).2.2)), 0)) := rfl

theorem x347_Ci : (x346_C A).i = x346_i A := rfl
theorem x347_Cp : (x346_C A).p = x346_p A := rfl
theorem x347_Ch : (x346_C A).h = x346_h A := rfl

theorem x347_q2 (x0 : A.G 0) (y1 : A.G 1) (hx : (A.dgla 0).IsDeg 0 x0) (hy : (A.dgla 1).IsDeg 0 y1) :
    httQ (x346_C A) 2 ![-1, 0] ![(x0, 0), (0, y1)] =
      (0, (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 + A.coface 1 x0) y1) := by
  rw [x346_Q_succ_succ, x347_mu2]
  swap
  · intro a; fin_cases a
    · exact ⟨by simpa using hx, (A.dgla 1).zero_mem _⟩
    · exact ⟨by simpa using (A.dgla 0).zero_mem 1, by simpa using hy⟩
  show x346_p A _ = _
  rw [x346_p_apply, x347_b_coe]
  simp only [x347_Ci, x347_i_coe, Matrix.cons_val_zero, Matrix.cons_val_one, x347_Dσ, x347_Dbr]
  have h0 : (A.dgla 1).σ (A.coface 0 x0) = A.coface 0 x0 := by
    rw [(A.dgla 1).σ_deg (A.coface_deg 0 hx)]; simp [parSign]
  have h1 : (A.dgla 1).σ (A.coface 1 x0) = A.coface 1 x0 := by
    rw [(A.dgla 1).σ_deg (A.coface_deg 1 hx)]; simp [parSign]
  simp only [map_add, map_sub, map_zero, map_neg, x346_pm_single, h0, h1, Finsupp.single_zero,
    neg_zero, LinearMap.zero_apply, add_zero, LinearMap.add_apply, x346_conv_single,
    x346_int_single, x346_ev1_single]
  simp only [LinearMap.sub_apply, Prod.mk.injEq, true_and]
  push_cast
  module

theorem x347_q3 (x0 : A.G 0) (y1 z1 : A.G 1) (hx : (A.dgla 0).IsDeg 0 x0)
    (hy : (A.dgla 1).IsDeg 0 y1) (hz : (A.dgla 1).IsDeg 0 z1) :
    httQ (x346_C A) 3 ![-1, 0, 0] ![(x0, 0), (0, y1), (0, z1)] =
      (0, (1 / 12 : ℚ) •
        ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1 +
         (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1)) := by
  rw [x346_Q_succ_succ, x347_mu3]
  rotate_left
  · intro a; fin_cases a
    · exact ⟨by simpa using hx, (A.dgla 1).zero_mem _⟩
    · exact ⟨by simpa using (A.dgla 0).zero_mem 1, by simpa using hy⟩
    · exact ⟨by simpa using (A.dgla 0).zero_mem 1, by simpa using hz⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp [parSign] at hab ⊢
  show x346_p A _ = _
  rw [x346_p_apply]
  simp only [x347_Ci, x347_Ch, Submodule.coe_add, Submodule.coe_neg, x347_b_coe, x347_h_coe,
    x347_i_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, x347_Dσ, x347_Dbr]
  have h0 : (A.dgla 1).σ (A.coface 0 x0) = A.coface 0 x0 := by
    rw [(A.dgla 1).σ_deg (A.coface_deg 0 hx)]; simp [parSign]
  have h1 : (A.dgla 1).σ (A.coface 1 x0) = A.coface 1 x0 := by
    rw [(A.dgla 1).σ_deg (A.coface_deg 1 hx)]; simp [parSign]
  have hσy : (A.dgla 1).σ y1 = y1 := by
    rw [(A.dgla 1).σ_deg hy]; simp [parSign]
  have hσz : (A.dgla 1).σ z1 = z1 := by
    rw [(A.dgla 1).σ_deg hz]; simp [parSign]
  simp only [map_add, map_sub, map_zero, map_neg, x346_pm_single, h0, h1, hσy, hσz,
    Finsupp.single_zero, neg_zero, LinearMap.zero_apply, add_zero, zero_add, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.sub_apply, x346_conv_single, x346_int_single, x346_ev1_single,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero]
  simp only [x347_Dbr, sub_self, smul_zero, Finsupp.single_zero, neg_zero, add_zero, zero_add,
    map_add, map_sub, map_zero, map_neg, x346_pm_single, h0, h1, hσy, hσz, LinearMap.zero_apply,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply, x346_conv_single,
    x346_int_single, x346_ev1_single, (A.dgla 0).br.map_zero₂, LinearMap.map_zero₂]
  have d00 : ∀ u v, (A.dgla 1).IsDeg 0 u → (A.dgla 1).IsDeg 0 v →
      (A.dgla 1).IsDeg 0 ((A.dgla 1).br u v) := fun u v hu hv => by
    simpa using (A.dgla 1).br_deg hu hv
  have sk : ∀ u v, (A.dgla 1).IsDeg 0 u → (A.dgla 1).IsDeg 0 v →
      (A.dgla 1).br v u = -((A.dgla 1).br u v) := fun u v hu hv => by
    rw [(A.dgla 1).br_skew hu hv]; simp [parSign]
  have c0 := A.coface_deg 0 hx
  have c1 := A.coface_deg 1 hx
  simp only [map_smul, map_sub]
  rw [sk _ y1 (d00 _ _ c1 hz) hy, sk _ y1 (d00 _ _ c0 hz) hy, sk _ z1 (d00 _ _ c1 hy) hz,
    sk _ z1 (d00 _ _ c0 hy) hz]
  simp only [Prod.mk.injEq, true_and]
  push_cast
  module

end Calc
end OMA.S_mo_129573

-- ===== X347 part f =====

namespace OMA.S_mo_129573

section Ex
variable {W : Type} [AddCommGroup W] [Module ℚ W]

def x347_dgla0 (B : W →ₗ[ℚ] W →ₗ[ℚ] W) (hskew : ∀ x y, B y x = -(B x y))
    (hjac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) : DGLA W where
  IsDeg k x := k = 0 ∨ x = 0
  zero_mem _ := Or.inr rfl
  add_mem hx hy := by
    rcases hx with h | h
    · exact Or.inl h
    · rcases hy with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [h, h'])
  neg_mem hx := by rcases hx with h | h; exacts [Or.inl h, Or.inr (by simp [h])]
  smul_mem q hx := by rcases hx with h | h; exacts [Or.inl h, Or.inr (by simp [h])]
  d := 0
  d_deg _ := Or.inr rfl
  d_sq _ := rfl
  br := B
  br_deg {k l x y} hx hy := by
    rcases hx with h | h
    · rcases hy with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (by simp [h'])
    · exact Or.inr (by simp [h])
  br_skew {k l x y} hx hy := by
    rcases hx with h | h
    · rcases hy with h' | h'
      · subst h h'; rw [hskew]; simp [parSign]
      · simp [h']
    · simp [h]
  br_leibniz _ := by simp
  br_jacobi {k l m x y z} hx hy hz := by
    rcases hx with h | h
    · rcases hy with h' | h'
      · rcases hz with h'' | h''
        · subst h h'; rw [hjac]; simp [parSign]
        · simp [h'']
      · simp [h']
    · simp [h]
  σ := LinearMap.id
  σ_deg {k x} hx := by
    rcases hx with h | h
    · subst h; simp [parSign]
    · simp [h]

end Ex

abbrev x347_W : Type := Matrix (Fin 2) (Fin 2) ℚ

def x347_Bn (n : ℕ) : (Fin (n + 2) → x347_W) →ₗ[ℚ] (Fin (n + 2) → x347_W) →ₗ[ℚ] (Fin (n + 2) → x347_W) :=
  LinearMap.mk₂ ℚ (fun f g k => f k * g k - g k * f k)
    (by intros; ext; simp [add_mul, mul_add]; abel)
    (by intros; ext; simp [mul_sub])
    (by intros; ext; simp [add_mul, mul_add]; abel)
    (by intros; ext; simp [mul_sub])

theorem x347_Bn_apply (n : ℕ) (f g : Fin (n + 2) → x347_W) (k : Fin (n + 2)) :
    x347_Bn n f g k = f k * g k - g k * f k := rfl

def x347_dg (n : ℕ) : DGLA (Fin (n + 2) → x347_W) :=
  x347_dgla0 (x347_Bn n)
    (by intro x y; ext k : 1; simp only [x347_Bn_apply, Pi.neg_apply]; abel)
    (by intro x y z; ext k : 1; simp only [x347_Bn_apply, Pi.add_apply]; noncomm_ring)

def x347_φ {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 3)) : Fin (n + 2) :=
  if h : k.val ≤ i.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

def x347_ψ {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 3) :=
  if h : k.val ≤ j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem x347_φv {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 3)) :
    (x347_φ i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  unfold x347_φ; split_ifs <;> rfl

theorem x347_ψv {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (x347_ψ j k).val = if k.val ≤ j.val then k.val else k.val + 1 := by
  unfold x347_ψ; split_ifs <;> rfl

def x347_A : CosimplicialDGLA where
  G n := Fin (n + 2) → x347_W
  dgla n := x347_dg n
  coface i := LinearMap.funLeft ℚ x347_W (x347_φ i)
  codeg j := LinearMap.funLeft ℚ x347_W (x347_ψ j)
  coface_deg := by
    intro n i k x hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])
  coface_d i x := by simp [x347_dg, x347_dgla0]
  coface_br i x y := by ext k : 1; simp [x347_dg, x347_dgla0, x347_Bn_apply, LinearMap.funLeft_apply]
  coface_σ i x := by simp [x347_dg, x347_dgla0]
  codeg_deg := by
    intro n j k x hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])
  codeg_d j x := by simp [x347_dg, x347_dgla0]
  codeg_br j x y := by ext k : 1; simp [x347_dg, x347_dgla0, x347_Bn_apply, LinearMap.funLeft_apply]
  coface_coface i j hij x := by
    ext k : 1; simp only [LinearMap.funLeft_apply]; congr 1
    ext; simp only [x347_φv]; split_ifs <;> omega
  codeg_codeg i j hij x := by
    ext k : 1; simp only [LinearMap.funLeft_apply]; congr 1
    ext; simp only [x347_ψv]; split_ifs <;> omega
  codeg_coface_lt i j hij x := by
    ext k : 1; simp only [LinearMap.funLeft_apply]; congr 1
    ext; simp only [x347_φv, x347_ψv]; split_ifs <;> omega
  codeg_coface_eq j x := by
    ext k : 1; simp only [LinearMap.funLeft_apply]; congr 1
    ext; simp only [x347_φv, x347_ψv]; split_ifs <;> omega
  codeg_coface_succ j x := by
    ext k : 1; simp only [LinearMap.funLeft_apply]; congr 1
    ext; simp only [x347_φv, x347_ψv]; split_ifs <;> omega
  codeg_coface_gt i j hij x := by
    ext k : 1; simp only [LinearMap.funLeft_apply]; congr 1
    ext; simp only [x347_φv, x347_ψv]; split_ifs <;> omega

end OMA.S_mo_129573

-- ===== X347 part g =====

namespace OMA.S_mo_129573

theorem x347_pillar2 (A : CosimplicialDGLA) :
        (∀ n (x : A.G n), cosimpDiff A (n + 1) (cosimpDiff A n x) = 0) ∧
        (∀ n (x : A.G n), IsNormalized A n x → IsNormalized A (n + 1) (cosimpDiff A n x)) ∧
        (∃ (_ : AddCommGroup (TW1 A)) (_ : Module ℚ (TW1 A))
            (DL : ShiftedDGLA (TW1 A)) (C : Contraction DL (tot1Complex A)),
          (∀ v : Tot1 A, C.p (C.i v) = v) ∧
          (∀ (x0 : A.G 0) (y1 : A.G 1),
            (A.dgla 0).IsDeg 0 x0 → (A.dgla 1).IsDeg 0 y1 →
            httQ C 2 ![-1, 0] ![(x0, 0), (0, y1)] =
              (0, (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 + A.coface 1 x0) y1)) ∧
          (∀ (x0 : A.G 0) (y1 z1 : A.G 1),
            (A.dgla 0).IsDeg 0 x0 → (A.dgla 1).IsDeg 0 y1 → (A.dgla 1).IsDeg 0 z1 →
            httQ C 3 ![-1, 0, 0] ![(x0, 0), (0, y1), (0, z1)] =
              (0, (1 / 12 : ℚ) •
                ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1 +
                 (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1)))) := by
  refine ⟨x346_delta_sq A, x346_norm A, inferInstance, inferInstance,
    x347_pullDL (x347_e A) (x346_DL A), x347_pullC (x347_e A) (x346_C A), ?_, ?_, ?_⟩
  · intro v
    simp [x347_pullC, x346_pi]
  · intro x0 y1 hx hy
    rw [x347_pull_Q]; exact x347_q2 A x0 y1 hx hy
  · intro x0 y1 z1 hx hy hz
    rw [x347_pull_Q]; exact x347_q3 A x0 y1 z1 hx hy hz

theorem x347_A_br (n : ℕ) : (x347_A.dgla n).br = x347_Bn n := rfl
theorem x347_A_cf (n : ℕ) (i : Fin (n + 2)) :
    x347_A.coface i = LinearMap.funLeft ℚ x347_W (x347_φ i) := rfl

theorem x347_pillar3 : ∃ (A : CosimplicialDGLA)
        (_ : AddCommGroup (TW1 A)) (_ : Module ℚ (TW1 A))
        (DL : ShiftedDGLA (TW1 A)) (C : Contraction DL (tot1Complex A))
        (x0 : A.G 0) (y1 z1 : A.G 1),
      (A.dgla 0).IsDeg 0 x0 ∧ (A.dgla 1).IsDeg 0 y1 ∧ (A.dgla 1).IsDeg 0 z1 ∧
      httQ C 3 ![-1, 0, 0] ![(x0, 0), (0, y1), (0, z1)] ≠ 0 := by
  obtain ⟨-, -, I1, I2, DL, C, -, -, h3⟩ := x347_pillar2 x347_A
  let e : x347_W := !![0, 1; 0, 0]
  let f : x347_W := !![0, 0; 1, 0]
  let x0 : x347_A.G 0 := ![e, 0]
  let y1 : x347_A.G 1 := ![0, f, 0]
  refine ⟨x347_A, I1, I2, DL, C, x0, y1, y1, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
  rw [h3 x0 y1 y1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
  intro h
  have h2 : ((1 / 12 : ℚ) • (x347_Bn 1 (x347_Bn 1 (LinearMap.funLeft ℚ x347_W (x347_φ 0) x0 -
      LinearMap.funLeft ℚ x347_W (x347_φ 1) x0) y1) y1 + x347_Bn 1 (x347_Bn 1
      (LinearMap.funLeft ℚ x347_W (x347_φ 0) x0 -
      LinearMap.funLeft ℚ x347_W (x347_φ 1) x0) y1) y1) : Fin 3 → x347_W) = 0 := congrArg Prod.snd h
  have h1 := congrFun (congrFun (congrFun h2 1) 1) 0
  simp only [Pi.smul_apply, Pi.add_apply, x347_Bn_apply, Pi.sub_apply, LinearMap.funLeft_apply] at h1
  simp [x347_Bn, x347_φ, Matrix.mul_apply, Fin.sum_univ_two, x0, y1, e, f] at h1
  norm_num at h1

end OMA.S_mo_129573

-- ===== X347 part h (Pillar 1 infrastructure) =====

namespace OMA.S_mo_129573

/-- block-sum permutation -/
def x347_sp {r s : ℕ} (α : Equiv.Perm (Fin r)) (β : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (r + s)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)

theorem x347_sp_L {r s : ℕ} (α : Equiv.Perm (Fin r)) (β : Equiv.Perm (Fin s)) (a : Fin r) :
    x347_sp α β (Fin.castAdd s a) = Fin.castAdd s (α a) := by simp [x347_sp]

theorem x347_sp_R {r s : ℕ} (α : Equiv.Perm (Fin r)) (β : Equiv.Perm (Fin s)) (b : Fin s) :
    x347_sp α β (Fin.natAdd r b) = Fin.natAdd r (β b) := by simp [x347_sp]

theorem x347_sp_mul {r s : ℕ} (α α' : Equiv.Perm (Fin r)) (β β' : Equiv.Perm (Fin s)) :
    x347_sp α β * x347_sp α' β' = x347_sp (α * α') (β * β') := by
  ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [x347_sp_L, x347_sp_R, Equiv.Perm.mul_apply]

theorem x347_sp_one {r s : ℕ} : x347_sp (1 : Equiv.Perm (Fin r)) (1 : Equiv.Perm (Fin s)) = 1 := by
  ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [x347_sp_L, x347_sp_R]

/-- Koszul sign of a block-sum permutation -/
theorem x347_koszul_sp {r s : ℕ} (E : Fin (r + s) → ℤ) (α : Equiv.Perm (Fin r))
    (β : Equiv.Perm (Fin s)) :
    koszulSign E (x347_sp α β) =
      koszulSign (fun a => E (Fin.castAdd s a)) α * koszulSign (fun b => E (Fin.natAdd r b)) β := by
  unfold koszulSign
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.univ_product_univ,
    Finset.prod_product, ← Finset.univ_product_univ, Finset.prod_product,
    ← Finset.univ_product_univ, Finset.prod_product, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, x347_sp_L, x347_sp_R, Finset.prod_mul_distrib]
  have h1 : ∀ (a : Fin r) (b : Fin s), (if Fin.castAdd s a < Fin.natAdd r b ∧
      Fin.natAdd r (β b) < Fin.castAdd s (α a) then
      parSign (E (Fin.castAdd s (α a))) (E (Fin.natAdd r (β b))) else 1) = 1 := by
    intro a b; rw [if_neg]; intro ⟨_, h⟩; simp [Fin.lt_def] at h; omega
  have h2 : ∀ (a : Fin r) (b : Fin s), (if Fin.natAdd r b < Fin.castAdd s a ∧
      Fin.castAdd s (α a) < Fin.natAdd r (β b) then
      parSign (E (Fin.natAdd r (β b))) (E (Fin.castAdd s (α a))) else 1) = 1 := by
    intro a b; rw [if_neg]; intro ⟨h, _⟩; simp [Fin.lt_def] at h; omega
  rw [Finset.prod_eq_one (s := Finset.univ) (fun x _ => Finset.prod_eq_one fun y _ => h1 x y),
    Finset.prod_eq_one (s := Finset.univ) (fun x _ => Finset.prod_eq_one fun y _ => h2 y x),
    mul_one, one_mul]
  congr 1 <;> refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun a' _ => ?_ <;>
    simp only [(Fin.strictMono_castAdd _).lt_iff_lt, Fin.natAdd_lt_natAdd_iff]

theorem x347_ais {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem x347_unsh_mk {r s : ℕ} (σ : Equiv.Perm (Fin (r + s))) :
    IsUnshuffle r s (σ * x347_sp (Tuple.sort (fun i : Fin r => σ (Fin.castAdd s i)))
      (Tuple.sort (fun j : Fin s => σ (Fin.natAdd r j)))) := by
  constructor
  · intro i j hij
    simp only [Equiv.Perm.mul_apply, x347_sp_L]
    have hm := Tuple.monotone_sort (fun i : Fin r => σ (Fin.castAdd s i))
    have hinj : Function.Injective ((fun i : Fin r => σ (Fin.castAdd s i)) ∘
        Tuple.sort (fun i : Fin r => σ (Fin.castAdd s i))) :=
      fun a b h => (Tuple.sort _).injective (Fin.castAdd_injective _ _ (σ.injective h))
    exact hm.strictMono_of_injective hinj hij
  · intro i j hij
    simp only [Equiv.Perm.mul_apply, x347_sp_R]
    have hm := Tuple.monotone_sort (fun j : Fin s => σ (Fin.natAdd r j))
    have hinj : Function.Injective ((fun j : Fin s => σ (Fin.natAdd r j)) ∘
        Tuple.sort (fun j : Fin s => σ (Fin.natAdd r j))) :=
      fun a b h => (Tuple.sort _).injective (Fin.natAdd_injective _ _ (σ.injective h))
    exact hm.strictMono_of_injective hinj hij

theorem x347_sort_L {r s : ℕ} (τ : Equiv.Perm (Fin (r + s))) (hτ : IsUnshuffle r s τ)
    (α : Equiv.Perm (Fin r)) (β : Equiv.Perm (Fin s)) :
    Tuple.sort (fun i : Fin r => (τ * x347_sp α β) (Fin.castAdd s i)) = α⁻¹ := by
  symm; rw [Tuple.eq_sort_iff]
  constructor
  · intro i j hij
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, x347_sp_L, x347_ais]
    rcases hij.lt_or_eq with h | h
    · exact (hτ.1 i j h).le
    · rw [h]
  · intro i j hij h
    simp only [Equiv.Perm.mul_apply, x347_sp_L, x347_ais] at h
    exact absurd (Fin.castAdd_injective _ _ (τ.injective h)) hij.ne

theorem x347_sort_R {r s : ℕ} (τ : Equiv.Perm (Fin (r + s))) (hτ : IsUnshuffle r s τ)
    (α : Equiv.Perm (Fin r)) (β : Equiv.Perm (Fin s)) :
    Tuple.sort (fun j : Fin s => (τ * x347_sp α β) (Fin.natAdd r j)) = β⁻¹ := by
  symm; rw [Tuple.eq_sort_iff]
  constructor
  · intro i j hij
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, x347_sp_R, x347_ais]
    rcases hij.lt_or_eq with h | h
    · exact (hτ.2 i j h).le
    · rw [h]
  · intro i j hij h
    simp only [Equiv.Perm.mul_apply, x347_sp_R, x347_ais] at h
    exact absurd (Fin.natAdd_injective _ _ (τ.injective h)) hij.ne

theorem x347_unsh_sum {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    (Φ : Equiv.Perm (Fin (r + s)) → M) (hΦ : ∀ τ α β, Φ (τ * x347_sp α β) = Φ τ) :
    ∑ σ, Φ σ = ((r.factorial * s.factorial : ℕ) : ℚ) •
      ∑ τ ∈ Finset.univ.filter (IsUnshuffle r s), Φ τ := by
  have e : ∑ σ, Φ σ = ∑ p ∈ Finset.univ.filter (IsUnshuffle r s) ×ˢ
      (Finset.univ ×ˢ Finset.univ), Φ (p.1 * x347_sp p.2.1 p.2.2) := by
    symm
    refine Finset.sum_nbij' (fun p => p.1 * x347_sp p.2.1 p.2.2)
      (fun σ => (σ * x347_sp (Tuple.sort (fun i : Fin r => σ (Fin.castAdd s i)))
        (Tuple.sort (fun j : Fin s => σ (Fin.natAdd r j))),
        (Tuple.sort (fun i : Fin r => σ (Fin.castAdd s i)))⁻¹,
        (Tuple.sort (fun j : Fin s => σ (Fin.natAdd r j)))⁻¹)) ?_ ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro σ _
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact x347_unsh_mk σ
    · rintro ⟨τ, α, β⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [x347_sort_L τ hp, x347_sort_R τ hp, mul_assoc, x347_sp_mul, inv_inv, mul_inv_cancel,
        x347_sp_one, mul_one]
    · intro σ _
      simp only [mul_assoc, x347_sp_mul, inv_mul_cancel, mul_inv_cancel, x347_sp_one, mul_one]
    · intros; rfl
  rw [e, Finset.sum_product]
  simp only [hΦ, Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Finset.smul_sum, Nat.cast_smul_eq_nsmul]

end OMA.S_mo_129573

-- ===== X347 part i (Pillar 1 infrastructure) =====

namespace OMA.S_mo_129573

theorem x347_ks_sq {n : ℕ} (ds : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    koszulSign ds π * koszulSign ds π = 1 := by
  unfold koszulSign; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun p _ => x346_parSign_sq _ _

def x347_cp {n m : ℕ} (h : n = m) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  (finCongr h).trans (π.trans (finCongr h).symm)

theorem x347_cp_apply {n m : ℕ} (h : n = m) (π : Equiv.Perm (Fin m)) (i : Fin n) :
    Fin.cast h (x347_cp h π i) = π (Fin.cast h i) := by
  simp [x347_cp]

theorem x347_ks_cast {n m : ℕ} (h : n = m) (ds : Fin m → ℤ) (π : Equiv.Perm (Fin m)) :
    koszulSign (ds ∘ Fin.cast h) (x347_cp h π) = koszulSign ds π := by
  subst h
  have : x347_cp rfl π = π := by ext i; simp [x347_cp]
  rw [this]; rfl

theorem x347_ks_one {n : ℕ} (ds : Fin n → ℤ) : koszulSign ds 1 = 1 := by
  unfold koszulSign
  refine Finset.prod_eq_one fun p hp => ?_
  have := (Finset.mem_filter.1 hp).2
  simp only [Equiv.Perm.one_apply] at this
  exact absurd this.1 (lt_asymm this.2)

theorem x347_ks_fin1 (ds : Fin 1 → ℤ) (π : Equiv.Perm (Fin 1)) : koszulSign ds π = 1 := by
  rw [Subsingleton.elim π 1, x347_ks_one]

variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

/-- summand of the bracket sum -/
def x347_T (C : Contraction DL DV) (r s m : ℕ) (h : r + s = m) (ds : Fin m → ℤ) (x : Fin m → V)
    (σ : Equiv.Perm (Fin (r + s))) : L :=
  koszulSign (ds ∘ Fin.cast h) σ •
    DL.b (httF C r (fun a => ds (Fin.cast h (σ (Fin.castAdd s a))))
            (fun a => x (Fin.cast h (σ (Fin.castAdd s a)))))
         (httF C s (fun b => ds (Fin.cast h (σ (Fin.natAdd r b))))
            (fun b => x (Fin.cast h (σ (Fin.natAdd r b)))))

def x347_SymF (C : Contraction DL DV) (r : ℕ) : Prop :=
  ∀ (ds : Fin r → ℤ) (x : Fin r → V) (π : Equiv.Perm (Fin r)),
    httF C r (ds ∘ π) (x ∘ π) = koszulSign ds π • httF C r ds x

theorem x347_T_block (C : Contraction DL DV) (r s m : ℕ) (h : r + s = m) (ds : Fin m → ℤ)
    (x : Fin m → V) (hr : x347_SymF C r) (hs : x347_SymF C s) (σ : Equiv.Perm (Fin (r + s)))
    (α : Equiv.Perm (Fin r)) (β : Equiv.Perm (Fin s)) :
    x347_T C r s m h ds x (σ * x347_sp α β) = x347_T C r s m h ds x σ := by
  unfold x347_T
  have e1 : (fun a => ds (Fin.cast h ((σ * x347_sp α β) (Fin.castAdd s a)))) =
      (fun a => ds (Fin.cast h (σ (Fin.castAdd s a)))) ∘ α := by
    funext a; simp [x347_sp_L]
  have e2 : (fun a => x (Fin.cast h ((σ * x347_sp α β) (Fin.castAdd s a)))) =
      (fun a => x (Fin.cast h (σ (Fin.castAdd s a)))) ∘ α := by
    funext a; simp [x347_sp_L]
  have e3 : (fun b => ds (Fin.cast h ((σ * x347_sp α β) (Fin.natAdd r b)))) =
      (fun b => ds (Fin.cast h (σ (Fin.natAdd r b)))) ∘ β := by
    funext a; simp [x347_sp_R]
  have e4 : (fun b => x (Fin.cast h ((σ * x347_sp α β) (Fin.natAdd r b)))) =
      (fun b => x (Fin.cast h (σ (Fin.natAdd r b)))) ∘ β := by
    funext a; simp [x347_sp_R]
  rw [e1, e2, e3, e4, hr, hs, x346_koszul_mul, x347_koszul_sp]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  have q1 := x347_ks_sq (fun a => ds (Fin.cast h (σ (Fin.castAdd s a)))) α
  have q2 := x347_ks_sq (fun b => ds (Fin.cast h (σ (Fin.natAdd r b)))) β
  simp only [Function.comp_apply] at q1 q2 ⊢
  linear_combination (koszulSign (ds ∘ Fin.cast h) σ *
    koszulSign (fun b => ds (Fin.cast h (σ (Fin.natAdd r b)))) β *
    koszulSign (fun b => ds (Fin.cast h (σ (Fin.natAdd r b)))) β) * q1 +
    koszulSign (ds ∘ Fin.cast h) σ * q2

theorem x347_T_perm (C : Contraction DL DV) (r s m : ℕ) (h : r + s = m) (ds : Fin m → ℤ)
    (x : Fin m → V) (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin (r + s))) :
    x347_T C r s m h (ds ∘ π) (x ∘ π) σ =
      koszulSign ds π • x347_T C r s m h ds x (x347_cp h π * σ) := by
  unfold x347_T
  have e : (ds ∘ π) ∘ Fin.cast h = (ds ∘ Fin.cast h) ∘ x347_cp h π := by
    funext i; simp only [Function.comp_apply, x347_cp_apply]
  rw [e, x346_koszul_mul (ds ∘ Fin.cast h) (x347_cp h π) σ, x347_ks_cast]
  simp only [Function.comp_apply, Equiv.Perm.mul_apply, x347_cp_apply, smul_smul, ← mul_assoc,
    x347_ks_sq, one_mul]

theorem x347_mu_eqT (C : Contraction DL DV) (k : ℕ) (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) :
    httMu C (k + 2) ds x = (1 / 2 : ℚ) • ∑ r : Fin (k + 1),
      ∑ τ ∈ Finset.univ.filter (IsUnshuffle (r.val + 1) ((k + 2) - (r.val + 1))),
        x347_T C (r.val + 1) ((k + 2) - (r.val + 1)) (k + 2) (by omega) ds x τ :=
  x346_mu_eq C k ds x

theorem x347_Tsum (C : Contraction DL DV) (r s m : ℕ) (h : r + s = m) (ds : Fin m → ℤ)
    (x : Fin m → V) (hr : x347_SymF C r) (hs : x347_SymF C s) (π : Equiv.Perm (Fin m)) :
    ∑ τ ∈ Finset.univ.filter (IsUnshuffle r s), x347_T C r s m h (ds ∘ π) (x ∘ π) τ =
      koszulSign ds π • ∑ τ ∈ Finset.univ.filter (IsUnshuffle r s), x347_T C r s m h ds x τ := by
  have U1 := x347_unsh_sum (fun σ => x347_T C r s m h (ds ∘ π) (x ∘ π) σ)
    (fun τ α β => x347_T_block C r s m h _ _ hr hs τ α β)
  have U2 := x347_unsh_sum (fun σ => x347_T C r s m h ds x σ)
    (fun τ α β => x347_T_block C r s m h _ _ hr hs τ α β)
  have E : ∑ σ, x347_T C r s m h (ds ∘ π) (x ∘ π) σ =
      koszulSign ds π • ∑ σ, x347_T C r s m h ds x σ := by
    simp only [x347_T_perm, ← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft (x347_cp h π)) (fun σ => x347_T C r s m h ds x σ)
  rw [U1, U2, smul_comm] at E
  have hc : ((r.factorial * s.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  exact smul_right_injective L hc E

theorem x347_sym (C : Contraction DL DV) (k : ℕ) : x347_SymF C k ∧
    ∀ (ds : Fin k → ℤ) (x : Fin k → V) (π : Equiv.Perm (Fin k)),
      httMu C k (ds ∘ π) (x ∘ π) = koszulSign ds π • httMu C k ds x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ =>
    refine ⟨fun ds x π => ?_, fun ds x π => ?_⟩
    · rw [x346_F_zero, x346_F_zero, smul_zero]
    · unfold httMu; rw [httPair, httPair, smul_zero]
  | 1, _ =>
    refine ⟨fun ds x π => ?_, fun ds x π => ?_⟩
    · rw [x346_F_one, x346_F_one, x347_ks_fin1, one_smul, Subsingleton.elim π 1]; rfl
    · rw [x346_mu_one, x346_mu_one, smul_zero]
  | k + 2, ih =>
    have hmu : ∀ (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) (π : Equiv.Perm (Fin (k + 2))),
        httMu C (k + 2) (ds ∘ π) (x ∘ π) = koszulSign ds π • httMu C (k + 2) ds x := by
      intro ds x π
      rw [x347_mu_eqT, x347_mu_eqT, smul_comm (koszulSign ds π) (1 / 2 : ℚ)]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact x347_Tsum C _ _ _ _ ds x ((ih _ (by omega)).1) ((ih _ (by omega)).1) π
    refine ⟨fun ds x π => ?_, hmu⟩
    rw [x346_F_succ_succ, x346_F_succ_succ, hmu, map_smul, smul_neg]

theorem x347_symQ (C : Contraction DL DV) (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V)
    (π : Equiv.Perm (Fin k)) :
    httQ C k (ds ∘ π) (x ∘ π) = koszulSign ds π • httQ C k ds x := by
  match k with
  | 0 => rw [httQ, httQ, smul_zero]
  | 1 => rw [httQ, httQ, x347_ks_fin1, one_smul, Subsingleton.elim π 1]; rfl
  | k + 2 => rw [x346_Q_succ_succ, x346_Q_succ_succ, (x347_sym C (k + 2)).2, map_smul]

end OMA.S_mo_129573

-- ===== X347 part j (Pillar 1b/1c reduced to E_n = 0) =====

namespace OMA.S_mo_129573

variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x347_F_split (C : Contraction DL DV) (m : ℕ) (ds : Fin m → ℤ) (x : Fin m → V) :
    httF C m ds x = (if h : m = 1 then C.i (x ⟨0, by omega⟩) else 0) - C.h (httMu C m ds x) := by
  match m with
  | 0 => rw [x346_F_zero]; unfold httMu; rw [httPair]; simp
  | 1 => rw [x346_F_one, x346_mu_one]; simp
  | k + 2 => rw [x346_F_succ_succ]; simp

theorem x347_Q_split (C : Contraction DL DV) (m : ℕ) (ds : Fin m → ℤ) (x : Fin m → V) :
    httQ C m ds x = (if h : m = 1 then DV.d (x ⟨0, by omega⟩) else 0) + C.p (httMu C m ds x) := by
  match m with
  | 0 => rw [httQ]; unfold httMu; rw [httPair]; simp
  | 1 => rw [httQ, x346_mu_one]; simp
  | k + 2 => rw [httQ]; simp

theorem x347_unsh_n0 (n : ℕ) : Finset.univ.filter (IsUnshuffle n 0) = {1} := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have hm : StrictMono (τ : Fin n → Fin n) := fun i j hij => h.1 i j hij
    let o : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective _ hm τ.surjective
    have : o = OrderIso.refl _ := Subsingleton.elim _ _
    ext i; exact congrArg Fin.val (congrArg (fun f : Fin n ≃o Fin n => f i) this)
  · rintro rfl; exact ⟨fun i j h => h, fun i => i.elim0⟩

theorem x347_lastQ {M : Type} [AddCommGroup M] [Module ℚ M] (C : Contraction DL DV)
    (n r' s' : ℕ) (hs : s' = 0) (h : r' + s' = n) (ds : Fin n → ℤ) (x : Fin n → V) (g : V → M) :
    ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'), koszulSign (ds ∘ Fin.cast h) τ •
      g (httQ C r' (fun a => ds (Fin.cast h (τ (Fin.castAdd s' a))))
        (fun a => x (Fin.cast h (τ (Fin.castAdd s' a))))) = g (httQ C n ds x) := by
  subst hs; subst h
  rw [x347_unsh_n0, Finset.sum_singleton, x347_ks_one, one_smul]
  rfl

/-- the obstruction element `E_n` -/
def x347_E (C : Contraction DL DV) (n : ℕ) (ds : Fin n → ℤ) (x : Fin n → V) : L :=
  DL.d (httMu C n ds x) + ∑ r : Fin n,
    ∑ τ ∈ Finset.univ.filter (IsUnshuffle (r.val + 1) (n - (r.val + 1))),
      koszulSign (ds ∘ Fin.cast (by omega)) τ •
        httMu C (n - (r.val + 1) + 1)
          (Fin.cons (1 + ∑ a : Fin (r.val + 1),
              ds (Fin.cast (by omega) (τ (Fin.castAdd (n - (r.val + 1)) a))))
            (fun b => ds (Fin.cast (by omega) (τ (Fin.natAdd (r.val + 1) b)))))
          (Fin.cons (httQ C (r.val + 1)
              (fun a => ds (Fin.cast (by omega) (τ (Fin.castAdd (n - (r.val + 1)) a))))
              (fun a => x (Fin.cast (by omega) (τ (Fin.castAdd (n - (r.val + 1)) a)))))
            (fun b => x (Fin.cast (by omega) (τ (Fin.natAdd (r.val + 1) b)))))

theorem x347_1c_of_E (C : Contraction DL DV) (n : ℕ) (hn : 2 ≤ n) (ds : Fin n → ℤ) (x : Fin n → V)
    (hE : x347_E C n ds x = 0) :
          DL.d (httF C n ds x) + httMu C n ds x =
          ∑ r : Fin n,
            let r' : ℕ := r.val + 1
            let s' : ℕ := n - r'
            let hsum : r' + s' = n := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                httF C (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b)))) := by
  have hS := eq_neg_of_add_eq_zero_right hE
  simp only [x347_F_split, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum,
    Function.comp_apply]
  rw [hS, dif_neg (by omega)]
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · have e1 : n - ((⟨n - 1, by omega⟩ : Fin n).val + 1) + 1 = 1 := by simp; omega
    simp only [dif_pos e1, Fin.zero_eta, Fin.cons_zero]
    rw [x347_lastQ C n ((⟨n - 1, by omega⟩ : Fin n).val + 1) (n - ((⟨n - 1, by omega⟩ : Fin n).val + 1))
      (by simp; omega) _ ds x C.i, x347_Q_split, dif_neg (by omega)]
    have hom := C.homotopy (httMu C n ds x)
    simp only [map_sub, map_neg, map_zero, zero_sub, map_add]
    linear_combination (norm := module) -hom
  · intro b _ hb
    have : n - (b.val + 1) + 1 ≠ 1 := by
      have := b.isLt; have : b.val ≠ n - 1 := fun h => hb (Fin.ext h); omega
    simp only [dif_neg this, smul_zero, Finset.sum_const_zero]
  · simp

theorem x347_Q_split_cons (C : Contraction DL DV) (m : ℕ) (d : ℤ) (ds : Fin m → ℤ) (v : V)
    (x : Fin m → V) :
    httQ C (m + 1) (Fin.cons d ds) (Fin.cons v x) =
      (if m = 0 then DV.d v else 0) + C.p (httMu C (m + 1) (Fin.cons d ds) (Fin.cons v x)) := by
  rw [x347_Q_split]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [dif_neg (by omega), if_neg hm]

theorem x347_1b_of_E (C : Contraction DL DV) (n : ℕ) (hn : 2 ≤ n) (ds : Fin n → ℤ) (x : Fin n → V)
    (hE : x347_E C n ds x = 0) :
          (∑ r : Fin n,
            let r' : ℕ := r.val + 1
            let s' : ℕ := n - r'
            let hsum : r' + s' = n := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                httQ C (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b))))) = 0 := by
  have hS := eq_neg_of_add_eq_zero_right hE
  simp only [x347_Q_split_cons, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum,
    Function.comp_apply]
  rw [hS]
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · have e1 : n - ((⟨n - 1, by omega⟩ : Fin n).val + 1) = 0 := by simp; omega
    simp only [if_pos e1]
    rw [x347_lastQ C n ((⟨n - 1, by omega⟩ : Fin n).val + 1) (n - ((⟨n - 1, by omega⟩ : Fin n).val + 1))
      (by simp; omega) _ ds x DV.d, x347_Q_split, dif_neg (by omega)]
    rw [map_add, map_zero, zero_add, C.p_chain, map_neg, add_neg_cancel]
  · intro b _ hb
    have : n - (b.val + 1) ≠ 0 := by
      have := b.isLt; have : b.val ≠ n - 1 := fun h => hb (Fin.ext h); omega
    simp only [if_neg this, smul_zero, Finset.sum_const_zero]
  · simp

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

theorem x348_ps_add_r (a b c : ℤ) : parSign c (a + b) = parSign c a * parSign c b := by
  rw [x346_parSign_comm, x347_ps_add, x346_parSign_comm a, x346_parSign_comm b]

theorem x348_ps_zero (a : ℤ) : parSign a 0 = 1 := by simp [parSign]

theorem x348_ps_prod_l {ι : Type} (s : Finset ι) (g : ι → ℤ) (c : ℤ) :
    ∏ i ∈ s, parSign (g i) c = parSign (∑ i ∈ s, g i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [x346_parSign_comm, x348_ps_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, x347_ps_add]

theorem x348_ps_prod_r {ι : Type} (s : Finset ι) (g : ι → ℤ) (c : ℤ) :
    ∏ i ∈ s, parSign c (g i) = parSign c (∑ i ∈ s, g i) := by
  simp only [x346_parSign_comm c]; exact x348_ps_prod_l s g c

variable {N : ℕ}

def x348_eps (ds : Fin N → ℤ) (A B : Finset (Fin N)) : ℚ :=
  ∏ a ∈ A, ∏ b ∈ B.filter (· < a), parSign (ds a) (ds b)

def x348_D (ds : Fin N → ℤ) (A : Finset (Fin N)) : ℤ := ∑ a ∈ A, ds a

def x348_emb (A : Finset (Fin N)) : Fin A.card ↪o Fin N := A.orderEmbOfFin rfl

theorem x348_D_union (ds : Fin N → ℤ) {A B : Finset (Fin N)} (h : Disjoint A B) :
    x348_D ds (A ∪ B) = x348_D ds A + x348_D ds B := sum_union h

theorem x348_eps_union_l (ds : Fin N → ℤ) {A B : Finset (Fin N)} (C : Finset (Fin N))
    (h : Disjoint A B) : x348_eps ds (A ∪ B) C = x348_eps ds A C * x348_eps ds B C :=
  prod_union h

theorem x348_eps_union_r (ds : Fin N → ℤ) (A : Finset (Fin N)) {B C : Finset (Fin N)}
    (h : Disjoint B C) : x348_eps ds A (B ∪ C) = x348_eps ds A B * x348_eps ds A C := by
  unfold x348_eps; rw [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [filter_union, prod_union (disjoint_filter_filter h)]

theorem x348_eps_empty_r (ds : Fin N → ℤ) (A : Finset (Fin N)) : x348_eps ds A ∅ = 1 := by
  simp [x348_eps]

theorem x348_eps_empty_l (ds : Fin N → ℤ) (B : Finset (Fin N)) : x348_eps ds ∅ B = 1 := by
  simp [x348_eps]

theorem x348_eps_swap (ds : Fin N → ℤ) {A B : Finset (Fin N)} (h : Disjoint A B) :
    x348_eps ds A B * x348_eps ds B A = parSign (x348_D ds A) (x348_D ds B) := by
  unfold x348_eps x348_D
  have e2 : (∏ b ∈ B, ∏ a ∈ A.filter (· < b), parSign (ds b) (ds a)) =
      ∏ a ∈ A, ∏ b ∈ B.filter (fun b => ¬ b < a), parSign (ds a) (ds b) := by
    rw [prod_comm' (t' := A) (s' := fun a => B.filter (fun b => ¬ b < a))]
    · refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => x346_parSign_comm _ _
    · intro b a
      simp only [mem_filter]
      constructor
      · rintro ⟨hb, ha, hab⟩; exact ⟨⟨hb, not_lt.mpr hab.le⟩, ha⟩
      · rintro ⟨⟨hb, hab⟩, ha⟩
        refine ⟨hb, ha, lt_of_le_of_ne (not_lt.mp hab) ?_⟩
        rintro rfl; exact Finset.disjoint_left.mp h ha hb
  rw [e2, ← prod_mul_distrib, ← x348_ps_prod_l]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_filter_mul_prod_filter_not, x348_ps_prod_r]

theorem x348_eps_sq (ds : Fin N → ℤ) (A B : Finset (Fin N)) :
    x348_eps ds A B * x348_eps ds A B = 1 := by
  unfold x348_eps; rw [← prod_mul_distrib]
  refine prod_eq_one fun a _ => ?_
  rw [← prod_mul_distrib]; exact prod_eq_one fun b _ => x346_parSign_sq _ _

theorem x348_eps_swap' (ds : Fin N → ℤ) {A B : Finset (Fin N)} (h : Disjoint A B) :
    x348_eps ds B A = parSign (x348_D ds A) (x348_D ds B) * x348_eps ds A B := by
  rw [← x348_eps_swap ds h, mul_comm (x348_eps ds A B), mul_assoc, x348_eps_sq, mul_one]

theorem x348_img_emb (A : Finset (Fin N)) : univ.image (x348_emb A) = A := by
  ext a
  simp only [mem_image, mem_univ, true_and]
  rw [← Set.mem_range (f := (x348_emb A : Fin A.card → Fin N))]
  unfold x348_emb
  rw [Finset.range_orderEmbOfFin]; rfl

theorem x348_sum_emb {M : Type} [AddCommMonoid M] (A : Finset (Fin N)) (g : Fin N → M) :
    ∑ a, g (x348_emb A a) = ∑ a ∈ A, g a := by
  conv_rhs => rw [← x348_img_emb A]
  rw [sum_image (fun a _ b _ h => (x348_emb A).injective h)]

theorem x348_oef {M : Type} (A : Finset (Fin N)) (G : (k : ℕ) → (Fin k → Fin N) → M) (k : ℕ)
    (h : A.card = k) : G k (A.orderEmbOfFin h) = G A.card (x348_emb A) := by
  subst h; rfl

theorem x348_nat {M : Type} (G : (k : ℕ) → (Fin k → Fin N) → M) (k : ℕ) (i : Fin k → Fin N)
    (hi : StrictMono i) : G k i = G (univ.image i).card (x348_emb (univ.image i)) := by
  have hc : (univ.image i).card = k := by
    rw [card_image_of_injective _ hi.injective, card_fin]
  have : i = (univ.image i).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun x => by simp) hi
  exact (congrArg (G k) this).trans (x348_oef _ G k hc)

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

theorem x348_unsh_card (r s : ℕ) : (univ.filter (IsUnshuffle r s)).card = (r + s).choose r := by
  have U := x347_unsh_sum (r := r) (s := s) (M := ℚ) (fun _ => (1 : ℚ)) (fun _ _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul] at U
  have h := Nat.add_choose_mul_factorial_mul_factorial r s
  rw [← Nat.choose_symm_add] at h
  have hpos : ((r.factorial * s.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have : ((univ.filter (IsUnshuffle r s)).card : ℚ) = ((r + s).choose r : ℕ) := by
    apply mul_left_cancel₀ hpos
    rw [← U, ← h]; push_cast; ring
  exact_mod_cast this

variable {N : ℕ}

theorem x348_unsh_pair {r s : ℕ} (τ : Equiv.Perm (Fin (r + s))) (hτ : IsUnshuffle r s τ)
    (p1 p2 : Fin (r + s)) (h12 : p1 < p2) (h21 : τ p2 < τ p1) :
    ∃ i j, p1 = Fin.castAdd s i ∧ p2 = Fin.natAdd r j := by
  induction p1 using Fin.addCases with
  | left i =>
    induction p2 using Fin.addCases with
    | left i' => exact absurd h21 (lt_asymm (hτ.1 i i' h12))
    | right j => exact ⟨i, j, rfl, rfl⟩
  | right j =>
    induction p2 using Fin.addCases with
    | left i' =>
      have h' := Fin.lt_def.mp h12
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
      have := i'.isLt; omega
    | right j' =>
      refine absurd h21 (lt_asymm (hτ.2 j j' ?_))
      have h' := Fin.lt_def.mp h12
      simp only [Fin.val_natAdd] at h'
      exact Fin.lt_def.mpr (by omega)

theorem x348_L_mono {n r s : ℕ} (h : r + s = n) (e : Fin n → Fin N) (he : StrictMono e)
    (τ : Equiv.Perm (Fin (r + s))) (hτ : IsUnshuffle r s τ) :
    StrictMono (fun a => e (Fin.cast h (τ (Fin.castAdd s a)))) :=
  fun i j hij => he (by simp only [Fin.lt_def, Fin.val_cast]; exact hτ.1 i j hij)

theorem x348_R_mono {n r s : ℕ} (h : r + s = n) (e : Fin n → Fin N) (he : StrictMono e)
    (τ : Equiv.Perm (Fin (r + s))) (hτ : IsUnshuffle r s τ) :
    StrictMono (fun b => e (Fin.cast h (τ (Fin.natAdd r b)))) :=
  fun i j hij => he (by simp only [Fin.lt_def, Fin.val_cast]; exact hτ.2 i j hij)

theorem x348_img_R {n r s : ℕ} (h : r + s = n) (e : Fin n → Fin N) (he : StrictMono e)
    (τ : Equiv.Perm (Fin (r + s))) :
    univ.image (fun b => e (Fin.cast h (τ (Fin.natAdd r b)))) =
      univ.image e \ univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a)))) := by
  ext a
  simp only [mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro ⟨a', ha'⟩
    have := congrArg Fin.val (τ.injective (Fin.cast_injective h (he.injective ha')))
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := a'.isLt; omega
  · rintro ⟨⟨j, rfl⟩, hn⟩
    obtain ⟨k, hk⟩ := τ.surjective (Fin.cast h.symm j)
    induction k using Fin.addCases with
    | left i => exact absurd ⟨i, by rw [hk]; simp⟩ hn
    | right b => exact ⟨b, by rw [hk]; simp⟩

theorem x348_eps_pairs (ds : Fin N → ℤ) (I J : Finset (Fin N)) :
    x348_eps ds I J = ∏ p ∈ (I ×ˢ J).filter (fun p => p.2 < p.1), parSign (ds p.1) (ds p.2) := by
  unfold x348_eps
  rw [prod_filter, prod_product]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_filter]

theorem x348_ks_eps {n r s : ℕ} (h : r + s = n) (e : Fin n → Fin N) (he : StrictMono e)
    (ds : Fin N → ℤ) (τ : Equiv.Perm (Fin (r + s))) (hτ : IsUnshuffle r s τ) :
    koszulSign ((ds ∘ e) ∘ Fin.cast h) τ =
      x348_eps ds (univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a)))))
        (univ.image (fun b => e (Fin.cast h (τ (Fin.natAdd r b))))) := by
  rw [x348_eps_pairs]
  unfold koszulSign
  refine prod_bij (fun p _ => (e (Fin.cast h (τ p.1)), e (Fin.cast h (τ p.2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨i, j, h1, h2⟩ := x348_unsh_pair τ hτ p.1 p.2 hp.1 hp.2
    simp only [mem_filter, mem_product, mem_image, mem_univ, true_and]
    refine ⟨⟨⟨i, by rw [h1]⟩, ⟨j, by rw [h2]⟩⟩, he ?_⟩
    simp only [Fin.lt_def, Fin.val_cast]; exact hp.2
  · intro p hp p' hp' hpp
    simp only [Prod.mk.injEq] at hpp
    exact Prod.ext (τ.injective (Fin.cast_injective h (he.injective hpp.1)))
      (τ.injective (Fin.cast_injective h (he.injective hpp.2)))
  · rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product, mem_image, mem_univ, true_and] at hab
    obtain ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, hlt⟩ := hab
    refine ⟨(Fin.castAdd s i, Fin.natAdd r j), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨Fin.lt_def.mpr (by simp only [Fin.val_natAdd, Fin.val_castAdd]; have := i.isLt; omega), ?_⟩
    exact (Fin.cast_lt_cast h).mp (he.lt_iff_lt.mp hlt)
  · intro p _; rfl

theorem x348_bridge {M : Type} [AddCommGroup M] [Module ℚ M] (n r s : ℕ) (h : r + s = n)
    (e : Fin n → Fin N) (he : StrictMono e) (ds : Fin N → ℤ)
    (Ψ : (r : ℕ) → (Fin r → Fin N) → (s : ℕ) → (Fin s → Fin N) → M) :
    ∑ τ ∈ univ.filter (IsUnshuffle r s), koszulSign ((ds ∘ e) ∘ Fin.cast h) τ •
        Ψ r (fun a => e (Fin.cast h (τ (Fin.castAdd s a)))) s
          (fun b => e (Fin.cast h (τ (Fin.natAdd r b)))) =
      ∑ A ∈ (univ.image e).powerset.filter (fun A => A.card = r),
        x348_eps ds A (univ.image e \ A) •
          Ψ A.card (x348_emb A) (univ.image e \ A).card (x348_emb (univ.image e \ A)) := by
  have hinj : ∀ τ₁ ∈ univ.filter (IsUnshuffle r s), ∀ τ₂ ∈ univ.filter (IsUnshuffle r s),
      univ.image (fun a => e (Fin.cast h (τ₁ (Fin.castAdd s a)))) =
        univ.image (fun a => e (Fin.cast h (τ₂ (Fin.castAdd s a)))) → τ₁ = τ₂ := by
    intro τ₁ h₁ τ₂ h₂ hI
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have hc : (univ.image (fun a => e (Fin.cast h (τ₁ (Fin.castAdd s a))))).card = r := by
      rw [card_image_of_injective _ (x348_L_mono h e he τ₁ h₁).injective, card_fin]
    have hc' : (univ.image (fun b => e (Fin.cast h (τ₁ (Fin.natAdd r b))))).card = s := by
      rw [card_image_of_injective _ (x348_R_mono h e he τ₁ h₁).injective, card_fin]
    have eL1 := Finset.orderEmbOfFin_unique hc (fun x => by simp) (x348_L_mono h e he τ₁ h₁)
    have eL2 := Finset.orderEmbOfFin_unique hc (fun x => by rw [hI]; simp)
      (x348_L_mono h e he τ₂ h₂)
    have eR1 := Finset.orderEmbOfFin_unique hc' (fun x => by simp) (x348_R_mono h e he τ₁ h₁)
    have eR2 := Finset.orderEmbOfFin_unique hc'
      (fun x => by rw [x348_img_R h e he τ₁, hI, ← x348_img_R h e he τ₂]; simp)
      (x348_R_mono h e he τ₂ h₂)
    ext1 k
    induction k using Fin.addCases with
    | left i =>
      have := congrFun (eL1.trans eL2.symm) i
      exact Fin.cast_injective h (he.injective this)
    | right j =>
      have := congrFun (eR1.trans eR2.symm) j
      exact Fin.cast_injective h (he.injective this)
  have hmaps : ∀ τ ∈ univ.filter (IsUnshuffle r s),
      univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a)))) ∈
        (univ.image e).powerset.filter (fun A => A.card = r) := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    simp only [mem_filter, mem_powerset]
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [mem_image, mem_univ, true_and] at ha ⊢
      obtain ⟨i, rfl⟩ := ha; exact ⟨_, rfl⟩
    · rw [card_image_of_injective _ (x348_L_mono h e he τ hτ).injective, card_fin]
  refine sum_bij (fun τ _ => univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a))))) hmaps
    (fun τ₁ h₁ τ₂ h₂ hI => hinj τ₁ h₁ τ₂ h₂ hI) ?_ ?_
  · intro A hA
    obtain ⟨τ, hτ, hτA⟩ := Finset.surj_on_of_inj_on_of_card_le
      (fun τ _ => univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a))))) hmaps
      (fun τ₁ τ₂ h₁ h₂ hI => hinj τ₁ h₁ τ₂ h₂ hI) (by
        rw [x348_unsh_card, ← powersetCard_eq_filter, card_powersetCard,
          card_image_of_injective _ he.injective, card_fin, h]) A hA
    exact ⟨τ, hτ, hτA.symm⟩
  · intro τ hτ
    have hτ' := (mem_filter.mp hτ).2
    rw [x348_ks_eps h e he ds τ hτ', x348_img_R h e he τ]
    congr 1
    rw [x348_nat (fun k i => Ψ k i s (fun b => e (Fin.cast h (τ (Fin.natAdd r b)))))
      r _ (x348_L_mono h e he τ hτ')]
    have := x348_nat (fun k i => Ψ (univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a))))).card
      (x348_emb (univ.image (fun a => e (Fin.cast h (τ (Fin.castAdd s a)))))) k i) s _
      (x348_R_mono h e he τ hτ')
    rw [this, x348_img_R h e he τ]

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {N : ℕ}

theorem x348_fiber {M : Type} [AddCommMonoid M] (m : ℕ) (P : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → M) :
    ∑ r : Fin m, ∑ A ∈ P.filter (fun A => A.card = r.val + 1), g A =
      ∑ A ∈ P.filter (fun A => A ≠ ∅ ∧ A.card ≤ m), g A := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  split_ifs with h
  · have h1 : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h.1)
    rw [sum_eq_single (⟨A.card - 1, by omega⟩ : Fin m)]
    · rw [if_pos (by simp; omega)]
    · intro b _ hb; rw [if_neg]; intro hc; apply hb; ext; simp; omega
    · simp
  · refine sum_eq_zero fun r _ => if_neg ?_
    intro hc; apply h
    refine ⟨?_, by omega⟩
    intro he; rw [he] at hc; simp at hc

variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

def x348_fS (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V) (T : Finset (Fin N)) : L :=
  httF C T.card (ds ∘ x348_emb T) (x ∘ x348_emb T)

def x348_qS (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V) (T : Finset (Fin N)) : V :=
  httQ C T.card (ds ∘ x348_emb T) (x ∘ x348_emb T)

def x348_fP (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V) (v : V) (d : ℤ)
    (U : Finset (Fin N)) : L :=
  httF C (U.card + 1) (Fin.cons d (ds ∘ x348_emb U)) (Fin.cons v (x ∘ x348_emb U))

def x348_mP (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V) (v : V) (d : ℤ)
    (U : Finset (Fin N)) : L :=
  httMu C (U.card + 1) (Fin.cons d (ds ∘ x348_emb U)) (Fin.cons v (x ∘ x348_emb U))

theorem x348_small {M : Type} [AddCommMonoid M] (I : Finset (Fin N)) (hI : I.card ≤ 1)
    (g : Finset (Fin N) → M) : ∑ A ∈ I.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ I), g A = 0 := by
  refine sum_eq_zero fun A hA => ?_
  simp only [mem_filter, mem_powerset] at hA
  have h1 : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hA.2.1)
  exact absurd (eq_of_subset_of_card_le hA.1 (by omega)) hA.2.2

theorem x348_mu_sub (C : Contraction DL DV) (n : ℕ) (e : Fin n → Fin N) (he : StrictMono e)
    (ds : Fin N → ℤ) (x : Fin N → V) :
    httMu C n (ds ∘ e) (x ∘ e) = (1 / 2 : ℚ) • ∑ A ∈ (univ.image e).powerset.filter
        (fun A => A ≠ ∅ ∧ A ≠ univ.image e),
      x348_eps ds A (univ.image e \ A) •
        DL.b (x348_fS C ds x A) (x348_fS C ds x (univ.image e \ A)) := by
  match n, e, he with
  | 0, e, he =>
    rw [x348_small _ (by rw [card_image_of_injective _ he.injective]; simp), smul_zero]
    unfold httMu; rw [httPair]
  | 1, e, he =>
    rw [x348_small _ (by rw [card_image_of_injective _ he.injective]; simp), smul_zero]
    exact x346_mu_one C _ _
  | k + 2, e, he =>
    rw [x346_mu_eq]
    congr 1
    have hf : (univ.image e).powerset.filter (fun A => A ≠ ∅ ∧ A ≠ univ.image e) =
        (univ.image e).powerset.filter (fun A => A ≠ ∅ ∧ A.card ≤ k + 1) := by
      refine filter_congr fun A hA => ?_
      rw [mem_powerset] at hA
      have hc : (univ.image e).card = k + 2 := by
        rw [card_image_of_injective _ he.injective, card_fin]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA, h2⟩); omega
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h => ?_⟩
        rw [h] at h2; omega
    rw [hf, ← x348_fiber]
    refine sum_congr rfl fun r _ => ?_
    refine (x348_bridge (k + 2) (r.val + 1) ((k + 2) - (r.val + 1)) (by omega) e he ds
      (fun k i s j => DL.b (httF C k (ds ∘ i) (x ∘ i)) (httF C s (ds ∘ j) (x ∘ j)))).trans ?_
    rfl

/-- the `1c` identity at arity `n` (statement form) -/
def x348_P1c (C : Contraction DL DV) (n : ℕ) (ds : Fin n → ℤ) (x : Fin n → V) : Prop :=
          DL.d (httF C n ds x) + httMu C n ds x =
          ∑ r : Fin n,
            let r' : ℕ := r.val + 1
            let s' : ℕ := n - r'
            let hsum : r' + s' = n := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                httF C (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b))))

theorem x348_1c_sub (C : Contraction DL DV) (n : ℕ) (e : Fin n → Fin N) (he : StrictMono e)
    (ds : Fin N → ℤ) (x : Fin N → V) (hc : x348_P1c C n (ds ∘ e) (x ∘ e)) :
    DL.d (httF C n (ds ∘ e) (x ∘ e)) + httMu C n (ds ∘ e) (x ∘ e) =
      ∑ A ∈ (univ.image e).powerset.filter (fun A => A ≠ ∅),
        x348_eps ds A (univ.image e \ A) •
          x348_fP C ds x (x348_qS C ds x A) (1 + x348_D ds A) (univ.image e \ A) := by
  rw [hc]
  have hf : (univ.image e).powerset.filter (fun A => A ≠ ∅) =
      (univ.image e).powerset.filter (fun A => A ≠ ∅ ∧ A.card ≤ n) := by
    refine filter_congr fun A hA => ?_
    rw [mem_powerset] at hA
    have := card_le_card hA
    rw [card_image_of_injective _ he.injective, card_fin] at this
    exact ⟨fun h => ⟨h, this⟩, fun h => h.1⟩
  rw [hf, ← x348_fiber]
  refine sum_congr rfl fun r _ => ?_
  refine (x348_bridge n (r.val + 1) (n - (r.val + 1)) (by omega) e he ds
    (fun k i s j => httF C (s + 1) (Fin.cons (1 + ∑ a : Fin k, ds (i a)) (ds ∘ j))
      (Fin.cons (httQ C k (ds ∘ i) (x ∘ i)) (x ∘ j)))).trans ?_
  refine sum_congr rfl fun A _ => ?_
  simp only [x348_fP, x348_qS, x348_D]
  rw [x348_sum_emb A ds]

theorem x348_E_sub (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V) :
    x347_E C N ds x = DL.d (httMu C N ds x) +
      ∑ A ∈ (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅),
        x348_eps ds A (univ \ A) •
          x348_mP C ds x (x348_qS C ds x A) (1 + x348_D ds A) (univ \ A) := by
  unfold x347_E
  congr 1
  have hf : (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅) =
      (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅ ∧ A.card ≤ N) := by
    refine filter_congr fun A hA => ?_
    have := card_le_univ A
    rw [Fintype.card_fin] at this
    exact ⟨fun h => ⟨h, this⟩, fun h => h.1⟩
  rw [hf, ← x348_fiber]
  refine sum_congr rfl fun r _ => ?_
  have B := x348_bridge N (r.val + 1) (N - (r.val + 1)) (by omega) id strictMono_id ds
    (fun k i s j => httMu C (s + 1) (Fin.cons (1 + ∑ a : Fin k, ds (i a)) (ds ∘ j))
      (Fin.cons (httQ C k (ds ∘ i) (x ∘ i)) (x ∘ j)))
  rw [image_id] at B
  refine B.trans ?_
  refine sum_congr rfl fun A _ => ?_
  simp only [x348_mP, x348_qS, x348_D]
  rw [x348_sum_emb A ds]

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {N : ℕ}

theorem x348_img_cons {k : ℕ} (j : Fin k → Fin N) :
    univ.image (Fin.cons 0 (Fin.succ ∘ j) : Fin (k + 1) → Fin (N + 1)) =
      insert 0 ((univ.image j).map (Fin.succEmb N)) := by
  ext a
  induction a using Fin.cases with
  | zero => simp only [mem_image, mem_univ, true_and, mem_insert, true_or, iff_true]; exact ⟨0, rfl⟩
  | succ a =>
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_map, Fin.coe_succEmb]
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => exact absurd hi (by simp only [Fin.cons_zero]; exact (Fin.succ_ne_zero a).symm)
      | succ i => right; exact ⟨j i, ⟨i, rfl⟩, by simpa using hi⟩
    · rintro (h | ⟨b, ⟨i, rfl⟩, hb⟩)
      · exact absurd h (Fin.succ_ne_zero a)
      · exact ⟨i.succ, by simpa using hb⟩

theorem x348_img_succ {k : ℕ} (j : Fin k → Fin N) :
    univ.image (Fin.succ ∘ j) = (univ.image j).map (Fin.succEmb N) := by
  ext a; simp [Fin.coe_succEmb]

theorem x348_cons_mono {k : ℕ} (j : Fin k → Fin N) (hj : StrictMono j) :
    StrictMono (Fin.cons 0 (Fin.succ ∘ j) : Fin (k + 1) → Fin (N + 1)) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b => simp [Fin.succ_pos]
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (not_lt.mpr (Fin.zero_le _))
    | succ b => simpa using hj (Fin.succ_lt_succ_iff.mp hab)

theorem x348_succ_mono {k : ℕ} (j : Fin k → Fin N) (hj : StrictMono j) :
    StrictMono (Fin.succ ∘ j) := fun a b hab => Fin.succ_lt_succ_iff.mpr (hj hab)

theorem x348_comp_cons {α : Type} {k : ℕ} (d : α) (ds : Fin N → α) (j : Fin k → Fin N) :
    (Fin.cons d ds : Fin (N + 1) → α) ∘ (Fin.cons 0 (Fin.succ ∘ j) : Fin (k + 1) → Fin (N + 1)) =
      Fin.cons d (ds ∘ j) := by
  funext a; induction a using Fin.cases <;> simp

theorem x348_comp_succ {α : Type} {k : ℕ} (d : α) (ds : Fin N → α) (j : Fin k → Fin N) :
    (Fin.cons d ds : Fin (N + 1) → α) ∘ (Fin.succ ∘ j) = ds ∘ j := by
  funext a; simp

theorem x348_eps_map (d : ℤ) (ds : Fin N → ℤ) (B C : Finset (Fin N)) :
    x348_eps (Fin.cons d ds) (B.map (Fin.succEmb N)) (C.map (Fin.succEmb N)) = x348_eps ds B C := by
  unfold x348_eps
  rw [prod_map]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_filter, prod_map, prod_filter]
  refine prod_congr rfl fun b _ => ?_
  simp [Fin.succ_lt_succ_iff]

theorem x348_eps_ins_l (ds : Fin (N + 1) → ℤ) (B C : Finset (Fin (N + 1))) (hB : (0 : Fin (N + 1)) ∉ B) :
    x348_eps ds (insert 0 B) C = x348_eps ds B C := by
  unfold x348_eps
  rw [prod_insert hB]
  have : C.filter (· < (0 : Fin (N + 1))) = ∅ := by
    ext b; simp [Fin.not_lt_zero]
  rw [this, prod_empty, one_mul]

theorem x348_eps_ins_r (d : ℤ) (ds : Fin N → ℤ) (B C : Finset (Fin N)) :
    x348_eps (Fin.cons d ds) (B.map (Fin.succEmb N)) (insert 0 (C.map (Fin.succEmb N))) =
      parSign (x348_D ds B) d * x348_eps ds B C := by
  rw [← x348_eps_map d ds B C]
  unfold x348_eps x348_D
  rw [← x348_ps_prod_l, prod_map, prod_map, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [filter_insert, if_pos (show (0 : Fin (N + 1)) < (Fin.succEmb N) a from Fin.succ_pos a),
    prod_insert (fun h => by
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h).1
      exact Fin.succ_ne_zero c hc)]
  simp

theorem x348_sd1 (U B : Finset (Fin N)) :
    insert 0 (U.map (Fin.succEmb N)) \ insert 0 (B.map (Fin.succEmb N)) =
      (U \ B).map (Fin.succEmb N) := by
  ext a; induction a using Fin.cases <;> simp [Fin.coe_succEmb]

theorem x348_sd2 (U B : Finset (Fin N)) :
    insert 0 (U.map (Fin.succEmb N)) \ (B.map (Fin.succEmb N)) =
      insert 0 ((U \ B).map (Fin.succEmb N)) := by
  ext a; induction a using Fin.cases <;> simp [Fin.coe_succEmb]

theorem x348_pow_split {M : Type} [AddCommMonoid M] (U : Finset (Fin N))
    (F : Finset (Fin (N + 1)) → M) :
    ∑ A ∈ (insert 0 (U.map (Fin.succEmb N))).powerset, F A =
      ∑ B ∈ U.powerset, F (B.map (Fin.succEmb N)) +
        ∑ B ∈ U.powerset, F (insert 0 (B.map (Fin.succEmb N))) := by
  rw [sum_powerset_insert (by simp)]
  simp only [map_eq_image]
  rw [powerset_image, sum_image, sum_image]
  · intro a _ b _ h; exact image_injective (Fin.succ_injective N) h
  · intro a _ b _ h; exact image_injective (Fin.succ_injective N) h

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {N : ℕ}
variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x348_fS_deg (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) (T : Finset (Fin N)) :
    DL.IsDeg (x348_D ds T) (x348_fS C ds x T) := by
  have := (x346_deg C T.card (ds ∘ x348_emb T) (x ∘ x348_emb T) (fun a => hx _)).1
  rwa [show ∑ a, (ds ∘ x348_emb T) a = x348_D ds T from x348_sum_emb T ds] at this

theorem x348_qS_deg (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) (T : Finset (Fin N)) :
    DV.IsDeg (1 + x348_D ds T) (x348_qS C ds x T) := by
  have := x346_degQ C T.card (ds ∘ x348_emb T) (x ∘ x348_emb T) (fun a => hx _)
  rwa [show ∑ a, (ds ∘ x348_emb T) a = x348_D ds T from x348_sum_emb T ds] at this

theorem x348_fP_deg (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) (v : V) (d : ℤ) (hv : DV.IsDeg d v) (U : Finset (Fin N)) :
    DL.IsDeg (d + x348_D ds U) (x348_fP C ds x v d U) := by
  have := (x346_deg C (U.card + 1) (Fin.cons d (ds ∘ x348_emb U)) (Fin.cons v (x ∘ x348_emb U))
    (fun a => by induction a using Fin.cases <;> simp [hv, hx])).1
  rw [Fin.sum_cons, show ∑ a, (ds ∘ x348_emb U) a = x348_D ds U from x348_sum_emb U ds] at this
  exact this

theorem x348_fS_succ (C : Contraction DL DV) (d : ℤ) (ds : Fin N → ℤ) (v : V) (x : Fin N → V)
    (B : Finset (Fin N)) :
    x348_fS C (Fin.cons d ds) (Fin.cons v x) (B.map (Fin.succEmb N)) = x348_fS C ds x B := by
  have := x348_nat (fun k i => httF C k ((Fin.cons d ds : Fin (N + 1) → ℤ) ∘ i)
    ((Fin.cons v x : Fin (N + 1) → V) ∘ i)) B.card (Fin.succ ∘ x348_emb B)
    (x348_succ_mono _ (x348_emb B).strictMono)
  rw [x348_img_succ, x348_img_emb, x348_comp_succ, x348_comp_succ] at this
  exact this.symm

theorem x348_fS_cons (C : Contraction DL DV) (d : ℤ) (ds : Fin N → ℤ) (v : V) (x : Fin N → V)
    (B : Finset (Fin N)) :
    x348_fS C (Fin.cons d ds) (Fin.cons v x) (insert 0 (B.map (Fin.succEmb N))) =
      x348_fP C ds x v d B := by
  have := x348_nat (fun k i => httF C k ((Fin.cons d ds : Fin (N + 1) → ℤ) ∘ i)
    ((Fin.cons v x : Fin (N + 1) → V) ∘ i)) (B.card + 1) (Fin.cons 0 (Fin.succ ∘ x348_emb B))
    (x348_cons_mono _ (x348_emb B).strictMono)
  rw [x348_img_cons, x348_img_emb, x348_comp_cons, x348_comp_cons] at this
  exact this.symm

theorem x348_mP_eq (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) (v : V) (d : ℤ) (hv : DV.IsDeg d v) (U : Finset (Fin N)) :
    x348_mP C ds x v d U = ∑ B ∈ U.powerset.filter (fun B => B ≠ U),
      x348_eps ds B (U \ B) • DL.b (x348_fP C ds x v d B) (x348_fS C ds x (U \ B)) := by
  have M := x348_mu_sub C (U.card + 1) (Fin.cons 0 (Fin.succ ∘ x348_emb U))
    (x348_cons_mono _ (x348_emb U).strictMono) (Fin.cons d ds) (Fin.cons v x)
  rw [x348_comp_cons, x348_comp_cons, x348_img_cons, x348_img_emb] at M
  unfold x348_mP
  rw [M, sum_filter, x348_pow_split]
  have e1 : ∑ B ∈ U.powerset, (if B.map (Fin.succEmb N) ≠ ∅ ∧
      B.map (Fin.succEmb N) ≠ insert 0 (U.map (Fin.succEmb N)) then
      x348_eps (Fin.cons d ds) (B.map (Fin.succEmb N))
        (insert 0 (U.map (Fin.succEmb N)) \ B.map (Fin.succEmb N)) •
      DL.b (x348_fS C (Fin.cons d ds) (Fin.cons v x) (B.map (Fin.succEmb N)))
        (x348_fS C (Fin.cons d ds) (Fin.cons v x)
          (insert 0 (U.map (Fin.succEmb N)) \ B.map (Fin.succEmb N))) else 0) =
      ∑ B ∈ U.powerset.filter (fun B => B ≠ ∅), parSign (x348_D ds B) d •
        x348_eps ds B (U \ B) • DL.b (x348_fS C ds x B) (x348_fP C ds x v d (U \ B)) := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    have h1 : B.map (Fin.succEmb N) ≠ insert 0 (U.map (Fin.succEmb N)) := by
      intro h
      have : (0 : Fin (N + 1)) ∈ B.map (Fin.succEmb N) := by rw [h]; exact mem_insert_self _ _
      obtain ⟨c, _, hc⟩ := mem_map.mp this
      exact Fin.succ_ne_zero c hc
    by_cases hB : B = ∅
    · subst hB; simp
    · rw [if_pos ⟨by simpa using hB, h1⟩, if_pos hB, x348_sd2, x348_eps_ins_r, x348_fS_succ,
        x348_fS_cons, mul_smul]
  have e2 : ∑ B ∈ U.powerset, (if insert 0 (B.map (Fin.succEmb N)) ≠ ∅ ∧
      insert 0 (B.map (Fin.succEmb N)) ≠ insert 0 (U.map (Fin.succEmb N)) then
      x348_eps (Fin.cons d ds) (insert 0 (B.map (Fin.succEmb N)))
        (insert 0 (U.map (Fin.succEmb N)) \ insert 0 (B.map (Fin.succEmb N))) •
      DL.b (x348_fS C (Fin.cons d ds) (Fin.cons v x) (insert 0 (B.map (Fin.succEmb N))))
        (x348_fS C (Fin.cons d ds) (Fin.cons v x)
          (insert 0 (U.map (Fin.succEmb N)) \ insert 0 (B.map (Fin.succEmb N)))) else 0) =
      ∑ B ∈ U.powerset.filter (fun B => B ≠ U),
        x348_eps ds B (U \ B) • DL.b (x348_fP C ds x v d B) (x348_fS C ds x (U \ B)) := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    have hiff : insert 0 (B.map (Fin.succEmb N)) ≠ insert 0 (U.map (Fin.succEmb N)) ↔ B ≠ U := by
      constructor
      · intro h h'; exact h (by rw [h'])
      · intro h h'; apply h
        have := congrArg (fun s => s.erase 0) h'
        rw [erase_insert (by simp), erase_insert (by simp)] at this
        exact map_injective _ this
    by_cases hB : B = U
    · rw [if_neg (show ¬ (B ≠ U) from fun h => h hB),
        if_neg (show ¬ (_ ∧ _) from fun h => (hiff.mp h.2) hB)]
    · rw [if_pos hB, if_pos ⟨insert_ne_empty _ _, hiff.mpr hB⟩, x348_sd1,
        x348_eps_ins_l _ _ _ (by simp), x348_eps_map, x348_fS_succ, x348_fS_cons]
  have e3 : ∑ B ∈ U.powerset.filter (fun B => B ≠ ∅), parSign (x348_D ds B) d •
        x348_eps ds B (U \ B) • DL.b (x348_fS C ds x B) (x348_fP C ds x v d (U \ B)) =
      ∑ B ∈ U.powerset.filter (fun B => B ≠ U),
        x348_eps ds B (U \ B) • DL.b (x348_fP C ds x v d B) (x348_fS C ds x (U \ B)) := by
    refine sum_nbij' (fun B => U \ B) (fun B => U \ B) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      simp only [mem_filter, mem_powerset, coe_filter] at hB ⊢
      refine ⟨sdiff_subset, fun h => hB.2 ?_⟩
      rw [Finset.sdiff_eq_self_iff_disjoint] at h
      exact subset_empty.mp (fun a ha => absurd ha (disjoint_left.mp h (hB.1 ha)))
    · intro B hB
      simp only [mem_filter, mem_powerset, coe_filter] at hB ⊢
      refine ⟨sdiff_subset, fun h => hB.2 ?_⟩
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact subset_antisymm hB.1 h
    · intro B hB
      simp only [mem_filter, mem_powerset, coe_filter] at hB
      exact Finset.sdiff_sdiff_eq_self hB.1
    · intro B hB
      simp only [mem_filter, mem_powerset, coe_filter] at hB
      exact Finset.sdiff_sdiff_eq_self hB.1
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      rw [Finset.sdiff_sdiff_eq_self hB.1]
      have hdis : Disjoint B (U \ B) := disjoint_sdiff
      rw [DL.b_symm (x348_fP_deg C ds x hx v d hv (U \ B)) (x348_fS_deg C ds x hx B),
        x348_eps_swap' ds hdis, smul_smul, smul_smul, x347_ps_add]
      congr 1
      have h1 := x346_parSign_sq d (x348_D ds B)
      rw [x346_parSign_comm (x348_D ds B) d, x346_parSign_comm (x348_D ds (U \ B)) (x348_D ds B)]
      linear_combination (x348_eps ds B (U \ B) * parSign (x348_D ds B) (x348_D ds (U \ B))) * h1
  rw [e1, e2, e3, ← two_smul ℚ, smul_smul]
  norm_num

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {N : ℕ}
variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x348_S1 (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    DL.d ((1 / 2 : ℚ) • ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      x348_eps ds T (univ \ T) • DL.b (x348_fS C ds x T) (x348_fS C ds x (univ \ T))) =
    -∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      x348_eps ds T (univ \ T) • DL.b (DL.d (x348_fS C ds x T)) (x348_fS C ds x (univ \ T)) := by
  have hL : ∀ T : Finset (Fin N), DL.d (DL.b (x348_fS C ds x T) (x348_fS C ds x (univ \ T))) =
      -DL.b (DL.d (x348_fS C ds x T)) (x348_fS C ds x (univ \ T)) -
        parSign (x348_D ds T) 1 • DL.b (x348_fS C ds x T) (DL.d (x348_fS C ds x (univ \ T))) := by
    intro T
    have := DL.b_leibniz (y := x348_fS C ds x (univ \ T)) (x348_fS_deg C ds x hx T)
    linear_combination (norm := module) this
  have hsym : ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      x348_eps ds T (univ \ T) • parSign (x348_D ds T) 1 •
        DL.b (x348_fS C ds x T) (DL.d (x348_fS C ds x (univ \ T))) =
      ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      x348_eps ds T (univ \ T) • DL.b (DL.d (x348_fS C ds x T)) (x348_fS C ds x (univ \ T)) := by
    refine sum_nbij' (fun T => univ \ T) (fun T => univ \ T) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset, subset_univ, true_and] at hT ⊢
      refine ⟨fun h => hT.2 ?_, fun h => hT.1 ?_⟩
      · rw [Finset.sdiff_eq_empty_iff_subset] at h; exact eq_univ_of_forall fun a => h (mem_univ a)
      · rw [Finset.sdiff_eq_self_iff_disjoint] at h
        exact subset_empty.mp fun a ha => absurd ha (disjoint_left.mp h (mem_univ a))
    · intro T hT
      simp only [mem_filter, mem_powerset, subset_univ, true_and] at hT ⊢
      refine ⟨fun h => hT.2 ?_, fun h => hT.1 ?_⟩
      · rw [Finset.sdiff_eq_empty_iff_subset] at h; exact eq_univ_of_forall fun a => h (mem_univ a)
      · rw [Finset.sdiff_eq_self_iff_disjoint] at h
        exact subset_empty.mp fun a ha => absurd ha (disjoint_left.mp h (mem_univ a))
    · intro T _; exact Finset.sdiff_sdiff_eq_self (subset_univ T)
    · intro T _; exact Finset.sdiff_sdiff_eq_self (subset_univ T)
    · intro T _
      rw [Finset.sdiff_sdiff_eq_self (subset_univ T)]
      have hdT := DL.d_deg (x348_fS_deg C ds x hx (univ \ T))
      rw [DL.b_symm hdT (x348_fS_deg C ds x hx T), x348_eps_swap' ds disjoint_sdiff, smul_smul,
        smul_smul, x347_ps_add]
      congr 1
      have h1 := x346_parSign_sq (x348_D ds T) 1
      rw [x346_parSign_comm 1 (x348_D ds T), x346_parSign_comm (x348_D ds (univ \ T)) (x348_D ds T)]
      linear_combination (x348_eps ds T (univ \ T) * parSign (x348_D ds T) (x348_D ds (univ \ T))) * h1
  rw [map_smul, map_sum]
  simp only [map_smul, hL, smul_sub, smul_neg, sum_sub_distrib, sum_neg_distrib]
  rw [hsym]
  module

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {N : ℕ}

theorem x348_s1 {A T : Finset (Fin N)} (h : A ⊆ T) : (univ \ A) \ (T \ A) = univ \ T := by
  ext a; simp only [mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ h3; exact h2 ⟨h3, h1⟩
  · intro h1; exact ⟨fun h2 => h1 (h h2), fun h2 => h1 h2.1⟩

theorem x348_s3 {A T : Finset (Fin N)} (h : A ⊆ T) : univ \ A = (T \ A) ∪ (univ \ T) := by
  ext a; simp only [mem_sdiff, mem_univ, true_and, mem_union]
  constructor
  · intro h1; by_cases h2 : a ∈ T
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr h2
  · rintro (⟨_, h2⟩ | h2)
    · exact h2
    · exact fun h3 => h2 (h h3)

theorem x348_s4 {A T : Finset (Fin N)} : Disjoint (T \ A) (univ \ T) := by
  rw [disjoint_left]; intro a h1 h2
  exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1

theorem x348_eps_T (ds : Fin N → ℤ) {A T : Finset (Fin N)} (h : A ⊆ T) :
    x348_eps ds T (univ \ T) = x348_eps ds A (univ \ T) * x348_eps ds (T \ A) (univ \ T) := by
  conv_lhs => rw [show T = A ∪ (T \ A) from (union_sdiff_of_subset h).symm]
  rw [x348_eps_union_l _ _ disjoint_sdiff, union_sdiff_of_subset h]

theorem x348_reidx3 {M : Type} [AddCommGroup M] [Module ℚ M] (ds : Fin N → ℤ)
    (Ψ : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → M) :
    ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      ∑ A ∈ T.powerset.filter (fun A => A ≠ ∅),
        (x348_eps ds T (univ \ T) * x348_eps ds A (T \ A)) • Ψ A (T \ A) (univ \ T) =
    ∑ A ∈ (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅),
      ∑ B ∈ (univ \ A).powerset.filter (fun B => B ≠ univ \ A),
        (x348_eps ds A (univ \ A) * x348_eps ds B ((univ \ A) \ B)) • Ψ A B ((univ \ A) \ B) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, subset_univ, true_and] at hp ⊢
    obtain ⟨⟨_, hTu⟩, hAT, hA⟩ := hp
    refine ⟨hA, sdiff_subset_sdiff (subset_univ T) le_rfl, fun h => hTu ?_⟩
    refine eq_univ_of_forall fun a => ?_
    by_cases ha : a ∈ A
    · exact hAT ha
    · have : a ∈ univ \ A := by simp [ha]
      rw [← h] at this; exact (mem_sdiff.mp this).1
  · rintro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, subset_univ, true_and] at hp ⊢
    obtain ⟨hA, hB, hBu⟩ := hp
    refine ⟨⟨fun h => hA ?_, fun h => hBu ?_⟩, subset_union_left, hA⟩
    · exact subset_empty.mp (h ▸ subset_union_left)
    · refine subset_antisymm hB fun a ha => ?_
      have : a ∈ A ∪ B := by rw [h]; exact mem_univ a
      rcases mem_union.mp this with h1 | h1
      · exact absurd h1 (mem_sdiff.mp ha).2
      · exact h1
  · rintro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp
    simp only [union_sdiff_of_subset hp.2.1]
  · rintro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp
    have hd : Disjoint A B := by
      rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp (hp.2.1 h2)).2 h1
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp
    have h := hp.2.1
    simp only
    rw [x348_s1 h]
    congr 1
    rw [x348_eps_T ds h, x348_s3 h, x348_eps_union_r ds A x348_s4]
    ring


theorem x348_reidxJ {M : Type} [AddCommGroup M] [Module ℚ M] (ds : Fin N → ℤ)
    (Ψ : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → M) :
    ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      ∑ A ∈ T.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ T),
        (x348_eps ds T (univ \ T) * x348_eps ds A (T \ A)) • Ψ A (T \ A) (univ \ T) =
    ∑ p ∈ (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter
        (fun p => Disjoint p.1 p.2 ∧ p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ p.1 ∪ p.2 ≠ univ),
      (x348_eps ds p.1 p.2 * x348_eps ds p.1 (univ \ (p.1 ∪ p.2)) *
        x348_eps ds p.2 (univ \ (p.1 ∪ p.2))) • Ψ p.1 p.2 (univ \ (p.1 ∪ p.2)) := by
  rw [sum_sigma']
  refine sum_nbij' (fun p => (p.2, p.1 \ p.2)) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, subset_univ, true_and, mem_univ] at hp ⊢
    obtain ⟨⟨_, hTu⟩, hAT, hA, hAT'⟩ := hp
    refine ⟨disjoint_sdiff, hA, fun h => hAT' ?_, by rw [union_sdiff_of_subset hAT]; exact hTu⟩
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact subset_antisymm hAT h
  · rintro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, subset_univ, true_and, mem_univ] at hp ⊢
    obtain ⟨hd, hA, hB, hu⟩ := hp
    refine ⟨⟨fun h => hA (subset_empty.mp (h ▸ subset_union_left)), hu⟩, subset_union_left, hA,
      fun h => hB ?_⟩
    refine subset_empty.mp fun a ha => ?_
    have : a ∈ A := by rw [h]; exact mem_union_right _ ha
    exact absurd ha (disjoint_left.mp hd this)
  · rintro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp
    simp only [union_sdiff_of_subset hp.2.1]
  · rintro ⟨A, B⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [union_sdiff_cancel_left hp.1]
  · rintro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp
    have h := hp.2.1
    simp only
    rw [union_sdiff_of_subset h]
    congr 1
    rw [x348_eps_T ds h]
    ring

theorem x348_K {A B : Finset (Fin N)} (hd : Disjoint A B) : univ \ (B ∪ (univ \ (A ∪ B))) = A := by
  ext a
  simp only [mem_sdiff, mem_univ, true_and, mem_union]
  have : a ∈ A → a ∉ B := fun h => disjoint_left.mp hd h
  tauto

theorem x348_rot {M : Type} [AddCommGroup M] [Module ℚ M] (g : Finset (Fin N) → Finset (Fin N) → M)
    (hg : ∀ A B : Finset (Fin N), Disjoint A B → A ≠ ∅ → B ≠ ∅ → A ∪ B ≠ univ →
      g A B + g B (univ \ (A ∪ B)) + g (univ \ (A ∪ B)) A = 0) :
    ∑ p ∈ (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter
        (fun p => Disjoint p.1 p.2 ∧ p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ p.1 ∪ p.2 ≠ univ), g p.1 p.2 = 0 := by
  set S := (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter
        (fun p => Disjoint p.1 p.2 ∧ p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ p.1 ∪ p.2 ≠ univ) with hS
  let ρ : Finset (Fin N) × Finset (Fin N) → Finset (Fin N) × Finset (Fin N) :=
    fun p => (p.2, univ \ (p.1 ∪ p.2))
  have hρ : ∀ p ∈ S, ρ p ∈ S := by
    rintro ⟨A, B⟩ hp
    simp only [hS, mem_filter, mem_univ, true_and, ρ] at hp ⊢
    obtain ⟨hd, hA, hB, hu⟩ := hp
    refine ⟨disjoint_sdiff_self_right.mono_right (sdiff_subset_sdiff le_rfl subset_union_right),
      hB, fun h => hu ?_, fun h => hA ?_⟩
    · rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact eq_univ_of_forall fun a => h (mem_univ a)
    · rw [← x348_K hd, h, Finset.sdiff_self]
  have hρ2 : ∀ p ∈ S, ρ (ρ p) = (univ \ (p.1 ∪ p.2), p.1) := by
    rintro ⟨A, B⟩ hp
    simp only [hS, mem_filter, mem_univ, true_and] at hp
    simp only [ρ, x348_K hp.1]
  have hρ3 : ∀ p ∈ S, ρ (ρ (ρ p)) = p := by
    rintro ⟨A, B⟩ hp
    rw [hρ2 _ hp]
    simp only [hS, mem_filter, mem_univ, true_and] at hp
    show (A, univ \ ((univ \ (A ∪ B)) ∪ A)) = (A, B)
    rw [union_comm _ A, union_comm A B, x348_K hp.1.symm]
  have h1 : ∑ p ∈ S, g (ρ p).1 (ρ p).2 = ∑ p ∈ S, g p.1 p.2 :=
    sum_nbij' ρ (fun p => ρ (ρ p)) hρ (fun p hp => hρ _ (hρ _ hp)) hρ3 hρ3 (fun _ _ => rfl)
  have h2 : ∑ p ∈ S, g (ρ (ρ p)).1 (ρ (ρ p)).2 = ∑ p ∈ S, g p.1 p.2 :=
    sum_nbij' (fun p => ρ (ρ p)) ρ (fun p hp => hρ _ (hρ _ hp)) hρ hρ3 hρ3 (fun _ _ => rfl)
  have h3 : ∑ p ∈ S, (g p.1 p.2 + g (ρ p).1 (ρ p).2 + g (ρ (ρ p)).1 (ρ (ρ p)).2) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [hρ2 p hp]
    have hp' := hp
    simp only [hS, mem_filter, mem_univ, true_and] at hp'
    exact hg p.1 p.2 hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
  rw [sum_add_distrib, sum_add_distrib, h1, h2] at h3
  have : (3 : ℚ) • ∑ p ∈ S, g p.1 p.2 = 0 := by rw [← h3]; module
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {N : ℕ}
variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x348_jac_term (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a)) (A B : Finset (Fin N)) (hd : Disjoint A B) :
    (x348_eps ds A B * x348_eps ds A (univ \ (A ∪ B)) * x348_eps ds B (univ \ (A ∪ B))) •
        DL.b (DL.b (x348_fS C ds x A) (x348_fS C ds x B)) (x348_fS C ds x (univ \ (A ∪ B))) +
      (x348_eps ds B (univ \ (A ∪ B)) * x348_eps ds B (univ \ (B ∪ (univ \ (A ∪ B)))) *
        x348_eps ds (univ \ (A ∪ B)) (univ \ (B ∪ (univ \ (A ∪ B))))) •
        DL.b (DL.b (x348_fS C ds x B) (x348_fS C ds x (univ \ (A ∪ B))))
          (x348_fS C ds x (univ \ (B ∪ (univ \ (A ∪ B))))) +
      (x348_eps ds (univ \ (A ∪ B)) A * x348_eps ds (univ \ (A ∪ B)) (univ \ ((univ \ (A ∪ B)) ∪ A)) *
        x348_eps ds A (univ \ ((univ \ (A ∪ B)) ∪ A))) •
        DL.b (DL.b (x348_fS C ds x (univ \ (A ∪ B))) (x348_fS C ds x A))
          (x348_fS C ds x (univ \ ((univ \ (A ∪ B)) ∪ A))) = 0 := by
  have hK2 : univ \ ((univ \ (A ∪ B)) ∪ A) = B := by
    rw [union_comm _ A, union_comm A B, x348_K hd.symm]
  rw [x348_K hd, hK2]
  set Cc := univ \ (A ∪ B) with hCc
  have hAC : Disjoint A Cc := by
    rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp h2).2 (mem_union_left _ h1)
  have hBC : Disjoint B Cc := by
    rw [disjoint_left]; intro a h1 h2; exact (mem_sdiff.mp h2).2 (mem_union_right _ h1)
  have hJ := DL.b_jacobi (x348_fS_deg C ds x hx A) (x348_fS_deg C ds x hx B)
    (x348_fS_deg C ds x hx Cc)
  rw [x348_ps_add_r, x348_ps_add_r, x346_parSign_comm (x348_D ds Cc) (x348_D ds A),
    x346_parSign_comm (x348_D ds Cc) (x348_D ds B)] at hJ
  rw [x348_eps_swap' ds hd, x348_eps_swap' ds hAC, x348_eps_swap' ds hBC]
  linear_combination (norm := module)
    (x348_eps ds A B * x348_eps ds A Cc * x348_eps ds B Cc) • hJ

theorem x348_core (C : Contraction DL DV) (ds : Fin N → ℤ) (x : Fin N → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a))
    (h1c : ∀ T : Finset (Fin N), T ≠ ∅ → T ≠ univ →
      DL.d (x348_fS C ds x T) + (1 / 2 : ℚ) • ∑ A ∈ T.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ T),
          x348_eps ds A (T \ A) • DL.b (x348_fS C ds x A) (x348_fS C ds x (T \ A)) =
        ∑ A ∈ T.powerset.filter (fun A => A ≠ ∅),
          x348_eps ds A (T \ A) • x348_fP C ds x (x348_qS C ds x A) (1 + x348_D ds A) (T \ A)) :
    DL.d ((1 / 2 : ℚ) • ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      x348_eps ds T (univ \ T) • DL.b (x348_fS C ds x T) (x348_fS C ds x (univ \ T))) +
    ∑ A ∈ (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅),
      x348_eps ds A (univ \ A) • x348_mP C ds x (x348_qS C ds x A) (1 + x348_D ds A) (univ \ A) = 0 := by
  rw [x348_S1 C ds x hx]
  have hI : ∑ A ∈ (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅),
      x348_eps ds A (univ \ A) • x348_mP C ds x (x348_qS C ds x A) (1 + x348_D ds A) (univ \ A) =
      ∑ A ∈ (univ : Finset (Fin N)).powerset.filter (fun A => A ≠ ∅),
        ∑ B ∈ (univ \ A).powerset.filter (fun B => B ≠ univ \ A),
          (x348_eps ds A (univ \ A) * x348_eps ds B ((univ \ A) \ B)) •
            DL.b (x348_fP C ds x (x348_qS C ds x A) (1 + x348_D ds A) B)
              (x348_fS C ds x ((univ \ A) \ B)) := by
    refine sum_congr rfl fun A _ => ?_
    rw [x348_mP_eq C ds x hx _ _ (x348_qS_deg C ds x hx A), smul_sum]
    simp only [smul_smul]
  rw [hI, ← x348_reidx3 ds (fun A B Cc =>
    DL.b (x348_fP C ds x (x348_qS C ds x A) (1 + x348_D ds A) B) (x348_fS C ds x Cc))]
  have hd : ∀ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T ≠ ∅ ∧ T ≠ univ),
      x348_eps ds T (univ \ T) • DL.b (DL.d (x348_fS C ds x T)) (x348_fS C ds x (univ \ T)) =
      ∑ A ∈ T.powerset.filter (fun A => A ≠ ∅),
        (x348_eps ds T (univ \ T) * x348_eps ds A (T \ A)) •
          DL.b (x348_fP C ds x (x348_qS C ds x A) (1 + x348_D ds A) (T \ A))
            (x348_fS C ds x (univ \ T)) -
      (1 / 2 : ℚ) • ∑ A ∈ T.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ T),
        (x348_eps ds T (univ \ T) * x348_eps ds A (T \ A)) •
          DL.b (DL.b (x348_fS C ds x A) (x348_fS C ds x (T \ A))) (x348_fS C ds x (univ \ T)) := by
    intro T hT
    simp only [mem_filter] at hT
    rw [eq_sub_of_add_eq (h1c T hT.2.1 hT.2.2)]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_sub, smul_sum, smul_smul]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    congr 1; ring
  rw [sum_congr rfl hd, sum_sub_distrib, ← smul_sum, x348_reidxJ ds (fun A B Cc =>
    DL.b (DL.b (x348_fS C ds x A) (x348_fS C ds x B)) (x348_fS C ds x Cc))]
  rw [x348_rot _ (fun A B hd _ _ _ => x348_jac_term C ds x hx A B hd)]
  simp

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x348_unsh1 {M : Type} [AddCommMonoid M] (r s : ℕ) (hs : s = 0)
    (F : Equiv.Perm (Fin (r + s)) → M) :
    ∑ τ ∈ univ.filter (IsUnshuffle r s), F τ = F 1 := by
  subst hs; rw [x347_unsh_n0, sum_singleton]

theorem x348_Q1 (C : Contraction DL DV) (m : ℕ) (hm : m = 1) (ds : Fin m → ℤ) (x : Fin m → V) :
    httQ C m ds x = DV.d (x ⟨0, by omega⟩) := by
  subst hm; rw [httQ]; rfl

theorem x348_P1c_one (C : Contraction DL DV) (ds : Fin 1 → ℤ) (x : Fin 1 → V) :
    x348_P1c C 1 ds x := by
  unfold x348_P1c
  dsimp only
  rw [x346_F_one, x346_mu_one, add_zero, C.i_chain, Fin.sum_univ_one, x348_unsh1, x347_ks_one,
    one_smul, x347_F1', x348_Q1]
  · congr 1; rw [Fin.zero_eta, Fin.cons_zero]
    exact congrArg _ (congrArg x (Subsingleton.elim _ _))
  all_goals simp

theorem x348_1b_one (C : Contraction DL DV) (ds : Fin 1 → ℤ) (x : Fin 1 → V) :
          (∑ r : Fin 1,
            let r' : ℕ := r.val + 1
            let s' : ℕ := 1 - r'
            let hsum : r' + s' = 1 := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                httQ C (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b))))) = 0 := by
  dsimp only
  rw [Fin.sum_univ_one, x348_unsh1, x347_ks_one, one_smul, x348_Q1, x348_Q1]
  · simp [DV.d_sq]
  all_goals simp

end OMA.S_mo_129573


namespace OMA.S_mo_129573

open Finset

variable {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V}

theorem x348_E_zero_of (C : Contraction DL DV) (n : ℕ) (ds : Fin n → ℤ) (x : Fin n → V)
    (hx : ∀ a, DV.IsDeg (ds a) (x a))
    (ih : ∀ m < n, 1 ≤ m → ∀ (ds : Fin m → ℤ) (x : Fin m → V),
      (∀ a, DV.IsDeg (ds a) (x a)) → x348_P1c C m ds x) :
    x347_E C n ds x = 0 := by
  rw [x348_E_sub]
  have hμ := x348_mu_sub C n id strictMono_id ds x
  rw [image_id] at hμ
  rw [show httMu C n ds x = httMu C n (ds ∘ id) (x ∘ id) from rfl, hμ]
  refine x348_core C ds x hx (fun T hT hTu => ?_)
  have hcard : T.card < n := by
    have := card_lt_card (ssubset_univ_iff.mpr hTu)
    simpa using this
  have hpos : 1 ≤ T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
  have H := x348_1c_sub C T.card (x348_emb T) (x348_emb T).strictMono ds x
    (ih T.card hcard hpos _ _ (fun a => hx _))
  have M := x348_mu_sub C T.card (x348_emb T) (x348_emb T).strictMono ds x
  rw [x348_img_emb] at H M
  rw [M] at H
  exact H

theorem x348_1c_all (C : Contraction DL DV) (n : ℕ) : 1 ≤ n → ∀ (ds : Fin n → ℤ) (x : Fin n → V),
    (∀ a, DV.IsDeg (ds a) (x a)) → x348_P1c C n ds x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn ds x hx
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact x348_P1c_one C ds x
  · unfold x348_P1c
    exact x347_1c_of_E C n h ds x (x348_E_zero_of C n ds x hx ih)

end OMA.S_mo_129573

theorem OMA.solution : type_of% @OMA.S_mo_129573.main := by
  refine ⟨fun L V _ _ _ _ DL DV C => ⟨?_, ?_, ?_⟩, OMA.S_mo_129573.x347_pillar2,
    OMA.S_mo_129573.x347_pillar3⟩
  · intro k ds x hx
    exact ⟨(OMA.S_mo_129573.x346_deg C k ds x hx).1, OMA.S_mo_129573.x346_degQ C k ds x hx,
      fun τ => ⟨(OMA.S_mo_129573.x347_sym C k).1 ds x τ, OMA.S_mo_129573.x347_symQ C k ds x τ⟩⟩
  · intro n hn ds x hx
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact OMA.S_mo_129573.x348_1b_one C ds x
    · exact OMA.S_mo_129573.x347_1b_of_E C n h ds x
        (OMA.S_mo_129573.x348_E_zero_of C n ds x hx
          (fun m hm hm1 => OMA.S_mo_129573.x348_1c_all C m hm1))
  · intro n hn ds x hx
    exact OMA.S_mo_129573.x348_1c_all C n hn ds x hx

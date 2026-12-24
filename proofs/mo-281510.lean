import OMAStatements.S_mo_281510
import Mathlib

open OMA.S_mo_281510

theorem OMA.solution : type_of% @OMA.S_mo_281510.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Linear Lagrangian orthogonality and Pythagorean decomposition
    intro n u v hω
    have horth : cIp u (cJ v) = 0 := by
      unfold cOmega cJ cIp at hω
      unfold cJ cIp
      simp only [Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib] at hω ⊢
      linarith
    have hpyth : cIp (u.1 + (cJ v).1, u.2 + (cJ v).2) (u.1 + (cJ v).1, u.2 + (cJ v).2) =
        cIp u u + cIp v v := by
      have hexp : cIp (u.1 + (cJ v).1, u.2 + (cJ v).2) (u.1 + (cJ v).1, u.2 + (cJ v).2) =
          cIp u u + 2 * cIp u (cJ v) + cIp (cJ v) (cJ v) := by
        unfold cIp
        simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin n, (cJ v).1 i * u.1 i) = ∑ i : Fin n, u.1 i * (cJ v).1 i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h2 : (∑ i : Fin n, (cJ v).2 i * u.2 i) = ∑ i : Fin n, u.2 i * (cJ v).2 i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        linarith
      have hJnorm : cIp (cJ v) (cJ v) = cIp v v := by
        unfold cIp cJ; simp only [Pi.neg_apply, neg_mul_neg]; exact add_comm _ _
      rw [hexp, horth, hJnorm]; ring
    exact ⟨horth, hpyth⟩
  · -- (2) Product torus Lagrangian, metric, Dazord 1-form, period, and CP^n projection
    intro n r θ j k hr
    have hω_tan : cOmega (torusTan r θ j) (torusTan r θ k) = 0 := by
      unfold cOmega cJ torusTan cIp
      simp only [Pi.neg_apply, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk
        have h1 : (∑ i : Fin (n + 1), -(if i = j then r j * Real.cos (θ j) else 0) *
            (if i = j then -r j * Real.sin (θ j) else 0)) =
            (r j * Real.cos (θ j)) * (r j * Real.sin (θ j)) := by
          simp [Finset.sum_ite_eq']
        have h2 : (∑ i : Fin (n + 1), (if i = j then -r j * Real.sin (θ j) else 0) *
            (if i = j then r j * Real.cos (θ j) else 0)) =
            -(r j * Real.sin (θ j)) * (r j * Real.cos (θ j)) := by
          simp [Finset.sum_ite_eq']
        rw [h1, h2]; ring
      · have h1 : (∑ i : Fin (n + 1), -(if i = j then r j * Real.cos (θ j) else 0) *
            (if i = k then -r k * Real.sin (θ k) else 0)) = 0 :=
          Finset.sum_eq_zero fun i _ => by by_cases hij : i = j <;> simp [hij, hjk]
        have h2 : (∑ i : Fin (n + 1), (if i = j then -r j * Real.sin (θ j) else 0) *
            (if i = k then r k * Real.cos (θ k) else 0)) = 0 :=
          Finset.sum_eq_zero fun i _ => by by_cases hij : i = j <;> simp [hij, hjk]
        rw [h1, h2]; ring
    have hg_tan : cIp (torusTan r θ j) (torusTan r θ k) = if j = k then r j ^ 2 else 0 := by
      unfold torusTan cIp
      simp only [Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, ite_mul, mul_zero,
          zero_mul]
        nlinarith [Real.cos_sq_add_sin_sq (θ j)]
      · simp only [hjk, ↓reduceIte]
        have h1 : (∑ i : Fin (n + 1), (if i = j then -r j * Real.sin (θ j) else 0) *
            (if i = k then -r k * Real.sin (θ k) else 0)) = 0 :=
          Finset.sum_eq_zero fun i _ => by by_cases hij : i = j <;> simp [hij, hjk]
        have h2 : (∑ i : Fin (n + 1), (if i = j then r j * Real.cos (θ j) else 0) *
            (if i = k then r k * Real.cos (θ k) else 0)) = 0 :=
          Finset.sum_eq_zero fun i _ => by by_cases hij : i = j <;> simp [hij, hjk]
        rw [h1, h2]; ring
    have hdaz_eq : ∀ φ : Fin (n + 1) → ℝ, cOmega (torusTan r φ k) (torusH r φ) = 1 := fun φ => by
      unfold cOmega cJ torusTan torusH cIp
      simp only [Pi.neg_apply, Pi.single_apply]
      have h1 : (∑ i : Fin (n + 1), -(if i = k then r k * Real.cos (φ k) else 0) *
          -(Real.cos (φ i) / r i)) = Real.cos (φ k) ^ 2 := by
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
        simp only [↓reduceIte]; field_simp [(hr k).ne']
      have h2 : (∑ i : Fin (n + 1), (if i = k then -r k * Real.sin (φ k) else 0) *
          -(Real.sin (φ i) / r i)) = Real.sin (φ k) ^ 2 := by
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
        simp only [↓reduceIte]; field_simp [(hr k).ne']
      rw [h1, h2]; exact Real.cos_sq_add_sin_sq (φ k)
    have hper : (∫ t in (0 : ℝ)..(2 * Real.pi),
        cOmega (torusTan r (Function.update θ k t) k) (torusH r (Function.update θ k t))) =
        2 * Real.pi := by
      simp_rw [hdaz_eq]
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hS_pos : 0 < ∑ i : Fin (n + 1), r i ^ 2 :=
      Finset.sum_pos (fun i _ => sq_pos_of_pos (hr i)) ⟨0, Finset.mem_univ 0⟩
    have hcpn : cOmega (torusTan r θ k)
        ((torusH r θ).1 + (((n + 1 : ℝ) / ∑ i : Fin (n + 1), r i ^ 2) • (torusPt r θ).1),
         (torusH r θ).2 + (((n + 1 : ℝ) / ∑ i : Fin (n + 1), r i ^ 2) • (torusPt r θ).2)) =
        1 - ((n + 1 : ℝ) * r k ^ 2) / ∑ i : Fin (n + 1), r i ^ 2 := by
      have hlin_aux : ∀ (a b d : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (c : ℝ),
          cOmega a (b.1 + c • d.1, b.2 + c • d.2) = cOmega a b + c * cOmega a d := fun a b d c => by
        unfold cOmega cIp
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm, ← Finset.mul_sum]
        ring
      have hlin := hlin_aux (torusTan r θ k) (torusH r θ) (torusPt r θ)
        ((n + 1 : ℝ) / ∑ i : Fin (n + 1), r i ^ 2)
      have hpt : cOmega (torusTan r θ k) (torusPt r θ) = -r k ^ 2 := by
        unfold cOmega cJ torusTan torusPt cIp
        simp only [Pi.neg_apply, Pi.single_apply]
        have h1 : (∑ i : Fin (n + 1), -(if i = k then r k * Real.cos (θ k) else 0) *
            (r i * Real.cos (θ i))) = -r k ^ 2 * Real.cos (θ k) ^ 2 := by
          rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
          simp only [↓reduceIte]; ring
        have h2 : (∑ i : Fin (n + 1), (if i = k then -r k * Real.sin (θ k) else 0) *
            (r i * Real.sin (θ i))) = -r k ^ 2 * Real.sin (θ k) ^ 2 := by
          rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
          simp only [↓reduceIte]; ring
        rw [h1, h2]; nlinarith [Real.cos_sq_add_sin_sq (θ k)]
      rw [hlin, hdaz_eq θ, hpt]; ring
    exact ⟨hω_tan, hg_tan, hdaz_eq θ, hper, hcpn⟩
  · -- (3) Hopf fiber vanishing and Clifford torus uniqueness
    intro n r hr
    dsimp only
    set S := ∑ i : Fin (n + 1), r i ^ 2 with hS_def
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ => sq_pos_of_pos (hr i)) ⟨0, Finset.mem_univ 0⟩
    have hsum0 : (∑ k : Fin (n + 1), (1 - ((n + 1 : ℝ) * r k ^ 2) / S)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.sum_div, ← Finset.mul_sum, ← hS_def]
      push_cast; field_simp [hS_pos.ne']; ring
    have hcliff : (∀ k : Fin (n + 1), 1 - ((n + 1 : ℝ) * r k ^ 2) / S = 0) ↔
        ∀ j k : Fin (n + 1), r j = r k := by
      constructor
      · intro h j k
        have hsq : ∀ i : Fin (n + 1), (n + 1 : ℝ) * r i ^ 2 = S := fun i => by
          have hi := h i
          have : ((n + 1 : ℝ) * r i ^ 2) / S = 1 := by linarith
          exact (div_eq_one_iff_eq hS_pos.ne').mp this
        have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have heq_sq : r j ^ 2 = r k ^ 2 := by nlinarith [hsq j, hsq k]
        nlinarith [hr j, hr k]
      · intro h k
        have hS_eq : S = (n + 1 : ℝ) * r k ^ 2 := by
          rw [hS_def]
          have : ∑ i : Fin (n + 1), r i ^ 2 = ∑ _ : Fin (n + 1), r k ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [h i k]
          rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        rw [hS_eq, div_self (mul_pos (by positivity) (sq_pos_of_pos (hr k))).ne']; ring
    exact ⟨hsum0, hcliff⟩

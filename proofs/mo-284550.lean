import OMAStatements.S_mo_284550

open OMA.S_mo_284550
open Complex Metric
open scoped Real

lemma circ_zpow (R : ℝ) (hR : 0 < R) (m : ℤ) :
    ∮ z in C(0, R), z ^ m = if m = -1 then 2 * π * Complex.I else 0 := by
  by_cases h : m = -1
  · subst h
    have := circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne'
    simpa [zpow_neg_one] using this
  · have := circleIntegral.integral_sub_zpow_of_ne h 0 0 R
    simpa [h] using this

lemma sphere_ne_zero {R : ℝ} (hR : 0 < R) {x : ℂ} (hx : x ∈ sphere (0 : ℂ) R) : x ≠ 0 := by
  intro h
  rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
  linarith

lemma cont_kernel (R : ℝ) (hR : 0 < R) (v : ℂ) (hv : R < ‖v‖) (m : ℤ) :
    ContinuousOn (fun x : ℂ => x ^ m / (v - x)) (sphere 0 R) := by
  apply ContinuousOn.div
  · exact continuousOn_id.zpow₀ m (fun x hx => Or.inl (sphere_ne_zero hR hx))
  · fun_prop
  · intro x hx
    have hx' : ‖x‖ = R := mem_sphere_zero_iff_norm.1 hx
    intro h
    have : v = x := by linear_combination h
    rw [this] at hv
    linarith

lemma circ_kernel_nonneg (R : ℝ) (hR : 0 < R) (v : ℂ) (hv : R < ‖v‖) (k : ℕ) :
    ∮ x in C(0, R), x ^ k / (v - x) = 0 := by
  apply circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
  · apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      have hx' : ‖x‖ ≤ R := by simpa using hx
      intro h
      have : v = x := by linear_combination h
      rw [this] at hv
      linarith
  · intro z hz
    have hz' : ‖z‖ < R := by simpa using hz.1
    have hne : v - z ≠ 0 := by
      intro h
      have : v = z := by linear_combination h
      rw [this] at hv
      linarith
    exact (differentiableAt_id.pow k).div ((differentiableAt_const v).sub differentiableAt_id) hne

lemma circ_kernel_neg (R : ℝ) (hR : 0 < R) (v : ℂ) (hv : R < ‖v‖) (k : ℕ) :
    ∮ x in C(0, R), x ^ (-(k + 1 : ℤ)) / (v - x) = 2 * π * Complex.I * v ^ (-(k + 1 : ℤ)) := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    linarith
  induction k with
  | zero =>
    have h0 : ∮ x in C(0, R), x ^ (-((0 : ℕ) : ℤ)) / (v - x) = 0 := by
      have := circ_kernel_nonneg R hR v hv 0
      simpa using this
    have hpt : ∀ x ∈ sphere (0 : ℂ) R, x ^ (-(((0 : ℕ) : ℤ) + 1)) / (v - x)
        = v⁻¹ * (x ^ (-(1 : ℤ)) + x ^ (-((0 : ℕ) : ℤ)) / (v - x)) := by
      intro x hx
      have hx0 := sphere_ne_zero hR hx
      have hvx : v - x ≠ 0 := by
        intro h
        have : v = x := by linear_combination h
        have hx' : ‖x‖ = R := mem_sphere_zero_iff_norm.1 hx
        rw [this] at hv
        linarith
      simp only [Nat.cast_zero, neg_zero, zpow_zero, zero_add, zpow_neg, zpow_one]
      field_simp
      ring
    rw [circleIntegral.integral_congr hR.le hpt,
      circleIntegral.integral_const_mul]
    have hint1 : CircleIntegrable (fun x : ℂ => x ^ (-(1 : ℤ))) 0 R := by
      apply ContinuousOn.circleIntegrable hR.le
      exact continuousOn_id.zpow₀ _ (fun x hx => Or.inl (sphere_ne_zero hR hx))
    have hint2 : CircleIntegrable (fun x : ℂ => x ^ (-((0 : ℕ) : ℤ)) / (v - x)) 0 R :=
      ContinuousOn.circleIntegrable hR.le (cont_kernel R hR v hv _)
    rw [circleIntegral.integral_add hint1 hint2, h0, circ_zpow R hR]
    simp [zpow_neg]
    field_simp
  | succ k ih =>
    have hpt : ∀ x ∈ sphere (0 : ℂ) R, x ^ (-(((k + 1 : ℕ) : ℤ) + 1)) / (v - x)
        = v⁻¹ * (x ^ (-(((k + 1 : ℕ) : ℤ) + 1)) + x ^ (-(((k : ℕ) : ℤ) + 1)) / (v - x)) := by
      intro x hx
      have hx0 := sphere_ne_zero hR hx
      have hvx : v - x ≠ 0 := by
        intro h
        have : v = x := by linear_combination h
        have hx' : ‖x‖ = R := mem_sphere_zero_iff_norm.1 hx
        rw [this] at hv
        linarith
      simp only [zpow_neg]
      push_cast
      rw [show ((k : ℤ) + 1 + 1) = ((k : ℤ) + 1) + 1 by ring]
      rw [zpow_add₀ hx0, zpow_one]
      field_simp
      ring
    rw [circleIntegral.integral_congr hR.le hpt, circleIntegral.integral_const_mul]
    have hint1 : CircleIntegrable (fun x : ℂ => x ^ (-(((k + 1 : ℕ) : ℤ) + 1))) 0 R := by
      apply ContinuousOn.circleIntegrable hR.le
      exact continuousOn_id.zpow₀ _ (fun x hx => Or.inl (sphere_ne_zero hR hx))
    have hint2 : CircleIntegrable (fun x : ℂ => x ^ (-(((k : ℕ) : ℤ) + 1)) / (v - x)) 0 R :=
      ContinuousOn.circleIntegrable hR.le (cont_kernel R hR v hv _)
    rw [circleIntegral.integral_add hint1 hint2, ih, circ_zpow R hR]
    have hne : (-(((k + 1 : ℕ) : ℤ) + 1)) ≠ -1 := by omega
    rw [if_neg hne]
    have e : (-(((k + 1 : ℕ) : ℤ) + 1)) = (-(((k : ℕ) : ℤ) + 1)) - 1 := by push_cast; ring
    rw [e, zpow_sub₀ hv0, zpow_one]
    rw [zero_add]
    field_simp


lemma nested_congr (n : ℕ) : ∀ (r : Fin n → ℝ), (∀ i, 0 ≤ r i) →
    ∀ {F G : (Fin n → ℂ) → ℂ}, (∀ w, (∀ k, ‖w k‖ = r k) → F w = G w) →
    nestedCircleInt n r F = nestedCircleInt n r G := by
  induction n with
  | zero =>
    intro r _ F G h
    simp only [nestedCircleInt]
    exact h _ (fun k => k.elim0)
  | succ n ih =>
    intro r hr F G h
    simp only [nestedCircleInt]
    apply ih (fun i => r i.succ) (fun i => hr _)
    intro v hv
    apply circleIntegral.integral_congr (hr 0)
    intro u hu
    apply h
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using mem_sphere_zero_iff_norm.1 hu
    · simpa using hv j

noncomputable def merge {n : ℕ} (m : Fin (n + 2) → ℤ) : Fin (n + 1) → ℤ :=
  (Fin.cons (m 0 + m 1) (fun i : Fin n => m i.succ.succ) : Fin (n + 1) → ℤ)

noncomputable def gc : (n : ℕ) → (Fin (n + 1) → ℤ) → ℂ
  | 0, m => if m 0 = -1 then 1 else 0
  | n + 1, m => if m 0 < 0 then gc n (merge m) else 0

lemma nested_sum_zero (r : Fin 1 → ℝ) (hpos : ∀ i, 0 < r i) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (m : ι → Fin 1 → ℤ) :
    nestedCircleInt 1 r (fun u => ∑ i ∈ s, c i *
        ((∏ k, u k ^ m i k) / ∏ k : Fin 0, (u k.succ - u k.castSucc)))
      = (2 * π * Complex.I) ^ 1 * ∑ i ∈ s, c i * gc 0 (m i) := by
  simp only [nestedCircleInt]
  have hint : ∀ i ∈ s, CircleIntegrable (fun u : ℂ => c i * u ^ m i 0) 0 (r 0) := by
    intro i _
    apply ContinuousOn.circleIntegrable (hpos 0).le
    exact continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun x hx => Or.inl (sphere_ne_zero (hpos 0) hx)))
  have e1 : (fun u : ℂ => ∑ i ∈ s, c i *
        ((∏ k, (Fin.cons u (fun i : Fin 0 => i.elim0) : Fin 1 → ℂ) k ^ m i k) /
          ∏ k : Fin 0, ((Fin.cons u (fun i : Fin 0 => i.elim0) : Fin 1 → ℂ) k.succ -
            (Fin.cons u (fun i : Fin 0 => i.elim0) : Fin 1 → ℂ) k.castSucc)))
      = fun u => ∑ i ∈ s, c i * u ^ m i 0 := by
    funext u
    simp
  rw [e1, circleIntegral.integral_fun_sum hint]
  simp only [circleIntegral.integral_const_mul, circ_zpow (r 0) (hpos 0), gc, pow_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : m i 0 = -1 <;> simp [h]; ring

lemma circ_kernel (R : ℝ) (hR : 0 < R) (v : ℂ) (hv : R < ‖v‖) (m : ℤ) :
    ∮ x in C(0, R), x ^ m / (v - x) = if m < 0 then 2 * π * Complex.I * v ^ m else 0 := by
  by_cases h : m < 0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
    subst hk
    rw [if_pos h]
    exact circ_kernel_neg R hR v hv k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    subst hk
    rw [if_neg h]
    simpa using circ_kernel_nonneg R hR v hv k

lemma merge_prod {n : ℕ} (w : Fin (n + 1) → ℂ) (m : Fin (n + 2) → ℤ) (hw0 : w 0 ≠ 0) :
    (∏ k : Fin (n + 1), w k ^ m k.succ) * w 0 ^ m 0 = ∏ k : Fin (n + 1), w k ^ merge m k := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [merge, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
  rw [zpow_add₀ hw0]
  ring

lemma nested_sum (n : ℕ) : ∀ (r : Fin (n + 1) → ℝ), (∀ i, 0 < r i) → StrictMono r →
    ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (m : ι → Fin (n + 1) → ℤ),
    nestedCircleInt (n + 1) r (fun u => ∑ i ∈ s, c i *
        ((∏ k, u k ^ m i k) / ∏ k : Fin n, (u k.succ - u k.castSucc)))
      = (2 * π * Complex.I) ^ (n + 1) * ∑ i ∈ s, c i * gc n (m i) := by
  induction n with
  | zero => intro r hpos _ ι s c m; exact nested_sum_zero r hpos s c m
  | succ n ih =>
    intro r hpos hmono ι s c m
    rw [nestedCircleInt]
    have key : ∀ w : Fin (n + 1) → ℂ, (∀ k, ‖w k‖ = r k.succ) →
        (∮ x in C(0, r 0), ∑ i ∈ s, c i *
          ((∏ k, (Fin.cons x w : Fin (n + 2) → ℂ) k ^ m i k) /
            ∏ k : Fin (n + 1), ((Fin.cons x w : Fin (n + 2) → ℂ) k.succ -
              (Fin.cons x w : Fin (n + 2) → ℂ) k.castSucc)))
        = ∑ i ∈ s, (2 * π * Complex.I * (c i * if m i 0 < 0 then 1 else 0)) *
            ((∏ k, w k ^ merge (m i) k) / ∏ k : Fin n, (w k.succ - w k.castSucc)) := by
      intro w hw
      have hr01 : r 0 < ‖w 0‖ := by
        rw [hw 0]; exact hmono (Fin.succ_pos 0)
      have hw0 : w 0 ≠ 0 := by
        intro h
        rw [h, norm_zero] at hr01
        linarith [hpos 0]
      have hpt : ∀ x : ℂ, (∑ i ∈ s, c i *
          ((∏ k, (Fin.cons x w : Fin (n + 2) → ℂ) k ^ m i k) /
            ∏ k : Fin (n + 1), ((Fin.cons x w : Fin (n + 2) → ℂ) k.succ -
              (Fin.cons x w : Fin (n + 2) → ℂ) k.castSucc)))
          = ∑ i ∈ s, (c i * (∏ k : Fin (n + 1), w k ^ m i k.succ) /
              ∏ k : Fin n, (w k.succ - w k.castSucc)) * (x ^ m i 0 / (w 0 - x)) := by
        intro x
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.prod_univ_succ, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero,
          ← Fin.succ_castSucc]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      simp only [hpt]
      have hint : ∀ i ∈ s, CircleIntegrable (fun x : ℂ => (c i * (∏ k : Fin (n + 1), w k ^ m i k.succ) /
              ∏ k : Fin n, (w k.succ - w k.castSucc)) * (x ^ m i 0 / (w 0 - x))) 0 (r 0) := by
        intro i _
        exact ContinuousOn.circleIntegrable (hpos 0).le
          (continuousOn_const.mul (cont_kernel (r 0) (hpos 0) (w 0) hr01 _))
      rw [circleIntegral.integral_fun_sum hint]
      apply Finset.sum_congr rfl
      intro i _
      rw [circleIntegral.integral_const_mul, circ_kernel (r 0) (hpos 0) (w 0) hr01]
      by_cases hneg : m i 0 < 0
      · rw [if_pos hneg, if_pos hneg, ← merge_prod w (m i) hw0]
        ring
      · rw [if_neg hneg, if_neg hneg]
        simp
    refine Eq.trans (nested_congr (n + 1) (fun i => r i.succ) (fun i => (hpos _).le)
      (G := fun w => ∑ i ∈ s, (2 * π * Complex.I * (c i * if m i 0 < 0 then 1 else 0)) *
            ((∏ k, w k ^ merge (m i) k) / ∏ k : Fin n, (w k.succ - w k.castSucc))) ?_) ?_
    · intro w hw
      exact key w hw
    · rw [ih (fun i => r i.succ) (fun i => hpos _)
        (fun a b hab => hmono (Fin.succ_lt_succ_iff.2 hab)) s
        (fun i => 2 * π * Complex.I * (c i * if m i 0 < 0 then 1 else 0)) (fun i => merge (m i))]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : m i 0 < 0
      · simp only [gc, if_pos h, mul_one]
        ring
      · simp only [gc, if_neg h]
        simp

lemma gc_eq (n : ℕ) : ∀ (w : Fin (n + 1) → ℤ) (W : ℕ → ℤ), (∀ i : Fin (n + 1), W i = w i) →
    gc n w = if (∀ t ∈ Finset.range n, ∑ i ∈ Finset.range (t + 1), W i < 0) ∧
      ∑ i ∈ Finset.range (n + 1), W i = -1 then 1 else 0 := by
  induction n with
  | zero =>
    intro w W hW
    have h0 : W 0 = w 0 := by simpa using hW 0
    simp [gc, h0]
  | succ n ih =>
    intro w W hW
    set W' : ℕ → ℤ := fun i => if i = 0 then W 0 + W 1 else W (i + 1) with hW'
    have hW'agree : ∀ i : Fin (n + 1), W' i = merge w i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have e0 : W 0 = w 0 := by simpa using hW 0
        have e1 : W 1 = w 1 := by simpa using hW 1
        simp [hW', merge, e0, e1]
      · have h1 : (j.succ : ℕ) ≠ 0 := by simp
        simp only [hW', Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, merge,
          Fin.cons_succ]
        have := hW j.succ.succ
        simpa using this
    have hsum : ∀ t : ℕ, ∑ i ∈ Finset.range (t + 1), W' i = ∑ i ∈ Finset.range (t + 2), W i := by
      intro t
      induction t with
      | zero => simp [hW', Finset.sum_range_succ]
      | succ t iht =>
        rw [Finset.sum_range_succ, iht, Finset.sum_range_succ (n := t + 2)]
        simp [hW']
    have h0 : W 0 = w 0 := by simpa using hW 0
    rw [gc, ih (merge w) W' hW'agree]
    simp only [hsum]
    have hC : (∀ t ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (t + 1), W i < 0) ↔
        (w 0 < 0 ∧ ∀ t ∈ Finset.range n, ∑ i ∈ Finset.range (t + 2), W i < 0) := by
      constructor
      · intro h
        refine ⟨?_, fun t ht => h (t + 1) (by simp at ht ⊢; omega)⟩
        have := h 0 (by simp)
        simpa [h0] using this
      · rintro ⟨h1, h2⟩ t ht
        cases t with
        | zero => simpa [h0] using h1
        | succ t => exact h2 t (by simp at ht ⊢; omega)
    by_cases hw : w 0 < 0
    · rw [if_pos hw]
      exact if_congr ⟨fun ⟨a, b⟩ => ⟨hC.2 ⟨hw, a⟩, b⟩, fun ⟨c, d⟩ => ⟨(hC.1 c).2, d⟩⟩ rfl rfl
    · rw [if_neg hw, if_neg]
      rintro ⟨c, _⟩
      exact hw (hC.1 c).1

def Ps (M : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, M i

lemma Ps_shift {N : ℕ} (M : ℕ → ℤ) (hM : ∀ i, M (i + N) = M i) (k : ℕ) :
    Ps M (N + k) = Ps M N + Ps M k := by
  unfold Ps
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, hM]

lemma sum_rot (M : ℕ → ℤ) (s t : ℕ) : ∑ i ∈ Finset.range t, M (s + i) = Ps M (s + t) - Ps M s := by
  unfold Ps
  rw [Finset.sum_range_add]
  ring

lemma raney_uniq_lt (n : ℕ) (M : ℕ → ℤ) (hper : ∀ k, Ps M (k + (n + 1)) = Ps M k - 1)
    {s1 s2 : ℕ} (h2 : s2 < n + 1) (hlt : s1 < s2)
    (g1 : ∀ t, 1 ≤ t → t ≤ n → Ps M (s1 + t) < Ps M s1)
    (g2 : ∀ t, 1 ≤ t → t ≤ n → Ps M (s2 + t) < Ps M s2) : False := by
  have a1 := g1 (s2 - s1) (by omega) (by omega)
  have e1 : s1 + (s2 - s1) = s2 := by omega
  rw [e1] at a1
  have a2 := g2 (n + 1 + s1 - s2) (by omega) (by omega)
  have e2 : s2 + (n + 1 + s1 - s2) = s1 + (n + 1) := by omega
  rw [e2, hper] at a2
  omega

lemma raney_core (n : ℕ) (M : ℕ → ℤ) (hM : ∀ i, M (i + (n + 1)) = M i)
    (htot : Ps M (n + 1) = -1) :
    ∃ s, (s < n + 1 ∧ ∀ t, 1 ≤ t → t ≤ n → Ps M (s + t) < Ps M s) ∧
      ∀ s', s' < n + 1 → (∀ t, 1 ≤ t → t ≤ n → Ps M (s' + t) < Ps M s') → s' = s := by
  classical
  have hper : ∀ k, Ps M (k + (n + 1)) = Ps M k - 1 := by
    intro k
    rw [add_comm, Ps_shift M hM, htot]
    ring
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (Ps M)
    ⟨0, by simp⟩
  set A := (Finset.range (n + 1)).filter (fun s => ∀ s' ∈ Finset.range (n + 1), Ps M s' ≤ Ps M s)
    with hA
  have hAne : A.Nonempty := ⟨a, by simp only [hA, Finset.mem_filter]; exact ⟨ha, hmax⟩⟩
  have hs0A : A.max' hAne ∈ A := Finset.max'_mem A hAne
  set s0 := A.max' hAne with hs0
  have hs0' : s0 ∈ Finset.range (n + 1) ∧ ∀ s' ∈ Finset.range (n + 1), Ps M s' ≤ Ps M s0 := by
    simpa [hA] using hs0A
  have hs0lt : s0 < n + 1 := Finset.mem_range.1 hs0'.1
  have hG0 : ∀ t, 1 ≤ t → t ≤ n → Ps M (s0 + t) < Ps M s0 := by
    intro t ht1 htn
    by_cases hlt : s0 + t < n + 1
    · have hmem : s0 + t ∈ Finset.range (n + 1) := Finset.mem_range.2 hlt
      have hle := hs0'.2 _ hmem
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        have hmemA : s0 + t ∈ A := by
          simp only [hA, Finset.mem_filter]
          refine ⟨hmem, fun s'' hs'' => ?_⟩
          rw [h]
          exact hs0'.2 _ hs''
        have := Finset.le_max' A _ hmemA
        omega
    · have e : s0 + t = (s0 + t - (n + 1)) + (n + 1) := by omega
      rw [e, hper]
      have hmem : s0 + t - (n + 1) ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      have := hs0'.2 _ hmem
      linarith
  refine ⟨s0, ⟨hs0lt, hG0⟩, ?_⟩
  intro s' hs' hG'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact raney_uniq_lt n M hper hs0lt h hG' hG0
  · exact raney_uniq_lt n M hper hs' h hG0 hG'

lemma raney (n : ℕ) (m : Fin (n + 1) → ℤ) :
    ∑ s : Fin (n + 1), gc n (fun k => m (k + s)) = if ∑ k, m k = -1 then 1 else 0 := by
  set M : ℕ → ℤ := fun j => m ⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hMdef
  have hM : ∀ i, M (i + (n + 1)) = M i := by
    intro i
    simp [hMdef, Nat.add_mod_right]
  have hMk : ∀ k : Fin (n + 1), M k = m k := by
    intro k
    simp only [hMdef]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have hPN : Ps M (n + 1) = ∑ k, m k := by
    unfold Ps
    rw [← Fin.sum_univ_eq_sum_range (fun i => M i) (n + 1)]
    exact Finset.sum_congr rfl (fun k _ => hMk k)
  have hterm : ∀ s : Fin (n + 1), gc n (fun k => m (k + s)) =
      if ((∀ t ∈ Finset.range n, ∑ i ∈ Finset.range (t + 1), M (s.val + i) < 0) ∧
        ∑ i ∈ Finset.range (n + 1), M (s.val + i) = -1) then 1 else 0 := by
    intro s
    apply gc_eq n _ (fun i => M (s.val + i))
    intro k
    simp only [hMdef]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, add_comm]
  have hB : ∀ s : Fin (n + 1), ∑ i ∈ Finset.range (n + 1), M (s.val + i) = ∑ k, m k := by
    intro s
    rw [sum_rot, add_comm s.val (n + 1), Ps_shift M hM, hPN]
    ring
  by_cases htot : ∑ k, m k = -1
  · rw [if_pos htot]
    obtain ⟨s0, ⟨hs0lt, hG⟩, huniq⟩ := raney_core n M hM (by rw [hPN]; exact htot)
    rw [Finset.sum_eq_single (⟨s0, hs0lt⟩ : Fin (n + 1))]
    · rw [hterm, if_pos]
      refine ⟨?_, by rw [hB]; exact htot⟩
      intro t ht
      have ht' : t < n := Finset.mem_range.1 ht
      rw [sum_rot]
      have := hG (t + 1) (by omega) (by omega)
      simp only
      linarith
    · intro s _ hs
      rw [hterm, if_neg]
      rintro ⟨hA, _⟩
      apply hs
      have : s.val = s0 := by
        apply huniq s.val s.isLt
        intro t ht1 htn
        have := hA (t - 1) (Finset.mem_range.2 (by omega))
        rw [sum_rot] at this
        have e : t - 1 + 1 = t := by omega
        rw [e] at this
        linarith
      exact Fin.ext this
    · simp
  · rw [if_neg htot]
    apply Finset.sum_eq_zero
    intro s _
    rw [hterm, if_neg]
    rintro ⟨_, hb⟩
    exact htot (by rw [← hB s]; exact hb)

lemma prod_zpow_sum {ι : Type} (s : Finset ι) (g : ι → ℤ) (u : ℂ) (hu : u ≠ 0) :
    ∏ k ∈ s, u ^ g k = u ^ (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

lemma chain_formula (n : ℕ) (r : Fin (n + 2) → ℝ) (hpos : ∀ i, 0 < r i) (hmono : StrictMono r)
    (f : Fin (n + 2) → ℂ → ℂ) (S : Finset ℤ) (c : Fin (n + 2) → ℤ → ℂ)
    (hf : ∀ i u, u ≠ 0 → f i u = ∑ m ∈ S, c i m * u ^ m) (σ : Equiv.Perm (Fin (n + 2))) :
    chainInt n r f σ = ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S),
      (∏ k, c (σ k) (m k)) * gc (n + 1) m := by
  have h := nested_sum (n + 1) r hpos hmono (Fintype.piFinset (fun _ : Fin (n + 2) => S))
    (fun m => ∏ k, c (σ k) (m k)) (fun m => m)
  have hcongr : nestedCircleInt (n + 2) r
      (fun u => (∏ k, f (σ k) (u k)) / ∏ k : Fin (n + 1), (u k.succ - u k.castSucc))
      = nestedCircleInt (n + 2) r (fun u => ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S),
          (∏ k, c (σ k) (m k)) *
            ((∏ k, u k ^ m k) / ∏ k : Fin (n + 1), (u k.succ - u k.castSucc))) := by
    apply nested_congr (n + 2) r (fun i => (hpos i).le)
    intro u hu
    have hu0 : ∀ k, u k ≠ 0 := by
      intro k h
      have := hu k
      rw [h, norm_zero] at this
      linarith [hpos k]
    have hfk : ∀ k, f (σ k) (u k) = ∑ m ∈ S, c (σ k) m * u k ^ m := fun k => hf _ _ (hu0 k)
    simp only [hfk]
    rw [Finset.prod_univ_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.prod_mul_distrib, mul_div_assoc]
  unfold chainInt
  rw [hcongr, h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_pow,
    one_mul]

lemma rhs_formula (n : ℕ) (f : Fin (n + 2) → ℂ → ℂ) (S : Finset ℤ) (c : Fin (n + 2) → ℤ → ℂ)
    (hf : ∀ i u, u ≠ 0 → f i u = ∑ m ∈ S, c i m * u ^ m) (ρ : ℝ) (hρ : 0 < ρ) :
    (2 * π * Complex.I)⁻¹ * ∮ u in C(0, ρ), ∏ k, f k u =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S),
        (∏ k, c k (m k)) * (if ∑ k, m k = -1 then 1 else 0) := by
  have hpt : ∀ u ∈ sphere (0 : ℂ) ρ, ∏ k, f k u =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S), (∏ k, c k (m k)) * u ^ (∑ k, m k) := by
    intro u hu
    have hu0 : u ≠ 0 := sphere_ne_zero hρ hu
    have hfk : ∀ k, f k u = ∑ m ∈ S, c k m * u ^ m := fun k => hf _ _ hu0
    simp only [hfk]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.prod_mul_distrib, prod_zpow_sum _ _ _ hu0]
  rw [circleIntegral.integral_congr hρ.le hpt]
  have hint : ∀ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S),
      CircleIntegrable (fun u : ℂ => (∏ k, c k (m k)) * u ^ (∑ k, m k)) 0 ρ := by
    intro m _
    apply ContinuousOn.circleIntegrable hρ.le
    exact continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun x hx => Or.inl (sphere_ne_zero hρ hx)))
  rw [circleIntegral.integral_fun_sum hint, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [circleIntegral.integral_const_mul, circ_zpow ρ hρ]
  by_cases h : ∑ k, m k = -1
  · rw [if_pos h, if_pos h]
    have : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  · simp [h]

lemma cyc_identity (n : ℕ) (r : Fin (n + 2) → ℝ) (hpos : ∀ i, 0 < r i) (hmono : StrictMono r)
    (f : Fin (n + 2) → ℂ → ℂ) (S : Finset ℤ) (c : Fin (n + 2) → ℤ → ℂ)
    (hf : ∀ i u, u ≠ 0 → f i u = ∑ m ∈ S, c i m * u ^ m) (ρ : ℝ) (hρ : 0 < ρ) :
    ∑ s : Fin (n + 2), chainInt n r f (Equiv.addRight s)
      = (2 * π * Complex.I)⁻¹ * ∮ u in C(0, ρ), ∏ k, f k u := by
  simp_rw [chain_formula n r hpos hmono f S c hf]
  rw [rhs_formula n f S c hf ρ hρ]
  have hre : ∀ s : Fin (n + 2), ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S),
      (∏ k, c ((Equiv.addRight s) k) (m k)) * gc (n + 1) m
      = ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 2) => S),
        (∏ k, c k (m k)) * gc (n + 1) (fun k => m (k + s)) := by
    intro s
    apply Finset.sum_nbij' (fun m k => m (k - s)) (fun m k => m (k + s))
    · intro m hm
      simp only [Fintype.mem_piFinset] at hm ⊢
      exact fun k => hm _
    · intro m hm
      simp only [Fintype.mem_piFinset] at hm ⊢
      exact fun k => hm _
    · intro m _
      funext k
      simp
    · intro m _
      funext k
      simp
    · intro m _
      have e : (∏ k, c ((Equiv.addRight s) k) (m k)) = ∏ k, c k (m (k - s)) := by
        rw [← Equiv.prod_comp (Equiv.addRight s) (fun k => c k (m (k - s)))]
        apply Finset.prod_congr rfl
        intro k _
        simp
      rw [e]
      congr 2
      funext k
      simp
  rw [Finset.sum_congr rfl (fun s _ => hre s), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, raney (n + 1) m]

theorem OMA.solution : type_of% @OMA.S_mo_284550.main := by
  intro n r hr0 hr f hf ρ hρ
  have hpos : ∀ i, 0 < r i := fun i => lt_of_lt_of_le hr0 (hr.monotone (Fin.zero_le i))
  choose c hc using hf
  set S : Finset ℤ := Finset.univ.biUnion (fun i => (c i).support) with hSdef
  have hS : ∀ i u, u ≠ 0 → f i u = ∑ m ∈ S, c i m * u ^ m := by
    intro i u hu
    rw [hc i u hu]
    unfold Finsupp.sum
    apply Finset.sum_subset
    · intro m hm
      simp only [hSdef, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hm⟩
    · intro m _ hm
      simp [Finsupp.notMem_support_iff.1 hm]
  refine ⟨cyc_identity n r hpos hr f S (fun i m => c i m) hS ρ hρ, ?_⟩
  have hperm : ∀ σ : Equiv.Perm (Fin (n + 2)),
      ∑ s : Fin (n + 2), chainInt n r f ((Equiv.addRight s).trans σ)
        = (2 * π * Complex.I)⁻¹ * ∮ u in C(0, ρ), ∏ k, f k u := by
    intro σ
    have h := cyc_identity n r hpos hr (fun k => f (σ k)) S (fun k m => c (σ k) m)
      (fun i u hu => hS (σ i) u hu) ρ hρ
    have e : ∀ u : ℂ, ∏ k, f (σ k) u = ∏ k, f k u := fun u =>
      Equiv.prod_comp σ (fun k => f k u)
    simp_rw [e] at h
    exact h
  have hsum : ∀ s : Fin (n + 2),
      ∑ σ : Equiv.Perm (Fin (n + 2)), chainInt n r f ((Equiv.addRight s).trans σ)
        = ∑ τ : Equiv.Perm (Fin (n + 2)), chainInt n r f τ := fun s =>
    Equiv.sum_comp (Equiv.mulRight (Equiv.addRight s)) (chainInt n r f)
  have hdouble : ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ s : Fin (n + 2),
      chainInt n r f ((Equiv.addRight s).trans σ)
      = ((n + 2 : ℕ) : ℂ) * ∑ τ : Equiv.Perm (Fin (n + 2)), chainInt n r f τ := by
    rw [Finset.sum_comm]
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcount : ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ s : Fin (n + 2),
      chainInt n r f ((Equiv.addRight s).trans σ)
      = ((n + 2 : ℕ) : ℂ) * (Nat.factorial (n + 1) : ℂ) *
        ((2 * π * Complex.I)⁻¹ * ∮ u in C(0, ρ), ∏ k, f k u) := by
    simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  apply mul_left_cancel₀ hne
  rw [← hdouble, hcount]
  ring

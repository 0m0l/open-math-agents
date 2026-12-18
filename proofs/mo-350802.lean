import OMAStatements.S_mo_350802

open OMA.S_mo_350802

namespace OMA.P_mo_350802

open scoped BigOperators

section BiasedCube

noncomputable def w {N : ℕ} (p : ℝ) (S : Finset (Fin N)) : ℝ :=
  p ^ S.card * (1 - p) ^ (N - S.card)

lemma w_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin N)) :
    0 ≤ w p S := by
  unfold w
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma w_pos {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset (Fin N)) :
    0 < w p S := by
  unfold w
  exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

noncomputable def E {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  ∑ S : Finset (Fin N), w p S * f S

lemma E_add {N : ℕ} (p : ℝ) (f g : Finset (Fin N) → ℝ) :
    E p (fun S => f S + g S) = E p f + E p g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

lemma E_sub {N : ℕ} (p : ℝ) (f g : Finset (Fin N) → ℝ) :
    E p (fun S => f S - g S) = E p f - E p g := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

lemma E_const_mul {N : ℕ} (p c : ℝ) (f : Finset (Fin N) → ℝ) :
    E p (fun S => c * f S) = c * E p f := by
  simp only [E, Finset.mul_sum]
  congr 1; ext S; ring

lemma E_mono {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset (Fin N) → ℝ} (h : ∀ S, f S ≤ g S) :
    E p f ≤ E p g := by
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_mul_of_nonneg_left (h S) (w_nonneg hp0 hp1 S)

lemma E_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Finset (Fin N) → ℝ} (h : ∀ S, 0 ≤ f S) :
    0 ≤ E p f := by
  apply Finset.sum_nonneg
  intro S _
  exact mul_nonneg (w_nonneg hp0 hp1 S) (h S)

lemma E_cauchy_schwarz {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : Finset (Fin N) → ℝ) :
    (E p (fun S => f S * g S)) ^ 2 ≤ E p (fun S => (f S) ^ 2) * E p (fun S => (g S) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin N)))
    (fun S => Real.sqrt (w p S) * f S) (fun S => Real.sqrt (w p S) * g S)
  have h1 : ∑ S : Finset (Fin N), (Real.sqrt (w p S) * f S) * (Real.sqrt (w p S) * g S) =
      E p (fun S => f S * g S) := by
    unfold E
    apply Finset.sum_congr rfl
    intro S _
    have hw := w_nonneg hp0 hp1 S
    calc (Real.sqrt (w p S) * f S) * (Real.sqrt (w p S) * g S)
        = (Real.sqrt (w p S) * Real.sqrt (w p S)) * (f S * g S) := by ring
      _ = w p S * (f S * g S) := by rw [Real.mul_self_sqrt hw]
  have h2 : ∑ S : Finset (Fin N), (Real.sqrt (w p S) * f S) ^ 2 = E p (fun S => (f S) ^ 2) := by
    unfold E
    apply Finset.sum_congr rfl
    intro S _
    rw [mul_pow, Real.sq_sqrt (w_nonneg hp0 hp1 S)]
  have h3 : ∑ S : Finset (Fin N), (Real.sqrt (w p S) * g S) ^ 2 = E p (fun S => (g S) ^ 2) := by
    unfold E
    apply Finset.sum_congr rfl
    intro S _
    rw [mul_pow, Real.sq_sqrt (w_nonneg hp0 hp1 S)]
  rw [h1, h2, h3] at hcs
  exact hcs

def splitEquiv (N : ℕ) : Finset (Fin (N + 1)) ≃ Finset (Fin N) × Bool where
  toFun S := (Finset.univ.filter (fun i : Fin N => i.castSucc ∈ S), decide (Fin.last N ∈ S))
  invFun p :=
    let T := p.1.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩
    if p.2 then insert (Fin.last N) T else T
  left_inv S := by
    ext x
    refine Fin.lastCases ?_ ?_ x
    · by_cases h : Fin.last N ∈ S
      · simp [h]
      · simp [h]
    · intro i
      by_cases h : Fin.last N ∈ S
      · simp [h, Fin.castSucc_ne_last]
      · simp [h]
  right_inv p := by
    rcases p with ⟨S', b⟩
    cases b
    · ext x
      · simp
      · simp
    · ext x
      · simp [Fin.castSucc_ne_last]
      · simp

lemma splitEquiv_symm_false {N : ℕ} (U' : Finset (Fin N)) :
    (splitEquiv N).symm (U', false) = U'.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩ := rfl

lemma splitEquiv_symm_true {N : ℕ} (U' : Finset (Fin N)) :
    (splitEquiv N).symm (U', true) =
      insert (Fin.last N) (U'.map ⟨Fin.castSucc, Fin.castSucc_injective N⟩) := rfl

lemma sum_fin0 (h : Finset (Fin 0) → ℝ) : ∑ S : Finset (Fin 0), h S = h ∅ :=
  Fintype.sum_eq_single (∅ : Finset (Fin 0))
    (fun S hS => absurd (Finset.eq_empty_of_isEmpty S) hS)

lemma mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
  have hs := Real.mul_self_sqrt (div_nonneg hb.le ha.le)
  have h0 : 0 ≤ a * Real.sqrt (b / a) := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have h1 : a * Real.sqrt (b / a) * (a * Real.sqrt (b / a)) = a * b := by
    calc a * Real.sqrt (b / a) * (a * Real.sqrt (b / a))
        = a * a * (Real.sqrt (b / a) * Real.sqrt (b / a)) := by ring
      _ = a * a * (b / a) := by rw [hs]
      _ = a * b := by field_simp
  rw [← h1, Real.sqrt_mul_self h0]

lemma aux_r {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpq : p + q = 1)
    (hr2 : r * r = p * q) : r / p + r / q = 1 / r := by
  rw [div_add_div _ _ hp.ne' hq.ne', div_eq_div_iff (mul_pos hp hq).ne' hr.ne']
  have : (r * q + p * r) * r = r * r * (p + q) := by ring
  rw [this, hr2, hpq]; ring

lemma splitEquiv_symm_card {N : ℕ} (S' : Finset (Fin N)) (b : Bool) :
    ((splitEquiv N).symm (S', b)).card = S'.card + if b then 1 else 0 := by
  cases b
  · simp [splitEquiv]
  · simp only [splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_map]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro a _ ha
    exact Fin.castSucc_ne_last a ha

lemma w_splitEquiv_symm {N : ℕ} (p : ℝ) (S' : Finset (Fin N)) (b : Bool) :
    w p ((splitEquiv N).symm (S', b)) = w p S' * (if b then p else 1 - p) := by
  unfold w
  rw [splitEquiv_symm_card]
  have hle : S'.card ≤ N := by
    simpa using Finset.card_le_univ S'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hsub : N + 1 - S'.card = (N - S'.card) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  · simp only [↓reduceIte]
    have hsub : N + 1 - (S'.card + 1) = N - S'.card := by omega
    rw [hsub, pow_succ]
    ring

lemma E_split {N : ℕ} (p : ℝ) (f : Finset (Fin (N + 1)) → ℝ) :
    E p f = E p (fun S' =>
      p * f ((splitEquiv N).symm (S', true)) +
      (1 - p) * f ((splitEquiv N).symm (S', false))) := by
  unfold E
  rw [← Equiv.sum_comp (splitEquiv N).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S' _
  rw [Fintype.sum_bool]
  simp only [w_splitEquiv_symm, ↓reduceIte, Bool.false_eq_true]
  ring

lemma E_one {N : ℕ} (p : ℝ) : E p (fun _ : Finset (Fin N) => (1 : ℝ)) = 1 := by
  induction N with
  | zero =>
    unfold E
    rw [sum_fin0]
    simp [w]
  | succ N ih =>
    rw [E_split]
    have h1 : (fun _ : Finset (Fin N) => p * (1 : ℝ) + (1 - p) * 1) = fun _ => 1 := by
      ext _; ring
    rw [h1, ih]

lemma E_const {N : ℕ} (p c : ℝ) : E p (fun _ : Finset (Fin N) => c) = c := by
  have h := E_const_mul p c (fun _ : Finset (Fin N) => (1 : ℝ))
  simp only [mul_one, E_one] at h
  exact h

noncomputable def phi (p : ℝ) (b : Bool) : ℝ :=
  if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

lemma phi_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * phi p true + (1 - p) * phi p false = 0 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  simp only [phi, ↓reduceIte, Bool.false_eq_true]
  have h1 : p * Real.sqrt ((1 - p) / p) = Real.sqrt (p * (1 - p)) := mul_sqrt_div hp0 hq
  have h2 : (1 - p) * Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) := by
    rw [mul_sqrt_div hq hp0, mul_comm]
  linarith

lemma phi_sq_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * (phi p true) ^ 2 + (1 - p) * (phi p false) ^ 2 = 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  simp only [phi, ↓reduceIte, Bool.false_eq_true, neg_sq]
  rw [Real.sq_sqrt (div_nonneg hq.le hp0.le), Real.sq_sqrt (div_nonneg hp0.le hq.le)]
  field_simp
  ring

lemma phi_mul_self_plus_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s t : Bool) :
    1 + phi p s * phi p t = if s = t then (if s then p else 1 - p)⁻¹ else 0 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  cases s <;> cases t <;> simp only [phi, ↓reduceIte, Bool.false_eq_true, reduceCtorEq]
  · rw [neg_mul_neg, Real.mul_self_sqrt (div_nonneg hp0.le hq.le)]
    field_simp
    ring
  · rw [neg_mul, ← Real.sqrt_mul (div_nonneg hp0.le hq.le)]
    have h1 : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp
    rw [h1, Real.sqrt_one]; ring
  · rw [mul_neg, ← Real.sqrt_mul (div_nonneg hq.le hp0.le)]
    have h1 : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp
    rw [h1, Real.sqrt_one]; ring
  · rw [Real.mul_self_sqrt (div_nonneg hq.le hp0.le)]
    field_simp
    ring

lemma phi_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi p true - phi p false = 1 / Real.sqrt (p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  simp only [phi, ↓reduceIte, Bool.false_eq_true, sub_neg_eq_add]
  have h1 : p * Real.sqrt ((1 - p) / p) = Real.sqrt (p * (1 - p)) := mul_sqrt_div hp0 hq
  have h2 : (1 - p) * Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) := by
    rw [mul_sqrt_div hq hp0, mul_comm]
  have hr : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp0 hq)
  have hr2 := Real.mul_self_sqrt (mul_pos hp0 hq).le
  have e1 : Real.sqrt ((1 - p) / p) = Real.sqrt (p * (1 - p)) / p :=
    eq_div_of_mul_eq hp0.ne' (by rw [mul_comm]; exact h1)
  have e2 : Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) / (1 - p) :=
    eq_div_of_mul_eq hq.ne' (by rw [mul_comm]; exact h2)
  rw [e1, e2]
  exact aux_r hp0 hq hr (by ring) hr2

noncomputable def chi {N : ℕ} (p : ℝ) (U S : Finset (Fin N)) : ℝ :=
  ∏ i ∈ U, phi p (decide (i ∈ S))

lemma chi_empty {N : ℕ} (p : ℝ) (S : Finset (Fin N)) : chi p ∅ S = 1 := by
  simp [chi]

lemma chi_splitEquiv_symm {N : ℕ} (p : ℝ) (U' S' : Finset (Fin N)) (u s : Bool) :
    chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', s)) =
      chi p U' S' * (if u then phi p s else 1) := by
  unfold chi
  have hmem : ∀ i : Fin N,
      (i.castSucc ∈ (splitEquiv N).symm (S', s)) ↔ (i ∈ S') := by
    intro i
    cases s <;> simp [splitEquiv, Fin.castSucc_ne_last]
  have hlast : (Fin.last N ∈ (splitEquiv N).symm (S', s)) ↔ (s = true) := by
    cases s
    · simp only [splitEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_map, Function.Embedding.coeFn_mk, iff_false, not_exists, not_and]
      intro a _ ha; exact Fin.castSucc_ne_last a ha
    · simp [splitEquiv]
  cases u
  · rw [splitEquiv_symm_false U', Finset.prod_map]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.Embedding.coeFn_mk, hmem]
  · rw [splitEquiv_symm_true U', Finset.prod_insert, Finset.prod_map, mul_comm]
    · simp only [↓reduceIte]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp only [Function.Embedding.coeFn_mk, hmem]
      · cases s <;> simp [hlast]
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro a _ ha; exact Fin.castSucc_ne_last a ha

lemma chi_orthonormal {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (U V : Finset (Fin N)) :
    E p (fun S => chi p U S * chi p V S) = if U = V then 1 else 0 := by
  induction N with
  | zero =>
    have hU : U = ∅ := Finset.eq_empty_of_isEmpty U
    have hV : V = ∅ := Finset.eq_empty_of_isEmpty V
    subst hU; subst hV
    simp [chi_empty, E_one]
  | succ N ih =>
    obtain ⟨⟨U', u⟩, rfl⟩ := (splitEquiv N).symm.surjective U
    obtain ⟨⟨V', v⟩, rfl⟩ := (splitEquiv N).symm.surjective V
    rw [E_split]
    have hfactor : ∀ S' : Finset (Fin N),
        p * (chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', true)) *
             chi p ((splitEquiv N).symm (V', v)) ((splitEquiv N).symm (S', true))) +
        (1 - p) * (chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', false)) *
             chi p ((splitEquiv N).symm (V', v)) ((splitEquiv N).symm (S', false))) =
        (if u = v then (1 : ℝ) else 0) * (chi p U' S' * chi p V' S') := by
      intro S'
      have hm := phi_mean hp0 hp1
      have hs := phi_sq_mean hp0 hp1
      simp only [chi_splitEquiv_symm]
      cases u <;> cases v <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, if_true, if_false,
          ↓reduceIte, mul_one, one_mul, zero_mul, reduceCtorEq] <;>
        first
          | ring1
          | linear_combination (chi p U' S' * chi p V' S') * hm
          | linear_combination (chi p U' S' * chi p V' S') * hs
    simp_rw [hfactor]
    rw [E_const_mul, ih U' V']
    have heq : ((splitEquiv N).symm (U', u) = (splitEquiv N).symm (V', v)) ↔ (U' = V' ∧ u = v) := by
      simp
    try simp only [heq]
    by_cases huv : u = v <;> by_cases hUV : U' = V' <;> simp [huv, hUV]

lemma sum_chi_mul_chi {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S T : Finset (Fin N)) :
    ∑ U : Finset (Fin N), chi p U S * chi p U T = if S = T then (w p S)⁻¹ else 0 := by
  induction N with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
    subst hS; subst hT
    rw [sum_fin0]
    simp [chi_empty, w]
  | succ N ih =>
    obtain ⟨⟨S', s⟩, rfl⟩ := (splitEquiv N).symm.surjective S
    obtain ⟨⟨T', t⟩, rfl⟩ := (splitEquiv N).symm.surjective T
    rw [← Equiv.sum_comp (splitEquiv N).symm, Fintype.sum_prod_type]
    have hstep : ∀ U' : Finset (Fin N),
        ∑ u : Bool, chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (S', s)) *
                    chi p ((splitEquiv N).symm (U', u)) ((splitEquiv N).symm (T', t)) =
        (chi p U' S' * chi p U' T') * (1 + phi p s * phi p t) := by
      intro U'
      rw [Fintype.sum_bool]
      simp only [chi_splitEquiv_symm, ↓reduceIte, Bool.false_eq_true, mul_one]
      ring
    simp_rw [hstep, ← Finset.sum_mul, ih S' T', phi_mul_self_plus_one hp0 hp1 s t, w_splitEquiv_symm]
    have heq : ((splitEquiv N).symm (S', s) = (splitEquiv N).symm (T', t)) ↔ (S' = T' ∧ s = t) := by
      simp
    try simp only [heq]
    by_cases hST : S' = T' <;> by_cases hst : s = t <;> simp [hST, hst, mul_inv] <;>
      cases t <;> simp [mul_inv] <;> ring

noncomputable def fhat {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) (U : Finset (Fin N)) : ℝ :=
  E p (fun S => f S * chi p U S)

lemma fhat_empty {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) :
    fhat p f ∅ = E p f := by
  simp [fhat, chi_empty]

lemma fourier_inversion {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    ∑ U : Finset (Fin N), fhat p f U * chi p U S = f S := by
  simp only [fhat, E, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ T : Finset (Fin N),
      ∑ U : Finset (Fin N), w p T * (f T * chi p U T) * chi p U S =
      w p T * f T * ∑ U : Finset (Fin N), chi p U T * chi p U S := by
    intro T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _; ring
  simp_rw [hterm, sum_chi_mul_chi hp0 hp1]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hw : w p S ≠ 0 := (w_pos hp0 hp1 S).ne'
  field_simp

lemma parseval {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f g : Finset (Fin N) → ℝ) :
    E p (fun S => f S * g S) = ∑ U : Finset (Fin N), fhat p f U * fhat p g U := by
  have h1 : E p (fun S => f S * g S) =
      E p (fun S => (∑ U : Finset (Fin N), fhat p f U * chi p U S) * g S) := by
    congr 1; ext S; rw [fourier_inversion hp0 hp1 f S]
  rw [h1]
  simp only [E, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  simp only [fhat, E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

lemma parseval_sq {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) :
    E p (fun S => (f S) ^ 2) = ∑ U : Finset (Fin N), (fhat p f U) ^ 2 := by
  simpa [sq] using parseval hp0 hp1 f f

lemma variance_fourier {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (hf : ∀ S, f S = 0 ∨ f S = 1) :
    E p f * (1 - E p f) = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅), (fhat p f U) ^ 2 := by
  have hsq : E p (fun S => (f S) ^ 2) = E p f := by
    congr 1; ext S
    rcases hf S with h | h <;> simp [h]
  rw [parseval_sq hp0 hp1 f] at hsq
  have hsplit : ∑ U : Finset (Fin N), (fhat p f U) ^ 2 =
      (fhat p f ∅) ^ 2 + ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅), (fhat p f U) ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun U : Finset (Fin N) => (fhat p f U) ^ 2) (Finset.mem_univ ∅)
    rw [← this]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext U; simp
  rw [hsplit, fhat_empty] at hsq
  nlinarith

end BiasedCube

section Hypercontractivity

noncomputable def noise {N : ℕ} (p rho : ℝ) (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ U : Finset (Fin N), rho ^ U.card * fhat p f U * chi p U S

lemma fhat_noise {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (rho : ℝ)
    (f : Finset (Fin N) → ℝ) (V : Finset (Fin N)) :
    fhat p (noise p rho f) V = rho ^ V.card * fhat p f V := by
  have h1 : fhat p (noise p rho f) V =
      ∑ U : Finset (Fin N), rho ^ U.card * fhat p f U * E p (fun S => chi p U S * chi p V S) := by
    show E p (fun S => noise p rho f S * chi p V S) = _
    unfold E
    simp only [noise, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro U _
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [h1]
  simp_rw [chi_orthonormal hp0 hp1]
  simp

lemma noise_self_adjoint {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (rho : ℝ)
    (f g : Finset (Fin N) → ℝ) :
    E p (fun S => noise p rho f S * g S) = E p (fun S => f S * noise p rho g S) := by
  rw [parseval hp0 hp1, parseval hp0 hp1]
  apply Finset.sum_congr rfl
  intro U _
  rw [fhat_noise hp0 hp1, fhat_noise hp0 hp1]
  ring

lemma noise_two_point {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    let rho := Real.sqrt (p * (1 - p)) / 3
    p * (a + rho * b * phi p true) ^ 4 + (1 - p) * (a + rho * b * phi p false) ^ 4 ≤
      (a ^ 2 + b ^ 2) ^ 2 := by
  intro rho
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hq
  have hpq_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hrho_nn : 0 ≤ rho := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hrho2 : rho ^ 2 = p * (1 - p) / 9 := by
    dsimp [rho]
    rw [div_pow, Real.sq_sqrt hpq_pos.le]
    norm_num
  have h1 : p * phi p true + (1 - p) * phi p false = 0 := phi_mean hp0 hp1
  have h2 : p * (phi p true) ^ 2 + (1 - p) * (phi p false) ^ 2 = 1 := phi_sq_mean hp0 hp1
  have h3_eq : p * (phi p true) ^ 3 + (1 - p) * (phi p false) ^ 3 =
      (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
    simp only [phi, ↓reduceIte, Bool.false_eq_true]
    have ht : (Real.sqrt ((1 - p) / p)) ^ 3 = ((1 - p) / p) * Real.sqrt ((1 - p) / p) := by
      rw [pow_succ, Real.sq_sqrt (div_nonneg hq.le hp0.le)]
    have hf : (-Real.sqrt (p / (1 - p))) ^ 3 = -((p / (1 - p)) * Real.sqrt (p / (1 - p))) := by
      have hsq := Real.sq_sqrt (div_nonneg hp0.le hq.le)
      calc (-Real.sqrt (p / (1 - p))) ^ 3
          = -(Real.sqrt (p / (1 - p)) ^ 2 * Real.sqrt (p / (1 - p))) := by ring
        _ = -((p / (1 - p)) * Real.sqrt (p / (1 - p))) := by rw [hsq]
    rw [ht, hf, Real.sqrt_div hq.le, Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hsq : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    field_simp
    have hsqp := Real.mul_self_sqrt hp0.le
    have hsqq := Real.mul_self_sqrt hq.le
    nlinarith
  have h4_eq : p * (phi p true) ^ 4 + (1 - p) * (phi p false) ^ 4 =
      ((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)) := by
    simp only [phi, ↓reduceIte, Bool.false_eq_true]
    have ht : (Real.sqrt ((1 - p) / p)) ^ 4 = ((1 - p) / p) ^ 2 := by
      calc (Real.sqrt ((1 - p) / p)) ^ 4 = ((Real.sqrt ((1 - p) / p)) ^ 2) ^ 2 := by ring
        _ = ((1 - p) / p) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hq.le hp0.le)]
    have hf : (-Real.sqrt (p / (1 - p))) ^ 4 = (p / (1 - p)) ^ 2 := by
      calc (-Real.sqrt (p / (1 - p))) ^ 4 = ((Real.sqrt (p / (1 - p))) ^ 2) ^ 2 := by ring
        _ = (p / (1 - p)) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hp0.le hq.le)]
    rw [ht, hf]
    field_simp
  have hexp : p * (a + rho * b * phi p true) ^ 4 + (1 - p) * (a + rho * b * phi p false) ^ 4 =
      a ^ 4 + 4 * rho * a ^ 3 * b * (p * phi p true + (1 - p) * phi p false) +
      6 * rho ^ 2 * a ^ 2 * b ^ 2 * (p * (phi p true) ^ 2 + (1 - p) * (phi p false) ^ 2) +
      4 * rho ^ 3 * a * b ^ 3 * (p * (phi p true) ^ 3 + (1 - p) * (phi p false) ^ 3) +
      rho ^ 4 * b ^ 4 * (p * (phi p true) ^ 4 + (1 - p) * (phi p false) ^ 4) := by
    ring
  rw [hexp, h1, h2, h3_eq, h4_eq]
  have h3_bound : rho ^ 3 * ((1 - 2 * p) / Real.sqrt (p * (1 - p))) =
      p * (1 - p) * (1 - 2 * p) / 27 := by
    have hspq : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpq_pos).ne'
    have hrho3 : rho ^ 3 = (p * (1 - p) / 9) * (Real.sqrt (p * (1 - p)) / 3) := by
      rw [pow_succ, hrho2]
    rw [hrho3]
    field_simp
    ring
  have h4_bound : rho ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p))) =
      p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81 := by
    have hrho4 : rho ^ 4 = (p * (1 - p)) ^ 2 / 81 := by
      calc rho ^ 4 = (rho ^ 2) ^ 2 := by ring
        _ = (p * (1 - p) / 9) ^ 2 := by rw [hrho2]
        _ = (p * (1 - p)) ^ 2 / 81 := by ring
    rw [hrho4]
    field_simp
  have hc3 : |p * (1 - p) * (1 - 2 * p) / 27| ≤ 1 / 108 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_pos hp0 hpq_pos, mul_pos hq hpq_pos]
  have hc4 : p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81 ≤ 1 / 324 := by
    have hsum : (1 - p) ^ 3 + p ^ 3 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hpq_pos.le]
  have hab : 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) ≤
      (1 / 27) * (a ^ 2 * b ^ 2 + b ^ 4) := by
    have h1' : -(1 / 108) ≤ p * (1 - p) * (1 - 2 * p) / 27 := (abs_le.mp hc3).1
    have h2' : p * (1 - p) * (1 - 2 * p) / 27 ≤ 1 / 108 := (abs_le.mp hc3).2
    have h3' : 2 * |a * b ^ 3| ≤ a ^ 2 * b ^ 2 + b ^ 4 := by
      have : 0 ≤ (|a * b| - b ^ 2) ^ 2 := sq_nonneg _
      have hsq : |a * b| ^ 2 = a ^ 2 * b ^ 2 := by rw [sq_abs]; ring
      have hab3 : |a * b ^ 3| = |a * b| * b ^ 2 := by
        rw [show a * b ^ 3 = (a * b) * b ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg b)]
      rw [hab3]
      nlinarith
    have h4' : 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) ≤
        4 * (1 / 108) * |a * b ^ 3| := by
      calc 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3)
          ≤ |4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3)| := le_abs_self _
        _ = 4 * |p * (1 - p) * (1 - 2 * p) / 27| * |a * b ^ 3| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        _ ≤ 4 * (1 / 108) * |a * b ^ 3| := by
            gcongr
    have hnn : 0 ≤ a ^ 2 * b ^ 2 + b ^ 4 := by positivity
    linarith
  have hterm3 : 4 * rho ^ 3 * a * b ^ 3 * ((1 - 2 * p) / Real.sqrt (p * (1 - p))) =
      4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) := by
    calc 4 * rho ^ 3 * a * b ^ 3 * ((1 - 2 * p) / Real.sqrt (p * (1 - p)))
        = 4 * (rho ^ 3 * ((1 - 2 * p) / Real.sqrt (p * (1 - p)))) * (a * b ^ 3) := by ring
      _ = 4 * (p * (1 - p) * (1 - 2 * p) / 27) * (a * b ^ 3) := by rw [h3_bound]
  have hterm4 : rho ^ 4 * b ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p))) =
      (p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81) * b ^ 4 := by
    calc rho ^ 4 * b ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)))
        = (rho ^ 4 * (((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)))) * b ^ 4 := by ring
      _ = (p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81) * b ^ 4 := by rw [h4_bound]
  rw [hterm3, hterm4, hrho2]
  have ha2b2 : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hb4 : 0 ≤ b ^ 4 := by positivity
  have e1 : p * (1 - p) * (a ^ 2 * b ^ 2) ≤ 1 / 4 * (a ^ 2 * b ^ 2) :=
    mul_le_mul_of_nonneg_right hpq_le ha2b2
  have e2 : (p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) / 81) * b ^ 4 ≤ 1 / 324 * b ^ 4 :=
    mul_le_mul_of_nonneg_right hc4 hb4
  nlinarith [e1, e2, hab, ha2b2, hb4]

lemma hypercontractivity_2_4 {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) :
    let rho := Real.sqrt (p * (1 - p)) / 3
    E p (fun S => (noise p rho f S) ^ 4) ≤ (E p (fun S => (f S) ^ 2)) ^ 2 := by
  intro rho
  induction N with
  | zero =>
    have hE : ∀ h : Finset (Fin 0) → ℝ, E p h = h ∅ := by
      intro h; unfold E; rw [sum_fin0]; simp [w]
    rw [hE, hE]
    have hnoise : noise p rho f ∅ = f ∅ := by
      unfold noise
      rw [sum_fin0]
      simp [fhat_empty, chi_empty, hE]
    simp only [hnoise]
    exact le_of_eq (by ring)
  | succ N ih =>
    let g : Finset (Fin N) → ℝ := fun S' =>
      p * f ((splitEquiv N).symm (S', true)) + (1 - p) * f ((splitEquiv N).symm (S', false))
    let h : Finset (Fin N) → ℝ := fun S' =>
      p * f ((splitEquiv N).symm (S', true)) * phi p true +
      (1 - p) * f ((splitEquiv N).symm (S', false)) * phi p false
    have hfhat_g : ∀ U' : Finset (Fin N),
        fhat p g U' = fhat p f ((splitEquiv N).symm (U', false)) := by
      intro U'
      unfold fhat
      rw [E_split p (fun S => f S * chi p ((splitEquiv N).symm (U', false)) S)]
      congr 1; ext S'
      simp only [g, chi_splitEquiv_symm, Bool.false_eq_true, ↓reduceIte, mul_one]
      ring
    have hfhat_h : ∀ U' : Finset (Fin N),
        fhat p h U' = fhat p f ((splitEquiv N).symm (U', true)) := by
      intro U'
      unfold fhat
      rw [E_split p (fun S => f S * chi p ((splitEquiv N).symm (U', true)) S)]
      congr 1; ext S'
      simp only [h, chi_splitEquiv_symm, ↓reduceIte]
      ring
    have hnoise_split : ∀ (S' : Finset (Fin N)) (s : Bool),
        noise p rho f ((splitEquiv N).symm (S', s)) =
          noise p rho g S' + rho * noise p rho h S' * phi p s := by
      intro S' s
      unfold noise
      rw [← Equiv.sum_comp (splitEquiv N).symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      rw [Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro U' _
        rw [splitEquiv_symm_card, chi_splitEquiv_symm, hfhat_g]
        simp
      · rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro U' _
        rw [splitEquiv_symm_card, chi_splitEquiv_symm, hfhat_h]
        simp only [↓reduceIte, pow_succ]
        ring
    have hE_f2 : E p (fun S => (f S) ^ 2) =
        E p (fun S' => (g S') ^ 2) + E p (fun S' => (h S') ^ 2) := by
      rw [parseval_sq hp0 hp1 f, parseval_sq hp0 hp1 g, parseval_sq hp0 hp1 h]
      rw [← Equiv.sum_comp (splitEquiv N).symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1 <;> (apply Finset.sum_congr rfl; intro U' _; simp [hfhat_g, hfhat_h])
    rw [E_split]
    have hstep1 : E p (fun S' =>
        p * (noise p rho f ((splitEquiv N).symm (S', true))) ^ 4 +
        (1 - p) * (noise p rho f ((splitEquiv N).symm (S', false))) ^ 4) ≤
        E p (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) := by
      apply E_mono hp0.le hp1.le
      intro S'
      rw [hnoise_split S' true, hnoise_split S' false]
      exact noise_two_point hp0 hp1 (noise p rho g S') (noise p rho h S')
    have hstep2 : E p (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) =
        E p (fun S' => (noise p rho g S') ^ 4) +
        2 * E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2) +
        E p (fun S' => (noise p rho h S') ^ 4) := by
      have hexp : (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) =
          (fun S' => ((noise p rho g S') ^ 4 +
            2 * ((noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) +
            (noise p rho h S') ^ 4) := by
        ext S'; ring
      rw [hexp, E_add, E_add, E_const_mul]
    have hcs := E_cauchy_schwarz hp0.le hp1.le
      (fun S' => (noise p rho g S') ^ 2) (fun S' => (noise p rho h S') ^ 2)
    have hcs_simp : (E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) ^ 2 ≤
        E p (fun S' => (noise p rho g S') ^ 4) * E p (fun S' => (noise p rho h S') ^ 4) := by
      have e4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
      have h' := hcs
      simp only [e4] at h'
      exact h'
    have hg4_le := ih g
    have hh4_le := ih h
    have hg2_nn : 0 ≤ E p (fun S' => (g S') ^ 2) := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
    have hh2_nn : 0 ≤ E p (fun S' => (h S') ^ 2) := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
    have hg4_nn : 0 ≤ E p (fun S' => (noise p rho g S') ^ 4) :=
      E_nonneg hp0.le hp1.le (fun _ => by positivity)
    have hh4_nn : 0 ≤ E p (fun S' => (noise p rho h S') ^ 4) :=
      E_nonneg hp0.le hp1.le (fun _ => by positivity)
    have hcross : E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2) ≤
        E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2) := by
      have hsq_le : (E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) ^ 2 ≤
          (E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2)) ^ 2 := by
        calc (E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2)) ^ 2
            ≤ E p (fun S' => (noise p rho g S') ^ 4) * E p (fun S' => (noise p rho h S') ^ 4) := hcs_simp
          _ ≤ (E p (fun S' => (g S') ^ 2)) ^ 2 * (E p (fun S' => (h S') ^ 2)) ^ 2 :=
              mul_le_mul hg4_le hh4_le hh4_nn (sq_nonneg _)
          _ = (E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2)) ^ 2 := by ring
      nlinarith [mul_nonneg hg2_nn hh2_nn]
    rw [hE_f2]
    calc E p (fun S' =>
            p * (noise p rho f ((splitEquiv N).symm (S', true))) ^ 4 +
            (1 - p) * (noise p rho f ((splitEquiv N).symm (S', false))) ^ 4)
        ≤ E p (fun S' => ((noise p rho g S') ^ 2 + (noise p rho h S') ^ 2) ^ 2) := hstep1
      _ = E p (fun S' => (noise p rho g S') ^ 4) +
          2 * E p (fun S' => (noise p rho g S') ^ 2 * (noise p rho h S') ^ 2) +
          E p (fun S' => (noise p rho h S') ^ 4) := hstep2
      _ ≤ (E p (fun S' => (g S') ^ 2)) ^ 2 +
          2 * (E p (fun S' => (g S') ^ 2) * E p (fun S' => (h S') ^ 2)) +
          (E p (fun S' => (h S') ^ 2)) ^ 2 := by linarith
      _ = (E p (fun S' => (g S') ^ 2) + E p (fun S' => (h S') ^ 2)) ^ 2 := by ring

lemma hypercontractivity_ternary {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : Finset (Fin N) → ℝ) (hg : ∀ S, g S = 0 ∨ g S = 1 ∨ g S = -1) :
    let rho := Real.sqrt (p * (1 - p)) / 3
    E p (fun S => (noise p rho g S) ^ 2) ≤
      E p (fun S => (g S) ^ 2) * Real.sqrt (E p (fun S => (g S) ^ 2)) := by
  intro rho
  let T := noise p rho g
  let F := noise p rho T
  have h1 : E p (fun S => (T S) ^ 2) = E p (fun S => g S * F S) := by
    have h := noise_self_adjoint hp0 hp1 rho g T
    simpa [T, F, sq] using h
  have hg_sq : ∀ S, (g S) ^ 2 = if g S = 0 then 0 else 1 := by
    intro S
    rcases hg S with h | h | h <;> simp [h]
  have hg_abs : ∀ S, g S * F S ≤ (g S) ^ 2 * |F S| := by
    intro S
    rcases hg S with h | h | h
    · simp [h]
    · simp [h, le_abs_self]
    · simp [h, neg_le_abs]
  have h2 : E p (fun S => (T S) ^ 2) ≤ E p (fun S => (g S) ^ 2 * |F S|) := by
    rw [h1]
    exact E_mono hp0.le hp1.le hg_abs
  have h3_cs1 : (E p (fun S => (g S) ^ 2 * |F S|)) ^ 2 ≤
      E p (fun S => (g S) ^ 2) * E p (fun S => (g S) ^ 2 * (F S) ^ 2) := by
    have hcs := E_cauchy_schwarz hp0.le hp1.le (fun S => (g S) ^ 2) (fun S => (g S) ^ 2 * |F S|)
    have hl : (fun S => (g S) ^ 2 * ((g S) ^ 2 * |F S|)) = fun S => (g S) ^ 2 * |F S| := by
      ext S; rcases hg S with h | h | h <;> simp [h]
    have hr1 : (fun S => ((g S) ^ 2) ^ 2) = fun S => (g S) ^ 2 := by
      ext S; rcases hg S with h | h | h <;> simp [h]
    have hr2 : (fun S => ((g S) ^ 2 * |F S|) ^ 2) = fun S => (g S) ^ 2 * (F S) ^ 2 := by
      ext S; rcases hg S with h | h | h <;> simp [h, sq_abs]
    rw [hl, hr1, hr2] at hcs
    exact hcs
  have h3_cs2 : (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 ≤
      E p (fun S => (g S) ^ 2) * E p (fun S => (F S) ^ 4) := by
    have hcs := E_cauchy_schwarz hp0.le hp1.le (fun S => (g S) ^ 2) (fun S => (F S) ^ 2)
    have hr1 : (fun S => ((g S) ^ 2) ^ 2) = fun S => (g S) ^ 2 := by
      ext S; rcases hg S with h | h | h <;> simp [h]
    have hr2 : (fun S => ((F S) ^ 2) ^ 2) = fun S => (F S) ^ 4 := by
      ext S; ring
    rw [hr1, hr2] at hcs
    exact hcs
  have h4 : E p (fun S => (F S) ^ 4) ≤ (E p (fun S => (T S) ^ 2)) ^ 2 :=
    hypercontractivity_2_4 hp0 hp1 T
  set a := E p (fun S => (T S) ^ 2)
  set b := E p (fun S => (g S) ^ 2)
  have ha_nn : 0 ≤ a := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
  have hb_nn : 0 ≤ b := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
  have hE_nn : 0 ≤ E p (fun S => (g S) ^ 2 * |F S|) :=
    E_nonneg hp0.le hp1.le (fun S => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hEF2_nn : 0 ≤ E p (fun S => (g S) ^ 2 * (F S) ^ 2) :=
    E_nonneg hp0.le hp1.le (fun S => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha4 : a ^ 4 ≤ b ^ 3 * a ^ 2 := by
    have h2sq : a ^ 2 ≤ (E p (fun S => (g S) ^ 2 * |F S|)) ^ 2 := by nlinarith
    have h2p4 : a ^ 4 ≤ ((E p (fun S => (g S) ^ 2 * |F S|)) ^ 2) ^ 2 := by
      have : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg a) h2sq 2
    have hstep : ((E p (fun S => (g S) ^ 2 * |F S|)) ^ 2) ^ 2 ≤
        b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 := by
      calc ((E p (fun S => (g S) ^ 2 * |F S|)) ^ 2) ^ 2
          ≤ (b * E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h3_cs1 2
        _ = b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 := by ring
    have hstep2 : b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2 ≤
        b ^ 3 * a ^ 2 := by
      calc b ^ 2 * (E p (fun S => (g S) ^ 2 * (F S) ^ 2)) ^ 2
          ≤ b ^ 2 * (b * E p (fun S => (F S) ^ 4)) :=
            mul_le_mul_of_nonneg_left h3_cs2 (sq_nonneg b)
        _ ≤ b ^ 2 * (b * a ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hb_nn) (sq_nonneg b)
        _ = b ^ 3 * a ^ 2 := by ring
    exact h2p4.trans (hstep.trans hstep2)
  by_cases ha0 : a = 0
  · rw [ha0]; exact mul_nonneg hb_nn (Real.sqrt_nonneg _)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have ha2_le : a ^ 2 ≤ b ^ 3 := by
      have : a ^ 2 * a ^ 2 ≤ b ^ 3 * a ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (sq_pos_of_pos ha_pos)
    have hrhs_sq : (b * Real.sqrt b) ^ 2 = b ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hb_nn]; ring
    rw [← hrhs_sq] at ha2_le
    nlinarith [mul_nonneg hb_nn (Real.sqrt_nonneg b)]

end Hypercontractivity

section BiasedKKL

def deriv {N : ℕ} (f : Finset (Fin N) → ℝ) (i : Fin N) (S : Finset (Fin N)) : ℝ :=
  f (insert i S) - f (S.erase i)

noncomputable def infl {N : ℕ} (p : ℝ) (f : Finset (Fin N) → ℝ) (i : Fin N) : ℝ :=
  E p (fun S => (deriv f i S) ^ 2)

lemma E_split_coord {N : ℕ} (p : ℝ) (i : Fin N) (h : Finset (Fin N) → ℝ) :
    E p h = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => i ∉ S),
      (w p (insert i S) * h (insert i S) + w p S * h S) := by
  unfold E
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => i ∈ S)]
  rw [Finset.sum_add_distrib]
  congr 1
  symm
  apply Finset.sum_nbij (fun S => insert i S)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact Finset.mem_insert_self i S
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have := congr_arg (fun T => T.erase i) heq
    simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using this
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.erase i, ?_, Finset.insert_erase hT⟩
    simp
  · intro S _; rfl

lemma w_insert_of_notMem {N : ℕ} {p : ℝ} (hp1 : p < 1) {i : Fin N} {S : Finset (Fin N)}
    (hi : i ∉ S) :
    w p (insert i S) * (1 - p) = w p S * p := by
  unfold w
  rw [Finset.card_insert_of_notMem hi]
  have hlt : S.card < N := by
    have hsub : insert i S ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hi, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hsub : N - S.card = (N - (S.card + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ]
  ring

lemma chi_insert_of_notMem {N : ℕ} (p : ℝ) {i : Fin N} {U S : Finset (Fin N)} (hi : i ∉ S) :
    chi p U (insert i S) = if i ∈ U then phi p true * chi p (U.erase i) S else chi p U S := by
  unfold chi
  by_cases hiU : i ∈ U
  · simp only [hiU, ↓reduceIte]
    rw [← Finset.mul_prod_erase U _ hiU]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Finset.mem_insert, hji]
  · simp only [hiU, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hiU (h ▸ hj)
    simp [Finset.mem_insert, hji]

lemma chi_of_notMem {N : ℕ} (p : ℝ) {i : Fin N} {U S : Finset (Fin N)} (hi : i ∉ S) :
    chi p U S = if i ∈ U then phi p false * chi p (U.erase i) S else chi p U S := by
  unfold chi
  by_cases hiU : i ∈ U
  · simp only [hiU, ↓reduceIte]
    rw [← Finset.mul_prod_erase U _ hiU]
    simp [hi]
  · simp only [hiU, ↓reduceIte]

lemma fhat_deriv {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (i : Fin N) (U : Finset (Fin N)) :
    fhat p (deriv f i) U =
      if i ∈ U then 0 else fhat p f (insert i U) / Real.sqrt (p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have hspq : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  unfold fhat
  rw [E_split_coord p i]
  by_cases hiU : i ∈ U
  · simp only [hiU, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hd1 : deriv f i (insert i S) = f (insert i S) - f S := by
      simp [deriv, Finset.erase_insert hS]
    have hd2 : deriv f i S = f (insert i S) - f S := by
      simp [deriv, Finset.erase_eq_of_notMem hS]
    rw [hd1, hd2, chi_insert_of_notMem p (U := U) hS, chi_of_notMem p (i := i) (U := U) hS]
    simp only [hiU, ↓reduceIte, if_true]
    have hw := w_insert_of_notMem hp1 hS
    have hm := phi_mean hp0 hp1
    have hcomb : w p (insert i S) * phi p true + w p S * phi p false = 0 := by
      have hmul : (w p (insert i S) * phi p true + w p S * phi p false) * (1 - p) = 0 := by
        calc (w p (insert i S) * phi p true + w p S * phi p false) * (1 - p)
            = (w p (insert i S) * (1 - p)) * phi p true + w p S * ((1 - p) * phi p false) := by ring
          _ = w p S * (p * phi p true + (1 - p) * phi p false) := by rw [hw]; ring
          _ = 0 := by rw [hm, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_right hq.ne'
    calc w p (insert i S) * ((f (insert i S) - f S) * (phi p true * chi p (U.erase i) S)) +
          w p S * ((f (insert i S) - f S) * (phi p false * chi p (U.erase i) S))
        = (w p (insert i S) * phi p true + w p S * phi p false) *
            ((f (insert i S) - f S) * chi p (U.erase i) S) := by ring
      _ = 0 := by rw [hcomb, zero_mul]
  · simp only [hiU, ↓reduceIte]
    rw [E_split_coord p i, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hd1 : deriv f i (insert i S) = f (insert i S) - f S := by
      simp [deriv, Finset.erase_insert hS]
    have hd2 : deriv f i S = f (insert i S) - f S := by
      simp [deriv, Finset.erase_eq_of_notMem hS]
    rw [hd1, hd2, chi_insert_of_notMem p (U := U) hS, chi_insert_of_notMem p (U := insert i U) hS,
      chi_of_notMem p (i := i) (U := insert i U) hS]
    simp only [hiU, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hiU, if_true, if_false]
    have hw := w_insert_of_notMem hp1 hS
    have hpt : p * phi p true = Real.sqrt (p * (1 - p)) := by
      simp only [phi, ↓reduceIte]
      exact mul_sqrt_div hp0 hq
    have hpf : (1 - p) * phi p false = -Real.sqrt (p * (1 - p)) := by
      have hm := phi_mean hp0 hp1
      linarith
    have hLHS : w p (insert i S) + w p S = w p S / (1 - p) := by
      have : (w p (insert i S) + w p S) * (1 - p) = w p S := by linarith
      field_simp [hq.ne']
      linarith
    have hRHS1 : w p (insert i S) * phi p true = w p S * Real.sqrt (p * (1 - p)) / (1 - p) := by
      have : (w p (insert i S) * phi p true) * (1 - p) = w p S * Real.sqrt (p * (1 - p)) := by
        calc (w p (insert i S) * phi p true) * (1 - p)
            = (w p (insert i S) * (1 - p)) * phi p true := by ring
          _ = w p S * (p * phi p true) := by rw [hw]; ring
          _ = w p S * Real.sqrt (p * (1 - p)) := by rw [hpt]
      field_simp [hq.ne']
      linarith
    have hRHS2 : w p S * phi p false = -(w p S * Real.sqrt (p * (1 - p)) / (1 - p)) := by
      have : (w p S * phi p false) * (1 - p) = -(w p S * Real.sqrt (p * (1 - p))) := by
        calc (w p S * phi p false) * (1 - p)
            = w p S * ((1 - p) * phi p false) := by ring
          _ = -(w p S * Real.sqrt (p * (1 - p))) := by rw [hpf]; ring
      field_simp [hq.ne']
      linarith
    calc w p (insert i S) * ((f (insert i S) - f S) * chi p U S) +
          w p S * ((f (insert i S) - f S) * chi p U S)
        = (w p (insert i S) + w p S) * ((f (insert i S) - f S) * chi p U S) := by ring
      _ = (w p S / (1 - p)) * ((f (insert i S) - f S) * chi p U S) := by rw [hLHS]
      _ = (w p (insert i S) * (f (insert i S) * (phi p true * chi p U S)) +
            w p S * (f S * (phi p false * chi p U S))) / Real.sqrt (p * (1 - p)) := by
          have hnum : w p (insert i S) * (f (insert i S) * (phi p true * chi p U S)) +
              w p S * (f S * (phi p false * chi p U S)) =
              (w p S * Real.sqrt (p * (1 - p)) / (1 - p)) * ((f (insert i S) - f S) * chi p U S) := by
            calc w p (insert i S) * (f (insert i S) * (phi p true * chi p U S)) +
                  w p S * (f S * (phi p false * chi p U S))
                = (w p (insert i S) * phi p true) * (f (insert i S) * chi p U S) +
                  (w p S * phi p false) * (f S * chi p U S) := by ring
              _ = (w p S * Real.sqrt (p * (1 - p)) / (1 - p)) *
                    ((f (insert i S) - f S) * chi p U S) := by rw [hRHS1, hRHS2]; ring
          rw [hnum]
          field_simp [hspq, hq.ne']

lemma infl_fourier {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (i : Fin N) :
    p * (1 - p) * infl p f i =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => i ∈ U), (fhat p f U) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  unfold infl
  rw [parseval_sq hp0 hp1]
  simp_rw [fhat_deriv hp0 hp1 f i]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin N) => i ∈ U)]
  have hzero : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => i ∈ U),
      (if i ∈ U then (0 : ℝ) else fhat p f (insert i U) / Real.sqrt (p * (1 - p))) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    simp [hU]
  rw [hzero, zero_add, Finset.mul_sum]
  apply Finset.sum_nbij (fun U => insert i U)
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    exact Finset.mem_insert_self i U
  · intro U₁ hU₁ U₂ hU₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
    have := congr_arg (fun T => T.erase i) heq
    simpa [Finset.erase_insert hU₁, Finset.erase_insert hU₂] using this
  · intro V hV
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hV
    refine ⟨V.erase i, ?_, Finset.insert_erase hV⟩
    simp
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    simp only [hU, ↓reduceIte, div_pow, Real.sq_sqrt hpq.le]
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp

lemma noise_deriv_fourier {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (rho : ℝ)
    (f : Finset (Fin N) → ℝ) (i : Fin N) :
    p * (1 - p) * E p (fun S => (noise p rho (deriv f i) S) ^ 2) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => i ∈ U),
        rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [parseval_sq hp0 hp1]
  simp_rw [fhat_noise hp0 hp1 rho (deriv f i), fhat_deriv hp0 hp1 f i]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin N) => i ∈ U)]
  have hzero : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => i ∈ U),
      (rho ^ U.card * if i ∈ U then (0 : ℝ) else fhat p f (insert i U) / Real.sqrt (p * (1 - p))) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    simp [hU]
  rw [hzero, zero_add, Finset.mul_sum]
  apply Finset.sum_nbij (fun U => insert i U)
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    exact Finset.mem_insert_self i U
  · intro U₁ hU₁ U₂ hU₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
    have := congr_arg (fun T => T.erase i) heq
    simpa [Finset.erase_insert hU₁, Finset.erase_insert hU₂] using this
  · intro V hV
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hV
    refine ⟨V.erase i, ?_, Finset.insert_erase hV⟩
    simp
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    simp only [hU, ↓reduceIte, Finset.card_insert_of_notMem hU, Nat.add_sub_cancel]
    rw [mul_pow, div_pow, Real.sq_sqrt hpq.le, ← pow_mul, mul_comm U.card 2]
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp

lemma biased_kkl {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset (Fin N) → ℝ) (hf : ∀ S, f S = 0 ∨ f S = 1)
    (k : ℕ) (hk : 1 ≤ k) (hN : 0 < N) :
    let V := E p f * (1 - E p f)
    let rho := Real.sqrt (p * (1 - p)) / 3
    0 < V →
    ∃ i : Fin N, min ((k : ℝ) * V / (2 * p * (1 - p) * (N : ℝ)))
      (rho ^ (4 * (k - 1)) / ((k : ℝ) ^ 2)) ≤ infl p f i := by
  intro V rho hV
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have hrho_pos : 0 < rho := div_pos (Real.sqrt_pos.mpr hpq) (by norm_num)
  have hrho_le1 : rho ≤ 1 := by
    have hpq_le : p * (1 - p) ≤ 1 := by nlinarith
    have hsq : Real.sqrt (p * (1 - p)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hpq_le
    dsimp [rho]; linarith
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    exact ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (infl p f) hne
  refine ⟨i₀, ?_⟩
  set M := infl p f i₀
  have hM_nn : 0 ≤ M := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
  set I := ∑ i : Fin N, infl p f i
  have hI_le : I ≤ (N : ℝ) * M := by
    calc I = ∑ i : Fin N, infl p f i := rfl
      _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum (fun i _ => hi₀ i (Finset.mem_univ i))
      _ = (N : ℝ) * M := by simp
  have hI_fourier : p * (1 - p) * I =
      ∑ U : Finset (Fin N), (U.card : ℝ) * (fhat p f U) ^ 2 := by
    simp only [I, Finset.mul_sum, infl_fourier hp0 hp1 f]
    have hrewrite : ∀ i : Fin N,
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => i ∈ U), (fhat p f U) ^ 2 =
        ∑ U : Finset (Fin N), if i ∈ U then (fhat p f U) ^ 2 else 0 := by
      intro i; rw [Finset.sum_filter]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  by_cases hcase : (k : ℝ) * V / 2 ≤ p * (1 - p) * I
  · apply le_trans (min_le_left _ _)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) * V ≤ 2 * (p * (1 - p) * I) := by linarith
    have : 2 * (p * (1 - p) * I) ≤ 2 * (p * (1 - p) * ((N : ℝ) * M)) := by nlinarith
    nlinarith
  · push_neg at hcase
    apply le_trans (min_le_right _ _)
    have hhyper_sum : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅),
        (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 ≤
        p * (1 - p) * Real.sqrt M * I := by
      have hLHS : ∑ i : Fin N, p * (1 - p) * E p (fun S => (noise p rho (deriv f i) S) ^ 2) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅),
            (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
        simp_rw [noise_deriv_fourier hp0 hp1 rho f]
        have hrew : ∀ i : Fin N,
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => i ∈ U),
              rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 =
            ∑ U : Finset (Fin N), if i ∈ U then rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 else 0 := by
          intro i; rw [Finset.sum_filter]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin N) => U ≠ ∅)]
        have hz : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => ¬U ≠ ∅),
            ∑ i : Fin N, (if i ∈ U then rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hU
          subst hU; simp
        rw [hz, add_zero]
        apply Finset.sum_congr rfl
        intro U _
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [← hLHS]
      calc ∑ i : Fin N, p * (1 - p) * E p (fun S => (noise p rho (deriv f i) S) ^ 2)
          ≤ ∑ i : Fin N, p * (1 - p) * (infl p f i * Real.sqrt (infl p f i)) := by
            apply Finset.sum_le_sum
            intro i _
            apply mul_le_mul_of_nonneg_left _ hpq.le
            have htern : ∀ S, deriv f i S = 0 ∨ deriv f i S = 1 ∨ deriv f i S = -1 := by
              intro S
              unfold deriv
              rcases hf (insert i S) with h1 | h1 <;> rcases hf (S.erase i) with h2 | h2 <;>
                simp [h1, h2]
            exact hypercontractivity_ternary hp0 hp1 (deriv f i) htern
        _ ≤ ∑ i : Fin N, p * (1 - p) * (infl p f i * Real.sqrt M) := by
            apply Finset.sum_le_sum
            intro i _
            have hinf_nn : 0 ≤ infl p f i := E_nonneg hp0.le hp1.le (fun _ => sq_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hi₀ i (Finset.mem_univ i))) hinf_nn)
              hpq.le
        _ = p * (1 - p) * Real.sqrt M * I := by
            simp only [I, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
    have htail : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => k < U.card),
        (fhat p f U) ^ 2 ≤ p * (1 - p) * I / (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hkpos, hI_fourier, Finset.sum_mul]
      calc ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => k < U.card), (fhat p f U) ^ 2 * (k : ℝ)
          ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => k < U.card), (U.card : ℝ) * (fhat p f U) ^ 2 := by
            apply Finset.sum_le_sum
            intro U hU
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
            have : (k : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr hU.le
            nlinarith [sq_nonneg (fhat p f U)]
        _ ≤ ∑ U : Finset (Fin N), (U.card : ℝ) * (fhat p f U) ^ 2 := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro U; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hlow : V / 2 ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k),
        (fhat p f U) ^ 2 := by
      have hvar := variance_fourier hp0 hp1 f hf
      have hsplit : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅), (fhat p f U) ^ 2 =
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k), (fhat p f U) ^ 2 +
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => k < U.card), (fhat p f U) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅)) (fun U => U.card ≤ k)]
        congr 1
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext U; simp
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩
            intro he; subst he; simp at h
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have htail_lt : p * (1 - p) * I / (k : ℝ) < V / 2 := by
        rw [div_lt_iff₀ hkpos]; linarith
      linarith
    have hlow_rho : rho ^ (2 * (k - 1)) * (V / 2) ≤
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅),
          (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
      calc rho ^ (2 * (k - 1)) * (V / 2)
          ≤ rho ^ (2 * (k - 1)) *
              ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k), (fhat p f U) ^ 2 :=
            mul_le_mul_of_nonneg_left hlow (pow_nonneg hrho_pos.le _)
        _ = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k),
              rho ^ (2 * (k - 1)) * (fhat p f U) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅ ∧ U.card ≤ k),
              (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
            apply Finset.sum_le_sum
            intro U hU
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
            have hcard1 : 1 ≤ U.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hU.1)
            have hcard1' : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr hcard1
            have hexp : 2 * (U.card - 1) ≤ 2 * (k - 1) := by omega
            have hpow : rho ^ (2 * (k - 1)) ≤ rho ^ (2 * (U.card - 1)) :=
              pow_le_pow_of_le_one hrho_pos.le hrho_le1 hexp
            have h1 : rho ^ (2 * (k - 1)) ≤ (U.card : ℝ) * rho ^ (2 * (U.card - 1)) := by
              nlinarith [pow_nonneg hrho_pos.le (2 * (U.card - 1))]
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) => U ≠ ∅),
              (U.card : ℝ) * rho ^ (2 * (U.card - 1)) * (fhat p f U) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro U hU
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
              exact hU.1
            · intro U _ _
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrho_pos.le _)) (sq_nonneg _)
    have hsqrt_bound : rho ^ (2 * (k - 1)) * (V / 2) ≤ Real.sqrt M * ((k : ℝ) * V / 2) := by
      have : p * (1 - p) * Real.sqrt M * I = Real.sqrt M * (p * (1 - p) * I) := by ring
      have h1 : rho ^ (2 * (k - 1)) * (V / 2) ≤ Real.sqrt M * (p * (1 - p) * I) := by linarith
      have h2 : Real.sqrt M * (p * (1 - p) * I) ≤ Real.sqrt M * ((k : ℝ) * V / 2) :=
        mul_le_mul_of_nonneg_left hcase.le (Real.sqrt_nonneg _)
      exact h1.trans h2
    have hsqrt_le : rho ^ (2 * (k - 1)) / (k : ℝ) ≤ Real.sqrt M := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hkpos]
      have hV2 : 0 < V / 2 := by linarith
      have : rho ^ (2 * (k - 1)) * (V / 2) ≤ (Real.sqrt M * (k : ℝ)) * (V / 2) := by linarith
      exact le_of_mul_le_mul_right this hV2
    have hsq : (rho ^ (2 * (k - 1)) / (k : ℝ)) ^ 2 ≤ (Real.sqrt M) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (pow_nonneg hrho_pos.le _) (Nat.cast_nonneg _)) hsqrt_le 2
    rw [Real.sq_sqrt hM_nn, div_pow, ← pow_mul] at hsq
    have h4 : 2 * (k - 1) * 2 = 4 * (k - 1) := by ring
    rw [h4] at hsq
    exact hsq

def expand {N : ℕ} (A : Set (Finset (Fin N))) (T : Finset (Fin N)) : Set (Finset (Fin N)) :=
  {S | ∃ U ∈ A, S \ T = U \ T}

noncomputable def ind {N : ℕ} (B : Set (Finset (Fin N))) (S : Finset (Fin N)) : ℝ := by
  classical
  exact if S ∈ B then 1 else 0

lemma ind_zero_or_one {N : ℕ} (B : Set (Finset (Fin N))) (S : Finset (Fin N)) :
    ind B S = 0 ∨ ind B S = 1 := by
  classical
  unfold ind
  split_ifs <;> simp

lemma expand_empty {N : ℕ} (A : Set (Finset (Fin N))) : expand A ∅ = A := by
  ext S; simp [expand]

lemma expand_insert_iff {N : ℕ} (A : Set (Finset (Fin N))) (T : Finset (Fin N))
    (i : Fin N) (S : Finset (Fin N)) :
    S ∈ expand A (insert i T) ↔ insert i S ∈ expand A T ∨ S.erase i ∈ expand A T := by
  constructor
  · rintro ⟨U, hU, hEq⟩
    by_cases hiU : i ∈ U
    · left
      refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi
        by_cases hiT : x ∈ T <;> simp [hiT, hiU]
      · have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_sdiff, Finset.mem_insert, hxi, false_or] at hx ⊢
        exact hx
    · right
      refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hiU]
      · have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hxi, false_or,
          ne_eq, not_false_eq_true, true_and] at hx ⊢
        exact hx
  · rintro (⟨U, hU, hEq⟩ | ⟨U, hU, hEq⟩)
    · refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_sdiff, Finset.mem_insert, hxi, false_or] at hx ⊢
        exact hx
    · refine ⟨U, hU, ?_⟩
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · have hx := Finset.ext_iff.mp hEq x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hxi, false_or,
          ne_eq, not_false_eq_true, true_and] at hx ⊢
        exact hx

lemma expand_greedy_step {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset (Fin N))) (T : Finset (Fin N)) (i : Fin N) :
    min p (1 - p) * infl p (ind (expand A T)) i ≤
      E p (ind (expand A (insert i T))) - E p (ind (expand A T)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [← E_sub]
  unfold infl
  rw [← E_const_mul, E_split_coord p i, E_split_coord p i]
  apply Finset.sum_le_sum
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hw := w_insert_of_notMem hp1 hS
  have hw_nn : 0 ≤ w p S := w_nonneg hp0.le hp1.le S
  have hwi_nn : 0 ≤ w p (insert i S) := w_nonneg hp0.le hp1.le (insert i S)
  have hd1 : deriv (ind (expand A T)) i (insert i S) =
      ind (expand A T) (insert i S) - ind (expand A T) S := by
    simp [deriv, Finset.erase_insert hS]
  have hd2 : deriv (ind (expand A T)) i S =
      ind (expand A T) (insert i S) - ind (expand A T) S := by
    simp [deriv, Finset.erase_eq_of_notMem hS]
  have hmem1 : insert i S ∈ expand A (insert i T) ↔
      insert i S ∈ expand A T ∨ S ∈ expand A T := by
    rw [expand_insert_iff]; simp [Finset.erase_insert hS]
  have hmem2 : S ∈ expand A (insert i T) ↔
      insert i S ∈ expand A T ∨ S ∈ expand A T := by
    rw [expand_insert_iff]; simp [Finset.erase_eq_of_notMem hS]
  rw [hd1, hd2]
  by_cases h1 : insert i S ∈ expand A T <;> by_cases h2 : S ∈ expand A T
  · simp [ind, h1, h2, hmem1, hmem2]
  · simp only [ind, h1, h2, hmem1, hmem2, true_or, ↓reduceIte, sub_zero, one_pow, mul_one,
      sub_self, mul_zero, zero_add]
    have hsum : w p (insert i S) + w p S = w p S / (1 - p) := by
      have : (w p (insert i S) + w p S) * (1 - p) = w p S := by linarith
      field_simp [hq.ne']; linarith
    have hmin : min p (1 - p) ≤ 1 - p := min_le_right _ _
    calc w p (insert i S) * min p (1 - p) + w p S * min p (1 - p)
        = (w p (insert i S) + w p S) * min p (1 - p) := by ring
      _ = (w p S / (1 - p)) * min p (1 - p) := by rw [hsum]
      _ ≤ (w p S / (1 - p)) * (1 - p) :=
          mul_le_mul_of_nonneg_left hmin (div_nonneg hw_nn hq.le)
      _ = w p S := by field_simp [hq.ne']
  · simp only [ind, h1, h2, hmem1, hmem2, or_true, ↓reduceIte, zero_sub, neg_sq, one_pow,
      mul_one, sub_self, mul_zero, add_zero, sub_zero]
    have hsum : w p (insert i S) + w p S = w p (insert i S) / p := by
      have : (w p (insert i S) + w p S) * p = w p (insert i S) := by linarith
      field_simp [hp0.ne']; linarith
    have hmin : min p (1 - p) ≤ p := min_le_left _ _
    calc w p (insert i S) * min p (1 - p) + w p S * min p (1 - p)
        = (w p (insert i S) + w p S) * min p (1 - p) := by ring
      _ = (w p (insert i S) / p) * min p (1 - p) := by rw [hsum]
      _ ≤ (w p (insert i S) / p) * p :=
          mul_le_mul_of_nonneg_left hmin (div_nonneg hwi_nn hp0.le)
      _ = w p (insert i S) := by field_simp [hp0.ne']
  · simp [ind, h1, h2, hmem1, hmem2]

lemma biased_agreement {p c δ ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Set (Finset (Fin N)),
      c ≤ E p (ind A) →
      ∃ T : Finset (Fin N), (T.card : ℝ) < δ * (N : ℝ) ∧
        1 - ε ≤ E p (ind (expand A T)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have hm_pos : 0 < min p (1 - p) := lt_min hp0 hq
  let rho := Real.sqrt (p * (1 - p)) / 3
  have hrho_pos : 0 < rho := div_pos (Real.sqrt_pos.mpr hpq) (by norm_num)
  let k : ℕ := Nat.ceil (6 * p * (1 - p) / (δ * c * ε * min p (1 - p))) + 1
  have hk1 : 1 ≤ k := by omega
  have hk_ge : 6 * p * (1 - p) / (δ * c * ε * min p (1 - p)) ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil (6 * p * (1 - p) / (δ * c * ε * min p (1 - p)))
    have h2 : (Nat.ceil (6 * p * (1 - p) / (δ * c * ε * min p (1 - p))) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  let N₁ : ℕ := Nat.ceil (3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1)))) + 1
  let N₂ : ℕ := Nat.ceil (6 / δ) + 1
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN A hA
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_size : ∀ T : Finset (Fin N),
      c ≤ E p (ind (expand A T)) → E p (ind (expand A T)) < 1 - ε →
      ∃ i : Fin N, 3 / (δ * (N : ℝ)) ≤
        E p (ind (expand A (insert i T))) - E p (ind (expand A T)) := by
    intro T hT_lo hT_hi
    have hV_ge : c * ε ≤ E p (ind (expand A T)) * (1 - E p (ind (expand A T))) := by
      have : ε ≤ 1 - E p (ind (expand A T)) := by linarith
      exact mul_le_mul hT_lo this hε.le (le_trans hc.le hT_lo)
    have hV_pos : 0 < E p (ind (expand A T)) * (1 - E p (ind (expand A T))) :=
      lt_of_lt_of_le (mul_pos hc hε) hV_ge
    obtain ⟨i, hi⟩ := biased_kkl hp0 hp1 (ind (expand A T)) (ind_zero_or_one _) k hk1 hN_pos hV_pos
    refine ⟨i, ?_⟩
    have h1 : 3 / (δ * (N : ℝ)) ≤
        min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
          (2 * p * (1 - p) * (N : ℝ))) := by
      have hk_mul : 6 * p * (1 - p) ≤ (k : ℝ) * (δ * c * ε * min p (1 - p)) := by
        rwa [div_le_iff₀ (by positivity)] at hk_ge
      rw [div_le_iff₀ (by positivity)]
      have hV_mul : 6 * p * (1 - p) ≤
          (k : ℝ) * (δ * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) * min p (1 - p)) := by
        have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have h0 : 0 ≤ (k : ℝ) * (δ * min p (1 - p)) := mul_nonneg hkn (mul_pos hδ hm_pos).le
        have h00 := mul_le_mul_of_nonneg_left hV_ge h0
        nlinarith [h00]
      have : 3 * (2 * p * (1 - p) * (N : ℝ)) ≤
          min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T))))) *
            (δ * (N : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hV_mul hN_real_pos.le]
      have hden : 0 < 2 * p * (1 - p) * (N : ℝ) := by positivity
      calc 3 = 3 * (2 * p * (1 - p) * (N : ℝ)) / (2 * p * (1 - p) * (N : ℝ)) := by field_simp
        _ ≤ min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T))))) *
              (δ * (N : ℝ)) / (2 * p * (1 - p) * (N : ℝ)) :=
            div_le_div_of_nonneg_right this hden.le
        _ = min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
              (2 * p * (1 - p) * (N : ℝ))) * (δ * (N : ℝ)) := by ring
    have h2 : 3 / (δ * (N : ℝ)) ≤ min p (1 - p) * (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2) := by
      have hN1' : 3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1))) ≤ (N : ℝ) := by
        have ha := Nat.le_ceil (3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1))))
        have hb : (Nat.ceil (3 * (k : ℝ) ^ 2 / (δ * min p (1 - p) * rho ^ (4 * (k - 1)))) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hN1
        exact ha.trans hb
      have hden1 : 0 < δ * min p (1 - p) * rho ^ (4 * (k - 1)) := by positivity
      rw [div_le_iff₀ hden1] at hN1'
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ (by positivity)]
      calc 3 = 3 * (k : ℝ) ^ 2 / (k : ℝ) ^ 2 := by field_simp
        _ ≤ (N : ℝ) * (δ * min p (1 - p) * rho ^ (4 * (k - 1))) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hN1' hk_pos.le
        _ = min p (1 - p) * (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2) * (δ * (N : ℝ)) := by ring
    have hmin : 3 / (δ * (N : ℝ)) ≤ min p (1 - p) * infl p (ind (expand A T)) i := by
      calc 3 / (δ * (N : ℝ))
          ≤ min (min p (1 - p) * ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
              (2 * p * (1 - p) * (N : ℝ))))
              (min p (1 - p) * (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2)) := le_min h1 h2
        _ = min p (1 - p) * min ((k : ℝ) * (E p (ind (expand A T)) * (1 - E p (ind (expand A T)))) /
              (2 * p * (1 - p) * (N : ℝ)))
              (rho ^ (4 * (k - 1)) / (k : ℝ) ^ 2) := (mul_min_of_nonneg _ _ hm_pos.le).symm
        _ ≤ min p (1 - p) * infl p (ind (expand A T)) i :=
            mul_le_mul_of_nonneg_left hi hm_pos.le
    exact hmin.trans (expand_greedy_step hp0 hp1 A T i)
  have hbuild : ∀ m : ℕ,
      ∃ T : Finset (Fin N), T.card ≤ m ∧
        (1 - ε ≤ E p (ind (expand A T)) ∨
         c + (m : ℝ) * (3 / (δ * (N : ℝ))) ≤ E p (ind (expand A T))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, by simp, Or.inr ?_⟩
      simpa [expand_empty] using hA
    | succ m ihm =>
      obtain ⟨T, hTcard, hTprop⟩ := ihm
      rcases hTprop with hdone | hprog
      · exact ⟨T, Nat.le_succ_of_le hTcard, Or.inl hdone⟩
      · by_cases hdone : 1 - ε ≤ E p (ind (expand A T))
        · exact ⟨T, Nat.le_succ_of_le hTcard, Or.inl hdone⟩
        · push_neg at hdone
          have hT_lo : c ≤ E p (ind (expand A T)) := by
            have : (0 : ℝ) ≤ (m : ℝ) * (3 / (δ * (N : ℝ))) := by positivity
            linarith
          obtain ⟨i, hi⟩ := hstep_size T hT_lo hdone
          refine ⟨insert i T, ?_, Or.inr ?_⟩
          · exact le_trans (Finset.card_insert_le i T) (Nat.succ_le_succ hTcard)
          · push_cast; linarith
  let m : ℕ := Nat.floor (δ * (N : ℝ) / 2)
  obtain ⟨T, hTcard, hTprop⟩ := hbuild m
  have hm_lt : (m : ℝ) < δ * (N : ℝ) := by
    have h1 : (m : ℝ) ≤ δ * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    linarith [mul_pos hδ hN_real_pos]
  have hT_lt : (T.card : ℝ) < δ * (N : ℝ) := lt_of_le_of_lt (Nat.cast_le.mpr hTcard) hm_lt
  refine ⟨T, hT_lt, ?_⟩
  rcases hTprop with hdone | hprog
  · exact hdone
  · exfalso
    have hE_le1 : E p (ind (expand A T)) ≤ 1 := by
      calc E p (ind (expand A T)) ≤ E p (fun _ => 1) := by
            apply E_mono hp0.le hp1.le
            intro S; rcases ind_zero_or_one (expand A T) S with h | h <;> linarith
        _ = 1 := E_one p
    have hN2' : 6 / δ < (N : ℝ) := by
      have ha := Nat.le_ceil (6 / δ)
      have hb : (Nat.ceil (6 / δ) : ℝ) < (N : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) hN2
      exact lt_of_le_of_lt ha hb
    have hm_gt : δ * (N : ℝ) / 2 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h3 : 1 < (m : ℝ) * (3 / (δ * (N : ℝ))) := by
      have h6 : 6 < δ * (N : ℝ) := by rwa [div_lt_iff₀ hδ, mul_comm] at hN2'
      have : (δ * (N : ℝ) / 2 - 1) * (3 / (δ * (N : ℝ))) < (m : ℝ) * (3 / (δ * (N : ℝ))) :=
        mul_lt_mul_of_pos_right hm_gt (by positivity)
      have heq : (δ * (N : ℝ) / 2 - 1) * (3 / (δ * (N : ℝ))) = 3 / 2 - 3 / (δ * (N : ℝ)) := by
        field_simp [hδ.ne', hN_real_pos.ne']
      have hfrac : 3 / (δ * (N : ℝ)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    linarith

end BiasedKKL

section Agreement

lemma E_half_eq_fraction {N : ℕ} (B : Set (Finset (Fin N))) :
    E (1 / 2 : ℝ) (ind B) = fraction Finset.univ (fun S => S ∈ B) := by
  classical
  unfold E fraction w ind
  have hw : ∀ S : Finset (Fin N),
      (1 / 2 : ℝ) ^ S.card * (1 - 1 / 2 : ℝ) ^ (N - S.card) = (2 ^ N : ℝ)⁻¹ := by
    intro S
    have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add, Nat.add_sub_of_le hle, one_div, inv_pow]
  simp_rw [hw, ← Finset.mul_sum]
  have hsum : (∑ S : Finset (Fin N), if S ∈ B then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun S => S ∈ B)).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum]
  have hcard : ((Finset.univ : Finset (Finset (Fin N))).card : ℝ) = (2 ^ N : ℝ) := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    norm_cast
  rw [hcard, div_eq_inv_mul]

lemma agreement_proof : AgreementQuestion := by
  intro c δ ε hc hδ hε
  obtain ⟨N₀, hN₀⟩ := biased_agreement (p := 1 / 2) (by norm_num) (by norm_num) hc hδ hε
  refine ⟨N₀, fun N hN A hA => ?_⟩
  rw [← E_half_eq_fraction] at hA
  obtain ⟨T, hTcard, hTE⟩ := hN₀ N hN A hA
  refine ⟨T, hTcard, ?_⟩
  rw [E_half_eq_fraction] at hTE
  exact hTE

end Agreement

section Partition

lemma exists_perm_map_eq {N : ℕ} (Q₁ Q₂ : Finset (Fin N)) (hcard : Q₁.card = Q₂.card) :
    ∃ τ : Equiv.Perm (Fin N), Q₁.map τ.toEmbedding = Q₂ := by
  classical
  have e1 : {x : Fin N // x ∈ Q₁} ≃ {x : Fin N // x ∈ Q₂} :=
    Fintype.equivOfCardEq (by simp [hcard])
  refine ⟨e1.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Equiv.extendSubtype_apply_of_mem e1 x hx]
    exact (e1 ⟨x, hx⟩).2
  · rw [Finset.card_map, hcard]

lemma map_mul_perm {N : ℕ} (P : Finset (Fin N)) (τ σ : Equiv.Perm (Fin N)) :
    P.map (τ * σ).toEmbedding = (P.map σ.toEmbedding).map τ.toEmbedding := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩

lemma map_inv_map {N : ℕ} (τ : Equiv.Perm (Fin N)) (Q : Finset (Fin N)) :
    (Q.map τ.toEmbedding).map τ⁻¹.toEmbedding = Q := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, by simp⟩

lemma map_map_inv {N : ℕ} (τ : Equiv.Perm (Fin N)) (Q : Finset (Fin N)) :
    (Q.map τ⁻¹.toEmbedding).map τ.toEmbedding = Q := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨τ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩

lemma card_perm_map_eq {N : ℕ} (P Q₁ Q₂ : Finset (Fin N))
    (h1 : Q₁.card = P.card) (h2 : Q₂.card = P.card) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q₁)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q₂)).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq Q₁ Q₂ (h1.trans h2.symm)
  apply Finset.card_bij (fun σ _ => τ * σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    calc P.map (τ * σ).toEmbedding = (P.map σ.toEmbedding).map τ.toEmbedding :=
          map_mul_perm P τ σ
      _ = Q₁.map τ.toEmbedding := by rw [hσ]
      _ = Q₂ := hτ
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hτ' : Q₂.map τ⁻¹.toEmbedding = Q₁ := by
      rw [← hτ]
      exact map_inv_map τ Q₁
    calc P.map (τ⁻¹ * σ).toEmbedding = (P.map σ.toEmbedding).map τ⁻¹.toEmbedding :=
          map_mul_perm P τ⁻¹ σ
      _ = Q₂.map τ⁻¹.toEmbedding := by rw [hσ]
      _ = Q₁ := hτ'

lemma perm_avg_eq_slice_fraction {N n : ℕ} (P : Finset (Fin N)) (hP : P.card = n)
    (good : Finset (Fin N) → Prop) [hdec : DecidablePred good] :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => good (P.map σ.toEmbedding))).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
    fraction (Finset.univ.powersetCard n) good := by
  classical
  obtain rfl : hdec = fun S => Classical.propDecidable (good S) := Subsingleton.elim _ _
  unfold fraction
  have hPmem : P ∈ (Finset.univ : Finset (Fin N)).powersetCard n := by
    simp [Finset.mem_powersetCard, hP]
  set F := (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = P)).card
  have hF_all : ∀ Q ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q)).card = F := by
    intro Q hQ
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ
    exact card_perm_map_eq P Q P (hQ.trans hP.symm) rfl
  have hcount : ∀ (Sset : Finset (Finset (Fin N))),
      Sset ⊆ (Finset.univ : Finset (Fin N)).powersetCard n →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding ∈ Sset)).card =
      Sset.card * F := by
    intro Sset hsub
    have hbi : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding ∈ Sset)).card =
        ∑ Q ∈ Sset, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp
      · intro Q₁ _ Q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hbi]
    calc ∑ Q ∈ Sset, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => P.map σ.toEmbedding = Q)).card
        = ∑ _Q ∈ Sset, F := Finset.sum_congr rfl (fun Q hQ => hF_all Q (hsub hQ))
      _ = Sset.card * F := by simp
  have htot : Fintype.card (Equiv.Perm (Fin N)) =
      ((Finset.univ : Finset (Fin N)).powersetCard n).card * F := by
    have h1 := hcount ((Finset.univ : Finset (Fin N)).powersetCard n) (Finset.Subset.refl _)
    have hall : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        P.map σ.toEmbedding ∈ (Finset.univ : Finset (Fin N)).powersetCard n) = Finset.univ := by
      ext σ; simp [Finset.mem_powersetCard, hP]
    rw [hall, Finset.card_univ] at h1
    exact h1
  have hgood : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => good (P.map σ.toEmbedding))).card =
      (((Finset.univ : Finset (Fin N)).powersetCard n).filter good).card * F := by
    have h1 := hcount (((Finset.univ : Finset (Fin N)).powersetCard n).filter good)
      (Finset.filter_subset _ _)
    have heq : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        P.map σ.toEmbedding ∈ ((Finset.univ : Finset (Fin N)).powersetCard n).filter good) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => good (P.map σ.toEmbedding)) := by
      ext σ; simp [Finset.mem_powersetCard, hP]
    rw [heq] at h1
    exact h1
  have hF_pos : (0 : ℝ) < F := by
    have : 0 < F := Finset.card_pos.mpr ⟨1, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact ha
      · intro hx
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
    exact Nat.cast_pos.mpr this
  have hpc_pos : (0 : ℝ) < ((Finset.univ : Finset (Fin N)).powersetCard n).card := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨P, hPmem⟩)
  rw [hgood, htot]
  push_cast
  rw [mul_div_mul_right _ _ hF_pos.ne']

lemma partitionLarge_slice_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (A : Set (Finset (Fin (k * n)))) (hA : PartitionLarge k A) :
    1 / (k : ℝ) ≤ fraction (Finset.univ.powersetCard n) (fun S => S ∈ A) := by
  classical
  let stdPart : Fin k → Finset (Fin (k * n)) := fun i =>
    Finset.univ.filter (fun x : Fin (k * n) => x.val / n = i.val)
  have hcard : ∀ i : Fin k, (stdPart i).card = n := by
    intro i
    have hbij : (stdPart i).card = (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_bij (fun x _ => ⟨x.val % n, Nat.mod_lt _ hn⟩)
      · intro x _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [stdPart, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have hmod : x₁.val % n = x₂.val % n := congr_arg Fin.val heq
        apply Fin.ext
        have h1 := Nat.div_add_mod x₁.val n
        have h2 := Nat.div_add_mod x₂.val n
        rw [hx₁] at h1
        rw [hx₂] at h2
        omega
      · intro r _
        have hlt : i.val * n + r.val < k * n := by
          have hi : i.val + 1 ≤ k := i.isLt
          have hr : r.val < n := r.isLt
          calc i.val * n + r.val < i.val * n + n := Nat.add_lt_add_left hr _
            _ = (i.val + 1) * n := by ring
            _ ≤ k * n := Nat.mul_le_mul_right n hi
        refine ⟨⟨i.val * n + r.val, hlt⟩, ?_, ?_⟩
        · simp only [stdPart, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.add_div_of_dvd_right (dvd_mul_left n i.val), Nat.mul_div_cancel _ hn,
            Nat.div_eq_of_lt r.isLt, add_zero]
        · apply Fin.ext; simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]
    simpa using hbij
  have hcover : ∀ σ : Equiv.Perm (Fin (k * n)),
      ∃ i : Fin k, (stdPart i).map σ.toEmbedding ∈ A := by
    intro σ
    let f : Fin (k * n) → Fin k := fun x =>
      ⟨(σ⁻¹ x).val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (σ⁻¹ x).isLt (Nat.mul_comm k n))⟩
    obtain ⟨i, hi⟩ := hA f
    refine ⟨i, ?_⟩
    have heq : (stdPart i).map σ.toEmbedding = Finset.univ.filter (fun x => f x = i) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [stdPart, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        apply Fin.ext
        show (σ⁻¹ (σ y)).val / n = i.val
        have h3 : σ⁻¹ (σ y) = y := by simp
        rw [h3]
        exact hy
      · intro hx
        refine ⟨σ⁻¹ x, ?_, by simp⟩
        simp only [stdPart, Finset.mem_filter, Finset.mem_univ, true_and]
        exact congr_arg Fin.val hx
    rw [heq]; exact hi
  have hsum_le : (Fintype.card (Equiv.Perm (Fin (k * n))) : ℝ) ≤
      ∑ i : Fin k, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (k * n)) =>
        (stdPart i).map σ.toEmbedding ∈ A)).card : ℝ) := by
    have hnat : Fintype.card (Equiv.Perm (Fin (k * n))) ≤
        ∑ i : Fin k, (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k * n)) =>
          (stdPart i).map σ.toEmbedding ∈ A)).card := by
      calc Fintype.card (Equiv.Perm (Fin (k * n)))
          = ∑ _σ : Equiv.Perm (Fin (k * n)), 1 := by simp
        _ ≤ ∑ σ : Equiv.Perm (Fin (k * n)),
              ∑ i : Fin k, if (stdPart i).map σ.toEmbedding ∈ A then 1 else 0 := by
            apply Finset.sum_le_sum
            intro σ _
            obtain ⟨i, hi⟩ := hcover σ
            calc 1 = if (stdPart i).map σ.toEmbedding ∈ A then 1 else 0 := by simp [hi]
              _ ≤ ∑ j : Fin k, if (stdPart j).map σ.toEmbedding ∈ A then 1 else 0 :=
                  Finset.single_le_sum
                    (f := fun j : Fin k => if (stdPart j).map σ.toEmbedding ∈ A then 1 else 0)
                    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = ∑ i : Fin k, ∑ σ : Equiv.Perm (Fin (k * n)),
              if (stdPart i).map σ.toEmbedding ∈ A then 1 else 0 := Finset.sum_comm
        _ = ∑ i : Fin k, (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k * n)) =>
              (stdPart i).map σ.toEmbedding ∈ A)).card := by
            apply Finset.sum_congr rfl; intro i _; simp [Finset.sum_boole]
    exact_mod_cast hnat
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (k * n))) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : (1 : ℝ) ≤
      ∑ i : Fin k, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (k * n)) =>
        (stdPart i).map σ.toEmbedding ∈ A)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (k * n))) : ℝ) := by
    rw [← Finset.sum_div, one_le_div hperm_pos]
    exact hsum_le
  have heach : ∀ i : Fin k,
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (k * n)) =>
        (stdPart i).map σ.toEmbedding ∈ A)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (k * n))) : ℝ) =
      fraction (Finset.univ.powersetCard n) (fun S => S ∈ A) := by
    intro i
    exact perm_avg_eq_slice_fraction (stdPart i) (hcard i) (fun S => S ∈ A)
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdiv
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkpos]
  linarith

lemma slice_fraction_mono {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm2 : m₂ ≤ N)
    (B : Set (Finset (Fin N))) (hB : UpwardClosed B) :
    fraction (Finset.univ.powersetCard m₁) (fun S => S ∈ B) ≤
    fraction (Finset.univ.powersetCard m₂) (fun S => S ∈ B) := by
  classical
  unfold fraction
  let A₁ := ((Finset.univ : Finset (Fin N)).powersetCard m₁).filter (fun S => S ∈ B)
  let A₂ := ((Finset.univ : Finset (Fin N)).powersetCard m₂).filter (fun S => S ∈ B)
  let pairs := (A₁ ×ˢ A₂).filter (fun p => p.1 ⊆ p.2)
  have hlow : A₁.card * (N - m₁).choose (m₂ - m₁) ≤ pairs.card := by
    have h1 : pairs.card = ∑ S ∈ A₁, (A₂.filter (fun T => S ⊆ T)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro S _; rw [Finset.card_filter]
    rw [h1]
    calc A₁.card * (N - m₁).choose (m₂ - m₁)
        = ∑ _S ∈ A₁, (N - m₁).choose (m₂ - m₁) := by simp
      _ ≤ ∑ S ∈ A₁, (A₂.filter (fun T => S ⊆ T)).card := by
          apply Finset.sum_le_sum
          intro S hS
          simp only [A₁, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hS
          have hcard_compl : Sᶜ.card = N - m₁ := by
            rw [Finset.card_compl, Fintype.card_fin, hS.1]
          rw [← hcard_compl, ← Finset.card_powersetCard]
          apply Finset.card_le_card_of_injOn (fun R => S ∪ R)
          · intro R hR
            simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
            have hdisj : Disjoint S R := Disjoint.mono_right hR.1 disjoint_compl_right
            simp only [A₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_univ, true_and]
            refine ⟨⟨?_, hB Finset.subset_union_left hS.2⟩, Finset.subset_union_left⟩
            rw [Finset.card_union_of_disjoint hdisj, hS.1, hR.2]
            omega
          · intro R₁ hR₁ R₂ hR₂ heq
            simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR₁ hR₂
            have hd1 : Disjoint S R₁ := Disjoint.mono_right hR₁.1 disjoint_compl_right
            have hd2 : Disjoint S R₂ := Disjoint.mono_right hR₂.1 disjoint_compl_right
            have := congr_arg (fun U => U \ S) heq
            simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
  have hhigh : pairs.card ≤ A₂.card * m₂.choose m₁ := by
    have h1 : pairs.card = ∑ T ∈ A₂, (A₁.filter (fun S => S ⊆ T)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      apply Finset.sum_congr rfl
      intro T _; rw [Finset.card_filter]
    rw [h1]
    calc ∑ T ∈ A₂, (A₁.filter (fun S => S ⊆ T)).card
        ≤ ∑ T ∈ A₂, (T.powersetCard m₁).card := by
          apply Finset.sum_le_sum
          intro T _
          apply Finset.card_le_card
          intro S hS
          simp only [A₁, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hS
          exact Finset.mem_powersetCard.mpr ⟨hS.2, hS.1.1⟩
      _ = ∑ _T ∈ A₂, m₂.choose m₁ := by
          apply Finset.sum_congr rfl
          intro T hT
          simp only [A₂, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hT
          rw [Finset.card_powersetCard, hT.1]
      _ = A₂.card * m₂.choose m₁ := by simp
  have hcomb : A₁.card * (N - m₁).choose (m₂ - m₁) ≤ A₂.card * m₂.choose m₁ :=
    hlow.trans hhigh
  have hchoose_id : N.choose m₁ * (N - m₁).choose (m₂ - m₁) = N.choose m₂ * m₂.choose m₁ := by
    exact (Nat.choose_mul (n := N) (k := m₂) (s := m₁) hm).symm
  have hpc1 : ((Finset.univ : Finset (Fin N)).powersetCard m₁).card = N.choose m₁ := by
    simp [Finset.card_powersetCard]
  have hpc2 : ((Finset.univ : Finset (Fin N)).powersetCard m₂).card = N.choose m₂ := by
    simp [Finset.card_powersetCard]
  rw [hpc1, hpc2]
  have hc1_pos : (0 : ℝ) < N.choose m₁ := Nat.cast_pos.mpr (Nat.choose_pos (le_trans hm hm2))
  have hc2_pos : (0 : ℝ) < N.choose m₂ := Nat.cast_pos.mpr (Nat.choose_pos hm2)
  have hcm_pos : (0 : ℝ) < (N - m₁).choose (m₂ - m₁) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ hc1_pos hc2_pos]
  have hcombR : (A₁.card : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) ≤
      (A₂.card : ℝ) * (m₂.choose m₁ : ℝ) := by exact_mod_cast hcomb
  have hidR : (N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) =
      (N.choose m₂ : ℝ) * (m₂.choose m₁ : ℝ) := by exact_mod_cast hchoose_id
  have hmul : (A₁.card : ℝ) * (N.choose m₂ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) ≤
      (A₂.card : ℝ) * (N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) := by
    calc (A₁.card : ℝ) * (N.choose m₂ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ)
        = ((A₁.card : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ)) * (N.choose m₂ : ℝ) := by ring
      _ ≤ ((A₂.card : ℝ) * (m₂.choose m₁ : ℝ)) * (N.choose m₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hcombR hc2_pos.le
      _ = (A₂.card : ℝ) * ((N.choose m₂ : ℝ) * (m₂.choose m₁ : ℝ)) := by ring
      _ = (A₂.card : ℝ) * ((N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ)) := by rw [← hidR]
      _ = (A₂.card : ℝ) * (N.choose m₁ : ℝ) * ((N - m₁).choose (m₂ - m₁) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hcm_pos

lemma E_card_mean {N : ℕ} (p : ℝ) :
    E p (fun S : Finset (Fin N) => (S.card : ℝ)) = (N : ℝ) * p := by
  induction N with
  | zero =>
    unfold E; rw [sum_fin0]; simp [w]
  | succ N ih =>
    rw [E_split]
    have hfun : (fun S' : Finset (Fin N) =>
        p * (((splitEquiv N).symm (S', true)).card : ℝ) +
        (1 - p) * (((splitEquiv N).symm (S', false)).card : ℝ)) =
        fun S' => (S'.card : ℝ) + p := by
      ext S'
      simp only [splitEquiv_symm_card, ↓reduceIte, Bool.false_eq_true, add_zero]
      push_cast; ring
    rw [hfun, E_add, ih, E_const]
    push_cast; ring

lemma E_card_var {N : ℕ} (p : ℝ) :
    E p (fun S : Finset (Fin N) => ((S.card : ℝ) - (N : ℝ) * p) ^ 2) =
      (N : ℝ) * p * (1 - p) := by
  induction N with
  | zero =>
    unfold E; rw [sum_fin0]; simp [w]
  | succ N ih =>
    rw [E_split]
    have hfun : (fun S' : Finset (Fin N) =>
        p * ((((splitEquiv N).symm (S', true)).card : ℝ) - ((N + 1 : ℕ) : ℝ) * p) ^ 2 +
        (1 - p) * ((((splitEquiv N).symm (S', false)).card : ℝ) - ((N + 1 : ℕ) : ℝ) * p) ^ 2) =
        fun S' => ((S'.card : ℝ) - (N : ℝ) * p) ^ 2 + p * (1 - p) := by
      ext S'
      simp only [splitEquiv_symm_card, ↓reduceIte, Bool.false_eq_true, add_zero]
      push_cast; ring
    rw [hfun, E_add, ih, E_const]
    push_cast; ring

lemma E_ind_as_slice_sum {N : ℕ} (p : ℝ) (B : Set (Finset (Fin N))) :
    E p (ind B) = ∑ m ∈ Finset.range (N + 1),
      (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
        fraction (Finset.univ.powersetCard m) (fun S => S ∈ B) := by
  classical
  unfold E ind fraction
  have hpart : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.range (N + 1)).biUnion (fun m => (Finset.univ : Finset (Fin N)).powersetCard m) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    refine ⟨S.card, Nat.lt_succ_of_le ?_, rfl⟩
    simpa using Finset.card_le_univ S
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_range] at hm
    have hmle : m ≤ N := Nat.lt_succ_iff.mp hm
    have hpc : ((Finset.univ : Finset (Fin N)).powersetCard m).card = N.choose m := by
      simp [Finset.card_powersetCard]
    have hpos : (0 : ℝ) < N.choose m := Nat.cast_pos.mpr (Nat.choose_pos hmle)
    rw [hpc]
    have hsum : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        w p S * (if S ∈ B then (1 : ℝ) else 0) =
        p ^ m * (1 - p) ^ (N - m) *
          ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) := by
      calc ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
              w p S * (if S ∈ B then (1 : ℝ) else 0)
          = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
              p ^ m * (1 - p) ^ (N - m) * (if S ∈ B then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro S hS
            simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
            simp [w, hS]
        _ = p ^ m * (1 - p) ^ (N - m) *
              ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m, if S ∈ B then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
        _ = p ^ m * (1 - p) ^ (N - m) *
              ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) := by
            simp [Finset.sum_boole]
    rw [hsum]
    field_simp [hpos.ne']
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma E_bin_prob_le {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (P : Finset (Fin N) → Prop) [DecidablePred P] (t : ℝ) (ht : 0 < t)
    (hP : ∀ S, P S → t ≤ |(S.card : ℝ) - (N : ℝ) * p|) :
    E p (fun S => if P S then (1 : ℝ) else 0) ≤ (N : ℝ) * p * (1 - p) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), ← E_card_var p, mul_comm, ← E_const_mul]
  apply E_mono hp0.le hp1.le
  intro S
  by_cases h : P S
  · simp only [h, ↓reduceIte, mul_one]
    have := hP S h
    have hsq : t ^ 2 ≤ |(S.card : ℝ) - (N : ℝ) * p| ^ 2 := pow_le_pow_left₀ ht.le this 2
    rwa [sq_abs] at hsq
  · simp only [h, ↓reduceIte, mul_zero]
    exact sq_nonneg _

lemma card_union_pairs_eq {N n t : ℕ} (U₁ U₂ : Finset (Fin N)) (hcard : U₁.card = U₂.card) :
    (((Finset.univ.powersetCard n ×ˢ Finset.univ.powersetCard t).filter
      (fun p : Finset (Fin N) × Finset (Fin N) => p.1 ∪ p.2 = U₁)).card) =
    (((Finset.univ.powersetCard n ×ˢ Finset.univ.powersetCard t).filter
      (fun p : Finset (Fin N) × Finset (Fin N) => p.1 ∪ p.2 = U₂)).card) := by
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq U₁ U₂ hcard
  apply Finset.card_bij (fun p _ => (p.1.map τ.toEmbedding, p.2.map τ.toEmbedding))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp ⊢
    refine ⟨⟨by simp [hp.1.1], by simp [hp.1.2]⟩, ?_⟩
    rw [← Finset.map_union, hp.2, hτ]
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext1
    · exact Finset.map_injective τ.toEmbedding heq.1
    · exact Finset.map_injective τ.toEmbedding heq.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hq
    refine ⟨(q.1.map τ⁻¹.toEmbedding, q.2.map τ⁻¹.toEmbedding), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨⟨by simp [hq.1.1], by simp [hq.1.2]⟩, ?_⟩
      rw [← Finset.map_union, hq.2, ← hτ]
      exact map_inv_map τ U₁
    · exact Prod.ext (map_map_inv τ q.1) (map_map_inv τ q.2)

lemma hypergeom_inter_moments {N n t : ℕ} (hn : n ≤ N) (ht : t ≤ N) (hN : 2 ≤ N)
    (S : Finset (Fin N)) (hS : S.card = n) :
    let Ω := (Finset.univ : Finset (Fin N)).powersetCard t
    (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) / (Ω.card : ℝ) = (n : ℝ) * (t : ℝ) / (N : ℝ) ∧
    (∑ T ∈ Ω, (((S ∩ T).card : ℝ) - (n : ℝ) * (t : ℝ) / (N : ℝ)) ^ 2) / (Ω.card : ℝ) ≤ (N : ℝ) := by
  intro Ω
  have hΩ_card : (Ω.card : ℝ) = (N.choose t : ℝ) := by
    simp [Ω, Finset.card_powersetCard]
  have hΩ_pos : (0 : ℝ) < Ω.card := by
    rw [hΩ_card]; exact Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmean : (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) = (Ω.card : ℝ) * ((n : ℝ) * (t : ℝ) / (N : ℝ)) := by
    have hnat : ∑ T ∈ Ω, (S ∩ T).card = n * (N - 1).choose (t - 1) * (if t = 0 then 0 else 1) := by
      by_cases ht0 : t = 0
      · subst ht0
        simp [Ω]
      · simp only [ht0, ↓reduceIte, mul_one]
        have h1 : ∑ T ∈ Ω, (S ∩ T).card = ∑ T ∈ Ω, ∑ x ∈ S, if x ∈ T then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.sum_boole]
          simp only [Nat.cast_id]
          exact congrArg Finset.card (by ext x; simp [Finset.mem_inter])
        rw [h1, Finset.sum_comm]
        calc ∑ x ∈ S, ∑ T ∈ Ω, (if x ∈ T then 1 else 0)
            = ∑ x ∈ S, (Ω.filter (fun T => x ∈ T)).card := by
              apply Finset.sum_congr rfl; intro x _; simp [Finset.sum_boole]
          _ = ∑ _x ∈ S, (N - 1).choose (t - 1) := by
              apply Finset.sum_congr rfl
              intro x _
              have hcard_er : ((Finset.univ : Finset (Fin N)).erase x).card = N - 1 := by
                simp
              rw [← hcard_er, ← Finset.card_powersetCard]
              apply Finset.card_bij (fun T _ => T.erase x)
              · intro T hT
                simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and] at hT
                rw [Finset.mem_powersetCard]
                exact ⟨Finset.erase_subset_erase x (Finset.subset_univ T),
                  by rw [Finset.card_erase_of_mem hT.2, hT.1]⟩
              · intro T₁ hT₁ T₂ hT₂ heq
                simp only [Finset.mem_filter] at hT₁ hT₂
                rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
              · intro R hR
                simp only [Finset.mem_powersetCard] at hR
                have hxR : x ∉ R := fun h => (Finset.mem_erase.mp (hR.1 h)).1 rfl
                refine ⟨insert x R, ?_, Finset.erase_insert hxR⟩
                simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and]
                exact ⟨by rw [Finset.card_insert_of_notMem hxR, hR.2]; omega,
                  Finset.mem_insert_self x R⟩
          _ = n * (N - 1).choose (t - 1) := by simp [hS]
    by_cases ht0 : t = 0
    · subst ht0; simp [Ω]
    · simp only [ht0, ↓reduceIte, mul_one] at hnat
      have hchoose : N * (N - 1).choose (t - 1) = t * N.choose t := by
        have h1 := Nat.add_one_mul_choose_eq (N - 1) (t - 1)
        have hN1 : N - 1 + 1 = N := by omega
        have ht1 : t - 1 + 1 = t := by omega
        rw [hN1, ht1] at h1
        linarith
      have hnatR : (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) = (n : ℝ) * ((N - 1).choose (t - 1) : ℝ) := by
        exact_mod_cast hnat
      have hchR : (N : ℝ) * ((N - 1).choose (t - 1) : ℝ) = (t : ℝ) * (N.choose t : ℝ) := by
        exact_mod_cast hchoose
      rw [hnatR, hΩ_card]
      field_simp [hN_pos.ne']
      first
        | linear_combination (n : ℝ) * hchR
        | linear_combination (-(n : ℝ)) * hchR
  refine ⟨by rw [hmean]; field_simp [hΩ_pos.ne'], ?_⟩
  -- Second factorial moment: ∑ T ∈ Ω, |S ∩ T| * (|S ∩ T| - 1)
  have hfact : (∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)) ≤
      (Ω.card : ℝ) * ((n : ℝ) * (t : ℝ) / (N : ℝ)) ^ 2 := by
    by_cases ht2 : t < 2
    · have hle0 : ∀ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1) ≤ 0 := by
        intro T hT
        simp only [Ω, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        have hle1 : (S ∩ T).card ≤ 1 := by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
          omega
        have hle1' : ((S ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast hle1
        have hge0 : (0 : ℝ) ≤ ((S ∩ T).card : ℝ) := Nat.cast_nonneg _
        nlinarith [hge0, hle1']
      calc ∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)
          ≤ ∑ _T ∈ Ω, (0 : ℝ) := Finset.sum_le_sum hle0
        _ = 0 := by simp
        _ ≤ (Ω.card : ℝ) * ((n : ℝ) * (t : ℝ) / (N : ℝ)) ^ 2 := by positivity
    · push_neg at ht2
      have hnat2 : ∑ T ∈ Ω, (S ∩ T).card * ((S ∩ T).card - 1) =
          n * (n - 1) * (N - 2).choose (t - 2) := by
        have h1 : ∀ T : Finset (Fin N),
            (S ∩ T).card * ((S ∩ T).card - 1) =
            ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0 := by
          intro T
          rw [Finset.sum_boole]
          have heq : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
              ((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => p.1 ≠ p.2) := by
            ext ⟨x, y⟩; simp [Finset.mem_inter]; tauto
          rw [heq]
          have hcard_off : (((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => p.1 ≠ p.2)).card =
              (S ∩ T).card * (S ∩ T).card - (S ∩ T).card := by
            have htot := Finset.card_filter_add_card_filter_not
              (s := (S ∩ T) ×ˢ (S ∩ T)) (fun p : Fin N × Fin N => p.1 ≠ p.2)
            have hdiag : (((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => ¬p.1 ≠ p.2)).card = (S ∩ T).card := by
              apply Finset.card_bij (fun p _ => p.1)
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
              · intro p₁ hp₁ p₂ hp₂ h
                simp only [Finset.mem_filter, not_not] at hp₁ hp₂
                exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
              · intro x hx
                exact ⟨(x, x), by simp [hx], rfl⟩
            rw [hdiag, Finset.card_product] at htot
            omega
          rw [hcard_off, Nat.mul_sub_left_distrib, mul_one]
          first
            | exact (Nat.cast_id _).symm
            | simp
        simp_rw [h1]
        rw [Finset.sum_comm]
        have hpair_card : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
            (∑ T ∈ Ω, if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0) = (N - 2).choose (t - 2) := by
          intro ⟨x, y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          rw [Finset.sum_boole]
          have hxy : x ≠ y := hp.2
          have hcard_er : (((Finset.univ : Finset (Fin N)).erase x).erase y).card = N - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
            omega
          rw [← hcard_er, ← Finset.card_powersetCard]
          apply Finset.card_bij (fun T _ => (T.erase x).erase y)
          · intro T hT
            simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and] at hT
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.erase_subset_erase y (Finset.erase_subset_erase x (Finset.subset_univ T)), ?_⟩
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hT.2.2⟩),
              Finset.card_erase_of_mem hT.2.1, hT.1]
            omega
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [Finset.mem_filter] at hT₁ hT₂
            have hy1 : y ∈ T₁.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hT₁.2.2⟩
            have hy2 : y ∈ T₂.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hT₂.2.2⟩
            have her : T₁.erase x = T₂.erase x := by
              rw [← Finset.insert_erase hy1, ← Finset.insert_erase hy2, heq]
            rw [← Finset.insert_erase hT₁.2.1, ← Finset.insert_erase hT₂.2.1, her]
          · intro R hR
            simp only [Finset.mem_powersetCard] at hR
            have hyR : y ∉ R := fun h => (Finset.mem_erase.mp (hR.1 h)).1 rfl
            have hxR : x ∉ R := fun h =>
              (Finset.mem_erase.mp (Finset.mem_erase.mp (hR.1 h)).2).1 rfl
            have hxiR : x ∉ insert y R := by simp [hxy, hxR]
            refine ⟨insert x (insert y R), ?_, ?_⟩
            · simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and]
              refine ⟨?_, Finset.mem_insert_self x _, Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩
              rw [Finset.card_insert_of_notMem hxiR, Finset.card_insert_of_notMem hyR, hR.2]
              omega
            · rw [Finset.erase_insert hxiR, Finset.erase_insert hyR]
        calc ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), ∑ T ∈ Ω, (if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0)
            = ∑ _p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), (N - 2).choose (t - 2) :=
              Finset.sum_congr rfl hpair_card
          _ = ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card * (N - 2).choose (t - 2) := by simp
          _ = n * (n - 1) * (N - 2).choose (t - 2) := by
              congr 1
              have htot := Finset.card_filter_add_card_filter_not
                (s := S ×ˢ S) (fun p : Fin N × Fin N => p.1 ≠ p.2)
              have hdiag : ((S ×ˢ S).filter (fun p => ¬p.1 ≠ p.2)).card = S.card := by
                apply Finset.card_bij (fun p _ => p.1)
                · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
                · intro p₁ hp₁ p₂ hp₂ h
                  simp only [Finset.mem_filter, not_not] at hp₁ hp₂
                  exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
                · intro x hx; exact ⟨(x, x), by simp [hx], rfl⟩
              rw [hdiag, Finset.card_product, hS] at htot
              rw [Nat.mul_sub_left_distrib, mul_one]
              omega
      have hcast : (∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)) =
          ((∑ T ∈ Ω, (S ∩ T).card * ((S ∩ T).card - 1)) : ℕ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro T _
        cases h : (S ∩ T).card with
        | zero => simp
        | succ m => simp [Nat.cast_add]
      rw [hcast, hnat2]
      have hch1 : N * (N - 1).choose (t - 1) = t * N.choose t := by
        have h1 := Nat.add_one_mul_choose_eq (N - 1) (t - 1)
        have hN1 : N - 1 + 1 = N := by omega
        have ht1 : t - 1 + 1 = t := by omega
        rw [hN1, ht1] at h1; linarith
      have hch2 : (N - 1) * (N - 2).choose (t - 2) = (t - 1) * (N - 1).choose (t - 1) := by
        have h1 := Nat.add_one_mul_choose_eq (N - 2) (t - 2)
        have hN1 : N - 2 + 1 = N - 1 := by omega
        have ht1 : t - 2 + 1 = t - 1 := by omega
        rw [hN1, ht1] at h1; linarith
      have hch_prod : N * (N - 1) * (N - 2).choose (t - 2) = t * (t - 1) * N.choose t := by
        calc N * (N - 1) * (N - 2).choose (t - 2)
            = N * ((N - 1) * (N - 2).choose (t - 2)) := by ring
          _ = N * ((t - 1) * (N - 1).choose (t - 1)) := by rw [hch2]
          _ = (t - 1) * (N * (N - 1).choose (t - 1)) := by ring
          _ = (t - 1) * (t * N.choose t) := by rw [hch1]
          _ = t * (t - 1) * N.choose t := by ring
      have hN1_pos : (0 : ℝ) < (N - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hch_prodR : (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) =
          (t : ℝ) * ((t - 1 : ℕ) : ℝ) * (N.choose t : ℝ) := by exact_mod_cast hch_prod
      have hnn1 : ((n - 1 : ℕ) : ℝ) * (N : ℝ) ≤ (n : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        have : (n - 1) * N ≤ n * (N - 1) := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hN1 : N = (N - 1) + 1 := by omega
            have hmN : m ≤ N - 1 := by omega
            calc m * N = m * ((N - 1) + 1) := by rw [← hN1]
              _ = m * (N - 1) + m := by ring
              _ ≤ m * (N - 1) + (N - 1) := Nat.add_le_add_left hmN _
              _ = (m + 1) * (N - 1) := by ring
        exact_mod_cast this
      have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.sub_le t 1)
      rw [hΩ_card]
      push_cast
      have hmul : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) *
          (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ≤
          (N.choose t : ℝ) * ((n : ℝ) * (t : ℝ)) ^ 2 * ((N - 1 : ℕ) : ℝ) := by
        calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) *
              (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ)
            = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (N : ℝ)) *
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ)) := by ring
          _ = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (N : ℝ)) *
              ((t : ℝ) * ((t - 1 : ℕ) : ℝ) * (N.choose t : ℝ)) := by rw [hch_prodR]
          _ ≤ (n : ℝ) * ((n : ℝ) * ((N - 1 : ℕ) : ℝ)) *
              ((t : ℝ) * (t : ℝ) * (N.choose t : ℝ)) := by
              gcongr
          _ = (N.choose t : ℝ) * ((n : ℝ) * (t : ℝ)) ^ 2 * ((N - 1 : ℕ) : ℝ) := by ring
      have hdiv_le : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((N - 2).choose (t - 2) : ℝ) * (N : ℝ) ^ 2 ≤
          (N.choose t : ℝ) * ((n : ℝ) * (t : ℝ)) ^ 2 :=
        le_of_mul_le_mul_right hmul hN1_pos
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hN_pos)]
      exact hdiv_le
  -- Combine mean and factorial second moment to bound variance
  set μ := (n : ℝ) * (t : ℝ) / (N : ℝ)
  have hvar_eq : ∑ T ∈ Ω, (((S ∩ T).card : ℝ) - μ) ^ 2 =
      (∑ T ∈ Ω, ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1)) +
      (1 - 2 * μ) * (∑ T ∈ Ω, ((S ∩ T).card : ℝ)) +
      (Ω.card : ℝ) * μ ^ 2 := by
    have h1 : ∀ T : Finset (Fin N),
        (((S ∩ T).card : ℝ) - μ) ^ 2 =
        ((S ∩ T).card : ℝ) * (((S ∩ T).card : ℝ) - 1) +
        (1 - 2 * μ) * ((S ∩ T).card : ℝ) + μ ^ 2 := by
      intro T; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hvar_eq, hmean, div_le_iff₀ hΩ_pos]
  have hμ_le : μ ≤ (N : ℝ) := by
    dsimp [μ]
    rw [div_le_iff₀ hN_pos]
    have hnR : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    have htR : (t : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ht
    nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
lemma partition_proof : PartitionQuestion := by
  classical
  intro k δ hk hδ0 hδ1 ε hε
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, fun n hn A hA _ => ?_⟩
    have hfloor_le : ⌊δ * ((1 * n : ℕ) : ℝ)⌋₊ ≤ 1 * n := by
      apply Nat.floor_le_of_le
      have : (0 : ℝ) ≤ ((1 * n : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq
      (show ⌊δ * ((1 * n : ℕ) : ℝ)⌋₊ ≤ (Finset.univ : Finset (Fin (1 * n))).card by
        simpa using hfloor_le)
    refine ⟨T, hTcard, ?_⟩
    have huniv_in : (Finset.univ : Finset (Fin (1 * n))) ∈ A := by
      obtain ⟨i, hi⟩ := hA (fun _ => ⟨0, Nat.zero_lt_one⟩)
      have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst hi0
      simpa using hi
    have hpc : (Finset.univ : Finset (Fin (1 * n))).powersetCard n = {Finset.univ} := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hSc
        apply Finset.eq_univ_of_card
        simpa using hSc
      · rintro rfl; simp
    have hfrac1 : fraction (Finset.univ.powersetCard n) (fun S => S ∪ T ∈ A) = 1 := by
      unfold fraction
      rw [hpc]
      have hpos : (0 : ℝ) < ({Finset.univ} : Finset (Finset (Fin (1 * n)))).card := by simp
      rw [div_eq_one_iff_eq hpos.ne']
      congr 1; congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      have huu : (Finset.univ : Finset (Fin (1 * n))) ∪ T = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr (fun x => Finset.mem_union_left _ (Finset.mem_univ x))
      rw [huu]
      exact huniv_in
    rw [hfrac1]
    linarith
  · have hk2 : 2 ≤ k := by omega
    let γ : ℝ := δ / 16
    have hγ_pos : 0 < γ := by positivity
    let p : ℝ := 1 / (k : ℝ) + γ
    have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      have : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      dsimp [p, γ]; linarith
    obtain ⟨N₁, hN₁⟩ := biased_agreement hp0 hp1 (c := 1 / (2 * (k : ℝ))) (δ := δ / 2)
      (ε := ε / 4) (by positivity) (by positivity) (by positivity)
    let N₂ : ℕ := Nat.ceil (2 / γ ^ 2) + 1
    let N₃ : ℕ := Nat.ceil (512 / (δ ^ 2 * ε)) + 1
    let N₄ : ℕ := Nat.ceil (24 / δ) + 1
    let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) 4)
    refine ⟨N₀, fun n hn A hA hUp => ?_⟩
    let N := k * n
    have hN_ge : N₀ ≤ N := le_trans hn (Nat.le_mul_of_pos_left n hk)
    have hn_pos : 0 < n := by
      have : 4 ≤ N₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN_ge
    have hN4 : N₄ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN_ge
    have hN_ge4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_eq : (N : ℝ) = (k : ℝ) * (n : ℝ) := by exact_mod_cast rfl
    have hNp : (N : ℝ) * p = (n : ℝ) + γ * (N : ℝ) := by
      dsimp [p]; rw [hN_eq]; field_simp [(by positivity : (k : ℝ) ≠ 0)]
    -- Step 1: E p (ind A) ≥ 1 / (2k)
    have hcheb_lo : E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) ≤ 1 / 2 := by
      have h1 := E_bin_prob_le hp0 hp1 (fun S : Finset (Fin N) => S.card < n) (γ * (N : ℝ))
        (by positivity) (by
          intro S hS
          have hSn : (S.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hS
          have hγN : 0 < γ * (N : ℝ) := mul_pos hγ_pos hN_pos
          rw [hNp, abs_of_neg (by linarith)]
          linarith)
      have hN2' : 2 / γ ^ 2 ≤ (N : ℝ) := by
        have ha := Nat.le_ceil (2 / γ ^ 2)
        have hb : (Nat.ceil (2 / γ ^ 2) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hN2
        exact ha.trans hb
      have hbound : (N : ℝ) * p * (1 - p) / (γ * (N : ℝ)) ^ 2 ≤ 1 / 2 := by
        have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
        have h1' : (N : ℝ) * p * (1 - p) ≤ (N : ℝ) := by nlinarith
        have h2' : 2 ≤ γ ^ 2 * (N : ℝ) := by rwa [div_le_iff₀ (sq_pos_of_pos hγ_pos), mul_comm] at hN2'
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans hbound
    have hA_slice : 1 / (k : ℝ) ≤ fraction (Finset.univ.powersetCard n) (fun S => S ∈ A) :=
      partitionLarge_slice_ge hk hn_pos A hA
    have hA_Ep : 1 / (2 * (k : ℝ)) ≤ E p (ind A) := by
      rw [E_ind_as_slice_sum p A]
      have hsum_ge : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
            fraction (Finset.univ.powersetCard m) (fun S => S ∈ A) ≤
          ∑ m ∈ Finset.range (N + 1),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (Finset.univ.powersetCard m) (fun S => S ∈ A) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro m _ _
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
          (pow_nonneg (sub_nonneg.mpr hp1.le) _)) (by unfold fraction; positivity)
      have hmono_sum : (∑ m ∈ (Finset.range (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) * (1 / (k : ℝ)) ≤
          ∑ m ∈ (Finset.range (N + 1)).filter (fun m => n ≤ m),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (Finset.univ.powersetCard m) (fun S => S ∈ A) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
            (pow_nonneg (sub_nonneg.mpr hp1.le) _))
        exact hA_slice.trans (slice_fraction_mono hm.2 (Nat.lt_succ_iff.mp hm.1) A hUp)
      have htail_eq : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) =
          1 - E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) := by
        have h1 := E_ind_as_slice_sum p {S : Finset (Fin N) | n ≤ S.card}
        have h2 : E p (ind {S : Finset (Fin N) | n ≤ S.card}) =
            1 - E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) := by
          have : E p (ind {S : Finset (Fin N) | n ≤ S.card}) +
              E p (fun S : Finset (Fin N) => if S.card < n then (1 : ℝ) else 0) = 1 := by
            rw [← E_add]
            trans E p (fun _ : Finset (Fin N) => (1 : ℝ))
            · congr 1; ext S
              by_cases h : n ≤ S.card
              · simp [ind, h, Nat.not_lt.mpr h]
              · simp [ind, h, Nat.lt_of_not_ge h]
            · exact E_one p
          linarith
        rw [← h2, h1]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun m => n ≤ m)]
        have hz : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => ¬n ≤ m),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (Finset.univ.powersetCard m) (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          have hf0 : fraction (Finset.univ.powersetCard m)
              (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = 0 := by
            unfold fraction
            have hempty : ((Finset.univ : Finset (Fin N)).powersetCard m).filter
                (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = ∅ := by
              ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, Set.mem_setOf_eq, Finset.notMem_empty, iff_false, not_and]
              intro hSc; rw [hSc]; exact hm.2
            simp [hempty]
            left; intro x hx; omega
          rw [hf0, mul_zero]
        rw [hz, add_zero]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        have hf1 : fraction (Finset.univ.powersetCard m)
            (fun S => S ∈ {S : Finset (Fin N) | n ≤ S.card}) = 1 := by
          unfold fraction
          have hpos : (0 : ℝ) < ((Finset.univ : Finset (Fin N)).powersetCard m).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hm.1))
          rw [div_eq_one_iff_eq hpos.ne']
          congr 1
          congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro hSc; rw [hSc]; exact hm.2
        rw [hf1, mul_one]
      have hge_half : 1 / 2 ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => n ≤ m),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := by linarith
      have : 1 / (2 * (k : ℝ)) = (1 / 2) * (1 / (k : ℝ)) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_right hge_half (by positivity)).trans (hmono_sum.trans hsum_ge)
    -- Step 2: Apply biased_agreement to get T₁ with |T₁| < (δ/2) N and E p (ind (expand A T₁)) ≥ 1 - ε/4
    obtain ⟨T₁, hT₁_card, hT₁_Ep⟩ := hN₁ N hN1 A hA_Ep
    let B := expand A T₁
    have hB_eq : ∀ S, S ∈ B ↔ S ∪ T₁ ∈ A := by
      intro S
      constructor
      · rintro ⟨U, hU, hEq⟩
        apply hUp _ hU
        intro x hx
        by_cases hxT : x ∈ T₁
        · exact Finset.mem_union_right S hxT
        · have hx1 : x ∈ U \ T₁ := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
          rw [← hEq] at hx1
          exact Finset.mem_union_left T₁ (Finset.mem_sdiff.mp hx1).1
      · intro hST
        exact ⟨S ∪ T₁, hST, by ext x; simp; tauto⟩
    have hB_up : UpwardClosed B := by
      intro S T hST hS
      rw [hB_eq] at hS ⊢
      exact hUp (Finset.union_subset_union_left hST) hS
    -- Step 3: Slice density of B at m₀ = Nat.ceil (n + 2 * γ * N) is ≥ 1 - ε/2
    let m₀ : ℕ := Nat.ceil ((n : ℝ) + 2 * γ * (N : ℝ))
    have hm₀_le : m₀ ≤ N := by
      apply Nat.ceil_le.mpr
      have : (n : ℝ) ≤ (N : ℝ) / 2 := by rw [hN_eq]; nlinarith
      dsimp [γ]; nlinarith
    have hcheb_hi : E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) ≤ 1 / 2 := by
      have h1 := E_bin_prob_le hp0 hp1 (fun S : Finset (Fin N) => m₀ < S.card) (γ * (N : ℝ))
        (by positivity) (by
          intro S hS
          have hSm : (m₀ : ℝ) < (S.card : ℝ) := Nat.cast_lt.mpr hS
          have hm₀_ge : (n : ℝ) + 2 * γ * (N : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
          have hγN : 0 < γ * (N : ℝ) := mul_pos hγ_pos hN_pos
          rw [hNp, abs_of_pos (by linarith)]
          linarith)
      have hN2' : 2 / γ ^ 2 ≤ (N : ℝ) := by
        have ha := Nat.le_ceil (2 / γ ^ 2)
        have hb : (Nat.ceil (2 / γ ^ 2) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hN2
        exact ha.trans hb
      have hbound : (N : ℝ) * p * (1 - p) / (γ * (N : ℝ)) ^ 2 ≤ 1 / 2 := by
        have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
        have h2' : 2 ≤ γ ^ 2 * (N : ℝ) := by rwa [div_le_iff₀ (sq_pos_of_pos hγ_pos), mul_comm] at hN2'
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans hbound
    have hB_m₀ : 1 - ε / 2 ≤ fraction (Finset.univ.powersetCard m₀) (fun S => S ∈ B) := by
      set q₀ := 1 - fraction (Finset.univ.powersetCard m₀) (fun S => S ∈ B)
      have h1_sub : 1 - E p (ind B) =
          ∑ m ∈ Finset.range (N + 1),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              (1 - fraction (Finset.univ.powersetCard m) (fun S => S ∈ B)) := by
        have huniv := E_ind_as_slice_sum p (Set.univ : Set (Finset (Fin N)))
        have hE1 : E p (ind (Set.univ : Set (Finset (Fin N)))) = 1 := by
          trans E p (fun _ : Finset (Fin N) => (1 : ℝ))
          · congr 1; ext S; simp [ind]
          · exact E_one p
        have hfu : ∀ m ∈ Finset.range (N + 1),
            fraction (Finset.univ.powersetCard m) (fun S : Finset (Fin N) => S ∈ (Set.univ : Set (Finset (Fin N)))) = 1 := by
          intro m hm
          unfold fraction
          have hpos : (0 : ℝ) < ((Finset.univ : Finset (Fin N)).powersetCard m).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
          rw [div_eq_one_iff_eq hpos.ne']
          congr 1; congr 1; simp
        have hsum1 : (∑ m ∈ Finset.range (N + 1),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) = 1 := by
          trans E p (ind (Set.univ : Set (Finset (Fin N))))
          · rw [huniv]
            apply Finset.sum_congr rfl
            intro m hm
            rw [hfu m hm, mul_one]
          · exact hE1
        calc 1 - E p (ind B)
            = (∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) -
                ∑ m ∈ Finset.range (N + 1),
                  (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                    fraction (Finset.univ.powersetCard m) (fun S => S ∈ B) := by
                rw [hsum1, E_ind_as_slice_sum p B]
          _ = ∑ m ∈ Finset.range (N + 1),
                (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                  (1 - fraction (Finset.univ.powersetCard m) (fun S => S ∈ B)) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro m _; ring
      have hge_q0 : (∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ m₀),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)) * q₀ ≤ 1 - E p (ind B) := by
        rw [h1_sub, Finset.sum_mul]
        calc ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ m₀),
              (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) * q₀
            ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ m₀),
              (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                (1 - fraction (Finset.univ.powersetCard m) (fun S => S ∈ B)) := by
              apply Finset.sum_le_sum
              intro m hm
              simp only [Finset.mem_filter, Finset.mem_range] at hm
              apply mul_le_mul_of_nonneg_left _
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
                  (pow_nonneg (sub_nonneg.mpr hp1.le) _))
              have hmono := slice_fraction_mono hm.2 hm₀_le B hB_up
              linarith
          _ ≤ ∑ m ∈ Finset.range (N + 1),
              (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
                (1 - fraction (Finset.univ.powersetCard m) (fun S => S ∈ B)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro m hm _
              apply mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
                (pow_nonneg (sub_nonneg.mpr hp1.le) _))
              unfold fraction
              have hle : (((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card ≤
                  ((Finset.univ : Finset (Fin N)).powersetCard m).card := Finset.card_filter_le _ _
              have hleR : ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) ≤
                  (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) := Nat.cast_le.mpr hle
              have hpos : (0 : ℝ) ≤ (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) :=
                Nat.cast_nonneg _
              have hdiv : ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun S => S ∈ B)).card : ℝ) /
                  (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) ≤ 1 := by
                by_cases hz : (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) = 0
                · rw [hz, div_zero]; norm_num
                · exact (div_le_one (lt_of_le_of_ne hpos (Ne.symm hz))).mpr hleR
              linarith
      have hprob_le : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ m₀),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) =
          1 - E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) := by
        have h1 := E_ind_as_slice_sum p {S : Finset (Fin N) | S.card ≤ m₀}
        have h2 : E p (ind {S : Finset (Fin N) | S.card ≤ m₀}) =
            1 - E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) := by
          have : E p (ind {S : Finset (Fin N) | S.card ≤ m₀}) +
              E p (fun S : Finset (Fin N) => if m₀ < S.card then (1 : ℝ) else 0) = 1 := by
            rw [← E_add]
            trans E p (fun _ : Finset (Fin N) => (1 : ℝ))
            · congr 1; ext S
              by_cases h : S.card ≤ m₀
              · simp [ind, h, Nat.not_lt.mpr h]
              · simp [ind, h, Nat.lt_of_not_ge h]
            · exact E_one p
          linarith
        rw [← h2, h1]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun m => m ≤ m₀)]
        have hz : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => ¬m ≤ m₀),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) *
              fraction (Finset.univ.powersetCard m) (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          have hf0 : fraction (Finset.univ.powersetCard m)
              (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = 0 := by
            unfold fraction
            have hempty : ((Finset.univ : Finset (Fin N)).powersetCard m).filter
                (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = ∅ := by
              ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, Set.mem_setOf_eq, Finset.notMem_empty, iff_false, not_and]
              intro hSc; rw [hSc]; exact hm.2
            simp [hempty]
            left; intro x hx; omega
          rw [hf0, mul_zero]
        rw [hz, add_zero]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        have hf1 : fraction (Finset.univ.powersetCard m)
            (fun S => S ∈ {S : Finset (Fin N) | S.card ≤ m₀}) = 1 := by
          unfold fraction
          have hpos : (0 : ℝ) < ((Finset.univ : Finset (Fin N)).powersetCard m).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hm.1))
          rw [div_eq_one_iff_eq hpos.ne']
          congr 1
          congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro hSc; rw [hSc]; exact hm.2
        rw [hf1, mul_one]
      have hq0_nn : 0 ≤ q₀ := by
        dsimp [q₀]; unfold fraction
        have hle : (((Finset.univ : Finset (Fin N)).powersetCard m₀).filter (fun S => S ∈ B)).card ≤
            ((Finset.univ : Finset (Fin N)).powersetCard m₀).card := Finset.card_filter_le _ _
        have hpos : (0 : ℝ) < (((Finset.univ : Finset (Fin N)).powersetCard m₀).card : ℝ) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact Nat.cast_pos.mpr (Nat.choose_pos hm₀_le)
        have : ((((Finset.univ : Finset (Fin N)).powersetCard m₀).filter (fun S => S ∈ B)).card : ℝ) /
            (((Finset.univ : Finset (Fin N)).powersetCard m₀).card : ℝ) ≤ 1 :=
          (div_le_one hpos).mpr (Nat.cast_le.mpr hle)
        linarith
      have h1 : (1 / 2) * q₀ ≤ 1 - E p (ind B) := by
        have : 1 / 2 ≤ ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ m₀),
            (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) := by linarith
        exact (mul_le_mul_of_nonneg_right this hq0_nn).trans hge_q0
      dsimp [q₀] at h1
      linarith
    -- Step 4: Choose random T₂ of size t₂ = ⌊δ N⌋₊ - T₁.card
    let tTarget : ℕ := ⌊δ * (N : ℝ)⌋₊
    have htTarget_le : tTarget ≤ N := by
      apply Nat.floor_le_of_le; nlinarith
    have hT₁_le_target : T₁.card ≤ tTarget := by
      apply Nat.le_floor
      have hN4' : 24 / δ ≤ (N : ℝ) := by
        have ha := Nat.le_ceil (24 / δ)
        have hb : (Nat.ceil (24 / δ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hN4
        exact ha.trans hb
      linarith
    let t₂ : ℕ := tTarget - T₁.card
    have ht₂_le : t₂ ≤ N := le_trans (Nat.sub_le _ _) htTarget_le
    have ht₂_ge : δ * (N : ℝ) / 2 - 1 ≤ (t₂ : ℝ) := by
      have h1 : δ * (N : ℝ) - 1 < (tTarget : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (t₂ : ℝ) = (tTarget : ℝ) - (T₁.card : ℝ) := by
        rw [Nat.cast_sub hT₁_le_target]
      linarith
    let Ωn := (Finset.univ : Finset (Fin N)).powersetCard n
    let Ωt := (Finset.univ : Finset (Fin N)).powersetCard t₂
    have hn_le_N : n ≤ N := Nat.le_mul_of_pos_left n hk
    have hΩn_pos : (0 : ℝ) < Ωn.card := by
      simp only [Ωn, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.choose_pos hn_le_N)
    have hΩt_pos : (0 : ℝ) < Ωt.card := by
      simp only [Ωt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.choose_pos ht₂_le)
    -- Bound Pr_{S, T₂}[|S ∪ T₂| < m₀] ≤ ε / 2
    have hsmall_union :
        (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card : ℝ) /
          ((Ωn.card : ℝ) * (Ωt.card : ℝ)) ≤ ε / 2 := by
      have hperS : ∀ S ∈ Ωn,
          ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) / (Ωt.card : ℝ) ≤ ε / 2 := by
        intro S hS
        simp only [Ωn, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        have hmom := hypergeom_inter_moments hn_le_N ht₂_le (by omega) S hS
        have hN4' : 24 / δ ≤ (N : ℝ) := by
          have ha := Nat.le_ceil (24 / δ)
          have hb : (Nat.ceil (24 / δ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) hN4
          exact ha.trans hb
        have h24 : 24 ≤ δ * (N : ℝ) := by rwa [div_le_iff₀ hδ0, mul_comm] at hN4'
        have hgap : δ * (N : ℝ) / 16 ≤
            (n : ℝ) + (t₂ : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ) - (m₀ : ℝ) := by
          have hm₀_lt : (m₀ : ℝ) < (n : ℝ) + 2 * γ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hnt : (n : ℝ) * (t₂ : ℝ) / (N : ℝ) = (t₂ : ℝ) / (k : ℝ) := by
            rw [hN_eq]; field_simp [(by positivity : (n : ℝ) ≠ 0), (by positivity : (k : ℝ) ≠ 0)]
          have htk : (t₂ : ℝ) / (k : ℝ) ≤ (t₂ : ℝ) / 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg t₂) (by norm_num) hkR
          dsimp [γ] at hm₀_lt
          linarith
        have hcheb : ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) * (δ * (N : ℝ) / 16) ^ 2 ≤
            ∑ T₂ ∈ Ωt, (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 := by
          calc ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) * (δ * (N : ℝ) / 16) ^ 2
              = ∑ _T₂ ∈ Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀), (δ * (N : ℝ) / 16) ^ 2 := by
                simp
            _ ≤ ∑ T₂ ∈ Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀),
                  (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 := by
                apply Finset.sum_le_sum
                intro T₂ hT₂
                simp only [Ωt, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and] at hT₂
                have hunion := Finset.card_union_add_card_inter S T₂
                rw [hS, hT₂.1] at hunion
                have hunionR : ((S ∪ T₂).card : ℝ) + ((S ∩ T₂).card : ℝ) = (n : ℝ) + (t₂ : ℝ) := by
                  exact_mod_cast hunion
                have hlt : ((S ∪ T₂).card : ℝ) < (m₀ : ℝ) := Nat.cast_lt.mpr hT₂.2
                have hdiff : δ * (N : ℝ) / 16 ≤ ((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ) := by
                  linarith
                exact pow_le_pow_left₀ (by positivity) hdiff 2
            _ ≤ ∑ T₂ ∈ Ωt, (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intro T₂ _ _; exact sq_nonneg _
        have hvar_le : ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) / (Ωt.card : ℝ) ≤
            (N : ℝ) / (δ * (N : ℝ) / 16) ^ 2 := by
          rw [div_le_div_iff₀ hΩt_pos (by positivity)]
          have h2 : ∑ T₂ ∈ Ωt, (((S ∩ T₂).card : ℝ) - (n : ℝ) * (t₂ : ℝ) / (N : ℝ)) ^ 2 ≤
              (N : ℝ) * (Ωt.card : ℝ) := by
            have := hmom.2
            rwa [div_le_iff₀ hΩt_pos] at this
          exact hcheb.trans h2
        have hN3' : 512 / (δ ^ 2 * ε) ≤ (N : ℝ) := by
          have ha := Nat.le_ceil (512 / (δ ^ 2 * ε))
          have hb : (Nat.ceil (512 / (δ ^ 2 * ε)) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) hN3
          exact ha.trans hb
        have hfinal : (N : ℝ) / (δ * (N : ℝ) / 16) ^ 2 ≤ ε / 2 := by
          have : 512 ≤ (N : ℝ) * (δ ^ 2 * ε) := by rwa [div_le_iff₀ (by positivity)] at hN3'
          rw [div_le_iff₀ (by positivity)]
          have h1 : (N : ℝ) * 512 ≤ (N : ℝ) * ((N : ℝ) * (δ ^ 2 * ε)) :=
            mul_le_mul_of_nonneg_left this hN_pos.le
          linarith
        exact hvar_le.trans hfinal
      have hsum_eq : (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card : ℝ) =
          ∑ S ∈ Ωn, ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ) := by
        have hnat : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card =
            ∑ S ∈ Ωn, (Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card := by
          rw [Finset.card_filter, Finset.sum_product]
          apply Finset.sum_congr rfl; intro S _; rw [Finset.card_filter]
        exact_mod_cast hnat
      rw [hsum_eq, div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)]
      calc ∑ S ∈ Ωn, ((Ωt.filter (fun T₂ => (S ∪ T₂).card < m₀)).card : ℝ)
          ≤ ∑ _S ∈ Ωn, (ε / 2) * (Ωt.card : ℝ) := by
            apply Finset.sum_le_sum
            intro S hS
            exact (div_le_iff₀ hΩt_pos).mp (hperS S hS)
        _ = ε / 2 * ((Ωn.card : ℝ) * (Ωt.card : ℝ)) := by simp; ring
    -- Bound Pr_{S, T₂}[|S ∪ T₂| ≥ m₀ ∧ S ∪ T₂ ∉ B] ≤ ε / 2
    have hbig_bad :
        (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) /
          ((Ωn.card : ℝ) * (Ωt.card : ℝ)) ≤ ε / 2 := by
      have hby_m : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) ≤
          (ε / 2) * (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card : ℝ) := by
        have hsplit1 : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) =
            ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m₀ ≤ m),
              (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) := by
          have hnat : ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card =
              ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m₀ ≤ m),
                ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext pr
              simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
              constructor
              · intro h
                refine ⟨(pr.1 ∪ pr.2).card, ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (pr.1 ∪ pr.2)), h.2.1⟩,
                  h.1, rfl, h.2.2⟩
              · rintro ⟨m, ⟨_, hm⟩, h1, h2, h3⟩
                exact ⟨h1, h2 ▸ hm, h3⟩
            · intro m₁ _ m₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro pr h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.1.symm.trans h2.2.1)
          exact_mod_cast hnat
        have hsplit2 : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card : ℝ) =
            ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m₀ ≤ m),
              (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card : ℝ) := by
          have hnat : ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card =
              ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m₀ ≤ m),
                ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext pr
              simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
              constructor
              · intro h
                refine ⟨(pr.1 ∪ pr.2).card, ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (pr.1 ∪ pr.2)), h.2⟩,
                  h.1, rfl⟩
              · rintro ⟨m, ⟨_, hm⟩, h1, h2⟩
                exact ⟨h1, h2 ▸ hm⟩
            · intro m₁ _ m₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro pr h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          exact_mod_cast hnat
        rw [hsplit1, hsplit2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        have hmN : m ≤ N := Nat.lt_succ_iff.mp hm.1
        obtain ⟨U₀, _, hU₀⟩ := Finset.exists_subset_card_eq
          (show m ≤ (Finset.univ : Finset (Fin N)).card by simpa using hmN)
        set c_m := ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U₀)).card
        have hfib : ∀ U ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
            ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card = c_m := by
          intro U hU
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
          exact card_union_pairs_eq U U₀ (hU.trans hU₀.symm)
        have hcnt_bad : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card =
            (((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card * c_m := by
          have h1 : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m ∧ pr.1 ∪ pr.2 ∉ B)).card =
              ∑ U ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B),
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext pr
              simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              constructor
              · intro h; exact ⟨pr.1 ∪ pr.2, ⟨h.2.1, h.2.2⟩, h.1, rfl⟩
              · rintro ⟨U, ⟨hUm, hUB⟩, h1, h2⟩; exact ⟨h1, h2 ▸ hUm, h2 ▸ hUB⟩
            · intro U₁ _ U₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro pr h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [h1]
          calc ∑ U ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B),
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card
              = ∑ _U ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B), c_m :=
                Finset.sum_congr rfl (fun U hU => hfib U (Finset.mem_of_mem_filter U hU))
            _ = _ := by simp
        have hcnt_all : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card =
            ((Finset.univ : Finset (Fin N)).powersetCard m).card * c_m := by
          have h1 : ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card = m)).card =
              ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext pr
              simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              constructor
              · intro h; exact ⟨pr.1 ∪ pr.2, h.2, h.1, rfl⟩
              · rintro ⟨U, hUm, h1, h2⟩; exact ⟨h1, h2 ▸ hUm⟩
            · intro U₁ _ U₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro pr h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [h1]
          calc ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 = U)).card
              = ∑ _U ∈ (Finset.univ : Finset (Fin N)).powersetCard m, c_m :=
                Finset.sum_congr rfl hfib
            _ = _ := by simp
        rw [hcnt_bad, hcnt_all]
        push_cast
        have hfrac_m : 1 - ε / 2 ≤ fraction (Finset.univ.powersetCard m) (fun U => U ∈ B) :=
          hB_m₀.trans (slice_fraction_mono hm.2 hmN B hB_up)
        have hbad_le : ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card : ℝ) ≤
            (ε / 2) * (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) := by
          unfold fraction at hfrac_m
          have hpos : (0 : ℝ) < ((Finset.univ : Finset (Fin N)).powersetCard m).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.cast_pos.mpr (Nat.choose_pos hmN)
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin N)).powersetCard m) (fun U => U ∈ B)
          have haddR : ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∈ B)).card : ℝ) +
              ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card : ℝ) =
              (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) := by exact_mod_cast hadd
          rw [le_div_iff₀ hpos] at hfrac_m
          linarith
        have hcm_nn : (0 : ℝ) ≤ (c_m : ℝ) := Nat.cast_nonneg _
        calc ((((Finset.univ : Finset (Fin N)).powersetCard m).filter (fun U => U ∉ B)).card : ℝ) * (c_m : ℝ)
            ≤ (ε / 2 * (((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ)) * (c_m : ℝ) :=
              mul_le_mul_of_nonneg_right hbad_le hcm_nn
          _ = ε / 2 * ((((Finset.univ : Finset (Fin N)).powersetCard m).card : ℝ) * (c_m : ℝ)) := by ring
      have hsub_le : (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card : ℝ) ≤
          (Ωn.card : ℝ) * (Ωt.card : ℝ) := by
        have h1 : ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card)).card ≤ (Ωn ×ˢ Ωt).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_product] at h1
        exact_mod_cast h1
      rw [div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)]
      exact hby_m.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
    -- Combine: total bad pairs ≤ ε * |Ωn| * |Ωt|, so ∃ T₂ ∈ Ωt with bad S ≤ ε * |Ωn|
    have htotal_bad :
        (((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card : ℝ) ≤
          ε * ((Ωn.card : ℝ) * (Ωt.card : ℝ)) := by
      have hsub : ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card ≤
          ((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card +
          ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card := by
        calc ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card
            ≤ (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)) ∪
                ((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B))).card := by
              apply Finset.card_le_card
              intro pr hpr
              simp only [Finset.mem_filter, Finset.mem_union] at hpr ⊢
              by_cases hlt : (pr.1 ∪ pr.2).card < m₀
              · exact Or.inl ⟨hpr.1, hlt⟩
              · exact Or.inr ⟨hpr.1, Nat.le_of_not_lt hlt, hpr.2⟩
          _ ≤ _ := Finset.card_union_le _ _
      have hsubR : (((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card : ℝ) ≤
          (((Ωn ×ˢ Ωt).filter (fun pr => (pr.1 ∪ pr.2).card < m₀)).card : ℝ) +
          (((Ωn ×ˢ Ωt).filter (fun pr => m₀ ≤ (pr.1 ∪ pr.2).card ∧ pr.1 ∪ pr.2 ∉ B)).card : ℝ) := by
        exact_mod_cast hsub
      have h1 := (div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)).mp hsmall_union
      have h2 := (div_le_iff₀ (mul_pos hΩn_pos hΩt_pos)).mp hbig_bad
      linarith
    have hsum_T₂ : ∑ T₂ ∈ Ωt, ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) ≤
        ∑ _T₂ ∈ Ωt, ε * (Ωn.card : ℝ) := by
      have hrew : ∑ T₂ ∈ Ωt, ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) =
          (((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card : ℝ) := by
        have hnat : ∑ T₂ ∈ Ωt, (Ωn.filter (fun S => S ∪ T₂ ∉ B)).card =
            ((Ωn ×ˢ Ωt).filter (fun pr => pr.1 ∪ pr.2 ∉ B)).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          apply Finset.sum_congr rfl; intro T₂ _; rw [Finset.card_filter]
        exact_mod_cast hnat
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hΩt_ne : Ωt.Nonempty := Finset.card_pos.mp (by exact_mod_cast hΩt_pos)
    obtain ⟨T₂, hT₂_mem, hT₂_good⟩ : ∃ T₂ ∈ Ωt,
        ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) ≤ ε * (Ωn.card : ℝ) := by
      by_contra hcontra
      push_neg at hcontra
      have hlt : ∑ _T₂ ∈ Ωt, ε * (Ωn.card : ℝ) <
          ∑ T₂ ∈ Ωt, ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hΩt_ne (fun T₂ hT₂ => hcontra T₂ hT₂)
      linarith
    -- Extend T₁ ∪ T₂ to T of exact cardinality tTarget
    simp only [Ωt, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT₂_mem
    have hcard_union : (T₁ ∪ T₂).card ≤ tTarget := by
      calc (T₁ ∪ T₂).card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
        _ = T₁.card + (tTarget - T₁.card) := by rw [hT₂_mem]
        _ = tTarget := Nat.add_sub_of_le hT₁_le_target
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_superset_card_eq
      (s := T₁ ∪ T₂) (n := tTarget) hcard_union (by simpa using htTarget_le)
    refine ⟨T, hT_card, ?_⟩
    unfold fraction
    have hadd := Finset.card_filter_add_card_filter_not (s := Ωn) (fun S => S ∪ T₂ ∈ B)
    have haddR : ((Ωn.filter (fun S => S ∪ T₂ ∈ B)).card : ℝ) +
        ((Ωn.filter (fun S => S ∪ T₂ ∉ B)).card : ℝ) = (Ωn.card : ℝ) := by exact_mod_cast hadd
    have hsub_good : (Ωn.filter (fun S => S ∪ T₂ ∈ B)).card ≤
        (Ωn.filter (fun S => S ∪ T ∈ A)).card := by
      apply Finset.card_le_card
      intro S hS
      simp only [Finset.mem_filter] at hS ⊢
      refine ⟨hS.1, ?_⟩
      have h1 : (S ∪ T₂) ∪ T₁ ∈ A := (hB_eq (S ∪ T₂)).mp hS.2
      have hsub : (S ∪ T₂) ∪ T₁ ⊆ S ∪ T := by
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hS' | hT₂') | hT₁'
        · exact Or.inl hS'
        · exact Or.inr (hT_sub (Finset.mem_union_right T₁ hT₂'))
        · exact Or.inr (hT_sub (Finset.mem_union_left T₂ hT₁'))
      exact hUp hsub h1
    have hsub_goodR : ((Ωn.filter (fun S => S ∪ T₂ ∈ B)).card : ℝ) ≤
        ((Ωn.filter (fun S => S ∪ T ∈ A)).card : ℝ) := Nat.cast_le.mpr hsub_good
    change 1 - ε ≤ ((Ωn.filter (fun S => S ∪ T ∈ A)).card : ℝ) / (Ωn.card : ℝ)
    rw [le_div_iff₀ hΩn_pos]
    linarith

end Partition

end OMA.P_mo_350802

theorem OMA.solution : type_of% @OMA.S_mo_350802.main :=
  ⟨OMA.P_mo_350802.partition_proof, OMA.P_mo_350802.agreement_proof⟩

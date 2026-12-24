import OMAStatements.S_mo_361868

-- Credit: @mjkang-estrella

open Polynomial

namespace OMA.Aux_mo_361868
variable {K : Type*} [Field K]

lemma sq_of_cop [IsAlgClosed K] {u v q : K[X]} (h : IsCoprime u v) (e : u * v = q ^ 2) :
    IsSquare u := by
  obtain ⟨d, w, hw⟩ := exists_associated_pow_of_mul_eq_pow' h e
  obtain ⟨r, -, hrw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq r two_pos
  refine ⟨d * C z, ?_⟩
  rw [← hw, ← hrw, ← hz, C_pow]; ring

lemma cop_lin {a b : K[X]} (hab : IsCoprime a b) (p q r t : K) (h : p * t - q * r ≠ 0) :
    IsCoprime (C p * a + C q * b) (C r * a + C t * b) := by
  obtain ⟨u, w, huw⟩ := hab
  have hD : C (p * t - q * r)⁻¹ * (C p * C t - C q * C r) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ h, C_1]
  refine ⟨C (p * t - q * r)⁻¹ * (u * C t - w * C r), C (p * t - q * r)⁻¹ * (w * C p - u * C q), ?_⟩
  linear_combination (C (p * t - q * r)⁻¹ * (C p * C t - C q * C r)) * huw + hD

lemma natDegree_lin_le (a b : K[X]) (p q : K) :
    (C p * a + C q * b).natDegree ≤ max a.natDegree b.natDegree := by
  refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
  · exact natDegree_C_mul_le _ _
  · exact natDegree_C_mul_le _ _

lemma descent [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (M : ℕ) : ∀ (a b : K[X]),
    max a.natDegree b.natDegree ≤ M → IsCoprime a b →
    ∀ p1 q1 p2 q2 p3 q3 p4 q4 : K,
    p1 * q2 - q1 * p2 ≠ 0 → p1 * q3 - q1 * p3 ≠ 0 → p1 * q4 - q1 * p4 ≠ 0 →
    p2 * q3 - q2 * p3 ≠ 0 → p2 * q4 - q2 * p4 ≠ 0 → p3 * q4 - q3 * p4 ≠ 0 →
    IsSquare (C p1 * a + C q1 * b) → IsSquare (C p2 * a + C q2 * b) →
    IsSquare (C p3 * a + C q3 * b) → IsSquare (C p4 * a + C q4 * b) →
    a.natDegree = 0 ∧ b.natDegree = 0 := by
  induction M using Nat.strong_induction_on with
  | _ M IH =>
  intro a b hM hab p1 q1 p2 q2 p3 q3 p4 q4 h12 h13 h14 h23 h24 h34 s1 s2 s3 s4
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0; omega
  obtain ⟨A, hA⟩ := s1
  obtain ⟨B, hB⟩ := s2
  set D := p1 * q2 - q1 * p2 with hDdef
  have hCD : (C D : K[X]) ≠ 0 := by simpa using h12
  have hAB : IsCoprime A B := by
    have := cop_lin hab p1 q1 p2 q2 h12
    rw [hA, hB] at this
    exact (this.of_mul_left_left).of_mul_right_left
  -- splitting the third and fourth forms
  have split : ∀ p3 q3 : K, p3 * q2 - q3 * p2 ≠ 0 → p1 * q3 - q1 * p3 ≠ 0 →
      IsSquare (C p3 * a + C q3 * b) →
      ∃ γ δ : K, γ ≠ 0 ∧ δ ≠ 0 ∧ γ ^ 2 * D = p3 * q2 - q3 * p2 ∧ δ ^ 2 * D = -(p1 * q3 - q1 * p3) ∧
        IsSquare (C γ * A + C δ * B) ∧ IsSquare (C γ * A + C (-δ) * B) := by
    intro p3 q3 hc hd s3
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((p3 * q2 - q3 * p2) / D) two_pos
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-(p1 * q3 - q1 * p3) / D) two_pos
    have hγ' : γ ^ 2 * D = p3 * q2 - q3 * p2 := by rw [hγ]; field_simp
    have hδ' : δ ^ 2 * D = -(p1 * q3 - q1 * p3) := by rw [hδ]; field_simp
    have hγ0 : γ ≠ 0 := by rintro rfl; apply hc; rw [← hγ']; ring
    have hδ0 : δ ≠ 0 := by rintro rfl; apply hd; linear_combination hδ'
    have key : C p3 * a + C q3 * b = (C γ * A + C δ * B) * (C γ * A + C (-δ) * B) := by
      apply mul_left_cancel₀ hCD
      have hγC : C γ ^ 2 * C D = C (p3 * q2 - q3 * p2) := by rw [← hγ', C_mul, C_pow]
      have hδC : C δ ^ 2 * C D = C (-(p1 * q3 - q1 * p3)) := by rw [← hδ', C_mul, C_pow]
      simp only [hDdef, C_mul, C_sub, C_neg] at hγC hδC ⊢
      linear_combination (-(A * A)) * hγC + (B * B) * hδC + (C p3 * C q2 - C q3 * C p2) * hA
        + (C p1 * C q3 - C q1 * C p3) * hB
    obtain ⟨S, hS⟩ := s3
    have hcop : IsCoprime (C γ * A + C δ * B) (C γ * A + C (-δ) * B) := by
      apply cop_lin hAB
      intro h0
      have : -(2 * γ * δ) = 0 := by linear_combination h0
      simp [h2, hγ0, hδ0] at this
    refine ⟨γ, δ, hγ0, hδ0, hγ', hδ', sq_of_cop hcop (q := S) (by rw [← key, hS]; ring),
      sq_of_cop hcop.symm (q := S) (by rw [mul_comm, ← key, hS]; ring)⟩
  obtain ⟨γ3, δ3, hγ30, hδ30, hγ3, hδ3, t1, t2⟩ := split p3 q3
    (by intro h; apply h23; linear_combination -h) h13 s3
  obtain ⟨γ4, δ4, hγ40, hδ40, hγ4, hδ4, t3, t4⟩ := split p4 q4
    (by intro h; apply h24; linear_combination -h) h14 s4
  have hX : (γ3 * δ4 - δ3 * γ4) * (γ3 * δ4 + δ3 * γ4) ≠ 0 := by
    intro h0
    apply h34
    apply mul_left_cancel₀ h12
    linear_combination (-(D^2)) * h0 + ((δ4^2*D) * hγ3 + (p3 * q2 - q3 * p2) * hδ4
      - ((γ4^2*D) * hδ3 + (-(p1 * q3 - q1 * p3)) * hγ4))
  have hL := left_ne_zero_of_mul hX
  have hR := right_ne_zero_of_mul hX
  have hdA : 2 * A.natDegree ≤ M := by
    have := natDegree_lin_le a b p1 q1; rw [hA, ← sq, natDegree_pow] at this; omega
  have hdB : 2 * B.natDegree ≤ M := by
    have := natDegree_lin_le a b p2 q2; rw [hB, ← sq, natDegree_pow] at this; omega
  obtain ⟨hA0, hB0⟩ := IH (M / 2) (by omega) A B (max_le (by omega) (by omega)) hAB
    γ3 δ3 γ3 (-δ3) γ4 δ4 γ4 (-δ4)
    (by intro h; have : -(2 * γ3 * δ3) = 0 := by linear_combination h
        simp [h2, hγ30, hδ30] at this)
    hL (by intro h; apply hR; linear_combination -h)
    (by intro h; apply hR; linear_combination h)
    (by intro h; apply hL; linear_combination -h)
    (by intro h; have : -(2 * γ4 * δ4) = 0 := by linear_combination h
        simp [h2, hγ40, hδ40] at this)
    t1 t2 t3 t4
  have hL1 : (A * A).natDegree = 0 := by rw [← sq, natDegree_pow, hA0]
  have hL2 : (B * B).natDegree = 0 := by rw [← sq, natDegree_pow, hB0]
  rw [← hA] at hL1; rw [← hB] at hL2
  have ea : C D * a = C q2 * (C p1 * a + C q1 * b) - C q1 * (C p2 * a + C q2 * b) := by
    rw [hDdef, C_sub, C_mul, C_mul]; ring
  have eb : C D * b = C p1 * (C p2 * a + C q2 * b) - C p2 * (C p1 * a + C q1 * b) := by
    rw [hDdef, C_sub, C_mul, C_mul]; ring
  constructor
  · rw [← natDegree_C_mul (p := a) h12, ea]
    refine Nat.le_zero.mp ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact (natDegree_C_mul_le _ _).trans hL1.le
    · exact (natDegree_C_mul_le _ _).trans hL2.le
  · rw [← natDegree_C_mul (p := b) h12, eb]
    refine Nat.le_zero.mp ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact (natDegree_C_mul_le _ _).trans hL2.le
    · exact (natDegree_C_mul_le _ _).trans hL1.le

lemma sq_poly (z : RatFunc K) (P : K[X]) (h : z ^ 2 = algebraMap K[X] (RatFunc K) P) :
    IsSquare P := by
  have hz := RatFunc.num_div_denom z
  have hd0 : algebraMap K[X] (RatFunc K) z.denom ≠ 0 := by
    simpa using RatFunc.denom_ne_zero z
  have e : z.num ^ 2 = P * z.denom ^ 2 := by
    apply RatFunc.algebraMap_injective K
    have hz' : z * algebraMap K[X] (RatFunc K) z.denom = algebraMap K[X] (RatFunc K) z.num := by
      nth_rewrite 1 [← hz]; exact div_mul_cancel₀ _ hd0
    rw [map_pow, map_mul, map_pow, ← h, ← hz', mul_pow]
  have hu : IsUnit z.denom := by
    have hc : IsCoprime (z.num ^ 2) z.denom := (RatFunc.isCoprime_num_denom z).pow_left
    exact hc.isUnit_of_dvd' ⟨P * z.denom, by rw [e]; ring⟩ dvd_rfl
  rw [(RatFunc.monic_denom z).isUnit_iff.mp hu] at e
  exact ⟨z.num, by rw [← sq, e]; ring⟩

theorem mainthm [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (c : K) (hc : c ≠ 0) (s : Finset K)
    (hs : 4 ≤ s.card) (x y : RatFunc K)
    (hxy : y ^ 2 = RatFunc.C c * ∏ α ∈ s, (x - RatFunc.C α)) :
    ∃ k : K, x = RatFunc.C k := by
  classical
  set φ := algebraMap K[X] (RatFunc K) with hφ
  set a := x.num
  set b := x.denom
  have hb0 : φ b ≠ 0 := by simpa [φ] using RatFunc.denom_ne_zero x
  have hx : x * φ b = φ a := by
    nth_rewrite 1 [← RatFunc.num_div_denom x]; exact div_mul_cancel₀ _ hb0
  set P : K[X] := C c * (∏ α ∈ s, (a - C α * b)) * b ^ s.card with hP
  have hsq : IsSquare P := by
    apply sq_poly (y * φ b ^ s.card)
    have : ∀ α ∈ s, (x - RatFunc.C α) * φ b = φ (a - C α * b) := by
      intro α _
      rw [map_sub, map_mul, RatFunc.algebraMap_C, ← hx]; ring
    calc (y * φ b ^ s.card) ^ 2 = y ^ 2 * φ b ^ s.card * φ b ^ s.card := by ring
      _ = RatFunc.C c * (∏ α ∈ s, (x - RatFunc.C α)) * φ b ^ s.card * φ b ^ s.card := by rw [hxy]
      _ = RatFunc.C c * (∏ α ∈ s, ((x - RatFunc.C α) * φ b)) * φ b ^ s.card := by
        rw [← Finset.prod_mul_pow_card]; ring
      _ = RatFunc.C c * (∏ α ∈ s, φ (a - C α * b)) * φ b ^ s.card := by
        rw [Finset.prod_congr rfl this]
      _ = φ P := by simp only [hP, map_mul, map_prod, map_pow, φ, RatFunc.algebraMap_C]
  have hab : IsCoprime a b := RatFunc.isCoprime_num_denom x
  have form : ∀ α : K, a - C α * b = C 1 * a + C (-α) * b := by
    intro α; simp; ring
  have sqα : ∀ α ∈ s, IsSquare (C 1 * a + C (-α) * b) := by
    intro α hα
    rw [← form]
    obtain ⟨q, hq⟩ := hsq
    apply sq_of_cop (v := C c * (∏ β ∈ s.erase α, (a - C β * b)) * b ^ s.card) (q := q)
    · refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
      · exact IsCoprime.symm ⟨C c⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hc, C_1]; ring⟩
      · apply IsCoprime.prod_right
        intro β hβ
        rw [form, form]
        apply cop_lin hab
        have := Finset.ne_of_mem_erase hβ
        intro h; apply this; linear_combination -h
      · apply IsCoprime.pow_right
        obtain ⟨u, w, huw⟩ := hab
        exact ⟨u, w + u * C α, by linear_combination huw⟩
    · rw [show q ^ 2 = q * q by ring, ← hq, hP, ← Finset.mul_prod_erase s (fun β => a - C β * b) hα]; ring
  obtain ⟨α1, hα1⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : 2 < (s.erase α1).card := by rw [Finset.card_erase_of_mem hα1]; omega
  obtain ⟨α2, α3, α4, h2m, h3m, h4m, n23, n24, n34⟩ := Finset.two_lt_card_iff.mp h3
  have n12 := (Finset.ne_of_mem_erase h2m).symm
  have n13 := (Finset.ne_of_mem_erase h3m).symm
  have n14 := (Finset.ne_of_mem_erase h4m).symm
  have m2 := Finset.mem_of_mem_erase h2m
  have m3 := Finset.mem_of_mem_erase h3m
  have m4 := Finset.mem_of_mem_erase h4m
  have dne : ∀ α β : K, α ≠ β → (1 : K) * (-β) - (-α) * 1 ≠ 0 := by
    intro α β h e; apply h; linear_combination e
  obtain ⟨ha0, hb00⟩ := descent h2 _ a b le_rfl hab 1 (-α1) 1 (-α2) 1 (-α3) 1 (-α4)
    (dne _ _ n12) (dne _ _ n13) (dne _ _ n14) (dne _ _ n23) (dne _ _ n24) (dne _ _ n34)
    (sqα _ hα1) (sqα _ m2) (sqα _ m3) (sqα _ m4)
  refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
  have ea := eq_C_of_natDegree_eq_zero ha0
  have eb := eq_C_of_natDegree_eq_zero hb00
  calc x = φ a / φ b := (RatFunc.num_div_denom x).symm
    _ = φ (C (a.coeff 0)) / φ (C (b.coeff 0)) := by conv_lhs => rw [ea, eb]
    _ = RatFunc.C (a.coeff 0 / b.coeff 0) := by
      rw [map_div₀, RatFunc.algebraMap_C, RatFunc.algebraMap_C]
end OMA.Aux_mo_361868

theorem OMA.solution : type_of% @OMA.S_mo_361868.main := by
  intro K _ _ h2 c hc s hs x y hxy
  exact OMA.Aux_mo_361868.mainthm h2 c hc s hs x y hxy

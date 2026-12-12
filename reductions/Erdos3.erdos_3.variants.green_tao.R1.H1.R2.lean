import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R2

private theorem pullback {S T : Finset ℕ} {a d : ℕ} (h : (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2*d ∈ S → a + 3*d ∈ S → False)) (hd : 0 < d)
    (ht : ∀ i ∈ T, a + d*i ∈ S) : (∀ a d : ℕ, 0 < d → a ∈ T → a + d ∈ T → a + 2*d ∈ T → a + 3*d ∈ T → False) := by
  intro i r hr h₀ h₁ h₂ h₃
  apply h (a + d*i) (d*r) (Nat.mul_pos hd hr) (ht i h₀)
  · convert ht _ h₁ using 1 <;> ring
  · convert ht _ h₂ using 1 <;> ring
  · convert ht _ h₃ using 1 <;> ring

private theorem iterate {ε L : ℝ} (hL : 0 < L)
    (step : ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.range n → (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2*d ∈ S → a + 3*d ∈ S → False) →
      ε < (S.card : ℝ) / n → L < Real.log n →
      ∃ (m a d : ℕ) (T : Finset ℕ), 0 < m ∧ m < n ∧ 0 < d ∧
        T ⊆ Finset.range m ∧ (∀ i ∈ T, a + d*i ∈ S) ∧
        Real.log n ≤ Real.log m + L ∧
        (S.card : ℝ) / n + 1 / L ≤ (T.card : ℝ) / m)
    (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hs : S ⊆ Finset.range n)
    (hf : (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2*d ∈ S → a + 3*d ∈ S → False)) (he : ε < (S.card : ℝ) / n) :
    Real.log n ≤ L + (1 - (S.card : ℝ) / n) * L ^ 2 := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : L < Real.log n
    · obtain ⟨m,a,d,T,hm,hmn,hd,ht,ha,hl,hg⟩ := step n S hs hf he h
      have e : ε < (T.card : ℝ) / m :=
        he.trans ((lt_add_of_pos_right _ (by positivity : 0 < 1 / L)).trans_le hg)
      have bound := ih m hmn hm T ht (pullback hf hd ha) e
      have iden : 1 / L * L ^ 2 = L := by field_simp
      linarith [mul_le_mul_of_nonneg_right hg (sq_nonneg L)]
    · have hc : (S.card : ℝ) / n ≤ 1 := by
        rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)), one_mul]
        exact_mod_cast (Finset.card_le_card hs).trans_eq (Finset.card_range n)
      exact (le_of_not_gt h).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg L)))

private theorem atom {α : Type} [Fintype α] [DecidableEq α] (x : α)
    (P : α → Prop) [DecidablePred P] :
    (∑ y, if P y then (if y = x then (1 : ℝ) else 0) else 0) =
      if P x then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- A single density increment on an integer progression. The cost L bounds
both the loss in log length and the reciprocal of the gain. -/
def H1 : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
    let L := ε ^ (-k)
    ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.range n → (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2*d ∈ S → a + 3*d ∈ S → False) →
      ε < (S.card : ℝ) / n → L < Real.log n →
      ∃ (m a d : ℕ) (T : Finset ℕ), 0 < m ∧ m < n ∧ 0 < d ∧
        T ⊆ Finset.range m ∧ (∀ i ∈ T, a + d*i ∈ S) ∧
        Real.log n ≤ Real.log m + L ∧
        (S.card : ℝ) / n + 1 / L ≤ (T.card : ℝ) / m

/-- Absorb the total logarithmic cost into one inverse power. -/
def H2 : Prop :=
  ∀ k : ℝ, 0 < k → ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
    ε ^ (-k) + (ε ^ (-k)) ^ 2 ≤ ε ^ (-B)

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R1.H1 := by
  rintro ⟨k,hk,step⟩ cost
  obtain ⟨B,hB,hcost⟩ := cost k hk
  refine ⟨1,B,by norm_num,hB,?_⟩
  intro p hp ε he hes A
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hu : (A.card : ℝ) / p ≤ 1 := by
    rw [div_le_iff₀ hp', one_mul]
    exact_mod_cast A.card_le_univ.trans_eq (ZMod.card p)
  have hpow : ((A.card : ℝ) / p) ^ 4 ≤ (A.card : ℝ) / p :=
    pow_le_of_le_one (by positivity) hu (by decide)
  let P := fun z : ZMod p × ZMod p => z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧
    z.1 + 2*z.2 ∈ A ∧ z.1 + 3*z.2 ∈ A
  suffices ∃ z : ZMod p × ZMod p, (ε < (A.card : ℝ) / p → P z) ∧
      (z.2 = 0 → (p : ℝ) ≤ Real.exp (ε ^ (-B))) by
    obtain ⟨x,hx,hz⟩ := this
    refine ⟨fun y => if y = x then 1 else 0, fun y => by by_cases h : y = x <;> simp [h],
      by simp, ?_, ?_⟩
    · rw [atom, one_mul]
      split
      · linarith
      · rename_i h
        exact hpow.trans (by simpa using le_of_not_gt (mt hx h))
    · rw [atom, one_mul, le_div_iff₀ hp']
      split
      · rename_i h
        simpa using hz h
      · rw [zero_mul]; exact (Real.exp_pos _).le
  by_cases low : ε < (A.card : ℝ) / p
  swap
  · exact ⟨(0,1), fun h => (low h).elim, fun h => (one_ne_zero h).elim⟩
  by_cases good : ∃ z : ZMod p × ZMod p, z.2 ≠ 0 ∧ P z
  · obtain ⟨z,hz,h⟩ := good
    exact ⟨z,fun _ => h,fun e => (hz e).elim⟩
  have pos : 0 < A.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at low
    simp at low
    linarith
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  refine ⟨(x,0), fun _ => by simp [P,hx], fun _ => ?_⟩
  let S := A.image ZMod.val
  have hs : S ⊆ Finset.range p := by
    intro i hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr y.val_lt
  have mem : ∀ i ∈ S, (i : ZMod p) ∈ A := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    simpa using hy
  have hf : (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2*d ∈ S → a + 3*d ∈ S → False) := by
    intro i d hd h₀ h₁ h₂ h₃
    have hlt := Finset.mem_range.mp (hs h₁)
    apply good
    refine ⟨(i,d), ?_, mem _ h₀, ?_, ?_, ?_⟩
    · change (d : ZMod p) ≠ 0
      intro eq
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (by omega : d < p), ZMod.val_zero] at this
      omega
    · simpa using mem _ h₁
    · simpa using mem _ h₂
    · simpa using mem _ h₃
  have hc : S.card = A.card := Finset.card_image_of_injective _ (ZMod.val_injective p)
  have b := iterate (by positivity : 0 < ε ^ (-k)) (step ε he hes) p hp.out.pos S hs hf
    (by rwa [hc])
  rw [← Real.log_le_iff_le_exp hp']
  exact b.trans ((add_le_add_right (mul_le_of_le_one_left (sq_nonneg _)
    (sub_le_self _ (by positivity))) _).trans (hcost ε he hes))

end OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R2

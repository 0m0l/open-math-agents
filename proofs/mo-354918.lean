import OMAStatements.S_mo_354918

-- Credit: @xor2k (first proof, PR #343340)
-- Credit: @a458312 (independent shorter proof)

/-!
# Elliptic gamma products

The equations are the classical identities (11)–(14) of Felder and Varchenko,
Theorem 3.1, https://arxiv.org/pdf/math/9907061#page=5.
We also check unconditional convergence over ℕ × ℕ of the product of quotients.
The numerator may have zero factors. All divisions of limits use nonvanishing
of the denominator product, proved separately by absolute convergence.
-/

namespace GammaGrid

noncomputable section

def e (z : ℂ) := Complex.exp (2 * Real.pi * Complex.I * z)
def term (z τ σ : ℂ) (i : ℕ × ℕ) := 1 - e (i.1 * τ + i.2 * σ + z)
def line (z σ : ℂ) (k : ℕ) := 1 - e (k * σ + z)
def grid (z τ σ : ℂ) := ∏' i, term z τ σ i
def row (z σ : ℂ) := ∏' k, line z σ k
def regular (z τ σ : ℂ) : Prop := ∀ j k : ℕ, e (j * τ + k * σ + z) ≠ 1
def ratio (z τ σ : ℂ) (i : ℕ × ℕ) : ℂ :=
    (1 - e (((i.1 + 1 : ℕ) : ℂ) * τ + ((i.2 + 1 : ℕ) : ℂ) * σ - z)) / term z τ σ i
def elliptic (z τ σ : ℂ) := ∏' i, ratio z τ σ i
def theta (z σ : ℂ) := ∏' k : ℕ, line z σ k * (1 - e (((k + 1 : ℕ) : ℂ) * σ - z))

lemma contract {τ : ℂ} (h : 0 < τ.im) : ‖e τ‖ < 1 := by
  rw [e,Complex.norm_exp,Real.exp_lt_one_iff]
  simp [Complex.mul_re,Complex.mul_im]
  nlinarith [mul_pos Real.pi_pos h]

lemma multiple (z : ℂ) (j : ℕ) : e (j * z) = e z ^ j := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma add (z w : ℂ) : e (z+w) = e z * e w := by
  simp only [e,mul_add,Complex.exp_add]

lemma plus_one (z : ℂ) : e (z+1) = e z := by
  rw [add,show e 1 = 1 by rw [e,mul_one,Complex.exp_two_pi_mul_I],mul_one]

lemma minus_one (z : ℂ) : e (z-1) = e z := by
  simpa only [sub_add_cancel] using (plus_one (z-1)).symm

lemma row_ok {σ : ℂ} (hσ : 0 < σ.im) (z : ℂ) : Multipliable (line z σ) := by
  unfold line
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simpa only [add,multiple,norm_neg,norm_mul,norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg (e σ)) (contract hσ)).mul_right ‖e z‖

lemma abs_grid {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (z : ℂ) :
    Summable fun i : ℕ × ℕ => ‖-e (i.1 * τ + i.2 * σ + z)‖ := by
  have a := summable_geometric_of_lt_one (norm_nonneg (e τ)) (contract hτ)
  have b := summable_geometric_of_lt_one (norm_nonneg (e σ)) (contract hσ)
  have h := a.mul_of_nonneg b (fun j => pow_nonneg (norm_nonneg _) j)
    (fun k => pow_nonneg (norm_nonneg _) k)
  simpa only [add,multiple,norm_neg,norm_mul,norm_pow] using h.mul_right ‖e z‖

lemma grid_ok {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (z : ℂ) :
    Multipliable (term z τ σ) := by
  unfold term
  simp only [sub_eq_add_neg]
  exact multipliable_one_add_of_summable (abs_grid hτ hσ z)

lemma nz {z τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (hz : regular z τ σ) :
    grid z τ σ ≠ 0 := by
  unfold grid term
  simp only [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable _ (abs_grid hτ hσ z)
  intro i
  rw [← sub_eq_add_neg]
  exact sub_ne_zero.mpr (hz i.1 i.2).symm

/-- Separate exactly the first row. No division at a zero of a numerator. -/
def splitRow : (ℕ ⊕ ℕ × ℕ) ≃ ℕ × ℕ where
  toFun := Sum.elim (fun k => (0,k)) (fun i => (i.1+1,i.2))
  invFun := fun
    | (0,k) => .inl k
    | (j+1,k) => .inr (j,k)
  left_inv := by rintro (k|⟨j,k⟩) <;> rfl
  right_inv := by rintro ⟨_|j,k⟩ <;> rfl

lemma split_grid {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (z : ℂ) :
    grid z τ σ = row z σ * grid (z+τ) τ σ := by
  let f := term z τ σ ∘ splitRow
  have l : f ∘ Sum.inl = line z σ := by
    funext k
    change term z τ σ (0,k) = _
    simp [term,line]
  have r : f ∘ Sum.inr = term (z+τ) τ σ := by
    funext i
    change term z τ σ (i.1+1,i.2) = _
    simp only [term,Nat.cast_add,Nat.cast_one]
    ring_nf
  have a : Multipliable (f ∘ Sum.inl) := l.symm ▸ row_ok hσ z
  have b : Multipliable (f ∘ Sum.inr) := r.symm ▸ grid_ok hτ hσ (z+τ)
  rw [grid,← splitRow.tprod_eq]
  change ∏' i, f i = _
  rw [Multipliable.tprod_sum a b]
  change (∏' k, (f ∘ Sum.inl) k) * (∏' i, (f ∘ Sum.inr) i) = _
  rw [l,r]
  rfl

lemma split_theta {σ : ℂ} (hσ : 0 < σ.im) (z : ℂ) :
    theta z σ = row z σ * row (σ-z) σ := by
  have eq : (fun k : ℕ => 1 - e (((k+1:ℕ):ℂ)*σ-z)) = line (σ-z) σ := by
    funext k
    simp only [line,Nat.cast_add,Nat.cast_one]
    ring_nf
  unfold theta
  simp_rw [fun k => congrFun eq k]
  exact (row_ok hσ z).tprod_mul (row_ok hσ (σ-z))

lemma quotient {z τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (hz : regular z τ σ) :
    HasProd (ratio z τ σ) (grid (τ+σ-z) τ σ / grid z τ σ) := by
  have eq : ratio z τ σ = fun i => term (τ+σ-z) τ σ i / term z τ σ i := by
    funext i
    simp only [ratio,term,Nat.cast_add,Nat.cast_one]
    ring_nf
  rw [eq]
  exact (grid_ok hτ hσ _).hasProd.div₀ (grid_ok hτ hσ _).hasProd (nz hτ hσ hz)

lemma symm (z τ σ : ℂ) : elliptic z τ σ = elliptic z σ τ := by
  unfold elliptic
  rw [← (Equiv.prodComm ℕ ℕ).tprod_eq (ratio z σ τ)]
  exact tprod_congr fun i => by simp [ratio,term,add_comm]

lemma periodic (z τ σ : ℂ) : elliptic (z+1) τ σ = elliptic z τ σ := by
  unfold elliptic
  apply tprod_congr
  intro i
  simp only [ratio,term,← sub_sub,minus_one,← add_assoc,plus_one]

lemma shift {z τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (hz : regular z τ σ) :
    elliptic (z+τ) τ σ = theta z σ * elliptic z τ σ := by
  have hz' : regular (z+τ) τ σ := by
    intro j k
    rw [show (j:ℂ)*τ + k*σ + (z+τ) = ((j+1:ℕ):ℂ)*τ + k*σ + z by push_cast; ring]
    exact hz (j+1) k
  rw [elliptic,elliptic,(quotient hτ hσ hz').tprod_eq,(quotient hτ hσ hz).tprod_eq,
      split_theta hσ,
      show τ+σ-(z+τ) = σ-z by ring,split_grid hτ hσ (σ-z),
      show σ-z+τ = τ+σ-z by ring]
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (nz hτ hσ hz') (nz hτ hσ hz)).mpr
  rw [split_grid hτ hσ z]
  ring

lemma shift₂ {z τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) (hz : regular z τ σ) :
    elliptic (z+σ) τ σ = theta z τ * elliptic z τ σ := by
  have ht : regular z σ τ := by
    intro j k
    rw [add_comm ((j:ℂ)*σ) ((k:ℂ)*τ)]
    exact hz k j
  rw [symm (z+σ) τ σ,shift hσ hτ ht,symm z σ τ]

end
end GammaGrid

open GammaGrid

theorem OMA.solution : type_of% @OMA.S_mo_354918.main := by
  intro z τ σ hτ hσ hz
  have h : regular z τ σ := hz
  exact ⟨(quotient hτ hσ h).multipliable,GammaGrid.symm z τ σ,periodic z τ σ,
    shift hτ hσ h,shift₂ hτ hσ h⟩

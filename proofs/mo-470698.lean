import OMAStatements.S_mo_470698
import Mathlib

-- Problem: mo-470698
-- Upstream: https://mathoverflow.net/questions/470698
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped BigOperators

theorem OMA.aux_gap {n : ℕ} (e : Fin n → ℤ) (he : StrictMono e) :
    ∀ (k : ℕ) (i j : Fin n), j.val = i.val + k → (k : ℤ) ≤ e j - e i := by
  intro k
  induction k with
  | zero =>
    intro i j h
    have : j = i := Fin.ext (by simpa using h)
    simp [this]
  | succ k ih =>
    intro i j h
    have hj := j.isLt
    have h1 := ih i ⟨i.val + k, by omega⟩ rfl
    have h2 : e ⟨i.val + k, by omega⟩ < e j := he (by rw [Fin.lt_def]; simp only; omega)
    push_cast
    omega

theorem OMA.aux_sum {n : ℕ} (c : (Fin n → ℤ) → ℂ)
    (hc : ∀ (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), c (k ∘ σ) = c k)
    (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (f : ℂ)
    (hf : HasSum (fun k => c k * OMA.S_mo_470698.fourierMonomial x k) f) :
    HasSum (fun k => c k * OMA.S_mo_470698.alternant x (fun i => k i + (i.val : ℤ)))
        (f * (Matrix.vandermonde x).det) := by
  have key : ∀ σ : Equiv.Perm (Fin n),
      HasSum (fun k : Fin n → ℤ => c k * ∏ i, x (σ i) ^ k i) f := by
    intro σ
    have h := (Equiv.hasSum_iff (Equiv.arrowCongr σ (Equiv.refl ℤ))).2 hf
    convert h using 1
    funext k
    have e1 : (Equiv.arrowCongr σ (Equiv.refl ℤ)) k = k ∘ (σ⁻¹ : Equiv.Perm (Fin n)) := by
      ext i; rfl
    simp only [Function.comp_apply, e1, hc, OMA.S_mo_470698.fourierMonomial]
    congr 1
    rw [← Equiv.prod_comp σ (fun i => x i ^ k (σ⁻¹ i))]
    simp
  have h2 := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun σ _ =>
    (key σ).mul_right ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val)))
  rw [← Finset.mul_sum] at h2
  rw [Matrix.det_apply']
  suffices e : ∀ k : Fin n → ℤ,
      c k * OMA.S_mo_470698.alternant x (fun i => k i + (i.val : ℤ)) =
      ∑ σ : Equiv.Perm (Fin n), (c k * ∏ i, x (σ i) ^ k i) *
        ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val)) by
    rw [funext e]
    exact h2
  intro k
  rw [OMA.S_mo_470698.alternant, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : ∏ i, (Matrix.of fun i j : Fin n => x i ^ (k j + (j.val : ℤ))) (σ i) i
      = (∏ i, x (σ i) ^ k i) * ∏ i, x (σ i) ^ (i.val) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, zpow_add₀ (hx _), zpow_natCast]
  rw [this]
  ring

theorem OMA.aux_quot {n : ℕ} (d : Fin n → ℤ) (m : ℤ) (p : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, d i = m + (p (σ i) : ℤ) + ((σ i).val : ℤ))
    (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) :
    OMA.S_mo_470698.alternant x d = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (∏ i, x i) ^ m *
      OMA.S_mo_470698.alternant x (fun i => (p i : ℤ) + (i.val : ℤ)) := by
  unfold OMA.S_mo_470698.alternant
  have e1 : (Matrix.of fun i j => x i ^ d j) =
      (Matrix.of fun i j => x i ^ m *
        (Matrix.of fun i j : Fin n => x i ^ ((p j : ℤ) + (j.val : ℤ))) i j).submatrix id σ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id]
    rw [h j, add_assoc, zpow_add₀ (hx i)]
  rw [e1, Matrix.det_permute', Matrix.det_mul_column, Finset.prod_zpow, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_470698.main := by
  refine ⟨?_, ?_⟩
  · intro n c hc x hx f hf
    have h := OMA.aux_sum c hc x hx f hf
    refine ⟨h, fun hi => ?_⟩
    have hv : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hi
    have h3 := h.div_const (Matrix.vandermonde x).det
    rw [mul_div_cancel_right₀ _ hv] at h3
    simpa only [mul_div_assoc] using h3
  · intro n d
    refine ⟨?_, ?_⟩
    · intro hd x
      rw [Function.not_injective_iff] at hd
      obtain ⟨a, b, hab, hne⟩ := hd
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [hab])
    · intro hd
      obtain ⟨τ, he⟩ : ∃ τ : Equiv.Perm (Fin n), StrictMono (d ∘ τ) :=
        ⟨Tuple.sort d, (Tuple.monotone_sort d).strictMono_of_injective
          (hd.comp (Tuple.sort d).injective)⟩
      have hg := OMA.aux_gap _ he
      obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ j : Fin n, m + (j.val : ℤ) ≤ (d ∘ τ) j := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; exact ⟨0, fun j => j.elim0⟩
        · refine ⟨(d ∘ τ) ⟨0, h0⟩, fun j => ?_⟩
          have := hg j.val ⟨0, h0⟩ j (by simp)
          omega
      have hd' : ∀ i, d i = m + ((((d ∘ τ) (τ⁻¹ i) - m - ((τ⁻¹ i).val : ℤ)).toNat : ℕ) : ℤ)
          + ((τ⁻¹ i).val : ℤ) := by
        intro i
        have h1 := hm (τ⁻¹ i)
        have h2 : (d ∘ τ) (τ⁻¹ i) = d i := by simp
        rw [h2] at h1 ⊢
        omega
      refine ⟨m, fun j => ((d ∘ τ) j - m - (j.val : ℤ)).toNat, τ⁻¹, ?_, hd', ?_⟩
      · intro i j hij
        have h2 := Fin.le_def.1 hij
        have h1 := hg (j.val - i.val) i j (by omega)
        simp only
        omega
      · intro x hx _
        rw [OMA.aux_quot d m (fun j => ((d ∘ τ) j - m - (j.val : ℤ)).toNat) τ⁻¹ hd' x hx,
          mul_div_assoc]
        rfl

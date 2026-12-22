import OMAReductions.R_mo_337937_R1
import Mathlib

/-!
Proof of `mo-337937.R1.H4`: every element of `tetrahedralGroup` has the normal form
`tetraFlip ^ a.val * (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ b.val * tetraCycle ^ c.val`
with `a, b : Fin 2` and `c : Fin 3`.
-/

open OMA.S_mo_337937

private def nfElem (a b : Fin 2) (c : Fin 3) : Coordinates 3 ≃ₗ[ℝ] Coordinates 3 :=
  tetraFlip ^ a.val * (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ b.val * tetraCycle ^ c.val

private lemma tetraFlip_sq : tetraFlip * tetraFlip = 1 := by
  ext x i
  change tetraFlip (tetraFlip x) i = x i
  fin_cases i <;> simp [tetraFlip]

private lemma tetraFlip_inv : tetraFlip⁻¹ = tetraFlip := by
  apply mul_left_cancel (a := tetraFlip)
  rw [mul_inv_cancel, tetraFlip_sq]

private lemma tetraCycle_cube : tetraCycle * tetraCycle * tetraCycle = 1 := by
  ext x i
  change tetraCycle (tetraCycle (tetraCycle x)) i = x i
  fin_cases i <;> rfl

private lemma tetraCycle_cube' : tetraCycle * (tetraCycle * tetraCycle) = 1 := by
  rw [← mul_assoc, tetraCycle_cube]

private lemma tetraCycle_inv_eq : tetraCycle⁻¹ = tetraCycle * tetraCycle := by
  apply mul_right_cancel (b := tetraCycle)
  rw [inv_mul_cancel, tetraCycle_cube]

private lemma conj_sq :
    (tetraCycle * tetraFlip * tetraCycle⁻¹) * (tetraCycle * tetraFlip * tetraCycle⁻¹) = 1 := by
  calc
    (tetraCycle * tetraFlip * tetraCycle⁻¹) * (tetraCycle * tetraFlip * tetraCycle⁻¹)
        = tetraCycle * (tetraFlip * ((tetraCycle⁻¹ * tetraCycle) * tetraFlip)) * tetraCycle⁻¹ := by
          simp [mul_assoc]
    _ = tetraCycle * (tetraFlip * tetraFlip) * tetraCycle⁻¹ := by
          rw [inv_mul_cancel, one_mul]
    _ = 1 := by rw [tetraFlip_sq, mul_one, mul_inv_cancel]

private lemma tetraConj_inv :
    (tetraCycle * tetraFlip * tetraCycle⁻¹)⁻¹ = tetraCycle * tetraFlip * tetraCycle⁻¹ := by
  apply mul_left_cancel (a := tetraCycle * tetraFlip * tetraCycle⁻¹)
  rw [mul_inv_cancel, conj_sq]

private lemma flip_comm_conj :
    tetraFlip * (tetraCycle * tetraFlip * tetraCycle⁻¹) =
      (tetraCycle * tetraFlip * tetraCycle⁻¹) * tetraFlip := by
  rw [tetraCycle_inv_eq]
  ext x i
  change tetraFlip (tetraCycle (tetraFlip (tetraCycle (tetraCycle x)))) i =
    tetraCycle (tetraFlip (tetraCycle (tetraCycle (tetraFlip x)))) i
  fin_cases i <;> simp [tetraFlip, tetraCycle]

private lemma cycle_mul_flip :
    tetraCycle * tetraFlip = (tetraCycle * tetraFlip * tetraCycle⁻¹) * tetraCycle := by
  rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

private lemma cycle_mul_conj :
    tetraCycle * (tetraCycle * tetraFlip * tetraCycle⁻¹) =
      tetraFlip * (tetraCycle * tetraFlip * tetraCycle⁻¹) * tetraCycle := by
  rw [tetraCycle_inv_eq]
  ext x i
  change tetraCycle (tetraCycle (tetraFlip (tetraCycle (tetraCycle x)))) i =
    tetraFlip (tetraCycle (tetraFlip (tetraCycle (tetraCycle (tetraCycle x))))) i
  fin_cases i <;> simp [tetraFlip, tetraCycle]

private lemma flip_pow_mul (a₁ a₂ : Fin 2) :
    tetraFlip ^ a₁.val * tetraFlip ^ a₂.val = tetraFlip ^ ((a₁.val + a₂.val) % 2) := by
  fin_cases a₁ <;> fin_cases a₂
  · simp
  · simp
  · simp
  · simpa using tetraFlip_sq

private lemma conj_pow_mul (b₁ b₂ : Fin 2) :
    (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ b₁.val *
      (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ b₂.val =
      (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ ((b₁.val + b₂.val) % 2) := by
  fin_cases b₁ <;> fin_cases b₂
  · simp
  · simp
  · simp
  · simpa using conj_sq

private lemma cycle_pow_mul (c₁ c₂ : Fin 3) :
    tetraCycle ^ c₁.val * tetraCycle ^ c₂.val = tetraCycle ^ ((c₁.val + c₂.val) % 3) := by
  fin_cases c₁ <;> fin_cases c₂
  · simp
  · simp
  · simp
  · simp
  · simp [pow_two]
  · simpa [pow_two] using tetraCycle_cube'
  · simp
  · simpa [pow_two] using tetraCycle_cube
  · calc
      tetraCycle ^ 2 * tetraCycle ^ 2 = (tetraCycle * tetraCycle * tetraCycle) * tetraCycle := by
        simp [pow_two, mul_assoc]
      _ = tetraCycle ^ 1 := by rw [tetraCycle_cube, one_mul, pow_one]

private lemma cycle_mul_nf (a b : Fin 2) (c : Fin 3) :
    ∃ (a' b' : Fin 2) (c' : Fin 3), tetraCycle * nfElem a b c = nfElem a' b' c' := by
  set f := tetraFlip
  set g := tetraCycle * tetraFlip * tetraCycle⁻¹
  have hcf : tetraCycle * f = g * tetraCycle := cycle_mul_flip
  have hcg : tetraCycle * g = f * g * tetraCycle := cycle_mul_conj
  have hfg : f * g = g * f := flip_comm_conj
  have hg2 : g * g = 1 := conj_sq
  have hstep : ∃ (a' b' : Fin 2), tetraCycle * (f ^ a.val * g ^ b.val) =
      f ^ a'.val * g ^ b'.val * tetraCycle := by
    fin_cases a <;> fin_cases b
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 1, by simpa using hcg⟩
    · exact ⟨0, 1, by simpa using hcf⟩
    · refine ⟨1, 0, ?_⟩
      calc
        tetraCycle * (f ^ 1 * g ^ 1) = (tetraCycle * f) * g := by simp [mul_assoc]
        _ = g * (tetraCycle * g) := by rw [hcf, mul_assoc]
        _ = g * (f * g * tetraCycle) := by rw [hcg]
        _ = f * (g * g) * tetraCycle := by
          rw [← mul_assoc, ← mul_assoc, ← hfg, mul_assoc f g g]
        _ = f ^ 1 * g ^ 0 * tetraCycle := by rw [hg2]; simp
  obtain ⟨a', b', hab⟩ := hstep
  refine ⟨a', b', ⟨(1 + c.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  unfold nfElem
  calc
    tetraCycle * (f ^ a.val * g ^ b.val * tetraCycle ^ c.val)
        = (tetraCycle * (f ^ a.val * g ^ b.val)) * tetraCycle ^ c.val := by rw [← mul_assoc]
    _ = (f ^ a'.val * g ^ b'.val * tetraCycle) * tetraCycle ^ c.val := by rw [hab]
    _ = f ^ a'.val * g ^ b'.val * (tetraCycle ^ (1 : Fin 3).val * tetraCycle ^ c.val) := by
          simp [mul_assoc]
    _ = f ^ a'.val * g ^ b'.val * tetraCycle ^ ((1 + c.val) % 3) := by
          rw [cycle_pow_mul 1 c]; rfl

private lemma cycle_pow_mul_nf (k : ℕ) (a b : Fin 2) (c : Fin 3) :
    ∃ (a' b' : Fin 2) (c' : Fin 3), tetraCycle ^ k * nfElem a b c = nfElem a' b' c' := by
  induction k generalizing a b c with
  | zero => exact ⟨a, b, c, by simp⟩
  | succ k ih =>
    obtain ⟨a₁, b₁, c₁, h₁⟩ := ih a b c
    obtain ⟨a₂, b₂, c₂, h₂⟩ := cycle_mul_nf a₁ b₁ c₁
    refine ⟨a₂, b₂, c₂, ?_⟩
    rw [pow_succ', mul_assoc, h₁, h₂]

private lemma nf_mul_nf (a₁ b₁ : Fin 2) (c₁ : Fin 3) (a₂ b₂ : Fin 2) (c₂ : Fin 3) :
    ∃ (a' b' : Fin 2) (c' : Fin 3), nfElem a₁ b₁ c₁ * nfElem a₂ b₂ c₂ = nfElem a' b' c' := by
  obtain ⟨a₃, b₃, c₃, h₃⟩ := cycle_pow_mul_nf c₁.val a₂ b₂ c₂
  refine ⟨⟨(a₁.val + a₃.val) % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨(b₁.val + b₃.val) % 2, Nat.mod_lt _ (by decide)⟩, c₃, ?_⟩
  set f := tetraFlip
  set g := tetraCycle * tetraFlip * tetraCycle⁻¹
  have hcomm : g ^ b₁.val * f ^ a₃.val = f ^ a₃.val * g ^ b₁.val := by
    fin_cases b₁ <;> fin_cases a₃
    · simp
    · simp
    · simp
    · simpa using flip_comm_conj.symm
  unfold nfElem at h₃ ⊢
  calc
    f ^ a₁.val * g ^ b₁.val * tetraCycle ^ c₁.val * (f ^ a₂.val * g ^ b₂.val * tetraCycle ^ c₂.val)
        = f ^ a₁.val * g ^ b₁.val * (tetraCycle ^ c₁.val * (f ^ a₂.val * g ^ b₂.val * tetraCycle ^ c₂.val)) := by
          simp [mul_assoc]
    _ = f ^ a₁.val * g ^ b₁.val * (f ^ a₃.val * g ^ b₃.val * tetraCycle ^ c₃.val) := by rw [h₃]
    _ = (f ^ a₁.val * (g ^ b₁.val * f ^ a₃.val)) * g ^ b₃.val * tetraCycle ^ c₃.val := by
          simp [mul_assoc]
    _ = (f ^ a₁.val * (f ^ a₃.val * g ^ b₁.val)) * g ^ b₃.val * tetraCycle ^ c₃.val := by
          rw [hcomm]
    _ = (f ^ a₁.val * f ^ a₃.val) * (g ^ b₁.val * g ^ b₃.val) * tetraCycle ^ c₃.val := by
          simp [mul_assoc]
    _ = f ^ ((a₁.val + a₃.val) % 2) * g ^ ((b₁.val + b₃.val) % 2) * tetraCycle ^ c₃.val := by
          rw [flip_pow_mul, conj_pow_mul]

private lemma nf_inv (a b : Fin 2) (c : Fin 3) :
    ∃ (a' b' : Fin 2) (c' : Fin 3), (nfElem a b c)⁻¹ = nfElem a' b' c' := by
  set f := tetraFlip
  set g := tetraCycle * tetraFlip * tetraCycle⁻¹
  have h1 : (tetraCycle ^ c.val)⁻¹ = tetraCycle ^ ((3 - c.val) % 3) := by
    apply mul_left_cancel (a := tetraCycle ^ c.val)
    rw [mul_inv_cancel]
    fin_cases c
    · simp
    · simpa [pow_two] using tetraCycle_cube'.symm
    · simpa [pow_two] using tetraCycle_cube.symm
  have h2 : (g ^ b.val)⁻¹ = g ^ b.val := by
    fin_cases b
    · simp
    · change (g ^ 1)⁻¹ = g ^ 1
      rw [pow_one]
      exact tetraConj_inv
  have h3 : (f ^ a.val)⁻¹ = f ^ a.val := by
    fin_cases a
    · simp
    · simpa using tetraFlip_inv
  have hcomm : g ^ b.val * f ^ a.val = f ^ a.val * g ^ b.val := by
    fin_cases b <;> fin_cases a
    · simp
    · simp
    · simp
    · simpa using flip_comm_conj.symm
  obtain ⟨a', b', c', h'⟩ := cycle_pow_mul_nf ((3 - c.val) % 3) a b 0
  refine ⟨a', b', c', ?_⟩
  have hgoal : (f ^ a.val * g ^ b.val * tetraCycle ^ c.val)⁻¹ =
      tetraCycle ^ ((3 - c.val) % 3) * (f ^ a.val * g ^ b.val) := by
    rw [mul_inv_rev, mul_inv_rev, h1, h2, h3, hcomm]
  unfold nfElem at h' ⊢
  change (f ^ a.val * g ^ b.val * tetraCycle ^ c.val)⁻¹ = _
  rw [hgoal]
  have h0 : (0 : Fin 3).val = 0 := rfl
  rw [h0, pow_zero, mul_one] at h'
  exact h'

private def nfSubgroup : Subgroup (Coordinates 3 ≃ₗ[ℝ] Coordinates 3) where
  carrier := {x | ∃ (a b : Fin 2) (c : Fin 3), x = nfElem a b c}
  one_mem' := ⟨0, 0, 0, by simp [nfElem]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    exact nf_mul_nf a₁ b₁ c₁ a₂ b₂ c₂
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact nf_inv a b c

theorem OMA.solution : OMA.R_mo_337937_R1.H4 := by
  intro g
  have hle : tetrahedralGroup ≤ nfSubgroup := by
    unfold tetrahedralGroup
    rw [Subgroup.closure_le]
    intro x hx
    rcases (show x = tetraCycle ∨ x = tetraFlip by simpa using hx) with rfl | rfl
    · exact ⟨0, 0, 1, by simp [nfElem]⟩
    · exact ⟨1, 0, 0, by simp [nfElem]⟩
  exact hle g.2

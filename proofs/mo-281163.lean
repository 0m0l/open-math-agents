import OMAStatements.S_mo_281163

namespace OMA.S_mo_281163

lemma quad_smul {n q} (M : Fin q → Fin q → Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) : quad M (c • x) = (c*c) • quad M x := by
  ext a b
  simp only [quad,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma subspace_iff {n q} (M : Fin q → Fin q → Matrix (Fin n) (Fin n) ℝ) :
    let S := {x : Fin n → ℝ | (-(quad M x)).PosSemidef}
    Convex ℝ S ↔ ∃ W : Submodule ℝ (Fin n → ℝ), S = (W : Set (Fin n → ℝ)) := by
  let S := {x : Fin n → ℝ | (-(quad M x)).PosSemidef}
  have hs (c : ℝ) (x : Fin n → ℝ) (hx : x ∈ S) : c • x ∈ S := by
    change (-(quad M (c • x))).PosSemidef
    rw [quad_smul, ← smul_neg]
    exact Matrix.PosSemidef.smul hx (mul_self_nonneg c)
  constructor
  · intro hconv
    refine ⟨{carrier := S, zero_mem' := ?_, smul_mem' := hs, add_mem' := ?_},rfl⟩
    · intro x y hx hy
      have hmid : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ S :=
        hconv hx hy (by norm_num) (by norm_num) (by norm_num)
      have h := hs 2 _ hmid
      simpa [smul_add,smul_smul] using h
    · change (-(quad M 0)).PosSemidef
      have hz : quad M 0 = 0 := by ext; simp [quad]
      rw [hz,neg_zero]
      exact Matrix.PosSemidef.zero
  · rintro ⟨W,hW⟩
    rw [hW]
    exact W.convex

end OMA.S_mo_281163

namespace OMA.S_mo_281163

open Matrix Finset

private lemma quad_gram {n q r : ℕ} (F : Fin r → Fin q → Fin n → ℝ) (x : Fin n → ℝ)
    (a b : Fin q) : quad (gramCoeff F) x a b =
    ∑ t, (∑ i, F t a i*x i)*(∑ j, F t b j*x j) := by
  change (∑ i, ∑ j, x i*(∑ t, F t a i*F t b j)*x j) = _
  simp only [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ t, ∑ j, x i*(F t a i*F t b j)*x j := by
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

lemma quad_gram_trans {n q r : ℕ} (F : Fin r → Fin q → Fin n → ℝ) (x : Fin n → ℝ)
    (a b : Fin q) : quad (gramCoeff F) x a b = quad (gramCoeff F) x b a := by
  simp only [quad_gram]
  exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)

lemma gram_feasible {n q r : ℕ} (F : Fin r → Fin q → Fin n → ℝ) (x : Fin n → ℝ) :
    (-(quad (gramCoeff F) x)).PosSemidef ↔ ∀ t a, (∑ i, F t a i*x i)=0 := by
  classical
  constructor
  · intro h t a
    have hneg := h.diag_nonneg (i := a)
    rw [Matrix.neg_apply,quad_gram] at hneg
    have hterm := single_le_sum
      (s := (univ : Finset (Fin r))) (f := fun t => (∑ i, F t a i*x i)*(∑ i, F t a i*x i))
      (fun t _ => mul_self_nonneg _) (mem_univ t)
    nlinarith
  · intro h
    have hzero : quad (gramCoeff F) x = 0 := by
      ext a b
      simp [quad_gram,h]
    rw [hzero,neg_zero]
    exact Matrix.PosSemidef.zero

end OMA.S_mo_281163

namespace OMA.S_mo_281163
open Matrix

lemma subspace_lmi {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ x, x ∈ W ↔ (lmi L x).PosSemidef := by
  obtain ⟨V,h⟩ := Submodule.exists_isCompl W
  let L := V.projection W h.symm
  refine ⟨L, fun x => ?_⟩
  have hker : LinearMap.ker L=W := Submodule.ker_projection h.symm
  rw [← hker,LinearMap.mem_ker,lmi,Matrix.posSemidef_diagonal_iff]
  constructor
  · intro hz i
    simp [hz]
  · intro hp
    funext i
    have hpos := hp (i,true)
    have hneg := hp (i,false)
    simpa using le_antisymm (by simpa using hneg : L x i ≤ 0) (by simpa using hpos : 0 ≤ L x i)

end OMA.S_mo_281163

open OMA.S_mo_281163

theorem OMA.solution : type_of% @OMA.S_mo_281163.main := by
  constructor
  · intro n q M _
    refine ⟨subspace_iff M,?_⟩
    intro h
    obtain ⟨W,he⟩ := (subspace_iff M).mp h
    obtain ⟨L,hL⟩ := subspace_lmi W
    exact ⟨L, fun x => by rw [he]; exact hL x⟩
  · intro n q r F x
    refine ⟨fun a b => by simp only [symmGram,add_comm],?_⟩
    have he : quad (symmGram F) x = quad (gramCoeff F) x := by
      ext a b
      calc
        _ = (1/2:ℝ) * (quad (gramCoeff F) x a b + quad (gramCoeff F) x b a) := by
          conv_rhs => rw [mul_add]
          simp only [quad,symmGram,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [← quad_gram_trans F x a b]; ring
    rw [he]
    exact gram_feasible F x

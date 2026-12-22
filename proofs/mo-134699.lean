import OMAStatements.S_mo_134699

open OMA.S_mo_134699

namespace OMA.P_mo_134699

variable {K ι : Type} [Field K] [Fintype ι]

lemma tangent_div (d w : ι → K) (a : K) (h : tangent d w) :
    tangent d (fun j => w j / a) := by
  unfold tangent at h ⊢
  simp only [← mul_div_assoc, ← Finset.sum_div, h, zero_div]

lemma pointwise (x d : ι → K) (hx : tangent d x) (k : ι) (hk : x k ≠ 0) :
    (∀ P, equations x d P ↔ ∃ v, tangent d v ∧ P = wedge x v) ∧
    (∀ v u, wedge x v = wedge x u ↔ ∃ r : K, ∀ j, v j = u j + r * x j) ∧
    (∀ P, equations x d P →
      tangent d (chart x P k) ∧ chart x P k k = 0 ∧
      (∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i)) ∧
      (∀ i j, x i ≠ 0 → chart x P i j =
        x k * (x i * chart x P k j - x j * chart x P k i) / x i ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    constructor
    · rintro ⟨_, _, hp, hd⟩
      refine ⟨fun j => P k j / x k, tangent_div d (P k) (x k) (hd k), ?_⟩
      funext i j
      dsimp [wedge]
      field_simp [hk]
      linear_combination hp k i j
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        simp [wedge]
      · intro i j
        unfold wedge
        ring
      · intro i j l
        unfold wedge
        ring
      · intro i
        have h : (∑ j, d j * wedge x v i j) =
            x i * (∑ j, d j * v j) - v i * (∑ j, d j * x j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          unfold wedge
          ring
        rw [h, show (∑ j, d j * v j) = 0 from hv,
          show (∑ j, d j * x j) = 0 from hx]
        ring
  · intro v u
    constructor
    · intro h
      refine ⟨(v k - u k) / x k, fun j => ?_⟩
      have he := congrFun (congrFun h k) j
      unfold wedge at he
      field_simp [hk]
      linear_combination he
    · rintro ⟨r, hr⟩
      funext i j
      unfold wedge
      rw [hr i, hr j]
      ring
  · rintro P ⟨hdiag, _, hp, hd⟩
    have hrep : ∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i) := by
      intro i j
      have h : x k * P i j = x i * P k j - x j * P k i := by
        linear_combination hp k i j
      symm
      calc
        _ = x k * (x i * P k j - x j * P k i) / x k ^ 2 := by
          simp only [chart, sub_div, mul_div_assoc]
        _ = P i j := by
          rw [← h]
          field_simp [hk]
          <;> ring
    refine ⟨tangent_div d (P k) (x k ^ 2) (hd k), by simp [chart, hdiag], hrep, ?_⟩
    intro i j _
    unfold chart at *
    rw [← hrep i j]

lemma quad_add (x : ι → K) (c e : Coeff ι K) (i j : ι) :
    quad x (c + e) i j = quad x c i j + quad x e i j := by
  simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma quad_smul (x : ι → K) (r : K) (c : Coeff ι K) (i j : ι) :
    quad x (r • c) i j = r * quad x c i j := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

def solutions (S : Type) (x d : S → ι → K) : Submodule K (Coeff ι K) where
  carrier := {c | ∀ s, equations (x s) (d s) (quad (x s) c)}
  zero_mem' := by
    simp [equations, quad]
  add_mem' := by
    intro c e hc he s
    rcases hc s with ⟨hc₁, hc₂, hc₃, hc₄⟩
    rcases he s with ⟨he₁, he₂, he₃, he₄⟩
    refine ⟨fun i => by simp [quad_add, hc₁ i, he₁ i], ?_, ?_, ?_⟩
    · intro i j
      simp only [quad_add, hc₂ i j, he₂ i j, neg_add]
    · intro i j k
      simp only [quad_add]
      linear_combination hc₃ i j k + he₃ i j k
    · intro i
      simp only [quad_add, mul_add, Finset.sum_add_distrib, hc₄ i, he₄ i, add_zero]
  smul_mem' := by
    intro r c hc s
    rcases hc s with ⟨hc₁, hc₂, hc₃, hc₄⟩
    refine ⟨fun i => by simp [quad_smul, hc₁ i], ?_, ?_, ?_⟩
    · intro i j
      simp only [quad_smul, hc₂ i j, mul_neg]
    · intro i j k
      simp only [quad_smul]
      linear_combination r * hc₃ i j k
    · intro i
      simp only [quad_smul, mul_left_comm (d s _), ← Finset.mul_sum, hc₄ i, mul_zero]

end OMA.P_mo_134699

open OMA.P_mo_134699

theorem OMA.solution : type_of% @OMA.S_mo_134699.main := by
  intro K ι _ _
  refine ⟨pointwise, ?_⟩
  intro S x d
  let U := solutions S x d
  let b := Module.finBasis K U
  refine ⟨Module.finrank K U, U.subtype.comp b.equivFun.symm.toLinearMap, fun c => ?_⟩
  constructor
  · intro hc
    refine ⟨b.equivFun ⟨c, hc⟩, ?_⟩
    change (b.equivFun.symm (b.equivFun ⟨c, hc⟩) : Coeff ι K) = c
    rw [LinearEquiv.symm_apply_apply]
  · rintro ⟨a, rfl⟩
    exact (b.equivFun.symm a).property

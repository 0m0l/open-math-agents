import OMAStatements.S_mo_91767
import Mathlib
open OMA.S_mo_91767

/-! Counterexample: the one-dimensional algebra `ℚ` in degree `0` with zero differential.
Since the differential is zero, `m₂` must equal the product, so `m₂(e, e) = e` for the unit
basis vector `e`. In the `n = 3` relation, every insertion of `m₁ = 0` vanishes by
multilinearity, `m₁ ∘ m₃` vanishes by minimality, and the two insertions of `m₂` at the
last slot (`j = 0` and `j = 1`) carry opposite signs. What is left is `m₂(m₂(e, e), e) = e`,
which the relation forces to be `0`. -/

namespace MO91767

def e : Fin 1 → ℚ := Pi.single 0 1

theorem hs (a : Fin 1) : Pi.single a (1 : ℚ) = e := by
  rw [Subsingleton.elim a 0]; rfl

def D1 : DGData 1 where
  d := 0
  d_sq := by ext; simp
  μ := LinearMap.mul ℚ (Fin 1 → ℚ)
  μ_assoc x y z := by simp [mul_assoc]
  deg _ := 0
  d_deg _ _ _ := by simp
  leibniz _ _ := by simp

theorem zero_entry {M : ℕ} (mops : ∀ n, (Fin n → (Fin M → ℚ)) → (Fin M → ℚ))
    (hsm : ∀ (n : ℕ) (i : Fin n) (xs : Fin n → (Fin M → ℚ)) (c : ℚ) (x : Fin M → ℚ),
      mops n (Function.update xs i (c • x)) = c • mops n (Function.update xs i x))
    (n : ℕ) (xs : Fin n → (Fin M → ℚ)) (i : Fin n) (h : xs i = 0) : mops n xs = 0 := by
  calc mops n xs = mops n (Function.update xs i ((0 : ℚ) • (0 : Fin M → ℚ))) := by
        rw [zero_smul, ← h, Function.update_eq_self]
    _ = 0 := by rw [hsm, zero_smul]

theorem append_const {a b : ℕ} (c : Fin 1 → ℚ) :
    Fin.append (fun _ : Fin a => c) (fun _ : Fin b => c) = fun _ => c := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp

theorem no_ops (ops : AInfOps D1) : False := by
  have P : ops.mops 2 (fun _ => e) = e := by
    have h := ops.prod_homotopy 0 0
    have hv : (![Pi.single 0 (1 : ℚ), Pi.single 0 (1 : ℚ)] : Fin 2 → Fin 1 → ℚ) = fun _ => e := by
      funext i; fin_cases i <;> rfl
    rw [hv] at h
    obtain ⟨y, hy⟩ := h
    have h0 : D1.d y = 0 := rfl
    rw [h0] at hy
    have hμ : D1.μ (Pi.single 0 (1 : ℚ)) (Pi.single 0 (1 : ℚ)) = e := by
      funext k; fin_cases k; simp [D1, e]
    rw [hμ] at hy
    exact (sub_eq_zero.mp hy.symm)
  have L1 : ∀ (n n1 n3 j : ℕ) (h : n1 + 1 + n3 = n) (hj : j ≤ n1) (idx : Fin n → Fin 1),
      insertionTerm ops.mops D1.deg n n1 1 n3 j h hj idx = 0 := by
    intro n n1 n3 j h hj idx
    unfold insertionTerm
    simp only [ops.minimal]
    rw [zero_entry ops.mops ops.multilinear_smul _ _ (Fin.natAdd n1 (Fin.castAdd n3 (0 : Fin 1)))
      (by simp [Fin.append_right, Fin.append_left]), smul_zero]
  have L3 : ∀ (n n2 j : ℕ) (h : 0 + n2 + 0 = n) (hj : j ≤ 0) (idx : Fin n → Fin 1),
      insertionTerm ops.mops D1.deg n 0 n2 0 j h hj idx = 0 := by
    intro n n2 j h hj idx
    unfold insertionTerm
    exact (congrArg _ (ops.minimal _)).trans (smul_zero _)
  have L2 : ∀ (n n1 n3 j : ℕ) (h : n1 + 2 + n3 = n) (hj : j ≤ n1) (idx : Fin n → Fin 1),
      n1 + n3 = 1 →
      insertionTerm ops.mops D1.deg n n1 2 n3 j h hj idx =
        (if Even (∑ t ∈ Finset.range j, (if t < n then 1 else 0)) then (1 : ℚ) else -1) • e := by
    intro n n1 n3 j h hj idx h13
    unfold insertionTerm
    simp only [hs, P, append_const]
    rw [show (∑ t ∈ Finset.range j, if h : t < n then (D1.deg (idx ⟨t, h⟩)).toNat + 1 else 0) =
        ∑ t ∈ Finset.range j, if t < n then 1 else 0 from
      Finset.sum_congr rfl (fun t _ => by split_ifs <;> rfl)]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (n1 = 0 ∧ n3 = 1) ∨ (n1 = 1 ∧ n3 = 0) := by omega
    · exact congrArg _ P
    · exact congrArg _ P
  have R := ops.ainf_relations 3 (fun _ => 0)
  simp only [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero] at R
  simp [L1, L2, L3, Finset.filter_singleton] at R
  have h0 := congrFun R 0
  simp [e] at h0

end MO91767

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91767.main) := by
  intro h
  obtain ⟨ops, -⟩ := h 1 MO91767.D1
  exact MO91767.no_ops ops

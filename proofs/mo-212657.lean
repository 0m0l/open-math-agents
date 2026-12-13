import OMAStatements.S_mo_212657
import Mathlib

open OMA.S_mo_212657 Matrix

theorem OMA.L212657.lapl {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (i : Fin n1) : (lap S *ᵥ x) (Sum.inl i) =
      (∑ j, S i j) * x (Sum.inl i) - ∑ j, S i j * x (Sum.inr j) := by
  simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal]
  ring

theorem OMA.L212657.lapr {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (j : Fin n2) : (lap S *ᵥ x) (Sum.inr j) =
      -(∑ i, S i j * x (Sum.inl i)) + (∑ i, S i j) * x (Sum.inr j) := by
  simp [lap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal]

theorem OMA.L212657.Jmv (n1 n2 : ℕ) (x : Fin n1 ⊕ Fin n2 → ℝ) (u : Fin n1 ⊕ Fin n2) :
    (OMA.S_mo_212657.J n1 n2 *ᵥ x) u = ∑ w, x w := by
  simp [OMA.S_mo_212657.J, Matrix.mulVec, dotProduct]

theorem OMA.L212657.colsum {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) : ∑ u, (lap S *ᵥ x) u = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [OMA.L212657.lapl, OMA.L212657.lapr]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => S i j * x (Sum.inr j))]
  rw [Finset.sum_comm (f := fun i j => S i j * x (Sum.inl i))]
  ring

theorem OMA.L212657.quad {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n1 ⊕ Fin n2 → ℝ) : ∑ u, x u * (lap S *ᵥ x) u =
      ∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [OMA.L212657.lapl, OMA.L212657.lapr]
  have e1 : ∑ i, x (Sum.inl i) * ((∑ j, S i j) * x (Sum.inl i) - ∑ j, S i j * x (Sum.inr j)) =
      ∑ i, ∑ j, (S i j * x (Sum.inl i) ^ 2 - S i j * x (Sum.inl i) * x (Sum.inr j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, x (Sum.inr j) * (-(∑ i, S i j * x (Sum.inl i)) + (∑ i, S i j) * x (Sum.inr j)) =
      ∑ i, ∑ j, (S i j * x (Sum.inr j) ^ 2 - S i j * x (Sum.inl i) * x (Sum.inr j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, mul_add, Finset.sum_mul, Finset.mul_sum, mul_neg, Finset.mul_sum]
    rw [neg_add_eq_sub]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem OMA.L212657.inj {n1 n2 : ℕ} (h1 : 0 < n1) (h2 : 0 < n2) (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hS : ∀ i j, 0 < S i j) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (hx : (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2) *ᵥ x = 0) : x = 0 := by
  set s := ∑ w, x w with hs
  have hn : (0 : ℝ) < n1 + n2 := by positivity
  have hent : ∀ u, (lap S *ᵥ x) u + (1 / (n1 + n2 : ℝ)) * s = 0 := by
    intro u
    have := congrFun hx u
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      OMA.L212657.Jmv, smul_eq_mul] at this
    exact this
  have hs0 : s = 0 := by
    have hsum : ∑ u, ((lap S *ᵥ x) u + (1 / (n1 + n2 : ℝ)) * s) = 0 :=
      Finset.sum_eq_zero fun u _ => hent u
    rw [Finset.sum_add_distrib, OMA.L212657.colsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    field_simp at hsum
    linarith
  have hl : ∀ u, (lap S *ᵥ x) u = 0 := fun u => by have := hent u; rw [hs0, mul_zero, add_zero] at this; exact this
  have hq := OMA.L212657.quad S x
  simp only [hl, mul_zero, Finset.sum_const_zero] at hq
  have hterm : ∀ i j, x (Sum.inl i) = x (Sum.inr j) := by
    intro i j
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hS i j).le (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hq.symm i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hS i j).le (sq_nonneg _))).1 hi j (Finset.mem_univ _)
    have := (mul_eq_zero.1 hij).resolve_left (hS i j).ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  have i0 : Fin n1 := ⟨0, h1⟩
  have j0 : Fin n2 := ⟨0, h2⟩
  have hconst : ∀ u, x u = x (Sum.inr j0) := by
    intro u
    rcases u with i | j
    · exact hterm i j0
    · rw [← hterm i0 j, hterm i0 j0]
  have hs' : s = (n1 + n2 : ℝ) * x (Sum.inr j0) := by
    rw [hs, Finset.sum_congr rfl fun u _ => hconst u, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hz : x (Sum.inr j0) = 0 := by
    rw [hs0] at hs'
    rcases mul_eq_zero.1 hs'.symm with h | h
    · linarith
    · exact h
  funext u
  rw [hconst u, hz]
  rfl

theorem OMA.L212657.Dzero {ι : Type} [Fintype ι] [Nonempty ι] (D : Matrix ι ι ℝ)
    (hrow : ∀ u, ∑ v, D u v = 0) (hdiag : ∀ u v, D u u + D v v - 2 * D u v = 0) : D = 0 := by
  set T := ∑ v, D v v with hTdef
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ u, (Fintype.card ι : ℝ) * D u u + T = 0 := by
    intro u
    have := Finset.sum_eq_zero (s := Finset.univ) fun v (_ : v ∈ Finset.univ) => hdiag u v
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow u,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hT : T = 0 := by
    have := Finset.sum_eq_zero (s := Finset.univ) fun u (_ : u ∈ Finset.univ) => h1 u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hTdef] at this
    nlinarith
  have hd : ∀ u, D u u = 0 := fun u => by
    have := h1 u
    rw [hT, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hn.ne'
  ext u v
  have := hdiag u v
  rw [hd u, hd v] at this
  simp only [Matrix.zero_apply]
  linarith

theorem OMA.L212657.Aone {n1 n2 : ℕ} (h1 : 0 < n1) (S : Matrix (Fin n1) (Fin n2) ℝ) :
    (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2) *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hn : (n1 + n2 : ℝ) ≠ 0 := by positivity
  funext u
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, OMA.L212657.Jmv,
    smul_eq_mul]
  have hl : (lap S *ᵥ fun _ => (1 : ℝ)) u = 0 := by
    rcases u with i | j
    · rw [OMA.L212657.lapl]; simp
    · rw [OMA.L212657.lapr]; simp
  rw [hl]
  simp [Finset.card_univ]
  field_simp

theorem OMA.L212657.props {n1 n2 : ℕ} (h1 : 0 < n1) (S : Matrix (Fin n1) (Fin n2) ℝ)
    (hdet : (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2).det ≠ 0) :
    (∀ u v, Ldag S u v = Ldag S v u) ∧ (∀ u, ∑ v, Ldag S u v = 0) := by
  have hn : (n1 + n2 : ℝ) ≠ 0 := by positivity
  set A := lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hsymA : Aᵀ = A := by
    ext u v
    rcases u with i | i <;> rcases v with j | j <;>
      simp [A, lap, OMA.S_mo_212657.J, Matrix.diagonal, eq_comm] <;>
      by_cases h : i = j <;> simp [h]
  have hsymG : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymA]
  have hGone : A⁻¹ *ᵥ (fun _ => 1) = fun _ => 1 := by
    conv_lhs => rw [← OMA.L212657.Aone h1 S]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  constructor
  · intro u v
    unfold Ldag
    rw [← hA]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have := congrFun (congrFun hsymG v) u
    rw [Matrix.transpose_apply] at this
    rw [this]
    simp [OMA.S_mo_212657.J]
  · intro u
    unfold Ldag
    rw [← hA]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib]
    have e : ∑ v, A⁻¹ u v = 1 := by
      have := congrFun hGone u
      simpa [Matrix.mulVec, dotProduct] using this
    rw [e]
    simp [OMA.S_mo_212657.J, Finset.card_univ]
    field_simp
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' hR
  rcases Nat.eq_zero_or_pos n1 with h1 | h1
  · subst h1
    ext i
    exact i.elim0
  rcases Nat.eq_zero_or_pos n2 with h2 | h2
  · subst h2
    ext i j
    exact j.elim0
  have hdet : ∀ T : Matrix (Fin n1) (Fin n2) ℝ, (∀ i j, 0 < T i j) →
      (lap T + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2).det ≠ 0 := by
    intro T hT hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    exact hv0 (OMA.L212657.inj h1 h2 T hT v hv)
  obtain ⟨-, r1⟩ := OMA.L212657.props h1 S (hdet S hS)
  obtain ⟨-, r2⟩ := OMA.L212657.props h1 S' (hdet S' hS')
  have : Nonempty (Fin n1 ⊕ Fin n2) := ⟨Sum.inl ⟨0, h1⟩⟩
  have hLd : Ldag S = Ldag S' := by
    refine sub_eq_zero.1 (OMA.L212657.Dzero _ ?_ ?_)
    · intro u
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, r1, r2, sub_zero]
    · intro u v
      have := hR u v
      unfold resist at this
      simp only [Matrix.sub_apply]
      linarith
  have hinv : (lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2)⁻¹ =
      (lap S' + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2)⁻¹ := by
    have := hLd
    unfold Ldag at this
    exact sub_left_injective this
  have hAA : lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 =
      lap S' + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 := by
    rw [← Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet S hS)), hinv,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet S' hS'))]
  have hlap := add_right_cancel hAA
  ext i j
  have := congrFun (congrFun hlap (Sum.inl i)) (Sum.inr j)
  simpa [lap] using this

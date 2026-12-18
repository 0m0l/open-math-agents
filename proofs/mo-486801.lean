-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_486801
import Mathlib

open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace Mo486801Proof

/-! ### Section 1: Skew-symmetric matrices and alternating bilinear forms -/

def formMatrix (B : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) →ₗ[ℂ] ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun r c => B (Pi.single r 1) (Pi.single c 1)

lemma formMatrix_apply (B : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) →ₗ[ℂ] ℂ) (u w : Fin 6 → ℂ) :
    B u w = dotProduct u ((formMatrix B).mulVec w) := by
  have hpi : ∀ x : Fin 6 → ℂ, x = ∑ i : Fin 6, x i • Pi.single i 1 := fun x => by
    ext j
    simp [Pi.single_apply]
  calc B u w
      = B (∑ i : Fin 6, u i • Pi.single i 1) w := by rw [← hpi u]
    _ = ∑ i : Fin 6, u i * B (Pi.single i 1) w := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin 6, u i * (∑ j : Fin 6, B (Pi.single i 1) (Pi.single j 1) * w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          conv_lhs => rw [hpi w]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
    _ = dotProduct u ((formMatrix B).mulVec w) := by
          simp [formMatrix, dotProduct, mulVec]

lemma formMatrix_skew (B : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) →ₗ[ℂ] ℂ) (hB : ∀ v, B v v = 0) :
    (formMatrix B)ᵀ = -formMatrix B := by
  ext r c
  simp only [transpose_apply, Matrix.neg_apply, formMatrix, of_apply]
  have h := hB (Pi.single r 1 + Pi.single c 1)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma skew_entry {n : Type*} (M : Matrix n n ℂ) (hM : Mᵀ = -M) (i j : n) :
    M j i = -M i j := by
  simpa [transpose_apply] using congr_fun (congr_fun hM i) j

lemma skew_diag {n : Type*} (M : Matrix n n ℂ) (hM : Mᵀ = -M) (i : n) :
    M i i = 0 := by
  have h := skew_entry M hM i i
  have h2 : (2 : ℂ) * M i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma skew_dotProduct_swap {n : Type*} [Fintype n] (M : Matrix n n ℂ) (hM : Mᵀ = -M)
    (u v : n → ℂ) : dotProduct u (M.mulVec v) = -dotProduct v (M.mulVec u) := by
  calc dotProduct u (M.mulVec v)
      = ∑ i, ∑ j, u i * (M i j * v j) := by simp [dotProduct, mulVec, Finset.mul_sum]
    _ = ∑ j, ∑ i, u i * (M i j * v j) := Finset.sum_comm
    _ = ∑ j, ∑ i, -(v j * (M j i * u i)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [skew_entry M hM i j]
          ring
    _ = -(∑ j, ∑ i, v j * (M j i * u i)) := by simp [Finset.sum_neg_distrib]
    _ = -dotProduct v (M.mulVec u) := by simp [dotProduct, mulVec, Finset.mul_sum]

lemma skew_dotProduct_self {n : Type*} [Fintype n] (M : Matrix n n ℂ) (hM : Mᵀ = -M)
    (v : n → ℂ) : dotProduct v (M.mulVec v) = 0 := by
  have h := skew_dotProduct_swap M hM v v
  have h2 : (2 : ℂ) * dotProduct v (M.mulVec v) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Section 2: Kernel dimension parity for alternating bilinear forms -/

def altKer {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    Submodule ℂ V where
  carrier := {v | ∀ w, B v w = 0}
  add_mem' ha hb w := by simp [ha w, hb w]
  zero_mem' w := by simp
  smul_mem' c x hx w := by simp [hx w]

lemma alt_skew {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ v, B v v = 0) (x y : V) : B y x = -B x y := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma alt_finrank_parity : ∀ n : ℕ, ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ),
    (∀ v, B v v = 0) → Module.finrank ℂ V = n →
    ∃ k : ℕ, Module.finrank ℂ V = Module.finrank ℂ (altKer B) + 2 * k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ B hB hn
    by_cases hzero : ∀ x y : V, B x y = 0
    · refine ⟨0, ?_⟩
      have htop : altKer B = ⊤ := by
        ext v
        simp [altKer, hzero]
      rw [htop, finrank_top, mul_zero, add_zero]
    · push Not at hzero
      rcases hzero with ⟨x, y0, hxy0⟩
      let y : V := (B x y0)⁻¹ • y0
      have hxy : B x y = 1 := by simp [y, inv_mul_cancel₀ hxy0]
      have hyx : B y x = -1 := by rw [alt_skew B hB x y, hxy]
      let W : Submodule ℂ V :=
        { carrier := {v | B x v = 0 ∧ B y v = 0}
          add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
          zero_mem' := ⟨by simp, by simp⟩
          smul_mem' := fun c v ⟨hv1, hv2⟩ => ⟨by simp [hv1], by simp [hv2]⟩ }
      let H : Submodule ℂ V := Submodule.span ℂ ({x, y} : Set V)
      have hdisj : Disjoint H W := by
        rw [Submodule.disjoint_def]
        intro v hvH hvW
        rw [Submodule.mem_span_pair] at hvH
        rcases hvH with ⟨a, b, rfl⟩
        rcases hvW with ⟨h1, h2⟩
        simp only [map_add, map_smul, smul_eq_mul, hB, hxy, hyx, mul_zero, mul_one,
          zero_add, add_zero] at h1 h2
        have ha : a = 0 := by linear_combination -h2
        rw [ha, h1, zero_smul, zero_smul, add_zero]
      have hsup : H ⊔ W = ⊤ := by
        rw [eq_top_iff]
        intro v _
        let w : V := v + (B y v) • x - (B x v) • y
        have hw : w ∈ W := by
          refine ⟨?_, ?_⟩
          · simp [w, hB, hxy]
          · simp [w, hB, hyx]
        have hh : (-(B y v) • x + (B x v) • y) ∈ H := by
          rw [Submodule.mem_span_pair]
          exact ⟨-(B y v), B x v, rfl⟩
        have hdecomp : (-(B y v) • x + (B x v) • y) + w = v := by
          simp [w]
        rw [← hdecomp]
        exact Submodule.add_mem_sup hh hw
      have hli : LinearIndependent ℂ ![x, y] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have h1 : B x (g 0 • x + g 1 • y) = 0 := by rw [hg, map_zero]
        have h2 : B y (g 0 • x + g 1 • y) = 0 := by rw [hg, map_zero]
        simp only [map_add, map_smul, smul_eq_mul, hB, hxy, hyx, mul_zero, mul_one,
          zero_add, add_zero] at h1 h2
        intro i
        fin_cases i
        · change g 0 = 0
          linear_combination -h2
        · exact h1
      have hHrank : Module.finrank ℂ H = 2 := by
        have hrange : Set.range ![x, y] = ({x, y} : Set V) := by
          ext z
          simp
          tauto
        have hH : H = Submodule.span ℂ (Set.range ![x, y]) := by rw [hrange]
        rw [hH, finrank_span_eq_card hli, Fintype.card_fin]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq H W
      rw [hsup, finrank_top, hdisj.eq_bot, finrank_bot, add_zero, hHrank] at hsum
      let BW : W →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
        LinearMap.mk₂ ℂ (fun u w : W => B u.1 w.1)
          (fun u1 u2 w => by simp)
          (fun c u w => by simp)
          (fun u w1 w2 => by simp)
          (fun c u w => by simp)
      have hker_eq : Module.finrank ℂ (altKer B) = Module.finrank ℂ (altKer BW) := by
        refine LinearEquiv.finrank_eq
          { toFun := fun v =>
              ⟨⟨v.1, ⟨by rw [alt_skew B hB v.1 x, v.2 x, neg_zero],
                      by rw [alt_skew B hB v.1 y, v.2 y, neg_zero]⟩⟩,
               fun w => v.2 w.1⟩
            invFun := fun v =>
              ⟨v.1.1, fun z => by
                let w : V := z + (B y z) • x - (B x z) • y
                have hw : w ∈ W := ⟨by simp [w, hB, hxy], by simp [w, hB, hyx]⟩
                have hz : z = (-(B y z) • x + (B x z) • y) + w := by
                  simp [w]
                have hvx : B v.1.1 x = 0 := by rw [alt_skew B hB x v.1.1, v.1.2.1, neg_zero]
                have hvy : B v.1.1 y = 0 := by rw [alt_skew B hB y v.1.1, v.1.2.2, neg_zero]
                have hvw : B v.1.1 w = 0 := v.2 ⟨w, hw⟩
                rw [hz]
                simp [hvx, hvy, hvw]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      obtain ⟨k, hk⟩ := ih (Module.finrank ℂ W) (by omega) BW (fun w => hB w.1) rfl
      refine ⟨k + 1, ?_⟩
      rw [hker_eq]
      omega

lemma skew6_finrank_ker_ge_two (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : Mᵀ = -M)
    (hdet : M.det = 0) : 2 ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
  let B : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u w => dotProduct u (M.mulVec w))
      (fun u1 u2 w => by simp [add_dotProduct])
      (fun c u w => by simp [smul_dotProduct])
      (fun u w1 w2 => by simp [mulVec_add, dotProduct_add])
      (fun c u w => by simp [mulVec_smul, dotProduct_smul])
  have hBalt : ∀ v, B v v = 0 := fun v => skew_dotProduct_self M hM v
  have hker_eq : altKer B = LinearMap.ker M.mulVecLin := by
    ext v
    simp only [altKer, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, LinearMap.mem_ker, mulVecLin_apply, B, LinearMap.mk₂_apply]
    constructor
    · intro hv
      ext i
      have h := hv (Pi.single i 1)
      rw [skew_dotProduct_swap M hM v (Pi.single i 1)] at h
      have h' : dotProduct (Pi.single i (1 : ℂ)) (M.mulVec v) = 0 := neg_eq_zero.mp h
      simpa [dotProduct, Pi.single_apply] using h'
    · intro hv w
      rw [skew_dotProduct_swap M hM v w, hv, dotProduct_zero, neg_zero]
  obtain ⟨k, hk⟩ := alt_finrank_parity 6 B hBalt (by simp)
  rw [hker_eq] at hk
  have hfin6 : Module.finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  rw [hfin6] at hk
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    refine ⟨⟨v, by simpa using hv_zero⟩, ?_⟩
    intro h
    exact hv_ne (congr_arg Subtype.val h)
  omega

/-! ### Section 3: 4x4 and 6x6 Pfaffians and det(M) = Pf(M)^2 -/

def pf4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

def pf6 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) : R :=
  M 0 1 * (M 2 3 * M 4 5 - M 2 4 * M 3 5 + M 2 5 * M 3 4)
  - M 0 2 * (M 1 3 * M 4 5 - M 1 4 * M 3 5 + M 1 5 * M 3 4)
  + M 0 3 * (M 1 2 * M 4 5 - M 1 4 * M 2 5 + M 1 5 * M 2 4)
  - M 0 4 * (M 1 2 * M 3 5 - M 1 3 * M 2 5 + M 1 5 * M 2 3)
  + M 0 5 * (M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3)

lemma pf6_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 6) (Fin 6) R) : f (pf6 M) = pf6 (M.map f) := by
  simp [pf6]

lemma det_eq_pf4_sq (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : Mᵀ = -M) :
    M.det = (pf4 M) ^ 2 := by
  have hd0 := skew_diag M hM 0
  have hd1 := skew_diag M hM 1
  have hd2 := skew_diag M hM 2
  have hd3 := skew_diag M hM 3
  have h10 := skew_entry M hM 0 1
  have h20 := skew_entry M hM 0 2
  have h30 := skew_entry M hM 0 3
  have h21 := skew_entry M hM 1 2
  have h31 := skew_entry M hM 1 3
  have h32 := skew_entry M hM 2 3
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply]
  have hs00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have hs01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have hs02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have hs20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have hs21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have hs22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have hs30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have hs31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have hs32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hsc0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hsc1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hsc2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32,
    hsc0, hsc1, hsc2, hv0, hv1, hv2, hv3]
  simp only [hd0, hd1, hd2, hd3, h10, h20, h30, h21, h31, h32, pf4]
  ring

lemma det_eq_pf6_sq_of_ne_zero (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : Mᵀ = -M)
    (ha : M 0 1 ≠ 0) : M.det = (pf6 M) ^ 2 := by
  set a : ℂ := M 0 1
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; -a, 0]
  let B : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of fun i j => M (e (Sum.inl i)) (e (Sum.inr j))
  let C : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun i j => M (e (Sum.inr i)) (e (Sum.inl j))
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => M (e (Sum.inr i)) (e (Sum.inr j))
  have hblk : M.submatrix e e = Matrix.fromBlocks A B C D := by
    have h10 := skew_entry M hM 0 1
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [A, a, e, finSumFinEquiv, skew_diag M hM, h10]
    · rfl
    · rfl
    · rfl
  let Ainv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -a⁻¹; a⁻¹, 0]
  have hAinv : Ainv * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two, ha]
  let _ : Invertible A := invertibleOfLeftInverse A Ainv hAinv
  have hdet_eq : M.det = A.det * (D - C * ⅟A * B).det := by
    rw [← Matrix.det_submatrix_equiv_self e M, hblk, Matrix.det_fromBlocks₁₁]
  have hAdet : A.det = a ^ 2 := by
    simp [A, Matrix.det_fin_two]
    ring
  let T : Matrix (Fin 4) (Fin 4) ℂ := a • (D - C * ⅟A * B)
  have hTdet : T.det = a ^ 4 * (D - C * ⅟A * B).det := by
    simp [T]
  have hT_entry : ∀ i j : Fin 4,
      T i j = a * M (e (Sum.inr i)) (e (Sum.inr j))
        + M 1 (e (Sum.inr i)) * M 0 (e (Sum.inr j))
        - M 0 (e (Sum.inr i)) * M 1 (e (Sum.inr j)) := by
    intro i j
    have hinv_eq : ⅟A = Ainv := rfl
    simp only [T, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hinv_eq, Matrix.mul_apply,
      Fin.sum_univ_two, Ainv, B, C, D, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hb0 : e (Sum.inl (0 : Fin 2)) = (0 : Fin 6) := rfl
    have hb1 : e (Sum.inl (1 : Fin 2)) = (1 : Fin 6) := rfl
    have hc0 : M (e (Sum.inr i)) (e (Sum.inl 0)) = -M 0 (e (Sum.inr i)) := by
      rw [hb0]
      exact skew_entry M hM 0 (e (Sum.inr i))
    have hc1 : M (e (Sum.inr i)) (e (Sum.inl 1)) = -M 1 (e (Sum.inr i)) := by
      rw [hb1]
      exact skew_entry M hM 1 (e (Sum.inr i))
    rw [hc0, hc1, hb0, hb1]
    field_simp [ha]
    ring
  have hTskew : Tᵀ = -T := by
    ext i j
    simp only [transpose_apply, Matrix.neg_apply, hT_entry]
    rw [skew_entry M hM (e (Sum.inr i)) (e (Sum.inr j))]
    ring
  have hTpf : T.det = (pf4 T) ^ 2 := det_eq_pf4_sq T hTskew
  have hpf4_eq : pf4 T = a * pf6 M := by
    unfold pf4 pf6
    rw [hT_entry 0 1, hT_entry 2 3, hT_entry 0 2, hT_entry 1 3, hT_entry 0 3, hT_entry 1 2]
    change (a * M 2 3 + M 1 2 * M 0 3 - M 0 2 * M 1 3) *
        (a * M 4 5 + M 1 4 * M 0 5 - M 0 4 * M 1 5) -
        (a * M 2 4 + M 1 2 * M 0 4 - M 0 2 * M 1 4) *
        (a * M 3 5 + M 1 3 * M 0 5 - M 0 3 * M 1 5) +
        (a * M 2 5 + M 1 2 * M 0 5 - M 0 2 * M 1 5) *
        (a * M 3 4 + M 1 3 * M 0 4 - M 0 3 * M 1 4) =
      a * (a * (M 2 3 * M 4 5 - M 2 4 * M 3 5 + M 2 5 * M 3 4) -
        M 0 2 * (M 1 3 * M 4 5 - M 1 4 * M 3 5 + M 1 5 * M 3 4) +
        M 0 3 * (M 1 2 * M 4 5 - M 1 4 * M 2 5 + M 1 5 * M 2 4) -
        M 0 4 * (M 1 2 * M 3 5 - M 1 3 * M 2 5 + M 1 5 * M 2 3) +
        M 0 5 * (M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3))
    ring
  have hmul : a ^ 2 * M.det = a ^ 2 * (pf6 M) ^ 2 := by
    calc a ^ 2 * M.det
        = a ^ 4 * (D - C * ⅟A * B).det := by rw [hdet_eq, hAdet]; ring
      _ = T.det := hTdet.symm
      _ = (pf4 T) ^ 2 := hTpf
      _ = (a * pf6 M) ^ 2 := by rw [hpf4_eq]
      _ = a ^ 2 * (pf6 M) ^ 2 := by ring
  exact mul_left_cancel₀ (pow_ne_zero 2 ha) hmul

lemma det_eq_pf6_sq (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : Mᵀ = -M) :
    M.det = (pf6 M) ^ 2 := by
  by_cases ha : M 0 1 ≠ 0
  · exact det_eq_pf6_sq_of_ne_zero M hM ha
  · push Not at ha
    let E : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    have hE : Eᵀ = -E := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E]
    let seq : ℕ → Matrix (Fin 6) (Fin 6) ℂ := fun k => M + ((k : ℂ) + 1)⁻¹ • E
    have hseq_eq : ∀ k : ℕ, (seq k).det = (pf6 (seq k)) ^ 2 := by
      intro k
      apply det_eq_pf6_sq_of_ne_zero
      · ext i j
        simp only [seq, transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul]
        rw [skew_entry M hM i j, skew_entry E hE i j]
        ring
      · simp only [seq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ha, zero_add,
          E, of_apply, and_self, ite_true, mul_one]
        have hnz : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact inv_ne_zero hnz
    have hinv_zero : Tendsto (fun k : ℕ => ((k : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k => by simp [one_div])
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hc
    have hseq_lim : Tendsto seq atTop (𝓝 M) := by
      have h1 : Tendsto (fun k : ℕ => M + ((k : ℂ) + 1)⁻¹ • E) atTop (𝓝 (M + (0 : ℂ) • E)) :=
        tendsto_const_nhds.add (hinv_zero.smul tendsto_const_nhds)
      simpa [seq] using h1
    have hdet_cont : Continuous (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) :=
      continuous_id.matrix_det
    have hdet_lim : Tendsto (fun k => (seq k).det) atTop (𝓝 M.det) :=
      (hdet_cont.tendsto M).comp hseq_lim
    have hpf_cont : Continuous (fun X : Matrix (Fin 6) (Fin 6) ℂ => (pf6 X) ^ 2) := by
      unfold pf6
      fun_prop
    have hpf_lim : Tendsto (fun k => (pf6 (seq k)) ^ 2) atTop (𝓝 ((pf6 M) ^ 2)) :=
      (hpf_cont.tendsto M).comp hseq_lim
    have hpf_lim' : Tendsto (fun k => (seq k).det) atTop (𝓝 ((pf6 M) ^ 2)) :=
      hpf_lim.congr (fun k => (hseq_eq k).symm)
    exact tendsto_nhds_unique hdet_lim hpf_lim'

/-! ### Section 4: Solving three bilinear equations on ℂ² -/

def rot2 (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![v 1, -v 0]

def J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma J2_mulVec (v : Fin 2 → ℂ) : J2.mulVec v = rot2 v := by
  ext i
  fin_cases i <;> simp [J2, rot2, mulVec, dotProduct, Fin.sum_univ_two]

lemma dotProduct_rot2 (v : Fin 2 → ℂ) : dotProduct (rot2 v) v = 0 := by
  simp [dotProduct, rot2, Fin.sum_univ_two]
  ring

lemma rot2_eq_zero_iff (v : Fin 2 → ℂ) : rot2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    fin_cases i
    · have h1 := congr_fun h 1
      simpa [rot2] using h1
    · have h0 := congr_fun h 0
      simpa [rot2] using h0
  · rintro rfl
    ext i
    fin_cases i <;> simp [rot2]

lemma exists_ne_zero_dotProduct_eq_zero (y : Fin 2 → ℂ) :
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ dotProduct y x = 0 := by
  by_cases hy : y = 0
  · refine ⟨![1, 0], ?_, by simp [hy]⟩
    intro h
    have := congr_fun h 0
    simp at this
  · refine ⟨rot2 y, mt (rot2_eq_zero_iff y).mp hy, ?_⟩
    rw [dotProduct_comm]
    exact dotProduct_rot2 y

lemma dotProduct_mulVec_fin2 (B : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    dotProduct u (B.mulVec v) = dotProduct (Bᵀ.mulVec u) v := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

lemma exists_eigenvector_fin2 (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ μ : ℂ, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ T.mulVec v = μ • v := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((T 0 0 - T 1 1) ^ 2 + 4 * T 0 1 * T 1 0)
  let μ : ℂ := (T 0 0 + T 1 1 + s) / 2
  let M : Matrix (Fin 2) (Fin 2) ℂ := T - μ • 1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    have h00 : M 0 0 = T 0 0 - μ := by simp [M]
    have h11 : M 1 1 = T 1 1 - μ := by simp [M]
    have h01 : M 0 1 = T 0 1 := by simp [M]
    have h10 : M 1 0 = T 1 0 := by simp [M]
    rw [h00, h11, h01, h10]
    dsimp only [μ]
    linear_combination -hs / 4
  have hsol : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.mulVec v = 0 := by
    by_cases h0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
    · refine ⟨![-M 0 1, M 0 0], ?_, ?_⟩
      · intro hv
        rcases h0 with h00 | h01
        · exact h00 (by simpa using congr_fun hv 1)
        · exact h01 (by simpa using neg_eq_zero.mp (congr_fun hv 0))
      · ext i
        fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          ring
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination hdet
    · push Not at h0
      by_cases h1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
      · refine ⟨![-M 1 1, M 1 0], ?_, ?_⟩
        · intro hv
          rcases h1 with h10 | h11
          · exact h10 (by simpa using congr_fun hv 1)
          · exact h11 (by simpa using neg_eq_zero.mp (congr_fun hv 0))
        · ext i
          fin_cases i
          · simp [mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
          · simp [mulVec, dotProduct, Fin.sum_univ_two]
            ring
      · push Not at h1
        refine ⟨![1, 0], ?_, ?_⟩
        · intro hv
          have := congr_fun hv 0
          simp at this
        · ext i
          fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
  rcases hsol with ⟨v, hv_ne, hv_ker⟩
  refine ⟨μ, v, hv_ne, ?_⟩
  have hsub : T.mulVec v - μ • v = 0 := by
    rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec] at hv_ker
    exact hv_ker
  exact sub_eq_zero.mp hsub

lemma solve_three_bilinear_fin2 (B01 B12 B20 : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ x0 x1 x2 : Fin 2 → ℂ,
      x0 ≠ 0 ∧ x1 ≠ 0 ∧ x2 ≠ 0 ∧
      dotProduct x0 (B01.mulVec x1) = 0 ∧
      dotProduct x1 (B12.mulVec x2) = 0 ∧
      dotProduct x2 (B20.mulVec x0) = 0 := by
  by_cases h01 : ∃ x1 : Fin 2 → ℂ, x1 ≠ 0 ∧ B01.mulVec x1 = 0
  · rcases h01 with ⟨x1, hx1, hB01⟩
    obtain ⟨x2, hx2, h12⟩ := exists_ne_zero_dotProduct_eq_zero (B12ᵀ.mulVec x1)
    obtain ⟨x0, hx0, h20⟩ := exists_ne_zero_dotProduct_eq_zero (B20ᵀ.mulVec x2)
    refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_, ?_, ?_⟩
    · simp [hB01]
    · rwa [dotProduct_mulVec_fin2]
    · rwa [dotProduct_mulVec_fin2]
  · by_cases h12 : ∃ x2 : Fin 2 → ℂ, x2 ≠ 0 ∧ B12.mulVec x2 = 0
    · rcases h12 with ⟨x2, hx2, hB12⟩
      obtain ⟨x0, hx0, h20⟩ := exists_ne_zero_dotProduct_eq_zero (B20ᵀ.mulVec x2)
      obtain ⟨x1, hx1, h01'⟩ := exists_ne_zero_dotProduct_eq_zero (B01ᵀ.mulVec x0)
      refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_, ?_, ?_⟩
      · rwa [dotProduct_mulVec_fin2]
      · simp [hB12]
      · rwa [dotProduct_mulVec_fin2]
    · by_cases h20 : ∃ x0 : Fin 2 → ℂ, x0 ≠ 0 ∧ B20.mulVec x0 = 0
      · rcases h20 with ⟨x0, hx0, hB20⟩
        obtain ⟨x1, hx1, h01'⟩ := exists_ne_zero_dotProduct_eq_zero (B01ᵀ.mulVec x0)
        obtain ⟨x2, hx2, h12'⟩ := exists_ne_zero_dotProduct_eq_zero (B12ᵀ.mulVec x1)
        refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_, ?_, ?_⟩
        · rwa [dotProduct_mulVec_fin2]
        · rwa [dotProduct_mulVec_fin2]
        · simp [hB20]
      · push Not at h01 h12 h20
        let T : Matrix (Fin 2) (Fin 2) ℂ := (J2 * B01) * (J2 * B12) * (J2 * B20)
        obtain ⟨μ, x0, hx0, hTx0⟩ := exists_eigenvector_fin2 T
        let x2 : Fin 2 → ℂ := rot2 (B20.mulVec x0)
        have hx2 : x2 ≠ 0 := mt (rot2_eq_zero_iff _).mp (h20 x0 hx0)
        let x1 : Fin 2 → ℂ := rot2 (B12.mulVec x2)
        have hx1 : x1 ≠ 0 := mt (rot2_eq_zero_iff _).mp (h12 x2 hx2)
        have hcycle : rot2 (B01.mulVec x1) = μ • x0 := by
          calc rot2 (B01.mulVec x1)
              = J2.mulVec (B01.mulVec (J2.mulVec (B12.mulVec (J2.mulVec (B20.mulVec x0))))) := by
                  dsimp only [x1, x2]
                  rw [← J2_mulVec, ← J2_mulVec, ← J2_mulVec]
            _ = T.mulVec x0 := by
                  simp only [T, mulVec_mulVec, Matrix.mul_assoc]
            _ = μ • x0 := hTx0
        have hμ : μ ≠ 0 := by
          intro hμ0
          rw [hμ0, zero_smul] at hcycle
          exact h01 x1 hx1 ((rot2_eq_zero_iff _).mp hcycle)
        refine ⟨x0, x1, x2, hx0, hx1, hx2, ?_, ?_, ?_⟩
        · have hmul : μ * dotProduct x0 (B01.mulVec x1) = 0 := by
            calc μ * dotProduct x0 (B01.mulVec x1)
                = dotProduct (μ • x0) (B01.mulVec x1) := by simp [smul_dotProduct]
              _ = dotProduct (rot2 (B01.mulVec x1)) (B01.mulVec x1) := by rw [hcycle]
              _ = 0 := dotProduct_rot2 _
          exact (mul_eq_zero.mp hmul).resolve_left hμ
        · exact dotProduct_rot2 _
        · exact dotProduct_rot2 _

/-! ### Section 5: Cubic Pfaffian pencil and discriminant -/

def cubicDisc {R : Type*} [CommRing R] (c3 c2 c1 c0 : R) : R :=
  18 * c3 * c2 * c1 * c0 - 4 * c2 ^ 3 * c0 + c2 ^ 2 * c1 ^ 2 -
    4 * c3 * c1 ^ 3 - 27 * c3 ^ 2 * c0 ^ 2

noncomputable def pencilPoly {R : Type*} [CommRing R] (A0 A1 : Matrix (Fin 6) (Fin 6) R) : R[X] :=
  pf6 (Matrix.of fun i j => C (A0 i j) * X + C (A1 i j))

lemma pencilPoly_eval (A0 A1 : Matrix (Fin 6) (Fin 6) ℂ) (x : ℂ) :
    (pencilPoly A0 A1).eval x = pf6 (x • A0 + A1) := by
  change Polynomial.evalRingHom x (pf6 _) = _
  rw [pf6_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, of_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma pencilPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A0 A1 : Matrix (Fin 6) (Fin 6) R) :
    (pencilPoly A0 A1).map f = pencilPoly (A0.map f) (A1.map f) := by
  change Polynomial.mapRingHom f (pf6 _) = _
  rw [pf6_map]
  congr 1
  ext i j
  simp

lemma natDegree_lin_le {R : Type*} [CommRing R] (a b : R) :
    (C a * X + C b).natDegree ≤ 1 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
  exact le_trans natDegree_mul_le (by simp [natDegree_X_le])

lemma natDegree_lin_triple_le {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ a₃ b₃ : R) :
    ((C a₁ * X + C b₁) * ((C a₂ * X + C b₂) * (C a₃ * X + C b₃))).natDegree ≤ 3 := by
  refine le_trans natDegree_mul_le ?_
  have h1 := natDegree_lin_le a₁ b₁
  have h23 : ((C a₂ * X + C b₂) * (C a₃ * X + C b₃)).natDegree ≤ 2 := by
    refine le_trans natDegree_mul_le ?_
    have h2 := natDegree_lin_le a₂ b₂
    have h3 := natDegree_lin_le a₃ b₃
    omega
  omega

lemma coeff3_lin_mul {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ a₃ b₃ : R) :
    ((C a₁ * X + C b₁) * ((C a₂ * X + C b₂) * (C a₃ * X + C b₃))).coeff 3 =
      a₁ * (a₂ * a₃) := by
  have h : (C a₁ * X + C b₁) * ((C a₂ * X + C b₂) * (C a₃ * X + C b₃)) =
      C (a₁ * (a₂ * a₃)) * X ^ 3 +
      C (a₁ * (a₂ * b₃ + b₂ * a₃) + b₁ * (a₂ * a₃)) * X ^ 2 +
      C (a₁ * (b₂ * b₃) + b₁ * (a₂ * b₃ + b₂ * a₃)) * X +
      C (b₁ * (b₂ * b₃)) := by
    simp only [map_add, map_mul]
    ring
  rw [h]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp

lemma coeff3_block {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ : R) :
    ((C a₁ * X + C b₁) * ((C a₂ * X + C b₂) * (C a₃ * X + C b₃) -
      (C a₄ * X + C b₄) * (C a₅ * X + C b₅) +
      (C a₆ * X + C b₆) * (C a₇ * X + C b₇))).coeff 3 =
      a₁ * (a₂ * a₃ - a₄ * a₅ + a₆ * a₇) := by
  rw [mul_add, mul_sub, coeff_add, coeff_sub, coeff3_lin_mul, coeff3_lin_mul, coeff3_lin_mul]
  ring

lemma pencilPoly_natDegree_le {R : Type*} [CommRing R] (A0 A1 : Matrix (Fin 6) (Fin 6) R) :
    (pencilPoly A0 A1).natDegree ≤ 3 := by
  unfold pencilPoly pf6
  simp only [of_apply]
  have hsub : ∀ p q : R[X], p.natDegree ≤ 3 → q.natDegree ≤ 3 → (p - q).natDegree ≤ 3 :=
    fun p q hp hq => le_trans (natDegree_sub_le _ _) (max_le hp hq)
  have hadd : ∀ p q : R[X], p.natDegree ≤ 3 → q.natDegree ≤ 3 → (p + q).natDegree ≤ 3 :=
    fun p q hp hq => le_trans (natDegree_add_le _ _) (max_le hp hq)
  have hblock : ∀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇ : R,
      ((C a₁ * X + C b₁) * ((C a₂ * X + C b₂) * (C a₃ * X + C b₃) -
        (C a₄ * X + C b₄) * (C a₅ * X + C b₅) +
        (C a₆ * X + C b₆) * (C a₇ * X + C b₇))).natDegree ≤ 3 := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ a₇ b₇
    rw [mul_add, mul_sub]
    exact hadd _ _ (hsub _ _ (natDegree_lin_triple_le _ _ _ _ _ _)
      (natDegree_lin_triple_le _ _ _ _ _ _)) (natDegree_lin_triple_le _ _ _ _ _ _)
  exact hadd _ _ (hsub _ _ (hadd _ _ (hsub _ _ (hblock ..) (hblock ..)) (hblock ..))
    (hblock ..)) (hblock ..)

lemma pencilPoly_coeff_three {R : Type*} [CommRing R] (A0 A1 : Matrix (Fin 6) (Fin 6) R) :
    (pencilPoly A0 A1).coeff 3 = pf6 A0 := by
  unfold pencilPoly pf6
  simp only [of_apply, coeff_add, coeff_sub, coeff3_block]

lemma eq_cubic_of_natDegree_le_three (p : ℂ[X]) (hp : p.natDegree ≤ 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext k
  match k with
  | 0 => simp [coeff_X_pow]
  | 1 => simp [coeff_X_pow]
  | 2 => simp [coeff_X_pow]
  | 3 => simp [coeff_X_pow]
  | n + 4 =>
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 4)]
    simp

lemma cubic_distinct_roots (p : ℂ[X]) (hdeg : p.natDegree ≤ 3)
    (hc3 : p.coeff 3 ≠ 0)
    (hdisc : cubicDisc (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) ≠ 0) :
    ∃ r : Fin 3 → ℂ, Function.Injective r ∧ ∀ k, p.eval (r k) = 0 := by
  have hp_deg : p.natDegree = 3 := by
    refine le_antisymm hdeg ?_
    exact le_natDegree_of_ne_zero hc3
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hc3
    exact hc3 rfl
  have hdeg_ne : p.degree ≠ 0 := by
    rw [degree_eq_natDegree hp_ne, hp_deg]
    decide
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root p hdeg_ne
  obtain ⟨q1, hq1⟩ := dvd_iff_isRoot.mpr hr0
  have hq1_ne : q1 ≠ 0 := fun h => hp_ne (by simp [hq1, h])
  have hq1_deg : q1.natDegree = 2 := by
    have h := natDegree_mul (X_sub_C_ne_zero r0) hq1_ne
    rw [← hq1, hp_deg, natDegree_X_sub_C] at h
    omega
  have hq1_deg_ne : q1.degree ≠ 0 := by
    rw [degree_eq_natDegree hq1_ne, hq1_deg]
    decide
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root q1 hq1_deg_ne
  obtain ⟨q2, hq2⟩ := dvd_iff_isRoot.mpr hr1
  have hq2_ne : q2 ≠ 0 := fun h => hq1_ne (by simp [hq2, h])
  have hq2_deg : q2.natDegree = 1 := by
    have h := natDegree_mul (X_sub_C_ne_zero r1) hq2_ne
    rw [← hq2, hq1_deg, natDegree_X_sub_C] at h
    omega
  have hq2_deg_ne : q2.degree ≠ 0 := by
    rw [degree_eq_natDegree hq2_ne, hq2_deg]
    decide
  obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_root q2 hq2_deg_ne
  obtain ⟨q3, hq3⟩ := dvd_iff_isRoot.mpr hr2
  have hq3_ne : q3 ≠ 0 := fun h => hq2_ne (by simp [hq3, h])
  have hq3_deg : q3.natDegree = 0 := by
    have h := natDegree_mul (X_sub_C_ne_zero r2) hq3_ne
    rw [← hq3, hq2_deg, natDegree_X_sub_C] at h
    omega
  have hq3_eq : q3 = C (q3.coeff 0) := eq_C_of_natDegree_eq_zero hq3_deg
  set a : ℂ := q3.coeff 0
  have hp_fact : p = C a * ((X - C r0) * (X - C r1) * (X - C r2)) := by
    rw [hq1, hq2, hq3, hq3_eq]
    ring
  have hp_exp : p = C a * X ^ 3 + C (-a * (r0 + r1 + r2)) * X ^ 2 +
      C (a * (r0 * r1 + r0 * r2 + r1 * r2)) * X + C (-a * r0 * r1 * r2) := by
    rw [hp_fact]
    simp only [map_add, map_mul, map_neg]
    ring
  have hc3_eq : p.coeff 3 = a := by
    rw [hp_exp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc2_eq : p.coeff 2 = -a * (r0 + r1 + r2) := by
    rw [hp_exp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc1_eq : p.coeff 1 = a * (r0 * r1 + r0 * r2 + r1 * r2) := by
    rw [hp_exp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc0_eq : p.coeff 0 = -a * r0 * r1 * r2 := by
    rw [hp_exp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hD : cubicDisc (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) =
      a ^ 4 * (r0 - r1) ^ 2 * (r0 - r2) ^ 2 * (r1 - r2) ^ 2 := by
    rw [hc3_eq, hc2_eq, hc1_eq, hc0_eq]
    unfold cubicDisc
    ring
  rw [hD] at hdisc
  have h01 : r0 ≠ r1 := fun h => hdisc (by simp [h])
  have h02 : r0 ≠ r2 := fun h => hdisc (by simp [h])
  have h12 : r1 ≠ r2 := fun h => hdisc (by simp [h])
  refine ⟨![r0, r1, r2], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro k
    fin_cases k <;> simp [hp_fact]

/-! ### Section 6: Hermitian inner product and 3-vector Gram-Schmidt -/

def hInner (x y : Fin 6 → ℂ) : ℂ := ∑ j : Fin 6, star (x j) * y j

noncomputable def hNormSq (x : Fin 6 → ℂ) : ℝ := ∑ j : Fin 6, ‖x j‖ ^ 2

lemma hInner_self (x : Fin 6 → ℂ) : hInner x x = (hNormSq x : ℂ) := by
  unfold hInner hNormSq
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma hInner_add_right (x y z : Fin 6 → ℂ) :
    hInner x (y + z) = hInner x y + hInner x z := by
  simp [hInner, mul_add, Finset.sum_add_distrib]

lemma hInner_sub_right (x y z : Fin 6 → ℂ) :
    hInner x (y - z) = hInner x y - hInner x z := by
  simp [hInner, mul_sub, Finset.sum_sub_distrib]

lemma hInner_smul_right (c : ℂ) (x y : Fin 6 → ℂ) :
    hInner x (c • y) = c * hInner x y := by
  simp only [hInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma hInner_smul_left (c : ℂ) (x y : Fin 6 → ℂ) :
    hInner (c • x) y = star c * hInner x y := by
  simp only [hInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma hInner_conj_symm (x y : Fin 6 → ℂ) :
    hInner y x = star (hInner x y) := by
  simp only [hInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma hNormSq_pos {x : Fin 6 → ℂ} (hx : x ≠ 0) : 0 < hNormSq x := by
  have hnn : 0 ≤ hNormSq x := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro h0
  apply hx
  ext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖x k‖)).mp h0.symm
    j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

noncomputable def hNormalize (x : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ((Real.sqrt (hNormSq x) : ℂ)⁻¹) • x

lemma hInner_normalize_self {x : Fin 6 → ℂ} (hx : x ≠ 0) :
    hInner (hNormalize x) (hNormalize x) = 1 := by
  have hpos : 0 < hNormSq x := hNormSq_pos hx
  have hr : 0 < Real.sqrt (hNormSq x) := Real.sqrt_pos.mpr hpos
  unfold hNormalize
  rw [hInner_smul_left, hInner_smul_right, hInner_self]
  have hstar : star ((Real.sqrt (hNormSq x) : ℂ)⁻¹) = (Real.sqrt (hNormSq x) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hstar]
  have hsq : (Real.sqrt (hNormSq x) : ℂ) * (Real.sqrt (hNormSq x) : ℂ) = (hNormSq x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
  have hrC : (Real.sqrt (hNormSq x) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← hsq]
  field_simp [hrC]

def IsOrthonormal3 (u : Fin 3 → Fin 6 → ℂ) : Prop :=
  ∀ a b : Fin 3, hInner (u a) (u b) = if a = b then 1 else 0

lemma isOrthonormal3_linearIndependent {u : Fin 3 → Fin 6 → ℂ} (hu : IsOrthonormal3 u) :
    LinearIndependent ℂ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have h := congr_arg (hInner (u b)) hc
  have hsum : hInner (u b) (∑ a : Fin 3, c a • u a) = c b := by
    calc hInner (u b) (∑ a : Fin 3, c a • u a)
        = ∑ a : Fin 3, c a * hInner (u b) (u a) := by
            simp only [hInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin 3, c a * (if b = a then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hu b a]
      _ = c b := by simp
  rw [hsum] at h
  simpa [hInner] using h

lemma gramSchmidt3 {v : Fin 3 → Fin 6 → ℂ} (hv : LinearIndependent ℂ v) :
    ∃ u : Fin 3 → Fin 6 → ℂ, IsOrthonormal3 u ∧
      ∀ a, u a ∈ Submodule.span ℂ (Set.range v) := by
  have hv0 : v 0 ≠ 0 := hv.ne_zero 0
  let r0 : ℂ := (Real.sqrt (hNormSq (v 0)) : ℂ)⁻¹
  let u0 : Fin 6 → ℂ := hNormalize (v 0)
  have hu00 : hInner u0 u0 = 1 := hInner_normalize_self hv0
  have hu0_eq : u0 = r0 • v 0 := rfl
  let w1 : Fin 6 → ℂ := v 1 - hInner u0 (v 1) • u0
  have hw1_ne : w1 ≠ 0 := by
    intro hw
    have hcomb : (-(hInner u0 (v 1) * r0)) • v 0 + (1 : ℂ) • v 1 + (0 : ℂ) • v 2 = 0 := by
      simpa [w1, hu0_eq, smul_smul, sub_eq_add_neg, add_comm] using hw
    have hsum : ∑ i : Fin 3, (![-(hInner u0 (v 1) * r0), 1, 0] : Fin 3 → ℂ) i • v i = 0 := by
      simpa [Fin.sum_univ_three] using hcomb
    have h1 := Fintype.linearIndependent_iff.mp hv ![-(hInner u0 (v 1) * r0), 1, 0] hsum 1
    simp at h1
  let r1 : ℂ := (Real.sqrt (hNormSq w1) : ℂ)⁻¹
  let u1 : Fin 6 → ℂ := hNormalize w1
  have hu11 : hInner u1 u1 = 1 := hInner_normalize_self hw1_ne
  have hu0w1 : hInner u0 w1 = 0 := by
    simp [w1, hInner_sub_right, hInner_smul_right, hu00]
  have hu01 : hInner u0 u1 = 0 := by
    simp [u1, hNormalize, hInner_smul_right, hu0w1]
  have hu10 : hInner u1 u0 = 0 := by
    rw [hInner_conj_symm, hu01, star_zero]
  have hu1_eq : u1 = (-(r1 * hInner u0 (v 1) * r0)) • v 0 + r1 • v 1 := by
    change r1 • (v 1 - hInner u0 (v 1) • (r0 • v 0)) = _
    rw [smul_sub, smul_smul, smul_smul]
    ext j
    simp
    ring
  let w2 : Fin 6 → ℂ := v 2 - hInner u0 (v 2) • u0 - hInner u1 (v 2) • u1
  have hw2_ne : w2 ≠ 0 := by
    intro hw
    set c0 : ℂ := -(hInner u0 (v 2) * r0) + hInner u1 (v 2) * (r1 * hInner u0 (v 1) * r0)
    set c1 : ℂ := -(hInner u1 (v 2) * r1)
    have hcomb : c0 • v 0 + c1 • v 1 + (1 : ℂ) • v 2 = 0 := by
      have h' : w2 = c0 • v 0 + c1 • v 1 + (1 : ℂ) • v 2 := by
        ext j
        simp only [w2, hu0_eq, hu1_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, c0, c1]
        ring
      rw [← h']
      exact hw
    have hsum : ∑ i : Fin 3, (![c0, c1, 1] : Fin 3 → ℂ) i • v i = 0 := by
      simpa [Fin.sum_univ_three] using hcomb
    have h2 := Fintype.linearIndependent_iff.mp hv ![c0, c1, 1] hsum 2
    simp at h2
  let u2 : Fin 6 → ℂ := hNormalize w2
  have hu22 : hInner u2 u2 = 1 := hInner_normalize_self hw2_ne
  have hu0w2 : hInner u0 w2 = 0 := by
    simp [w2, hInner_sub_right, hInner_smul_right, hu00, hu01]
  have hu1w2 : hInner u1 w2 = 0 := by
    simp [w2, hInner_sub_right, hInner_smul_right, hu10, hu11]
  have hu02 : hInner u0 u2 = 0 := by
    simp [u2, hNormalize, hInner_smul_right, hu0w2]
  have hu20 : hInner u2 u0 = 0 := by
    rw [hInner_conj_symm, hu02, star_zero]
  have hu12 : hInner u1 u2 = 0 := by
    simp [u2, hNormalize, hInner_smul_right, hu1w2]
  have hu21 : hInner u2 u1 = 0 := by
    rw [hInner_conj_symm, hu12, star_zero]
  have hv_mem : ∀ k : Fin 3, v k ∈ Submodule.span ℂ (Set.range v) :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  have hu0_mem : u0 ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.smul_mem _ _ (hv_mem 0)
  have hu1_mem : u1 ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_mem 1) (Submodule.smul_mem _ _ hu0_mem))
  have hu2_mem : u2 ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (hv_mem 2) (Submodule.smul_mem _ _ hu0_mem))
      (Submodule.smul_mem _ _ hu1_mem))
  refine ⟨![u0, u1, u2], ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hu00, hu01, hu02, hu10, hu11, hu12, hu20, hu21, hu22]
  · intro a
    fin_cases a <;> simp [hu0_mem, hu1_mem, hu2_mem]

lemma isotropic_span {M : Matrix (Fin 6) (Fin 6) ℂ} {v : Fin 3 → Fin 6 → ℂ}
    (hiso : ∀ a b : Fin 3, dotProduct (v a) (M.mulVec (v b)) = 0)
    {x y : Fin 6 → ℂ} (hx : x ∈ Submodule.span ℂ (Set.range v))
    (hy : y ∈ Submodule.span ℂ (Set.range v)) :
    dotProduct x (M.mulVec y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨b, rfl⟩
      exact hiso a b
    | zero => simp
    | add y1 y2 _ _ ih1 ih2 => simp [mulVec_add, dotProduct_add, ih1, ih2]
    | smul c y _ ih => simp [mulVec_smul, dotProduct_smul, ih]
  | zero => simp
  | add x1 x2 _ _ ih1 ih2 => simp [add_dotProduct, ih1, ih2]
  | smul c x _ ih => simp [smul_dotProduct, ih]

/-! ### Section 7: Generic case solution -/

lemma exists_two_linIndep_of_finrank_ge_two {S : Submodule ℂ (Fin 6 → ℂ)}
    (hS : 2 ≤ Module.finrank ℂ S) :
    ∃ e0 e1 : Fin 6 → ℂ, e0 ∈ S ∧ e1 ∈ S ∧
      ∀ a b : ℂ, a • e0 + b • e1 = 0 → a = 0 ∧ b = 0 := by
  have hpos : 0 < Module.finrank ℂ S := by omega
  obtain ⟨⟨e0, he0⟩, he0_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have he0_nz : e0 ≠ 0 := fun h => he0_ne (Subtype.ext h)
  let L : Submodule ℂ S := Submodule.span ℂ {⟨e0, he0⟩}
  have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    have h1 : Module.finrank ℂ L = Module.finrank ℂ S := by
      rw [htop, finrank_top]
    have hle : Module.finrank ℂ L ≤ 1 := by
      simpa [L] using finrank_span_le_card ({⟨e0, he0⟩} : Set S)
    omega
  have hnot_top : ∃ x : S, x ∉ L := by
    by_contra hall
    push Not at hall
    exact hL_lt.ne (eq_top_iff.mpr fun x _ => hall x)
  rcases hnot_top with ⟨⟨e1, he1⟩, he1_not⟩
  refine ⟨e0, e1, he0, he1, fun a b hab => ?_⟩
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right he0_nz, hb⟩
  · exfalso
    apply he1_not
    rw [Submodule.mem_span_singleton]
    refine ⟨-(b⁻¹ * a), Subtype.ext ?_⟩
    change (-(b⁻¹ * a)) • e0 = e1
    have h1 : b • e1 = -(a • e0) := eq_neg_of_add_eq_zero_right hab
    have h2 : b⁻¹ • (b • e1) = b⁻¹ • (-(a • e0)) := congr_arg (b⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
    exact h2.symm

lemma generic_case (A0 A1 A2 : Matrix (Fin 6) (Fin 6) ℂ)
    (hA0 : A0ᵀ = -A0) (hA1 : A1ᵀ = -A1) (hA2 : A2ᵀ = -A2)
    (hc3 : (pencilPoly A0 A1).coeff 3 ≠ 0)
    (hdisc : cubicDisc ((pencilPoly A0 A1).coeff 3) ((pencilPoly A0 A1).coeff 2)
      ((pencilPoly A0 A1).coeff 1) ((pencilPoly A0 A1).coeff 0) ≠ 0) :
    ∃ u : Fin 3 → Fin 6 → ℂ, IsOrthonormal3 u ∧
      (∀ a b, dotProduct (u a) (A0.mulVec (u b)) = 0) ∧
      (∀ a b, dotProduct (u a) (A1.mulVec (u b)) = 0) ∧
      (∀ a b, dotProduct (u a) (A2.mulVec (u b)) = 0) := by
  obtain ⟨r, hr_inj, hr_root⟩ :=
    cubic_distinct_roots (pencilPoly A0 A1) (pencilPoly_natDegree_le A0 A1) hc3 hdisc
  have hA0_det : A0.det ≠ 0 := by
    rw [det_eq_pf6_sq A0 hA0, ← pencilPoly_coeff_three A0 A1]
    exact pow_ne_zero 2 hc3
  have hker_rank : ∀ k : Fin 3,
      2 ≤ Module.finrank ℂ (LinearMap.ker (r k • A0 + A1).mulVecLin) := by
    intro k
    have hskew : (r k • A0 + A1)ᵀ = -(r k • A0 + A1) := by
      ext i j
      simp only [transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      rw [skew_entry A0 hA0 i j, skew_entry A1 hA1 i j]
      ring
    have hdet : (r k • A0 + A1).det = 0 := by
      rw [det_eq_pf6_sq _ hskew, ← pencilPoly_eval, hr_root k, zero_pow two_ne_zero]
    exact skew6_finrank_ker_ge_two _ hskew hdet
  have hbasis : ∀ k : Fin 3, ∃ e0 e1 : Fin 6 → ℂ,
      (r k • A0 + A1).mulVec e0 = 0 ∧ (r k • A0 + A1).mulVec e1 = 0 ∧
      ∀ a b : ℂ, a • e0 + b • e1 = 0 → a = 0 ∧ b = 0 := by
    intro k
    obtain ⟨e0, e1, he0, he1, hli⟩ := exists_two_linIndep_of_finrank_ge_two (hker_rank k)
    exact ⟨e0, e1, LinearMap.mem_ker.mp he0, LinearMap.mem_ker.mp he1, hli⟩
  choose e0 e1 he0 he1 hli using hbasis
  let E : Fin 3 → Fin 2 → Fin 6 → ℂ := fun k i => if i = 0 then e0 k else e1 k
  have hE_ker : ∀ k i, (r k • A0 + A1).mulVec (E k i) = 0 := by
    intro k i
    fin_cases i <;> simp [E, he0, he1]
  let B01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => dotProduct (E 0 i) (A2.mulVec (E 1 j))
  let B12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => dotProduct (E 1 i) (A2.mulVec (E 2 j))
  let B20 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => dotProduct (E 2 i) (A2.mulVec (E 0 j))
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, h01, h12, h20⟩ := solve_three_bilinear_fin2 B01 B12 B20
  let xs : Fin 3 → Fin 2 → ℂ := ![x0, x1, x2]
  let v : Fin 3 → Fin 6 → ℂ := fun k => xs k 0 • e0 k + xs k 1 • e1 k
  have hv_ne : ∀ k : Fin 3, v k ≠ 0 := by
    intro k hvk
    have ⟨h0, h1⟩ := hli k (xs k 0) (xs k 1) hvk
    have hxs0 : xs k = 0 := by
      ext i
      fin_cases i <;> simp [h0, h1]
    fin_cases k
    · exact hx0 hxs0
    · exact hx1 hxs0
    · exact hx2 hxs0
  have hv_A1 : ∀ k : Fin 3, A1.mulVec (v k) = (-r k) • A0.mulVec (v k) := by
    intro k
    have hker : (r k • A0 + A1).mulVec (v k) = 0 := by
      simp only [v, mulVec_add, mulVec_smul, he0 k, he1 k, smul_zero, add_zero]
    rw [add_mulVec, Matrix.smul_mulVec] at hker
    have := eq_neg_of_add_eq_zero_right hker
    simpa [neg_smul] using this
  let P : Matrix (Fin 6) (Fin 6) ℂ := A0⁻¹ * A1
  have hPv : ∀ k : Fin 3, P.mulVec (v k) = (-r k) • v k := by
    intro k
    have hinv : A0⁻¹ * A0 = 1 := Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr hA0_det)
    calc P.mulVec (v k)
        = A0⁻¹.mulVec (A1.mulVec (v k)) := by rw [← mulVec_mulVec]
      _ = A0⁻¹.mulVec ((-r k) • A0.mulVec (v k)) := by rw [hv_A1 k]
      _ = (-r k) • (A0⁻¹ * A0).mulVec (v k) := by rw [mulVec_smul, ← mulVec_mulVec]
      _ = (-r k) • v k := by rw [hinv, one_mulVec]
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have h0 : f 0 • v 0 + f 1 • v 1 + f 2 • v 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hf
    have h1 : (-r 0 * f 0) • v 0 + (-r 1 * f 1) • v 1 + (-r 2 * f 2) • v 2 = 0 := by
      have hp := congr_arg P.mulVec h0
      simp only [mulVec_add, mulVec_smul, mulVec_zero, hPv, smul_smul] at hp
      simpa [mul_comm] using hp
    have h2 : (r 0 ^ 2 * f 0) • v 0 + (r 1 ^ 2 * f 1) • v 1 + (r 2 ^ 2 * f 2) • v 2 = 0 := by
      have hp := congr_arg P.mulVec h1
      simp only [mulVec_add, mulVec_smul, mulVec_zero, hPv, smul_smul] at hp
      have hmul : ∀ k : Fin 3, -r k * f k * -r k = r k ^ 2 * f k := fun k => by ring
      rw [hmul 0, hmul 1, hmul 2] at hp
      exact hp
    have helim : ∀ a b : ℂ,
        ((r 0 - a) * (r 0 - b) * f 0) • v 0 +
        ((r 1 - a) * (r 1 - b) * f 1) • v 1 +
        ((r 2 - a) * (r 2 - b) * f 2) • v 2 = 0 := by
      intro a b
      have hcomb : (a * b) • (f 0 • v 0 + f 1 • v 1 + f 2 • v 2) +
          (a + b) • ((-r 0 * f 0) • v 0 + (-r 1 * f 1) • v 1 + (-r 2 * f 2) • v 2) +
          ((r 0 ^ 2 * f 0) • v 0 + (r 1 ^ 2 * f 1) • v 1 + (r 2 ^ 2 * f 2) • v 2) = 0 := by
        rw [h0, h1, h2]
        simp
      rw [← hcomb]
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    intro i
    fin_cases i
    · have hs := helim (r 1) (r 2)
      simp only [sub_self, zero_mul, mul_zero, zero_smul, add_zero] at hs
      have hmul0 := (smul_eq_zero.mp hs).resolve_right (hv_ne 0)
      have h01 : r 0 - r 1 ≠ 0 := sub_ne_zero.mpr (fun h => by exact absurd (hr_inj h) (by decide))
      have h02 : r 0 - r 2 ≠ 0 := sub_ne_zero.mpr (fun h => by exact absurd (hr_inj h) (by decide))
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero h01 h02)
    · have hs := helim (r 0) (r 2)
      simp only [sub_self, zero_mul, mul_zero, zero_smul, zero_add, add_zero] at hs
      have hmul0 := (smul_eq_zero.mp hs).resolve_right (hv_ne 1)
      have h10 : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (fun h => by exact absurd (hr_inj h) (by decide))
      have h12 : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr (fun h => by exact absurd (hr_inj h) (by decide))
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero h10 h12)
    · have hs := helim (r 0) (r 1)
      simp only [sub_self, zero_mul, mul_zero, zero_smul, zero_add] at hs
      have hmul0 := (smul_eq_zero.mp hs).resolve_right (hv_ne 2)
      have h20 : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr (fun h => by exact absurd (hr_inj h) (by decide))
      have h21 : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr (fun h => by exact absurd (hr_inj h) (by decide))
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero h20 h21)
  have hA0_iso : ∀ a b : Fin 3, dotProduct (v a) (A0.mulVec (v b)) = 0 := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
      exact skew_dotProduct_self A0 hA0 (v b)
    · have h1 : dotProduct (v a) (A1.mulVec (v b)) =
          (-r b) * dotProduct (v a) (A0.mulVec (v b)) := by
        rw [hv_A1 b, dotProduct_smul, smul_eq_mul]
      have h2 : dotProduct (v a) (A1.mulVec (v b)) =
          (-r a) * dotProduct (v a) (A0.mulVec (v b)) := by
        rw [skew_dotProduct_swap A1 hA1 (v a) (v b), hv_A1 a, dotProduct_smul, smul_eq_mul,
          skew_dotProduct_swap A0 hA0 (v b) (v a)]
        ring
      have hdiff : (r a - r b) * dotProduct (v a) (A0.mulVec (v b)) = 0 := by
        linear_combination h2 - h1
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun h => hab (hr_inj h)))
  have hA1_iso : ∀ a b : Fin 3, dotProduct (v a) (A1.mulVec (v b)) = 0 := by
    intro a b
    rw [hv_A1 b, dotProduct_smul, smul_eq_mul, hA0_iso a b, mul_zero]
  have hA2_pair : ∀ a b : Fin 3,
      dotProduct (v a) (A2.mulVec (v b)) =
        dotProduct (xs a) ((Matrix.of fun i j => dotProduct (E a i) (A2.mulVec (E b j))).mulVec (xs b)) := by
    intro a b
    have hrhs : dotProduct (xs a)
        ((Matrix.of fun i j => dotProduct (E a i) (A2.mulVec (E b j))).mulVec (xs b)) =
        xs a 0 * (dotProduct (e0 a) (A2.mulVec (e0 b)) * xs b 0 +
          dotProduct (e0 a) (A2.mulVec (e1 b)) * xs b 1) +
        xs a 1 * (dotProduct (e1 a) (A2.mulVec (e0 b)) * xs b 0 +
          dotProduct (e1 a) (A2.mulVec (e1 b)) * xs b 1) := by
      change ∑ i : Fin 2, xs a i * (∑ j : Fin 2, dotProduct (E a i) (A2.mulVec (E b j)) * xs b j) = _
      simp [Fin.sum_univ_two, E]
    rw [hrhs]
    simp only [v, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  have hA2_01 : dotProduct (v 0) (A2.mulVec (v 1)) = 0 := by
    rw [hA2_pair 0 1]
    exact h01
  have hA2_12 : dotProduct (v 1) (A2.mulVec (v 2)) = 0 := by
    rw [hA2_pair 1 2]
    exact h12
  have hA2_20 : dotProduct (v 2) (A2.mulVec (v 0)) = 0 := by
    rw [hA2_pair 2 0]
    exact h20
  have hA2_iso : ∀ a b : Fin 3, dotProduct (v a) (A2.mulVec (v b)) = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp only
    · exact skew_dotProduct_self A2 hA2 (v 0)
    · exact hA2_01
    · change dotProduct (v 0) (A2.mulVec (v 2)) = 0
      rw [skew_dotProduct_swap A2 hA2 (v 0) (v 2), hA2_20, neg_zero]
    · change dotProduct (v 1) (A2.mulVec (v 0)) = 0
      rw [skew_dotProduct_swap A2 hA2 (v 1) (v 0), hA2_01, neg_zero]
    · exact skew_dotProduct_self A2 hA2 (v 1)
    · exact hA2_12
    · exact hA2_20
    · change dotProduct (v 2) (A2.mulVec (v 1)) = 0
      rw [skew_dotProduct_swap A2 hA2 (v 2) (v 1), hA2_12, neg_zero]
    · exact skew_dotProduct_self A2 hA2 (v 2)
  obtain ⟨u, hu_on, hu_span⟩ := gramSchmidt3 hv_li
  refine ⟨u, hu_on, ?_, ?_, ?_⟩
  · exact fun a b => isotropic_span hA0_iso (hu_span a) (hu_span b)
  · exact fun a b => isotropic_span hA1_iso (hu_span a) (hu_span b)
  · exact fun a b => isotropic_span hA2_iso (hu_span a) (hu_span b)

/-! ### Section 8: Perturbation family and compactness -/

def J0 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 2 then -1
    else if i = 4 ∧ j = 5 then 1
    else if i = 5 ∧ j = 4 then -1
    else 0

def J1 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 3 then 2
    else if i = 3 ∧ j = 2 then -2
    else if i = 4 ∧ j = 5 then 3
    else if i = 5 ∧ j = 4 then -3
    else 0

lemma J0_skew : J0ᵀ = -J0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J0]

lemma J1_skew : J1ᵀ = -J1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J1]

lemma pencilPoly_J0_J1 :
    pencilPoly J0 J1 = X ^ 3 + C 6 * X ^ 2 + C 11 * X + C 6 := by
  unfold pencilPoly pf6
  simp [J0, J1]
  simp only [map_ofNat]
  ring

lemma exists_generic_seq (A0 A1 : Matrix (Fin 6) (Fin 6) ℂ) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 (1 : ℂ)) ∧
      ∀ k : ℕ,
        let A0t := (1 - t k) • J0 + t k • A0
        let A1t := (1 - t k) • J1 + t k • A1
        (pencilPoly A0t A1t).coeff 3 ≠ 0 ∧
        cubicDisc ((pencilPoly A0t A1t).coeff 3) ((pencilPoly A0t A1t).coeff 2)
          ((pencilPoly A0t A1t).coeff 1) ((pencilPoly A0t A1t).coeff 0) ≠ 0 := by
  let A0P : Matrix (Fin 6) (Fin 6) ℂ[X] :=
    Matrix.of fun i j => C (J0 i j) * (1 - X) + C (A0 i j) * X
  let A1P : Matrix (Fin 6) (Fin 6) ℂ[X] :=
    Matrix.of fun i j => C (J1 i j) * (1 - X) + C (A1 i j) * X
  let P : (ℂ[X])[X] := pencilPoly A0P A1P
  let c3 : ℂ[X] := P.coeff 3
  let c2 : ℂ[X] := P.coeff 2
  let c1 : ℂ[X] := P.coeff 1
  let c0 : ℂ[X] := P.coeff 0
  let Q : ℂ[X] := c3 * cubicDisc c3 c2 c1 c0
  have hmap_eval : ∀ z : ℂ,
      P.map (Polynomial.evalRingHom z) =
        pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1) := by
    intro z
    rw [pencilPoly_map]
    congr 1 <;> (
      ext i j
      simp only [Matrix.map_apply, A0P, A1P, of_apply, coe_evalRingHom, eval_add, eval_mul,
        eval_sub, eval_one, eval_C, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring)
  have hcoeff_eval : ∀ (z : ℂ) (m : ℕ),
      (P.coeff m).eval z = (pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1)).coeff m := by
    intro z m
    have h := congr_arg (fun q => q.coeff m) (hmap_eval z)
    simpa [coeff_map] using h
  have hQ_eval : ∀ z : ℂ,
      Q.eval z =
        (pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1)).coeff 3 *
        cubicDisc
          ((pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1)).coeff 3)
          ((pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1)).coeff 2)
          ((pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1)).coeff 1)
          ((pencilPoly ((1 - z) • J0 + z • A0) ((1 - z) • J1 + z • A1)).coeff 0) := by
    intro z
    simp only [Q, cubicDisc, eval_mul, eval_sub, eval_add, eval_pow, eval_ofNat,
      c3, c2, c1, c0, hcoeff_eval]
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hQ_eval 0]
    simp only [sub_zero, one_smul, zero_smul, add_zero, pencilPoly_J0_J1]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, cubicDisc]
    norm_num
  have hQ_ne : Q ≠ 0 := fun h => hQ0 (by simp [h])
  let s : ℕ → ℂ := fun n => 1 - ((n : ℂ) + 1)⁻¹
  have hs_inj : Function.Injective s := by
    intro m n hmn
    have h1 : ((m : ℂ) + 1)⁻¹ = ((n : ℂ) + 1)⁻¹ := by linear_combination -hmn
    have h2 : (m : ℂ) + 1 = (n : ℂ) + 1 := inv_injective h1
    exact Nat.cast_injective (add_right_cancel h2)
  have hfin : {n : ℕ | Q.eval (s n) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hQ_ne).preimage hs_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨fun k => s (k + N + 1), ?_, ?_⟩
  · have hreal : Tendsto (fun k : ℕ => ((k + N + 1 : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1)))
    have hinv : Tendsto (fun k : ℕ => (((k + N + 1 : ℕ) : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      have h0 : Tendsto (fun k : ℕ => (((k + N + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp hreal
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa [s] using tendsto_const_nhds.sub hinv
  · intro k
    have hne : Q.eval (s (k + N + 1)) ≠ 0 := by
      intro hroot
      have hle : k + N + 1 ≤ N := hN hroot
      omega
    rw [hQ_eval] at hne
    exact mul_ne_zero_iff.mp hne

lemma isOrthonormal3_mem_closedBall {u : Fin 3 → Fin 6 → ℂ} (hu : IsOrthonormal3 u) :
    u ∈ Metric.closedBall (0 : Fin 3 → Fin 6 → ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hsum : hNormSq (u a) = 1 := by
    have h1 := hInner_self (u a)
    rw [hu a a, if_pos rfl] at h1
    exact_mod_cast h1.symm
  have hle : ‖u a j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖u a k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (u a j)]

lemma main_matrices (A0 A1 A2 : Matrix (Fin 6) (Fin 6) ℂ)
    (hA0 : A0ᵀ = -A0) (hA1 : A1ᵀ = -A1) (hA2 : A2ᵀ = -A2) :
    ∃ u : Fin 3 → Fin 6 → ℂ, IsOrthonormal3 u ∧
      (∀ a b, dotProduct (u a) (A0.mulVec (u b)) = 0) ∧
      (∀ a b, dotProduct (u a) (A1.mulVec (u b)) = 0) ∧
      (∀ a b, dotProduct (u a) (A2.mulVec (u b)) = 0) := by
  obtain ⟨t, ht_lim, ht_gen⟩ := exists_generic_seq A0 A1
  have hstep : ∀ k : ℕ, ∃ u : Fin 3 → Fin 6 → ℂ, IsOrthonormal3 u ∧
      (∀ a b, dotProduct (u a) (((1 - t k) • J0 + t k • A0).mulVec (u b)) = 0) ∧
      (∀ a b, dotProduct (u a) (((1 - t k) • J1 + t k • A1).mulVec (u b)) = 0) ∧
      (∀ a b, dotProduct (u a) (A2.mulVec (u b)) = 0) := by
    intro k
    have ⟨hc3, hdisc⟩ := ht_gen k
    exact generic_case _ _ A2
      (by
        ext i j
        simp only [transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul]
        rw [skew_entry J0 J0_skew i j, skew_entry A0 hA0 i j]
        ring)
      (by
        ext i j
        simp only [transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul]
        rw [skew_entry J1 J1_skew i j, skew_entry A1 hA1 i j]
        ring)
      hA2 hc3 hdisc
  choose u hu_on hu0 hu1 hu2 using hstep
  obtain ⟨u_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : Fin 3 → Fin 6 → ℂ)) (r := 1))
      (fun k => isOrthonormal3_mem_closedBall (hu_on k))
  have ht_sub : Tendsto (t ∘ φ) atTop (𝓝 (1 : ℂ)) :=
    ht_lim.comp hφ_mono.tendsto_atTop
  have hcoord : ∀ a : Fin 3, ∀ j : Fin 6,
      Tendsto (fun k => u (φ k) a j) atTop (𝓝 (u_lim a j)) := by
    intro a j
    exact ((continuous_apply j).comp (continuous_apply a)).continuousAt.tendsto.comp hφ_lim
  refine ⟨u_lim, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hlim : Tendsto (fun k => hInner (u (φ k) a) (u (φ k) b)) atTop
        (𝓝 (hInner (u_lim a) (u_lim b))) := by
      unfold hInner
      exact tendsto_finsetSum _ fun j _ =>
        (continuous_star.continuousAt.tendsto.comp (hcoord a j)).mul (hcoord b j)
    have hconst : Tendsto (fun k => hInner (u (φ k) a) (u (φ k) b)) atTop
        (𝓝 (if a = b then (1 : ℂ) else 0)) :=
      tendsto_const_nhds.congr (fun k => (hu_on (φ k) a b).symm)
    exact tendsto_nhds_unique hlim hconst
  · intro a b
    have hlim : Tendsto
        (fun k => dotProduct (u (φ k) a) (((1 - t (φ k)) • J0 + t (φ k) • A0).mulVec (u (φ k) b)))
        atTop (𝓝 (dotProduct (u_lim a) (((1 - (1 : ℂ)) • J0 + (1 : ℂ) • A0).mulVec (u_lim b)))) := by
      simp only [dotProduct, mulVec]
      refine tendsto_finsetSum _ fun i _ => (hcoord a i).mul ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      have hM : Tendsto (fun k => (1 - t (φ k)) * J0 i j + t (φ k) * A0 i j) atTop
          (𝓝 ((1 - (1 : ℂ)) * J0 i j + (1 : ℂ) * A0 i j)) :=
        ((tendsto_const_nhds.sub ht_sub).mul tendsto_const_nhds).add
          (ht_sub.mul tendsto_const_nhds)
      simpa using hM.mul (hcoord b j)
    have hconst : Tendsto
        (fun k => dotProduct (u (φ k) a) (((1 - t (φ k)) • J0 + t (φ k) • A0).mulVec (u (φ k) b)))
        atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr (fun k => (hu0 (φ k) a b).symm)
    have heq := tendsto_nhds_unique hlim hconst
    simpa using heq
  · intro a b
    have hlim : Tendsto
        (fun k => dotProduct (u (φ k) a) (((1 - t (φ k)) • J1 + t (φ k) • A1).mulVec (u (φ k) b)))
        atTop (𝓝 (dotProduct (u_lim a) (((1 - (1 : ℂ)) • J1 + (1 : ℂ) • A1).mulVec (u_lim b)))) := by
      simp only [dotProduct, mulVec]
      refine tendsto_finsetSum _ fun i _ => (hcoord a i).mul ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      have hM : Tendsto (fun k => (1 - t (φ k)) * J1 i j + t (φ k) * A1 i j) atTop
          (𝓝 ((1 - (1 : ℂ)) * J1 i j + (1 : ℂ) * A1 i j)) :=
        ((tendsto_const_nhds.sub ht_sub).mul tendsto_const_nhds).add
          (ht_sub.mul tendsto_const_nhds)
      simpa using hM.mul (hcoord b j)
    have hconst : Tendsto
        (fun k => dotProduct (u (φ k) a) (((1 - t (φ k)) • J1 + t (φ k) • A1).mulVec (u (φ k) b)))
        atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr (fun k => (hu1 (φ k) a b).symm)
    have heq := tendsto_nhds_unique hlim hconst
    simpa using heq
  · intro a b
    have hlim : Tendsto (fun k => dotProduct (u (φ k) a) (A2.mulVec (u (φ k) b))) atTop
        (𝓝 (dotProduct (u_lim a) (A2.mulVec (u_lim b)))) := by
      simp only [dotProduct, mulVec]
      refine tendsto_finsetSum _ fun i _ => (hcoord a i).mul ?_
      refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hcoord b j)
    have hconst : Tendsto (fun k => dotProduct (u (φ k) a) (A2.mulVec (u (φ k) b))) atTop
        (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr (fun k => (hu2 (φ k) a b).symm)
    exact tendsto_nhds_unique hlim hconst

end Mo486801Proof

theorem OMA.solution : type_of% @OMA.S_mo_486801.main := by
  intro α hα
  let A0 := Mo486801Proof.formMatrix (α 0)
  let A1 := Mo486801Proof.formMatrix (α 1)
  let A2 := Mo486801Proof.formMatrix (α 2)
  obtain ⟨u, hu_on, h0, h1, h2⟩ := Mo486801Proof.main_matrices A0 A1 A2
    (Mo486801Proof.formMatrix_skew (α 0) (hα 0))
    (Mo486801Proof.formMatrix_skew (α 1) (hα 1))
    (Mo486801Proof.formMatrix_skew (α 2) (hα 2))
  refine ⟨Submodule.span ℂ (Set.range u), ?_, ?_⟩
  · rw [finrank_span_eq_card (Mo486801Proof.isOrthonormal3_linearIndependent hu_on),
      Fintype.card_fin]
  · intro i x hx y hy
    rw [Mo486801Proof.formMatrix_apply]
    fin_cases i
    · exact Mo486801Proof.isotropic_span h0 hx hy
    · exact Mo486801Proof.isotropic_span h1 hx hy
    · exact Mo486801Proof.isotropic_span h2 hx hy

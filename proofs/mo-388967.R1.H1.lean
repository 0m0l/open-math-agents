import OMAReductions.R_mo_388967_R1
import Mathlib

-- Step mo-388967.R1.H1: the value 2n-1 is attained.
-- Construction: A i = v(i) v(i)ᵀ with v(t) = (1, t, ..., t^(n-1)). Any n of them sum to
-- Vᵀ V for a Vandermonde matrix V with distinct nodes, and the span is the space of
-- Hankel matrices, of dimension 2n-1.

namespace OMA.Step_mo_388967_R1_H1

open OMA.S_mo_388967 Matrix

/-- The moment vector of `i`. -/
noncomputable def mom (N : ℕ) (i : ℕ) : Fin N → ℂ := fun l => (i : ℂ) ^ (l : ℕ)

/-- The Hankel map. -/
noncomputable def hank (n : ℕ) : (Fin (2 * n - 1) → ℂ) →ₗ[ℂ] Sq n where
  toFun c := Matrix.of fun j k => if h : (j : ℕ) + k < 2 * n - 1 then c ⟨j + k, h⟩ else 0
  map_add' a b := by
    ext j k
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a b := by
    ext j k
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma hank_inj (n : ℕ) : Function.Injective (hank n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext l
  have hl := l.2
  have hn : 0 < n := by omega
  set j : ℕ := min (l : ℕ) (n - 1) with hj
  set k : ℕ := (l : ℕ) - j with hk
  have hj' : j < n := by omega
  have hk' : k < n := by omega
  have hjk : j + k = l := by omega
  have := congrFun (congrFun hc ⟨j, hj'⟩) ⟨k, hk'⟩
  simp only [hank, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.zero_apply] at this
  rw [dif_pos (by omega)] at this
  simpa [hjk] using this

/-- The family of rank-one matrices. -/
noncomputable def A (n : ℕ) (i : ℕ) : Sq n :=
  Matrix.vecMulVec (fun j : Fin n => (i : ℂ) ^ (j : ℕ)) (fun j : Fin n => (i : ℂ) ^ (j : ℕ))

lemma A_eq (n : ℕ) (i : ℕ) : A n i = hank n (mom (2 * n - 1) i) := by
  ext j k
  simp only [A, hank, mom, Matrix.vecMulVec_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]
  rw [dif_pos (by omega), pow_add]

lemma A_rank (n : ℕ) (hn : 0 < n) (i : ℕ) : (A n i).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hx := LinearMap.mem_range_self (A n i).mulVecLin (Pi.single ⟨0, hn⟩ 1)
  simp only [A] at hx
  rw [h0, Submodule.mem_bot] at hx
  have := congrFun hx ⟨0, hn⟩
  simp [A, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.single_apply] at this

lemma A_admissible (n : ℕ) (hn : 0 < n) : Admissible n (A n) := by
  refine ⟨A_rank n hn, ?_⟩
  intro s hs
  set e := s.orderEmbOfFin hs
  set w : Fin n → ℂ := fun m => ((e m : ℕ) : ℂ)
  have hsum : ∑ i ∈ s, A n i = (vandermonde w)ᵀ * vandermonde w := by
    ext j k
    rw [vandermonde_transpose_mul_vandermonde]
    conv_lhs => rw [← s.map_orderEmbOfFin_univ hs]
    rw [Finset.sum_map, Matrix.sum_apply]
    simp only [ A, Matrix.vecMulVec_apply, ← pow_add]
    rfl
  rw [hsum, isUnit_iff_ne_zero, det_mul, det_transpose]
  have hw : Function.Injective w := by
    intro a b h
    have h' : ((e a : ℕ) : ℂ) = ((e b : ℕ) : ℂ) := h
    exact e.injective (by exact_mod_cast h')
  have := det_vandermonde_ne_zero_iff.mpr hw
  exact mul_ne_zero this this

lemma span_mom (N : ℕ) (hN : 0 < N) :
    Submodule.span ℂ (Set.range (mom N)) = ⊤ := by
  have hli : LinearIndependent ℂ (fun i : Fin N => mom N i) := by
    have h := linearIndependent_rows_of_det_ne_zero
      (det_vandermonde_ne_zero_iff.mpr (fun a b (h : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ)) =>
        Fin.ext (by exact_mod_cast h)) : (vandermonde (fun i : Fin N => ((i : ℕ) : ℂ))).det ≠ 0)
    have heq : (fun i : Fin N => mom N i) = fun i => vandermonde (fun i : Fin N => ((i : ℕ) : ℂ)) i := by
      funext i l
      simp [mom, vandermonde_apply]
    rw [heq]
    exact h
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
  rw [eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

end OMA.Step_mo_388967_R1_H1

open OMA.Step_mo_388967_R1_H1 in
theorem OMA.solution : OMA.R_mo_388967_R1.H1 := by
  intro n hn
  refine ⟨A n, A_admissible n hn, ?_⟩
  have hrange : Set.range (A n) = (hank n) '' Set.range (mom (2 * n - 1)) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact A_eq n i
  rw [hrange, Submodule.span_image, span_mom _ (by omega), Submodule.map_top,
    LinearMap.finrank_range_of_inj (hank_inj n)]
  simp

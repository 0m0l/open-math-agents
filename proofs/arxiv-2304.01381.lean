import OMAStatements.S_arxiv_2304_01381
import Mathlib

namespace OMA_H_C

open Matrix OMA.S_arxiv_2304_01381

variable {R : Type} [CommRing R] {n : ℕ}

lemma cancelTwo [Invertible (2 : R)] {a : R} (h : a + a = 0) : a = 0 := by
  have h' : (2 : R) * a = 0 := by rwa [two_mul]
  simpa [← mul_assoc] using congrArg (fun t : R => ⅟ (2 : R) * t) h'

lemma entry {B : Matrix (Fin n) (Fin n) R} (h : Bᵀ = -B) (i j : Fin n) :
    B i j = -B j i :=
  congrArg (fun M : Matrix (Fin n) (Fin n) R => M j i) h

lemma diagonal [Invertible (2 : R)] {B : Matrix (Fin n) (Fin n) R}
    (h : Bᵀ = -B) (i : Fin n) : B i i = 0 :=
  cancelTwo (by have e := entry h i i; exact (eq_neg_iff_add_eq_zero).mp e)

lemma memGraph (B : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (B *ᵥ x, x) ∈ graphSub B := ⟨x, rfl⟩

lemma quadPolar [Invertible (2 : R)] (B : Matrix (Fin n) (Fin n) R) :
    ((∀ v ∈ graphSub B, hypQuad v = 0) ↔
      ∀ v ∈ graphSub B, ∀ w ∈ graphSub B, hypPolar v w = 0) := by
  constructor
  · intro h v hv w hw
    have he : hypQuad (v + w) = hypQuad v + hypQuad w + hypPolar v w := by
      simp only [hypQuad, hypPolar, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h _ ((graphSub B).add_mem hv hw), h _ hv, h _ hw, zero_add, zero_add] at he
    exact he.symm
  · intro h v hv
    apply cancelTwo
    simpa only [hypPolar, hypQuad, Finset.sum_add_distrib] using h v hv v hv

lemma polarSkew (B : Matrix (Fin n) (Fin n) R) :
    (∀ v ∈ graphSub B, ∀ w ∈ graphSub B, hypPolar v w = 0) ↔ Bᵀ = -B := by
  classical
  constructor
  · intro h
    ext i j
    change B j i = -B i j
    apply eq_neg_of_add_eq_zero_left
    have e := h _ (memGraph B (Pi.single i 1)) _ (memGraph B (Pi.single j 1))
    rw [hypPolar, Finset.sum_add_distrib] at e
    change ((B *ᵥ Pi.single i 1) ⬝ᵥ Pi.single j 1) +
      ((B *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i 1) = 0 at e
    simpa [Matrix.mulVec_single] using e
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change hypPolar (B *ᵥ x, x) (B *ᵥ y, y) = 0
    rw [hypPolar, Finset.sum_add_distrib]
    change ((B *ᵥ x) ⬝ᵥ y) + ((B *ᵥ y) ⬝ᵥ x) = 0
    rw [dotProduct_comm (B *ᵥ x) y, ← dotProduct_transpose_mulVec, h,
      neg_mulVec, dotProduct_neg, dotProduct_comm x, neg_add_cancel]

lemma graphExists (W : Submodule R ((Fin n → R) × (Fin n → R)))
    (h : IsCompl W (LinearMap.range (LinearMap.inl R (Fin n → R) (Fin n → R)))) :
    ∃! B : Matrix (Fin n) (Fin n) R, W = graphSub B := by
  classical
  let S := LinearMap.range (LinearMap.inl R (Fin n → R) (Fin n → R))
  let P := W.projection S h
  let f := (LinearMap.fst R (Fin n → R) (Fin n → R)).comp
    (P.comp (LinearMap.inr R (Fin n → R) (Fin n → R)))
  have ps (v : (Fin n → R) × (Fin n → R)) : (P v).2 = v.2 := by
    obtain ⟨a, ha⟩ := Submodule.sub_projection_mem h v
    have e : v.2 - (P v).2 = 0 := (congrArg Prod.snd ha).symm
    exact (sub_eq_zero.mp e).symm
  have hp (a x : Fin n → R) : P (a, x) = P (0, x) := by
    have z : P (a, 0) = 0 := Submodule.projection_apply_of_mem_right h ⟨a, rfl⟩
    have e : (a, x) = (a, 0) + (0, x) := by simp
    rw [e, map_add, z, zero_add]
  let B := LinearMap.toMatrix' f
  have bm (x : Fin n → R) : B *ᵥ x = (P (0, x)).1 := LinearMap.toMatrix'_mulVec f x
  have e : W = graphSub B := by
    ext v
    constructor
    · intro hv
      refine ⟨v.2, Prod.ext ?_ rfl⟩
      change (B *ᵥ v.2) = v.1
      rw [bm, ← hp v.1, ← show (v.1, v.2) = v from rfl,
        Submodule.projection_apply_of_mem_left h hv]
    · rintro ⟨x, rfl⟩
      have eh : (B *ᵥ x, x) = P (0, x) := Prod.ext (bm x) (ps (0, x)).symm
      change (B *ᵥ x, x) ∈ W
      rw [eh]
      exact Submodule.projection_apply_mem h _
  refine ⟨B, e, ?_⟩
  intro C hc
  ext i j
  have hm := memGraph C (Pi.single j 1)
  rw [← hc, e] at hm
  obtain ⟨x, hx⟩ := hm
  have hx' : x = Pi.single j (1 : R) := congrArg Prod.snd hx
  subst x
  have hh := congrFun (congrArg Prod.fst hx) i
  change (B *ᵥ Pi.single j 1) i = (C *ᵥ Pi.single j 1) i at hh
  simpa [Matrix.mulVec_single] using hh.symm

lemma detFour [Invertible (2 : R)] (B : Matrix (Fin 4) (Fin 4) R) (h : Bᵀ = -B) :
    B.det = (pfaffian4 B) ^ 2 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
  change ((-1) ^ (0 : ℕ) * B 0 0 * (B 1 1 * B 2 2 * B 3 3 - B 1 1 * B 2 3 * B 3 2 - B 1 2 * B 2 1 * B 3 3 + B 1 2 * B 2 3 * B 3 1 + B 1 3 * B 2 1 * B 3 2 - B 1 3 * B 2 2 * B 3 1) + ((-1) ^ (1 : ℕ) * B 0 1 * (B 1 0 * B 2 2 * B 3 3 - B 1 0 * B 2 3 * B 3 2 - B 1 2 * B 2 0 * B 3 3 + B 1 2 * B 2 3 * B 3 0 + B 1 3 * B 2 0 * B 3 2 - B 1 3 * B 2 2 * B 3 0) + ((-1) ^ (2 : ℕ) * B 0 2 * (B 1 0 * B 2 1 * B 3 3 - B 1 0 * B 2 3 * B 3 1 - B 1 1 * B 2 0 * B 3 3 + B 1 1 * B 2 3 * B 3 0 + B 1 3 * B 2 0 * B 3 1 - B 1 3 * B 2 1 * B 3 0) + ((-1) ^ (3 : ℕ) * B 0 3 * (B 1 0 * B 2 1 * B 3 2 - B 1 0 * B 2 2 * B 3 1 - B 1 1 * B 2 0 * B 3 2 + B 1 1 * B 2 2 * B 3 0 + B 1 2 * B 2 0 * B 3 1 - B 1 2 * B 2 1 * B 3 0) + 0)))) = (pfaffian4 B) ^ 2
  simp only [pfaffian4, diagonal h, entry h 1 0, entry h 2 0, entry h 2 1, entry h 3 0, entry h 3 1, entry h 3 2]
  ring

end OMA_H_C

open Matrix OMA.S_arxiv_2304_01381 OMA_H_C in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_01381.main := by
  intro R _ _
  refine ⟨fun n B => ⟨(quadPolar B).trans (polarSkew B), polarSkew B⟩,
    fun n W h => graphExists W h, ?_, ?_, detFour, ?_⟩
  · intro n B h
    refine ⟨diagonal h, fun i j => ?_⟩
    rw [det_fin_two]
    change B i i * B j j - B i j * B j i = (B i j) ^ 2
    rw [diagonal h, diagonal h, entry h j i]
    ring
  · intro B h
    rw [det_fin_two, diagonal h, diagonal h, entry h 1 0]
    ring
  · intro A _ n hn ω
    have ht (m : ℕ) (hm : 1 ≤ m) :
        (∑ k ∈ Finset.Ico 1 m, (ω (k + 1) - ω k)) = ω m - ω 1 := by
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases he : m = 0
        · subst m
          simp
        · have hh : 1 ≤ m := by omega
          rw [Finset.sum_Ico_succ_top hh, ih hh]
          abel
    rw [ht (n - 2) (by omega)]
    abel

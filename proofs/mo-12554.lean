import OMAStatements.S_mo_12554
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8B

open OMA.S_mo_12554

lemma colsum {V E : Type} [Fintype V] [DecidableEq V] (src tgt : E → V) (e : E) :
    (∑ v : V, incidenceMat src tgt v e) = 0 := by
  unfold incidenceMat
  rw [Finset.sum_sub_distrib]
  simp

lemma step_mulVec {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] (src tgt : E → V)
    (s : E × Bool) (v : V) :
    Matrix.mulVec (incidenceMat src tgt) (walkChain [s]) v =
      (if v = stepHead src tgt s then 1 else 0) - (if v = stepTail src tgt s then 1 else 0) := by
  obtain ⟨e, b⟩ := s
  simp only [Matrix.mulVec, dotProduct, walkChain, Pi.zero_apply, add_zero]
  rw [Finset.sum_eq_single e]
  · cases b <;> simp [stepHead, stepTail, incidenceMat]
  · intro e' _ he'
    simp [he']
  · intro h; exact absurd (Finset.mem_univ e) h

lemma walkChain_cons {E : Type} [DecidableEq E] (s : E × Bool) (rest : List (E × Bool)) :
    walkChain (s :: rest) = walkChain [s] + walkChain rest := by
  obtain ⟨e, b⟩ := s
  funext e'
  simp [walkChain]

lemma part2 {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] (src tgt : E → V) :
    ∀ (rest : List (E × Bool)) (s : E × Bool),
      IsOrientedWalk src tgt (s :: rest) →
      ∀ v : V,
        Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
          (if v = stepHead src tgt (rest.getLastD s) then 1 else 0) -
          (if v = stepTail src tgt s then 1 else 0) := by
  intro rest
  induction rest with
  | nil =>
    intro s _ v
    simpa using step_mulVec src tgt s v
  | cons s2 rest ih =>
    intro s hw v
    obtain ⟨h1, h2⟩ := hw
    rw [walkChain_cons, Matrix.mulVec_add, Pi.add_apply, step_mulVec, ih s2 h2 v, h1]
    have : (s2 :: rest).getLastD s = rest.getLastD s2 := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons]
    rw [this]
    ring

lemma quad {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
      (d0 : Matrix V E Int) (d1 : Matrix E F Int) (x : E → Int) :
        dotProduct x (Matrix.mulVec (laplacian1 d0 d1) x) =
          (∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v) +
          (∑ f : F, Matrix.mulVec d1.transpose x f * Matrix.mulVec d1.transpose x f) := by
  unfold laplacian1
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x d0.transpose, Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec x d1]
  have : Matrix.vecMul x d1 = Matrix.mulVec d1.transpose x := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [this]
  rfl

lemma sumsq_zero {ι : Type} [Fintype ι] (g : ι → Int) (h : ∑ i, g i * g i = 0) : g = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (g j))).1 h i
    (Finset.mem_univ i)
  simpa using this

theorem solution' : type_of% @OMA.S_mo_12554.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V E _ _ _ src tgt
    refine ⟨colsum src tgt, ?_⟩
    intro x
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, colsum]
  · intro V E _ _ _ src tgt s rest hw v
    exact part2 src tgt rest s hw v
  · intro V E F _ _ _ src tgt bdry hc
    funext v f
    show (∑ e, incidenceMat src tgt v e * walkChain (bdry f) e) = 0
    have hcf := hc f
    generalize bdry f = l at hcf
    cases l with
    | nil => simp [walkChain]
    | cons s rest =>
      obtain ⟨hw, hcl⟩ := hcf
      have := part2 src tgt rest s hw v
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this, hcl]
      simp
  · intro V E _ _ src tgt x
    have key : ∀ v, Matrix.mulVec (incidenceMat src tgt) x v =
        (∑ e : E, if v = tgt e then x e else 0) - (∑ e : E, if v = src e then x e else 0) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, incidenceMat]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    constructor
    · intro h v
      have := congrFun h v
      rw [key] at this
      simpa [sub_eq_zero] using this
    · intro h
      funext v
      rw [key, h v]
      simp
  · intro V E F _ _ _ d0 d1
    refine ⟨?_, quad d0 d1, ?_, ?_⟩
    · unfold laplacian1
      simp [Matrix.transpose_add, Matrix.transpose_mul]
    · intro x
      constructor
      · intro h
        have hq := quad d0 d1 x
        rw [h, dotProduct_zero] at hq
        have a1 := Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) =>
          mul_self_nonneg (Matrix.mulVec d0 x v))
        have a2 := Finset.sum_nonneg (fun f (_ : f ∈ Finset.univ) =>
          mul_self_nonneg (Matrix.mulVec d1.transpose x f))
        exact ⟨sumsq_zero _ (by linarith), sumsq_zero _ (by linarith)⟩
      · rintro ⟨h1, h2⟩
        unfold laplacian1
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
        simp
    · intro h u y
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h]
      simp

end OMA.X210w8B

theorem OMA.solution : type_of% @OMA.S_mo_12554.main := OMA.X210w8B.solution'

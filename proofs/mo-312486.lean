import OMAStatements.S_mo_312486

open OMA.S_mo_312486
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  let m : A ⊗[k] A →ₗ[k] A := LinearMap.mul' k A
  let p : A →ₗ[k] (A ⧸ k ∙ (1 : A)) := (k ∙ (1 : A)).mkQ
  let q : A ⊗[k] A →ₗ[k] A ⊗[k] (A ⧸ k ∙ (1 : A)) := p.lTensor A
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (f := p)
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  have hps (b : A ⧸ k ∙ (1 : A)) : p (s b) = b := by
    simpa using LinearMap.congr_fun hs b
  let S : A ⊗[k] (A ⧸ k ∙ (1 : A)) →ₗ[k] A ⊗[k] A := s.lTensor A
  let r : A →ₗ[k] A ⊗[k] A :=
    { toFun := fun a => a ⊗ₜ[k] (1 : A)
      map_add' := fun a b => TensorProduct.add_tmul a b (1 : A)
      map_smul' := fun c a => TensorProduct.smul_tmul' c a (1 : A) }
  have hr_apply (a : A) : r a = a ⊗ₜ[k] (1 : A) := rfl
  have hm_tmul (a b : A) : m (a ⊗ₜ[k] b) = a * b := by
    simp [m]
  have hq_tmul (a b : A) : q (a ⊗ₜ[k] b) = a ⊗ₜ[k] p b := by
    simp [q]
  have hS_tmul (a : A) (b : A ⧸ k ∙ (1 : A)) :
      S (a ⊗ₜ[k] b) = a ⊗ₜ[k] s b := by
    simp [S]
  have hp1 : p (1 : A) = 0 := by
    simp [p]
  have hone (a d : A) (hd : d ∈ k ∙ (1 : A)) :
      (a * d) ⊗ₜ[k] (1 : A) = a ⊗ₜ[k] d := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
    calc
      (a * (c • (1 : A))) ⊗ₜ[k] (1 : A) = (c • a) ⊗ₜ[k] (1 : A) := by
        rw [Algebra.mul_smul_comm, mul_one]
      _ = c • (a ⊗ₜ[k] (1 : A)) := by
        rw [TensorProduct.smul_tmul']
      _ = a ⊗ₜ[k] (c • (1 : A)) := by
        rw [TensorProduct.tmul_smul]
  have hpure (a b : A) :
      a ⊗ₜ[k] b =
        (a * b - a * s (p b)) ⊗ₜ[k] (1 : A) + a ⊗ₜ[k] s (p b) := by
    have hd0 : p (b - s (p b)) = 0 := by
      simp [hps]
    have hd : b - s (p b) ∈ k ∙ (1 : A) := by
      have hd' : b - s (p b) ∈ LinearMap.ker p := hd0
      simpa [p] using hd'
    rw [← mul_sub, hone a (b - s (p b)) hd, ← TensorProduct.tmul_add]
    congr 1
    abel
  have hqs (y : A ⊗[k] (A ⧸ k ∙ (1 : A))) : q (S y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [q, S, hps]
    | add x y hx hy => simp [map_add, hx, hy]
  have hm_r (a : A) : m (r a) = a := by
    rw [hr_apply a]
    rw [hm_tmul a (1 : A), mul_one]
  have hq_r_zero (a : A) : q (r a) = 0 := by
    have hra : q (r a) = a ⊗ₜ[k] p (1 : A) := by
      rw [hr_apply a]
      exact hq_tmul a (1 : A)
    rw [hra, hp1]
    simp
  have hdecomp (u : A ⊗[k] A) :
      u = r (m u - m (S (q u))) + S (q u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
        have hqab : q (a ⊗ₜ[k] b) = a ⊗ₜ[k] p b := hq_tmul a b
        have hSq : S (q (a ⊗ₜ[k] b)) = a ⊗ₜ[k] s (p b) := by
          rw [hqab, hS_tmul a (p b)]
        have hmab : m (a ⊗ₜ[k] b) = a * b := hm_tmul a b
        have hmSq : m (S (q (a ⊗ₜ[k] b))) = a * s (p b) := by
          rw [hSq]
          exact hm_tmul a (s (p b))
        calc
          a ⊗ₜ[k] b =
              (a * b - a * s (p b)) ⊗ₜ[k] (1 : A) +
                a ⊗ₜ[k] s (p b) := hpure a b
          _ = r (a * b - a * s (p b)) + a ⊗ₜ[k] s (p b) := by
                rw [hr_apply]
          _ = r (m (a ⊗ₜ[k] b) - m (S (q (a ⊗ₜ[k] b)))) +
                S (q (a ⊗ₜ[k] b)) := by
                rw [hmab, hmSq, hSq]
    | add x y hx hy =>
      calc
        x + y =
            (r (m x - m (S (q x))) + S (q x)) +
              (r (m y - m (S (q y))) + S (q y)) :=
          congrArg₂ (fun u v : A ⊗[k] A => u + v) hx hy
        _ = r (m (x + y) - m (S (q (x + y)))) + S (q (x + y)) := by
          simp only [map_add, map_sub]
          abel
  let f : LinearMap.ker m →ₗ[k] A ⊗[k] (A ⧸ k ∙ (1 : A)) :=
    q.comp (LinearMap.ker m).subtype
  have hzero {x : LinearMap.ker m} (hx : f x = 0) : x = 0 := by
    change q x.val = 0 at hx
    have hmx : m x.val = 0 := x.property
    have hval : x.val = 0 := by
      calc
        x.val = r (m x.val - m (S (q x.val))) + S (q x.val) := hdecomp x.val
        _ = 0 := by
          rw [hmx, hx]
          simp
    exact Subtype.ext hval
  have hinj : Function.Injective f := by
    intro x y hxy
    have hz : f (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hsub : x - y = 0 := hzero hz
    exact sub_eq_zero.mp hsub
  have hsurj : Function.Surjective f := by
    intro y
    let z : A ⊗[k] A := S y
    let w : A ⊗[k] A := z - r (m z)
    have hmw : m w = 0 := by
      have hrz : m (r (m z)) = m z := hm_r (m z)
      dsimp [w]
      rw [map_sub, hrz, sub_self]
    have hqw : q w = y := by
      have hqSy : q (S y) = y := hqs y
      dsimp [w, z]
      rw [map_sub, hqSy, hq_r_zero (m (S y))]
      simp
    refine ⟨⟨w, hmw⟩, ?_⟩
    change q w = y
    exact hqw
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  intro x
  rfl

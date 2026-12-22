import OMAStatements.S_mo_190833
import Mathlib

open OMA.S_mo_190833

theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N i1 i2 i3 i4 i5 H a b
  have dmul : ∀ (x y : G) (t : T M N), diag a b (x*y) t = diag a b x (diag a b y t) := by
    intro x y t
    have : diag a b (x*y) = (diag a b x) ∘ₗ (diag a b y) := by
      unfold diag
      rw [map_mul, map_mul, ← TensorProduct.map_comp]
      rfl
    rw [this]
    rfl
  have done' : ∀ t : T M N, diag a b 1 t = t := by
    intro t
    have : diag a b 1 = LinearMap.id := by
      unfold diag
      rw [map_one, map_one]
      exact TensorProduct.map_id
    rw [this]
    rfl
  let f : (G →₀ T M N) →ₗ[ℚ] (T M N ⧸ RS H a b) :=
    Finsupp.lsum ℚ (fun g => (RS H a b).mkQ ∘ₗ diag a b g)
  have fs : ∀ (g : G) (t : T M N), f (Finsupp.single g t) = (RS H a b).mkQ (diag a b g t) := by
    intro g t
    simp [f]
  have hf : LS H a b ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    change LRel H a b x at hx
    show x ∈ LinearMap.ker f
    rw [LinearMap.mem_ker]
    cases hx with
    | inner h g t =>
      rw [map_sub, fs, fs, dmul, sub_eq_zero]
      refine (Submodule.Quotient.eq (RS H a b)).mpr ?_
      exact Submodule.subset_span ⟨h, diag a b g t, rfl⟩
    | outer g k t =>
      rw [map_sub, fs, fs, dmul, sub_self]
  let k : T M N →ₗ[ℚ] ((G →₀ T M N) ⧸ LS H a b) :=
    (LS H a b).mkQ ∘ₗ Finsupp.lsingle (1 : G)
  have outerEq : ∀ (g : G) (t : T M N),
      (LS H a b).mkQ (Finsupp.single g t) = (LS H a b).mkQ (Finsupp.single 1 (diag a b g t)) := by
    intro g t
    refine (Submodule.Quotient.eq (LS H a b)).mpr ?_
    have := LRel.outer (H := H) (a := a) (b := b) 1 g t
    rw [one_mul] at this
    exact Submodule.subset_span this
  have innerEq : ∀ (h : H) (t : T M N),
      (LS H a b).mkQ (Finsupp.single h.val t) = (LS H a b).mkQ (Finsupp.single 1 t) := by
    intro h t
    refine (Submodule.Quotient.eq (LS H a b)).mpr ?_
    have := LRel.inner (H := H) (a := a) (b := b) h 1 t
    rw [mul_one] at this
    exact Submodule.subset_span this
  have hk : RS H a b ≤ LinearMap.ker k := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨h, t, rfl⟩
    show diag a b h.val t - t ∈ LinearMap.ker k
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (outerEq h.val t).symm.trans (innerEq h t)
  let F := (LS H a b).liftQ f hf
  let K := (RS H a b).liftQ k hk
  have FK : F ∘ₗ K = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro t
    show f (Finsupp.single 1 t) = (RS H a b).mkQ t
    exact (fs 1 t).trans (congrArg (RS H a b).mkQ (done' t))
  have KF : K ∘ₗ F = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext
    intro g t
    show K (f (Finsupp.single g t)) = (LS H a b).mkQ (Finsupp.single g t)
    rw [fs g t]
    exact (outerEq g t).symm
  refine ⟨LinearEquiv.ofLinear F K FK KF, ?_⟩
  intro g t
  show f (Finsupp.single g t) = (RS H a b).mkQ (diag a b g t)
  exact fs g t

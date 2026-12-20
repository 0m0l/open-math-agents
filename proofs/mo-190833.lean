import OMAStatements.S_mo_190833
import Mathlib

namespace R190833

open OMA.S_mo_190833

universe u v w

variable {G : Type u} {M : Type v} {N : Type w} [Group G] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

lemma diag_mul (a : Representation ℚ G M) (b : Representation ℚ G N) (g k : G) (t : T M N) :
    diag a b (g * k) t = diag a b g (diag a b k t) := by
  simp only [diag, map_mul]
  rw [← LinearMap.comp_apply (TensorProduct.map (a g) (b g)), ← TensorProduct.map_comp]
  rfl

lemma diag_one (a : Representation ℚ G M) (b : Representation ℚ G N) (t : T M N) :
    diag a b 1 t = t := by
  simp [diag]

noncomputable def phi0 (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    (G →₀ T M N) →ₗ[ℚ] T M N ⧸ RS H a b :=
  Finsupp.lsum ℚ (fun g => (RS H a b).mkQ ∘ₗ diag a b g)

lemma phi0_single (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N)
    (g : G) (t : T M N) : phi0 H a b (Finsupp.single g t) = (RS H a b).mkQ (diag a b g t) := by
  simp [phi0]

lemma LS_le (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    LS H a b ≤ LinearMap.ker (phi0 H a b) := by
  unfold LS
  refine Submodule.span_le.mpr ?_
  intro x hx
  change LRel H a b x at hx
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  cases hx with
  | inner h g t =>
    rw [map_sub, phi0_single, phi0_single, diag_mul, sub_eq_zero, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨h, diag a b g t, rfl⟩
  | outer g k t =>
    rw [map_sub, phi0_single, phi0_single, diag_mul, sub_self]

noncomputable def phi (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    ((G →₀ T M N) ⧸ LS H a b) →ₗ[ℚ] T M N ⧸ RS H a b :=
  (LS H a b).liftQ (phi0 H a b) (LS_le H a b)

noncomputable def psi0 (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    T M N →ₗ[ℚ] (G →₀ T M N) ⧸ LS H a b :=
  (LS H a b).mkQ ∘ₗ Finsupp.lsingle 1

lemma rel_single (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N)
    (g : G) (t : T M N) :
    (LS H a b).mkQ (Finsupp.single 1 (diag a b g t)) = (LS H a b).mkQ (Finsupp.single g t) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hmem : Finsupp.single (1 * g) t - Finsupp.single 1 (diag a b g t) ∈ LS H a b :=
    Submodule.subset_span (LRel.outer 1 g t)
  rw [one_mul] at hmem
  rw [← neg_mem_iff, neg_sub]
  exact hmem

lemma RS_le (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    RS H a b ≤ LinearMap.ker (psi0 H a b) := by
  unfold RS
  refine Submodule.span_le.mpr ?_
  rintro x ⟨h, t, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, psi0, LinearMap.coe_comp, Function.comp_apply,
    Finsupp.lsingle_apply, map_sub]
  rw [rel_single, sub_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hmem : Finsupp.single (h.val * 1) t - Finsupp.single 1 t ∈ LS H a b :=
    Submodule.subset_span (LRel.inner h 1 t)
  rwa [mul_one] at hmem

noncomputable def psi (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    (T M N ⧸ RS H a b) →ₗ[ℚ] (G →₀ T M N) ⧸ LS H a b :=
  (RS H a b).liftQ (psi0 H a b) (RS_le H a b)

end R190833

open R190833 in
theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N _ _ _ _ _ H a b
  refine ⟨LinearEquiv.ofLinear (phi H a b) (psi H a b) ?_ ?_, ?_⟩
  · apply Submodule.linearMap_qext
    refine LinearMap.ext fun t => ?_
    simp [phi, psi, psi0, phi0_single, diag_one]
  · apply Submodule.linearMap_qext
    refine Finsupp.lhom_ext' fun g => LinearMap.ext fun t => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, phi, psi,
      Finsupp.lsingle_apply, LinearMap.id_comp, LinearMap.id_coe, id_eq]
    rw [Submodule.liftQ_apply, phi0_single, Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp only [psi0, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    exact rel_single H a b g t
  · intro g t
    simp [phi, phi0_single]

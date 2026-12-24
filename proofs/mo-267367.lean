import OMAStatements.S_mo_267367
import Mathlib

-- Problem: mo-267367
-- Upstream: https://mathoverflow.net/questions/267367
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux267367

noncomputable section

open LinearMap

class Good (K V : Type) [Field K] [AddCommGroup V] [Module K V] : Prop where
  dual : ∀ v : V, v ≠ 0 → ∃ θ : V →ₗ[K] K, θ v = 1
  inf : ¬ FiniteDimensional K V
  nz : ∃ v : V, v ≠ 0

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]


def FR (f : (Module.End K V)) : Prop := FiniteDimensional (K) (LinearMap.range f)

lemma FR_zero : FR (0 : (Module.End K V)) := by
  unfold FR; rw [LinearMap.range_zero]; infer_instance

lemma FR_of_le {f : (Module.End K V)} (W : Submodule (K) V) [FiniteDimensional (K) W]
    (h : LinearMap.range f ≤ W) : FR f :=
  Submodule.finiteDimensional_of_le h

lemma FR_add {f g : (Module.End K V)} (hf : FR f) (hg : FR g) : FR (f + g) := by
  unfold FR at hf hg
  have := hf; have := hg
  refine FR_of_le (LinearMap.range f ⊔ LinearMap.range g) ?_
  rintro _ ⟨x, rfl⟩
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

lemma FR_neg {f : (Module.End K V)} (hf : FR f) : FR (-f) := by
  unfold FR at *; rw [LinearMap.range_neg]; exact hf

lemma FR_mul_left {f : (Module.End K V)} (g : (Module.End K V)) (hf : FR f) : FR (f * g) := by
  unfold FR at hf
  have := hf
  refine FR_of_le (LinearMap.range f) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, rfl⟩

lemma FR_mul_right {f : (Module.End K V)} (g : (Module.End K V)) (hf : FR f) : FR (g * f) := by
  unfold FR at hf
  have := hf
  refine FR_of_le ((LinearMap.range f).map g) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, ⟨x, rfl⟩, rfl⟩

lemma FR_smulRight (φ : V →ₗ[(K)] (K)) (v : V) : FR (φ.smulRight v) := by
  refine FR_of_le (Submodule.span (K) {v}) ?_
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

lemma not_FR_one [Good K V] : ¬ FR (1 : (Module.End K V)) := by
  intro h
  unfold FR at h
  have h2 : LinearMap.range (1 : (Module.End K V)) = ⊤ := LinearMap.range_id
  rw [h2] at h
  exact Good.inf (K := K) (Module.Finite.equiv (Submodule.topEquiv (R := K) (M := V)))

variable (K V) in
def SS : Subring (Module.End K V) where
  carrier := {f | ∃ c : (K), FR (f - c • 1)}
  mul_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    have : f * g - (c * d) • (1 : (Module.End K V)) = (f - c • 1) * g + (c • (1 : (Module.End K V))) * (g - d • 1) := by
      rw [sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]; module
    rw [this]
    exact FR_add (FR_mul_left _ hc) (FR_mul_right _ hd)
  one_mem' := ⟨1, by rw [one_smul, sub_self]; exact FR_zero⟩
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    have : f + g - (c + d) • (1 : (Module.End K V)) = (f - c • 1) + (g - d • 1) := by module
    rw [this]
    exact FR_add hc hd
  zero_mem' := ⟨0, by rw [zero_smul, sub_self]; exact FR_zero⟩
  neg_mem' := by
    rintro f ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have : -f - (-c) • (1 : (Module.End K V)) = -(f - c • 1) := by module
    rw [this]
    exact FR_neg hc

lemma mem_S_of_FR {f : (Module.End K V)} (h : FR f) : f ∈ SS K V := ⟨0, by rw [zero_smul, sub_zero]; exact h⟩

lemma exists_dual [Good K V] (v : V) (hv : v ≠ 0) : ∃ θ : V →ₗ[(K)] (K), θ v = 1 :=
  Good.dual v hv


/-- rank one element of (SS K V) -/
def rk (φ : V →ₗ[(K)] (K)) (v : V) : (SS K V) := ⟨φ.smulRight v, mem_S_of_FR (FR_smulRight φ v)⟩

@[simp] lemma rk_apply (φ : V →ₗ[(K)] (K)) (v x : V) : (rk φ v).1 x = φ x • v := rfl

def J : Submodule (SS K V)ᵐᵒᵖ (SS K V) where
  carrier := {f | FR f.1}
  add_mem' := fun ha hb => FR_add ha hb
  zero_mem' := FR_zero
  smul_mem' := by
    intro r f hf
    change FR ((r • f : (SS K V)) : (Module.End K V))
    rw [MulOpposite.smul_eq_mul_unop]
    exact FR_mul_left _ hf

variable (K) in
def Iv (v : V) : Submodule (SS K V)ᵐᵒᵖ (SS K V) where
  carrier := {g | ∀ x, ∃ c : (K), g.1 x = c • v}
  add_mem' := by
    intro a b ha hb x
    obtain ⟨c, hc⟩ := ha x
    obtain ⟨d, hd⟩ := hb x
    exact ⟨c + d, by simp [hc, hd, add_smul]⟩
  zero_mem' := fun x => ⟨0, by simp⟩
  smul_mem' := by
    intro r g hg x
    rw [MulOpposite.smul_eq_mul_unop]
    exact hg (r.unop.1 x)

lemma ne_zero_of_apply {f : (SS K V)} {v : V} (h : f.1 v ≠ 0) : f ≠ 0 := by
  rintro rfl; exact h rfl

lemma exists_apply_ne {f : (SS K V)} (h : f ≠ 0) : ∃ v, f.1 v ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (Subtype.ext (LinearMap.ext hc))

lemma Iv_atom [Good K V] (v : V) (hv : v ≠ 0) : IsAtom (Iv K v) := by
  obtain ⟨θ, hθ⟩ := exists_dual (K := K) v hv
  constructor
  · intro h
    have hm : rk θ v ∈ Iv K v := fun x => ⟨θ x, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    exact ne_zero_of_apply (f := rk θ v) (v := v) (by simp [hθ, hv]) hm
  · intro I' hlt
    by_contra hne
    obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨w, hw⟩ := exists_apply_ne hg0
    obtain ⟨c, hc⟩ := hlt.le hgI w
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hw hc
    refine hlt.not_ge ?_
    intro h hh
    have : h = MulOpposite.op (rk (θ ∘ₗ h.1) (c⁻¹ • w)) • g := by
      rw [MulOpposite.smul_eq_mul_unop]
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      obtain ⟨d, hd⟩ := hh x
      simp [hd, hc, hθ, smul_smul, hc0]
    rw [this]
    exact I'.smul_mem _ hgI

lemma J_le [Good K V] : J ≤ sSup {I : Submodule (SS K V)ᵐᵒᵖ (SS K V) | IsAtom I} := by
  intro f hf
  have hf' : FiniteDimensional (K) (LinearMap.range f.1) := hf
  let b := Module.finBasis (K) (LinearMap.range f.1)
  have key : f = ∑ i, rk ((b.coord i) ∘ₗ f.1.rangeRestrict) (b i : V) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h1 := congrArg Subtype.val (b.sum_repr (f.1.rangeRestrict x))
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    simpa using h1.symm
  rw [key]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hat : IsAtom (Iv K (b i : V)) := Iv_atom _ (by
    intro h
    exact b.ne_zero i (Subtype.ext h))
  exact (le_sSup (a := Iv K (b i : V)) hat) (fun x => ⟨_, rfl⟩)

lemma le_J [Good K V] : sSup {I : Submodule (SS K V)ᵐᵒᵖ (SS K V) | IsAtom I} ≤ J := by
  refine sSup_le fun I hI => ?_
  have hI : IsAtom I := hI
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
  obtain ⟨v, hv⟩ := exists_apply_ne hf0
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨θ, hθ⟩ := exists_dual (K := K) v hv0
  have hmem : MulOpposite.op (rk θ v) • f ∈ I ⊓ J := by
    refine ⟨I.smul_mem _ hfI, ?_⟩
    change FR ((MulOpposite.op (rk θ v) • f : (SS K V)) : (Module.End K V))
    rw [MulOpposite.smul_eq_mul_unop]
    exact FR_mul_right _ (FR_smulRight θ v)
  have hne : I ⊓ J ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot, MulOpposite.smul_eq_mul_unop] at hmem
    refine ne_zero_of_apply (f := f * rk θ v) (v := v) ?_ hmem
    simp [hθ, hv]
  rcases (hI.le_iff).1 (inf_le_left : I ⊓ J ≤ I) with h | h
  · exact absurd h hne
  · exact inf_eq_left.1 h

lemma soc_eq [Good K V] : sSup {I : Submodule (SS K V)ᵐᵒᵖ (SS K V) | IsAtom I} = J := le_antisymm le_J J_le

lemma prime_S [Good K V] (a b : (SS K V)) (h : ∀ x : (SS K V), a * x * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨v, hv⟩ := exists_apply_ne hc.1
  obtain ⟨w, hw⟩ := exists_apply_ne hc.2
  obtain ⟨θ, hθ⟩ := exists_dual (K := K) _ hw
  have := h (rk θ v)
  refine ne_zero_of_apply (f := a * rk θ v * b) (v := w) ?_ this
  simp [hθ, hv]

lemma J_ne_bot [Good K V] : (J : Submodule (SS K V)ᵐᵒᵖ (SS K V)) ≠ ⊥ := by
  intro h
  obtain ⟨v, hv⟩ := Good.nz (K := K) (V := V)
  obtain ⟨θ, hθ⟩ := exists_dual (K := K) v hv
  have hm : rk θ v ∈ J := FR_smulRight _ _
  rw [h, Submodule.mem_bot] at hm
  exact ne_zero_of_apply (f := rk θ v) (v := v) (by simp [hθ, hv]) hm

lemma J_ne_top [Good K V] : (J : Submodule (SS K V)ᵐᵒᵖ (SS K V)) ≠ ⊤ := by
  intro h
  have : (1 : (SS K V)) ∈ J := by rw [h]; trivial
  exact not_FR_one this

lemma J_left (r s : (SS K V)) (hs : s ∈ J) : r * s ∈ J := FR_mul_right r.1 hs

lemma J_bool (hK : ∀ c : K, c = 0 ∨ c = 1) (r : (SS K V)) : r * r - r ∈ J := by
  obtain ⟨r, c, hc⟩ := r
  change FR (r * r - r)
  rcases hK c with rfl | rfl
  · simp only [zero_smul, sub_zero] at hc
    have : r * r - r = r * r + -r := by abel
    rw [this]
    exact FR_add (FR_mul_left _ hc) (FR_neg hc)
  · simp only [one_smul] at hc
    have : r * r - r = (r - 1) * r := by simp [sub_mul]
    rw [this]
    exact FR_mul_left _ hc

end

end OMA.Aux267367

open OMA.Aux267367 in
theorem OMA.solution : type_of% @OMA.S_mo_267367.main := by
  have : Good (ZMod 2) (ℕ →₀ ZMod 2) :=
    { dual := by
        intro v hv
        obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hv
        refine ⟨(v i)⁻¹ • Finsupp.lapply i, ?_⟩
        have hi' : v i ≠ 0 := hi
        change (v i)⁻¹ * v i = 1
        exact inv_mul_cancel₀ hi'
      inf := by
        intro h
        have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ZMod 2) (ι := ℕ))
        exact not_finite ℕ
      nz := ⟨Finsupp.single 0 1, by
        intro h
        have := DFunLike.congr_fun h 0
        rw [Finsupp.single_eq_same] at this
        exact one_ne_zero this⟩ }
  refine ⟨SS (ZMod 2) (ℕ →₀ ZMod 2), inferInstance, prime_S, ?_, ?_, ?_, ?_⟩
  · rw [soc_eq]; exact J_ne_bot
  · rw [soc_eq]; exact J_ne_top
  · rw [soc_eq]; exact J_left
  · rw [soc_eq]; exact J_bool (by decide)

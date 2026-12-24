import OMAStatements.S_mo_321330
import Mathlib
-- Credit: @pankajarm

namespace OMA.P321330
open OMA.S_mo_321330 Filter Topology

section basics
variable {K : Type*} [NontriviallyNormedField K] {n : ℕ} {s : ℝ}

lemma lw_pos (hs : 1 ≤ s) (α : Fin n → ℤ) : 0 < laurentWeight s α :=
  pow_pos (by linarith) _

lemma one_le_lw (hs : 1 ≤ s) (α : Fin n → ℤ) : 1 ≤ laurentWeight s α := one_le_pow₀ hs

lemma lw_add (hs : 1 ≤ s) (α β : Fin n → ℤ) :
    laurentWeight s (α + β) ≤ laurentWeight s α * laurentWeight s β := by
  unfold laurentWeight
  rw [← pow_add]
  apply pow_le_pow_right₀ hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  exact Int.natAbs_add_le _ _

lemma ext' {f g : PolyannulusSeries K n s} (h : f.coeff = g.coeff) : f = g := by
  cases f; cases g; cases h; rfl

lemma tendsto_cof_iff {ι : Type*} {φ : ι → ℝ} (h0 : ∀ i, 0 ≤ φ i) :
    Tendsto φ cofinite (𝓝 0) ↔ ∀ ε > 0, {i | ε ≤ φ i}.Finite := by
  rw [Metric.tendsto_nhds]
  simp only [Filter.eventually_cofinite, Real.dist_eq, sub_zero, abs_of_nonneg (h0 _), not_lt]

lemma tz_of_le {ι : Type*} {φ ψ : ι → ℝ} (C : ℝ) (h0 : ∀ i, 0 ≤ φ i) (h : ∀ i, φ i ≤ C * ψ i)
    (hψ : Tendsto ψ cofinite (𝓝 0)) : Tendsto φ cofinite (𝓝 0) := by
  have := hψ.const_mul C
  rw [mul_zero] at this
  exact squeeze_zero h0 h this

lemma tz_add {ι : Type*} {φ ψ : ι → ℝ} (h1 : Tendsto φ cofinite (𝓝 0))
    (h2 : Tendsto ψ cofinite (𝓝 0)) : Tendsto (fun i => φ i + ψ i) cofinite (𝓝 0) := by
  simpa using h1.add h2

lemma wn_nonneg (hs : 1 ≤ s) (a : (Fin n → ℤ) → K) (α : Fin n → ℤ) :
    0 ≤ ‖a α‖ * laurentWeight s α := mul_nonneg (norm_nonneg _) (lw_pos hs α).le

lemma coeff_le (hs : 1 ≤ s) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ ≤ ‖f.coeff α‖ * laurentWeight s α :=
  le_mul_of_one_le_right (norm_nonneg _) (one_le_lw hs α)

lemma coeff_tz (hs : 1 ≤ s) (f : PolyannulusSeries K n s) :
    Tendsto f.coeff cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tz_of_le 1 (fun _ => norm_nonneg _) (fun α => by rw [one_mul]; exact coeff_le hs f α)
    f.tendsto_zero

lemma bdd (f : PolyannulusSeries K n s) :
    BddAbove (Set.range fun α => ‖f.coeff α‖ * laurentWeight s α) :=
  f.tendsto_zero.bddAbove_range_of_cofinite

lemma le_gn (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ * laurentWeight s α ≤ gaussNorm f := le_ciSup (bdd f) α

lemma gn_le {f : PolyannulusSeries K n s} {C : ℝ}
    (h : ∀ α, ‖f.coeff α‖ * laurentWeight s α ≤ C) : gaussNorm f ≤ C := ciSup_le h

lemma gn_nonneg (hs : 1 ≤ s) (f : PolyannulusSeries K n s) : 0 ≤ gaussNorm f :=
  (wn_nonneg hs f.coeff 0).trans (le_gn f 0)

lemma coeff_le_gn (hs : 1 ≤ s) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ ≤ gaussNorm f := (coeff_le hs f α).trans (le_gn f α)

/-- convolution of coefficient functions -/
noncomputable def conv (a b : (Fin n → ℤ) → K) : (Fin n → ℤ) → K :=
  fun γ => ∑' α, a α * b (γ - α)

lemma conv_bound [IsUltrametricDist K] (hs : 1 ≤ s) (a b : (Fin n → ℤ) → K) (γ : Fin n → ℤ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ α, (‖a α‖ * laurentWeight s α) * (‖b (γ - α)‖ * laurentWeight s (γ - α)) ≤ C) :
    ‖conv a b γ‖ * laurentWeight s γ ≤ C := by
  have hw := lw_pos hs γ
  rw [← le_div_iff₀ hw]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hC hw.le)
  intro α
  rw [norm_mul, le_div_iff₀ hw]
  have e : α + (γ - α) = γ := by abel
  have hl := lw_add hs α (γ - α)
  rw [e] at hl
  calc ‖a α‖ * ‖b (γ - α)‖ * laurentWeight s γ
      ≤ ‖a α‖ * ‖b (γ - α)‖ * (laurentWeight s α * laurentWeight s (γ - α)) := by
        gcongr
    _ = (‖a α‖ * laurentWeight s α) * (‖b (γ - α)‖ * laurentWeight s (γ - α)) := by ring
    _ ≤ C := h α

lemma conv_null [IsUltrametricDist K] (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    Tendsto (fun γ => ‖conv f.coeff g.coeff γ‖ * laurentWeight s γ) cofinite (𝓝 0) := by
  rw [tendsto_cof_iff (fun γ => wn_nonneg hs _ γ)]
  intro ε hε
  set A := gaussNorm f
  set B := gaussNorm g
  have hA : 0 ≤ A := gn_nonneg hs f
  have hB : 0 ≤ B := gn_nonneg hs g
  set δ := ε / (2 * (A + B + 1)) with hδ
  have hδp : 0 < δ := by positivity
  have hδlt : δ * (A + B) < ε := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 := (tendsto_cof_iff (fun α => wn_nonneg hs f.coeff α)).1 f.tendsto_zero δ hδp
  have h2 := (tendsto_cof_iff (fun α => wn_nonneg hs g.coeff α)).1 g.tendsto_zero δ hδp
  apply ((h1.prod h2).image (fun p => p.1 + p.2)).subset
  intro γ hγ
  simp only [Set.mem_setOf_eq] at hγ
  by_contra hn
  have hb : ∀ α, (‖f.coeff α‖ * laurentWeight s α) *
      (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) ≤ δ * (A + B) := by
    intro α
    by_cases h1 : δ ≤ ‖f.coeff α‖ * laurentWeight s α
    · have h2 : ¬ δ ≤ ‖g.coeff (γ - α)‖ * laurentWeight s (γ - α) := by
        intro h2
        exact hn ⟨(α, γ - α), Set.mk_mem_prod h1 h2, by simp⟩
      push Not at h2
      have := le_gn f α
      have := wn_nonneg hs g.coeff (γ - α)
      nlinarith
    · push Not at h1
      have := le_gn g (γ - α)
      have := wn_nonneg hs f.coeff α
      nlinarith
  have := conv_bound hs f.coeff g.coeff γ (by positivity) hb
  linarith

end basics

section alg
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]

lemma tz_sum {ι : Type*} {F : ι → K} (h : Tendsto F cofinite (𝓝 0)) : Summable F :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h

lemma tz_comp {ι ι' : Type*} {F : ι → K} (h : Tendsto F cofinite (𝓝 0)) {e : ι' → ι}
    (he : Function.Injective e) : Tendsto (F ∘ e) cofinite (𝓝 0) :=
  h.comp he.tendsto_cofinite

lemma conv_summable {a b : (Fin n → ℤ) → K} (ha : Tendsto a cofinite (𝓝 0))
    (hb : Tendsto b cofinite (𝓝 0)) (γ : Fin n → ℤ) :
    Summable (fun α => a α * b (γ - α)) := by
  apply tz_sum
  have := tz_comp (tendsto_mul_cofinite_nhds_zero ha hb)
    (e := fun α : Fin n → ℤ => (α, γ - α)) (fun x y h => (Prod.ext_iff.1 h).1)
  exact this

lemma conv_comm' (a b : (Fin n → ℤ) → K) : conv a b = conv b a := by
  funext γ
  show ∑' α, a α * b (γ - α) = ∑' β, b β * a (γ - β)
  rw [← (Equiv.subLeft γ).tsum_eq (fun β => b β * a (γ - β))]
  congr 1; funext α; simp [Equiv.subLeft_apply, mul_comm]

lemma conv_add' {a b c : (Fin n → ℤ) → K} (ha : Tendsto a cofinite (𝓝 0))
    (hb : Tendsto b cofinite (𝓝 0)) (hc : Tendsto c cofinite (𝓝 0)) :
    conv a (b + c) = conv a b + conv a c := by
  funext γ
  simp only [conv, Pi.add_apply, mul_add]
  exact (conv_summable ha hb γ).tsum_add (conv_summable ha hc γ)

lemma conv_smul' (c : K) (a b : (Fin n → ℤ) → K) : conv (c • a) b = c • conv a b := by
  funext γ
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

lemma conv_assoc' {a b c : (Fin n → ℤ) → K} (ha : Tendsto a cofinite (𝓝 0))
    (hb : Tendsto b cofinite (𝓝 0)) (hc : Tendsto c cofinite (𝓝 0)) :
    conv (conv a b) c = conv a (conv b c) := by
  funext γ
  let T : (Fin n → ℤ) × (Fin n → ℤ) → K := fun p => a p.1 * b (p.2 - p.1) * c (γ - p.2)
  have hT : Tendsto T cofinite (𝓝 0) := by
    have h3 := tendsto_mul_cofinite_nhds_zero (tendsto_mul_cofinite_nhds_zero ha hb) hc
    have := tz_comp h3 (e := fun p : (Fin n → ℤ) × (Fin n → ℤ) => ((p.1, p.2 - p.1), γ - p.2))
      (by
        intro x y h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, _⟩ := h
        refine Prod.ext h1 ?_
        have := congrArg (· + x.1) h2
        simp only [sub_add_cancel] at this
        rw [this, h1, sub_add_cancel])
    exact this
  have hTs : Summable T := tz_sum hT
  have hT1 : ∀ α, Summable (fun β => T (α, β)) := fun α =>
    tz_sum (tz_comp hT (e := fun β => (α, β)) (fun x y h => (Prod.ext_iff.1 h).2))
  have hT2 : ∀ β, Summable (fun α => T (α, β)) := fun β =>
    tz_sum (tz_comp hT (e := fun α => (α, β)) (fun x y h => (Prod.ext_iff.1 h).1))
  have lhs : conv (conv a b) c γ = ∑' β, ∑' α, T (α, β) := by
    simp only [conv, T]
    congr 1; funext β
    rw [tsum_mul_right]
  have rhs : conv a (conv b c) γ = ∑' α, ∑' β, T (α, β) := by
    simp only [conv, T]
    congr 1; funext α
    rw [← tsum_mul_left]
    rw [← (Equiv.subRight α).tsum_eq]
    congr 1; funext β
    simp only [Equiv.subRight_apply]
    rw [mul_assoc]
    congr 3
    abel
  rw [lhs, rhs]
  exact hTs.tsum_comm' hT1 hT2

/-- monomials -/
def mono (α0 : Fin n → ℤ) : PolyannulusSeries K n s :=
  ⟨fun α => if α = α0 then 1 else 0, by
    rw [tendsto_cof_iff (φ := fun α => ‖(if α = α0 then (1:K) else 0)‖ * laurentWeight s α)
      (fun α => mul_nonneg (norm_nonneg _) (lw_pos hs.out α).le)]
    intro ε hε
    apply (Set.finite_singleton α0).subset
    intro α hα
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp only [Set.mem_setOf_eq, h, if_false, norm_zero, zero_mul] at hα
    linarith⟩

instance : Zero (PolyannulusSeries K n s) := ⟨⟨0, by simpa using tendsto_const_nhds⟩⟩
instance : Add (PolyannulusSeries K n s) := ⟨fun f g => ⟨f.coeff + g.coeff, by
  apply tz_of_le 1 (fun α => wn_nonneg hs.out _ α) _ (tz_add f.tendsto_zero g.tendsto_zero)
  intro α
  rw [one_mul, ← add_mul]
  gcongr
  · exact (lw_pos hs.out α).le
  · exact norm_add_le _ _⟩⟩
instance : Neg (PolyannulusSeries K n s) := ⟨fun f => ⟨-f.coeff, by simpa using f.tendsto_zero⟩⟩
instance : Sub (PolyannulusSeries K n s) := ⟨fun f g => ⟨f.coeff - g.coeff, by
  apply tz_of_le 1 (fun α => wn_nonneg hs.out _ α) _ (tz_add f.tendsto_zero g.tendsto_zero)
  intro α
  rw [one_mul, ← add_mul]
  gcongr
  · exact (lw_pos hs.out α).le
  · exact norm_sub_le _ _⟩⟩
instance : SMul K (PolyannulusSeries K n s) := ⟨fun c f => ⟨c • f.coeff, by
  apply tz_of_le ‖c‖ (fun α => wn_nonneg hs.out _ α) _ f.tendsto_zero
  intro α
  simp [norm_mul, mul_assoc]⟩⟩
instance : SMul ℕ (PolyannulusSeries K n s) := ⟨fun m f => ⟨m • f.coeff, by
  apply tz_of_le m (fun α => wn_nonneg hs.out _ α) _ f.tendsto_zero
  intro α
  rw [← mul_assoc]
  gcongr
  · exact (lw_pos hs.out α).le
  · exact norm_nsmul_le⟩⟩
instance : SMul ℤ (PolyannulusSeries K n s) := ⟨fun m f => ⟨m • f.coeff, by
  apply tz_of_le ‖m‖ (fun α => wn_nonneg hs.out _ α) _ f.tendsto_zero
  intro α
  rw [← mul_assoc]
  gcongr
  · exact (lw_pos hs.out α).le
  · exact norm_zsmul_le _ _⟩⟩
noncomputable instance : Mul (PolyannulusSeries K n s) :=
  ⟨fun f g => ⟨conv f.coeff g.coeff, conv_null hs.out f g⟩⟩
instance : One (PolyannulusSeries K n s) := ⟨mono 0⟩

@[simp] lemma coeff_zero' : (0 : PolyannulusSeries K n s).coeff = 0 := rfl
@[simp] lemma coeff_add' (f g : PolyannulusSeries K n s) : (f + g).coeff = f.coeff + g.coeff := rfl
@[simp] lemma coeff_neg' (f : PolyannulusSeries K n s) : (-f).coeff = -f.coeff := rfl
@[simp] lemma coeff_sub' (f g : PolyannulusSeries K n s) : (f - g).coeff = f.coeff - g.coeff := rfl
@[simp] lemma coeff_smul' (c : K) (f : PolyannulusSeries K n s) : (c • f).coeff = c • f.coeff := rfl
lemma coeff_mul' (f g : PolyannulusSeries K n s) : (f * g).coeff = conv f.coeff g.coeff := rfl
lemma coeff_one' : (1 : PolyannulusSeries K n s).coeff = fun α => if α = 0 then 1 else 0 := rfl
@[simp] lemma coeff_mono (α0 α : Fin n → ℤ) :
    (mono α0 : PolyannulusSeries K n s).coeff α = if α = α0 then 1 else 0 := rfl

instance instACG : AddCommGroup (PolyannulusSeries K n s) :=
  Function.Injective.addCommGroup (fun f : PolyannulusSeries K n s => f.coeff)
    (fun _ _ h => ext' h) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma conv_one_left (b : (Fin n → ℤ) → K) :
    conv (fun α => if α = 0 then (1 : K) else 0) b = b := by
  funext γ
  simp only [conv]
  rw [tsum_eq_single 0]
  · simp
  · intro α hα; simp [hα]

noncomputable instance instCR : CommRing (PolyannulusSeries K n s) :=
  { instACG with
    mul_assoc := fun f g h => ext' (conv_assoc' (coeff_tz hs.out f) (coeff_tz hs.out g)
      (coeff_tz hs.out h))
    one_mul := fun f => ext' (conv_one_left f.coeff)
    mul_one := fun f => ext' (by
      rw [coeff_mul', conv_comm']; exact conv_one_left f.coeff)
    zero_mul := fun f => ext' (by funext γ; simp [coeff_mul', conv])
    mul_zero := fun f => ext' (by funext γ; simp [coeff_mul', conv])
    left_distrib := fun f g h => ext' (conv_add' (coeff_tz hs.out f) (coeff_tz hs.out g)
      (coeff_tz hs.out h))
    right_distrib := fun f g h => ext' (by
      rw [coeff_mul', coeff_add', conv_comm', conv_add' (coeff_tz hs.out h)
        (coeff_tz hs.out f) (coeff_tz hs.out g), conv_comm' h.coeff, conv_comm' h.coeff]; rfl)
    mul_comm := fun f g => ext' (conv_comm' f.coeff g.coeff) }

noncomputable def gnorm : AddGroupNorm (PolyannulusSeries K n s) where
  toFun := gaussNorm
  map_zero' := le_antisymm (gn_le (fun α => by simp)) (gn_nonneg hs.out _)
  add_le' f g := gn_le fun α => by
    calc ‖(f + g).coeff α‖ * laurentWeight s α
        ≤ (‖f.coeff α‖ + ‖g.coeff α‖) * laurentWeight s α := by
          gcongr
          · exact (lw_pos hs.out α).le
          · exact norm_add_le _ _
      _ ≤ gaussNorm f + gaussNorm g := by
          rw [add_mul]; exact add_le_add (le_gn f α) (le_gn g α)
  neg' f := by
    show gaussNorm (-f) = gaussNorm f
    unfold gaussNorm
    congr 1; funext α; simp
  eq_zero_of_map_eq_zero' f hf := by
    apply ext'; funext α
    have h1 := le_gn f α
    have hf' : gaussNorm f = 0 := hf
    rw [hf'] at h1
    have hw := lw_pos hs.out α
    have : ‖f.coeff α‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (f.coeff α)]) (norm_nonneg _)
    simpa using this

noncomputable instance instNACG : NormedAddCommGroup (PolyannulusSeries K n s) :=
  gnorm.toNormedAddCommGroup

lemma norm_def' (f : PolyannulusSeries K n s) : ‖f‖ = gaussNorm f := rfl

noncomputable instance instNCR : NormedCommRing (PolyannulusSeries K n s) :=
  { instNACG, instCR with
    norm_mul_le := fun f g => by
      show gaussNorm (f * g) ≤ gaussNorm f * gaussNorm g
      apply gn_le
      intro γ
      apply conv_bound hs.out f.coeff g.coeff γ
        (mul_nonneg (gn_nonneg hs.out f) (gn_nonneg hs.out g))
      intro α
      exact mul_le_mul (le_gn f α) (le_gn g _) (wn_nonneg hs.out _ _) (gn_nonneg hs.out f) }

noncomputable def coeffHom : PolyannulusSeries K n s →+ ((Fin n → ℤ) → K) where
  toFun f := f.coeff
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance instMod : Module K (PolyannulusSeries K n s) :=
  Function.Injective.module K coeffHom (fun _ _ h => ext' h) (fun _ _ => rfl)

noncomputable instance instAlg' : Algebra K (PolyannulusSeries K n s) :=
  Algebra.ofModule (fun c f g => ext' (by
      show conv (c • f.coeff) g.coeff = c • conv f.coeff g.coeff
      exact conv_smul' c _ _))
    (fun c f g => ext' (by
      show conv f.coeff (c • g.coeff) = c • conv f.coeff g.coeff
      rw [conv_comm', conv_smul', conv_comm']))

noncomputable instance instNA : NormedAlgebra K (PolyannulusSeries K n s) :=
  { instAlg' with
    norm_smul_le := fun c f => by
      show gaussNorm (c • f) ≤ ‖c‖ * gaussNorm f
      apply gn_le
      intro α
      simp only [coeff_smul', Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_gn f α) (norm_nonneg c) }

instance instUM : IsUltrametricDist (PolyannulusSeries K n s) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro f g
  show gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g)
  apply gn_le
  intro α
  simp only [coeff_add', Pi.add_apply]
  calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α
      ≤ max ‖f.coeff α‖ ‖g.coeff α‖ * laurentWeight s α := by
        gcongr
        · exact (lw_pos hs.out α).le
        · exact IsUltrametricDist.norm_add_le_max _ _
    _ = max (‖f.coeff α‖ * laurentWeight s α) (‖g.coeff α‖ * laurentWeight s α) :=
        max_mul_of_nonneg _ _ (lw_pos hs.out α).le
    _ ≤ max (gaussNorm f) (gaussNorm g) := max_le_max (le_gn f α) (le_gn g α)

instance instCS : CompleteSpace (PolyannulusSeries K n s) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc : ∀ α, CauchySeq (fun m => (u m).coeff α) := by
    intro α
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm m' hm' => ?_⟩
    have := hN m hm m' hm'
    rw [dist_eq_norm] at this ⊢
    calc ‖(u m).coeff α - (u m').coeff α‖ = ‖(u m - u m').coeff α‖ := rfl
      _ ≤ gaussNorm (u m - u m') := coeff_le_gn hs.out _ α
      _ < ε := this
  choose c hc' using fun α => cauchySeq_tendsto_of_complete (hc α)
  have key : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ α,
      ‖c α - (u m).coeff α‖ * laurentWeight s α ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm α => ?_⟩
    have hlim : Tendsto (fun m' => ‖(u m').coeff α - (u m).coeff α‖ * laurentWeight s α)
        atTop (𝓝 (‖c α - (u m).coeff α‖ * laurentWeight s α)) :=
      (((hc' α).sub_const _).norm).mul_const _
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with m' hm'
    have := hN m' hm' m hm
    rw [dist_eq_norm] at this
    exact (le_gn (u m' - u m) α).trans this.le
  have cnull : Tendsto (fun α => ‖c α‖ * laurentWeight s α) cofinite (𝓝 0) := by
    rw [tendsto_cof_iff (fun α => wn_nonneg hs.out c α)]
    intro ε hε
    obtain ⟨N, hN⟩ := key (ε/2) (by positivity)
    have hfin := (tendsto_cof_iff (fun α => wn_nonneg hs.out (u N).coeff α)).1
      (u N).tendsto_zero (ε/2) (by positivity)
    apply hfin.subset
    intro α hα
    simp only [Set.mem_setOf_eq] at hα ⊢
    by_contra h
    push Not at h
    have h1 := hN N le_rfl α
    have h2 : ‖c α‖ ≤ ‖c α - (u N).coeff α‖ + ‖(u N).coeff α‖ := norm_le_norm_sub_add _ _
    have hw := lw_pos hs.out α
    nlinarith
  refine ⟨⟨c, cnull⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε/2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have : gaussNorm (u m - ⟨c, cnull⟩) ≤ ε / 2 := by
    apply gn_le
    intro α
    rw [coeff_sub', Pi.sub_apply, norm_sub_rev]
    exact hN m hm α
  show gaussNorm (u m - ⟨c, cnull⟩) < ε
  linarith

end alg

section iota
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]

lemma mono_mul' (α β : Fin n → ℤ) :
    (mono (α + β) : PolyannulusSeries K n s) = mono α * mono β := by
  apply ext'; funext γ
  rw [coeff_mul']
  simp only [conv, coeff_mono]
  rw [tsum_eq_single α]
  · simp only [if_true, one_mul]
    by_cases h : γ = α + β
    · simp [h]
    · have : γ - α ≠ β := fun h' => h (by rw [← h']; abel)
      simp [h, this]
  · intro δ hδ; simp [hδ]

noncomputable def monoM : Multiplicative (Fin n → ℤ) →* PolyannulusSeries K n s where
  toFun a := mono a.toAdd
  map_one' := rfl
  map_mul' a b := mono_mul' a.toAdd b.toAdd

noncomputable def iota : TorusCoordRing K n →ₐ[K] PolyannulusSeries K n s :=
  AddMonoidAlgebra.lift K (PolyannulusSeries K n s) (Fin n → ℤ) monoM

lemma iota_single (α : Fin n → ℤ) (a : K) :
    (iota (AddMonoidAlgebra.single α a) : PolyannulusSeries K n s) = a • mono α := by
  simp [iota, AddMonoidAlgebra.lift_single, monoM]

lemma coeff_iota (p : TorusCoordRing K n) :
    (iota p : PolyannulusSeries K n s).coeff = fun β => p.coeff β := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => funext β; simp
  | add p q hp hq =>
    rw [map_add, coeff_add', hp, hq]; funext β; simp [AddMonoidAlgebra.coeff_add]
  | single α a =>
    rw [iota_single]; funext β
    by_cases h : β = α
    · subst h; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    · simp [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm h]

lemma norm_mono (α : Fin n → ℤ) : ‖(mono α : PolyannulusSeries K n s)‖ ≤ laurentWeight s α := by
  rw [norm_def']
  apply gn_le
  intro β
  rw [coeff_mono]
  by_cases h : β = α
  · subst h; simp
  · simp only [h, if_false, norm_zero, zero_mul]; exact (lw_pos hs.out α).le

lemma iota_dense : DenseRange (iota : TorusCoordRing K n → PolyannulusSeries K n s) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hfin := (tendsto_cof_iff (fun α => wn_nonneg hs.out f.coeff α)).1 f.tendsto_zero
    (ε/2) (by positivity)
  classical
  refine ⟨∑ α ∈ hfin.toFinset, AddMonoidAlgebra.single α (f.coeff α), ?_⟩
  rw [dist_eq_norm]
  have hsum : (iota (∑ α ∈ hfin.toFinset, AddMonoidAlgebra.single α (f.coeff α)) :
      PolyannulusSeries K n s).coeff
      = ∑ α ∈ hfin.toFinset, (iota (AddMonoidAlgebra.single α (f.coeff α)) :
        PolyannulusSeries K n s).coeff := by
    rw [map_sum]; exact map_sum coeffHom _ _
  have hc : ∀ β, (f - iota (∑ α ∈ hfin.toFinset, AddMonoidAlgebra.single α (f.coeff α))).coeff β
      = if β ∈ hfin.toFinset then 0 else f.coeff β := by
    intro β
    rw [coeff_sub', Pi.sub_apply, hsum, Finset.sum_apply]
    simp only [iota_single, coeff_smul', Pi.smul_apply, coeff_mono, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  have : ‖f - iota (∑ α ∈ hfin.toFinset, AddMonoidAlgebra.single α (f.coeff α))‖ ≤ ε / 2 := by
    rw [norm_def']
    apply gn_le
    intro β
    rw [hc]
    split_ifs with h
    · simp; positivity
    · simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at h
      exact h.le
  linarith

end iota

section resS
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n : ℕ} {s t : ℝ} [hs : Fact (1 ≤ s)] [ht : Fact (1 ≤ t)]

lemma lw_mono (hst : s ≤ t) (α : Fin n → ℤ) : laurentWeight s α ≤ laurentWeight t α :=
  pow_le_pow_left₀ (by linarith [hs.out]) hst _

noncomputable def resG (hst : s ≤ t) :
    PolyannulusSeries K n t →ₐ[K] PolyannulusSeries K n s where
  toFun f := ⟨f.coeff, tz_of_le 1 (fun α => wn_nonneg hs.out f.coeff α)
    (fun α => by rw [one_mul]; exact mul_le_mul_of_nonneg_left (lw_mono hst α) (norm_nonneg _))
    f.tendsto_zero⟩
  map_one' := ext' rfl
  map_mul' _ _ := ext' rfl
  map_zero' := ext' rfl
  map_add' _ _ := ext' rfl
  commutes' _ := ext' rfl

lemma coeff_resG (hst : s ≤ t) (f : PolyannulusSeries K n t) :
    (resG hst f : PolyannulusSeries K n s).coeff = f.coeff := rfl

lemma norm_resG (hst : s ≤ t) (f : PolyannulusSeries K n t) :
    ‖(resG hst f : PolyannulusSeries K n s)‖ ≤ ‖f‖ := by
  rw [norm_def', norm_def']
  apply gn_le
  intro α
  rw [coeff_resG]
  exact (mul_le_mul_of_nonneg_left (lw_mono hst α) (norm_nonneg _)).trans (le_gn f α)

lemma cont_resG (hst : s ≤ t) :
    Continuous (resG hst : PolyannulusSeries K n t → PolyannulusSeries K n s) :=
  AddMonoidHomClass.continuous_of_bound (resG hst) 1 (fun f => by
    rw [one_mul]; exact norm_resG hst f)

lemma resG_iota (hst : s ≤ t) (p : TorusCoordRing K n) :
    resG hst (iota p : PolyannulusSeries K n t) = (iota p : PolyannulusSeries K n s) := by
  apply ext'
  rw [coeff_resG, coeff_iota, coeff_iota]

end resS

section extn
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

lemma norm_prod_le_C (ι : Type*) (t : Finset ι) (f : ι → B) :
    ‖∏ i ∈ t, f i‖ ≤ max ‖(1 : B)‖ 1 * ∏ i ∈ t, ‖f i‖ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc ‖f a * ∏ i ∈ t, f i‖ ≤ ‖f a‖ * ‖∏ i ∈ t, f i‖ := norm_mul_le _ _
      _ ≤ ‖f a‖ * (max ‖(1 : B)‖ 1 * ∏ i ∈ t, ‖f i‖) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring

lemma norm_pow_le_C (y : B) (m : ℕ) : ‖y ^ m‖ ≤ max ‖(1 : B)‖ 1 * ‖y‖ ^ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · calc ‖y ^ m‖ ≤ ‖y‖ ^ m := norm_pow_le' y h
      _ ≤ max ‖(1 : B)‖ 1 * ‖y‖ ^ m :=
          le_mul_of_one_le_left (by positivity) (le_max_right _ _)

lemma pi_single_eq (i : Fin n) (z : ℤ) :
    (Pi.single i z : Fin n → ℤ) =
      if 0 ≤ z then z.natAbs • (Pi.single i 1 : Fin n → ℤ)
      else z.natAbs • (Pi.single i (-1) : Fin n → ℤ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  · split_ifs <;> simp [hj]

lemma mono_bound (φ : TorusCoordRing K n →ₐ[K] B) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin n, ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ≤ M ∧
      ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ M) (α : Fin n → ℤ) :
    ‖φ (AddMonoidAlgebra.single α 1)‖ ≤
      max ‖(1 : B)‖ 1 ^ (n + 1) * M ^ (∑ i : Fin n, (α i).natAbs) := by
  set C0 := max ‖(1 : B)‖ 1 with hC0
  have hC0p : 0 ≤ C0 := by positivity
  have e : (AddMonoidAlgebra.single α (1 : K) : TorusCoordRing K n) =
      ∏ i : Fin n, AddMonoidAlgebra.single (Pi.single i (α i)) 1 := by
    rw [AddMonoidAlgebra.prod_single, Finset.univ_sum_single, Finset.prod_const_one]
  have hfac : ∀ i : Fin n, ‖φ (AddMonoidAlgebra.single (Pi.single i (α i)) (1 : K))‖ ≤
      C0 * M ^ (α i).natAbs := by
    intro i
    rw [pi_single_eq]
    split_ifs
    · rw [← one_pow (M := K) (α i).natAbs, ← AddMonoidAlgebra.single_pow, map_pow]
      exact (norm_pow_le_C _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (h i).1 _) hC0p)
    · rw [← one_pow (M := K) (α i).natAbs, ← AddMonoidAlgebra.single_pow, map_pow]
      exact (norm_pow_le_C _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (h i).2 _) hC0p)
  rw [e, map_prod]
  calc ‖∏ i : Fin n, φ (AddMonoidAlgebra.single (Pi.single i (α i)) 1)‖
      ≤ C0 * ∏ i : Fin n, ‖φ (AddMonoidAlgebra.single (Pi.single i (α i)) 1)‖ :=
        norm_prod_le_C _ _ _
    _ ≤ C0 * ∏ i : Fin n, (C0 * M ^ (α i).natAbs) := by
        gcongr with i
        exact hfac i
    _ = C0 ^ (n + 1) * M ^ (∑ i : Fin n, (α i).natAbs) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, pow_succ]
        ring

variable (φ : TorusCoordRing K n →ₐ[K] B) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ α, ‖φ (AddMonoidAlgebra.single α 1)‖ ≤ C * laurentWeight s α)
include hC hb

lemma ext_summable (f : PolyannulusSeries K n s) :
    Summable (fun α => f.coeff α • φ (AddMonoidAlgebra.single α 1)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tz_of_le C (fun _ => norm_nonneg _) _ f.tendsto_zero
  intro α
  calc ‖f.coeff α • φ (AddMonoidAlgebra.single α 1)‖
      ≤ ‖f.coeff α‖ * ‖φ (AddMonoidAlgebra.single α 1)‖ := norm_smul_le _ _
    _ ≤ ‖f.coeff α‖ * (C * laurentWeight s α) :=
        mul_le_mul_of_nonneg_left (hb α) (norm_nonneg _)
    _ = C * (‖f.coeff α‖ * laurentWeight s α) := by ring

noncomputable def extL : PolyannulusSeries K n s →ₗ[K] B where
  toFun f := ∑' α, f.coeff α • φ (AddMonoidAlgebra.single α 1)
  map_add' f g := by
    simp only [coeff_add', Pi.add_apply, add_smul]
    exact (ext_summable φ hC hb f).tsum_add (ext_summable φ hC hb g)
  map_smul' c f := by
    simp only [coeff_smul', Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (ext_summable φ hC hb f).tsum_const_smul c

lemma extL_bound (f : PolyannulusSeries K n s) : ‖extL φ hC hb f‖ ≤ C * ‖f‖ := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg hC (norm_nonneg _))
  intro α
  calc ‖f.coeff α • φ (AddMonoidAlgebra.single α 1)‖
      ≤ ‖f.coeff α‖ * ‖φ (AddMonoidAlgebra.single α 1)‖ := norm_smul_le _ _
    _ ≤ ‖f.coeff α‖ * (C * laurentWeight s α) :=
        mul_le_mul_of_nonneg_left (hb α) (norm_nonneg _)
    _ = C * (‖f.coeff α‖ * laurentWeight s α) := by ring
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (le_gn f α) hC

lemma extL_cont : Continuous (extL φ hC hb) :=
  AddMonoidHomClass.continuous_of_bound (extL φ hC hb) C (extL_bound φ hC hb)

lemma extL_iota (p : TorusCoordRing K n) : extL φ hC hb (iota p) = φ p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | single α a =>
    rw [iota_single, map_smul]
    have e1 : extL φ hC hb (mono α) = φ (AddMonoidAlgebra.single α 1) := by
      show ∑' β, (mono α : PolyannulusSeries K n s).coeff β • φ (AddMonoidAlgebra.single β 1) = _
      rw [tsum_eq_single α]
      · simp
      · intro β hβ; simp [hβ]
    rw [e1, ← map_smul, AddMonoidAlgebra.smul_single', mul_one]

lemma extL_mul (f g : PolyannulusSeries K n s) :
    extL φ hC hb (f * g) = extL φ hC hb f * extL φ hC hb g := by
  have hc := extL_cont φ hC hb
  refine DenseRange.induction_on₂ (p := fun f g => extL φ hC hb (f * g) =
    extL φ hC hb f * extL φ hC hb g) iota_dense ?_ ?_ f g
  · exact isClosed_eq (hc.comp (continuous_fst.mul continuous_snd))
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
  · intro p q
    rw [← map_mul, extL_iota, extL_iota, extL_iota, map_mul]

noncomputable def extA : PolyannulusSeries K n s →ₐ[K] B where
  toFun := extL φ hC hb
  map_one' := by
    have := extL_iota φ hC hb 1
    rw [map_one (iota : TorusCoordRing K n →ₐ[K] PolyannulusSeries K n s), map_one φ] at this
    exact this
  map_mul' := extL_mul φ hC hb
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [← AlgHom.commutes (iota : TorusCoordRing K n →ₐ[K] PolyannulusSeries K n s) c]
    show extL φ hC hb (iota (algebraMap K (TorusCoordRing K n) c)) = _
    rw [extL_iota, AlgHom.commutes]

lemma extA_cont : Continuous (extA φ hC hb) := extL_cont φ hC hb

lemma extA_comp : (extA φ hC hb).comp iota = φ := by
  apply AlgHom.ext
  intro p
  exact extL_iota φ hC hb p

omit hC hb in
lemma alg_uniq (Φ1 Φ2 : PolyannulusSeries K n s →ₐ[K] B) (h1 : Continuous Φ1)
    (h2 : Continuous Φ2) (h : Φ1.comp iota = Φ2.comp iota) : Φ1 = Φ2 := by
  apply AlgHom.ext
  intro f
  have := iota_dense.equalizer h1 h2 (funext fun p => congrArg (fun F => F p) h)
  exact congrFun this f

end extn

section fin
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n : ℕ}

lemma lw_single {s : ℝ} (i : Fin n) (z : ℤ) :
    laurentWeight s (Pi.single i z : Fin n → ℤ) = s ^ z.natAbs := by
  unfold laurentWeight
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma pow_bound_le {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ m : ℕ, 1 ≤ m → a ^ m ≤ C * b ^ m) : a ≤ b := by
  by_contra hab
  push Not at hab
  have h1 : 1 < a / b := by rw [lt_div_iff₀ hb]; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C h1
  have hm' := h (m + 1) (by omega)
  have h2 : (a / b) ^ m ≤ (a / b) ^ (m + 1) := pow_le_pow_right₀ h1.le (by omega)
  have h3 : (a / b) ^ (m + 1) ≤ C := by
    rw [div_pow, div_le_iff₀ (by positivity)]; exact hm'
  linarith

lemma exists_k {r : ℝ} (hr : 1 < r) (a : Fin n → ℝ) : ∃ k : ℕ, ∀ i, a i ≤ r ^ k := by
  choose kf hkf using fun i => pow_unbounded_of_one_lt (a i) hr
  refine ⟨Finset.univ.sup kf, fun i => (hkf i).le.trans ?_⟩
  exact pow_le_pow_right₀ hr.le (Finset.le_sup (Finset.mem_univ i))

lemma pt_bound {s : ℝ} [hs : Fact (1 ≤ s)] (Φ : PolyannulusSeries K n s →ₐ[K] K)
    (hc : Continuous Φ) (α : Fin n → ℤ) (hα : laurentWeight s α = s) :
    ‖Φ (iota (AddMonoidAlgebra.single α 1))‖ ≤ s := by
  let ΦL : PolyannulusSeries K n s →L[K] K := ⟨Φ.toLinearMap, hc⟩
  have hCb : ∀ f, ‖Φ f‖ ≤ ‖ΦL‖ * ‖f‖ := fun f => ΦL.le_opNorm f
  set C := ‖ΦL‖
  have hn : ‖(iota (AddMonoidAlgebra.single α (1 : K)) : PolyannulusSeries K n s)‖ ≤ s := by
    rw [iota_single, one_smul]
    calc ‖(mono α : PolyannulusSeries K n s)‖ ≤ laurentWeight s α := norm_mono α
      _ = s := hα
  apply pow_bound_le (norm_nonneg _) (by linarith [hs.out]) (C := C)
  intro m hm
  rw [← norm_pow, ← map_pow]
  calc ‖Φ ((iota (AddMonoidAlgebra.single α 1)) ^ m)‖
      ≤ C * ‖(iota (AddMonoidAlgebra.single α (1 : K)) : PolyannulusSeries K n s) ^ m‖ :=
        hCb _
    _ ≤ C * ‖(iota (AddMonoidAlgebra.single α (1 : K)) : PolyannulusSeries K n s)‖ ^ m := by
        gcongr; exact norm_pow_le' _ hm
    _ ≤ C * s ^ m := by gcongr

lemma xx_inv (i : Fin n) :
    (AddMonoidAlgebra.single (Pi.single i 1) (1 : K) : TorusCoordRing K n) *
      AddMonoidAlgebra.single (Pi.single i (-1)) 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
    mul_one, AddMonoidAlgebra.one_def]

lemma sph_eq {r : ℝ} (hr : 1 < r) (k : ℕ) (u : Kˣ)
    (h : ‖(u : K)‖ ≤ r ^ k ∧ ‖(u : K)⁻¹‖ ≤ r ^ (-(k : ℤ))) : ‖(u : K)‖ = r ^ k := by
  have hu : 0 < ‖(u : K)‖ := norm_pos_iff.2 u.ne_zero
  have hrk : 0 < r ^ k := by positivity
  rw [norm_inv, zpow_neg, zpow_natCast] at h
  have := (inv_le_inv₀ hu hrk).1 h.2
  linarith [h.1]

theorem sol : type_of% @OMA.S_mo_321330.main := by
  intro K _ _ _ n r hr
  have hF : ∀ k : ℕ, Fact (1 ≤ r ^ k) := fun k => ⟨one_le_pow₀ hr.le⟩
  refine ⟨fun k => inferInstance, fun k => inferInstance, fun k => inferInstance,
    fun k => inferInstance, fun k => iota, fun {k m} h => resG (pow_le_pow_right₀ hr.le h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k f; rfl
  · intro k f g γ; rfl
  · intro k α a β
    rw [iota_single]
    show a * (if β = α then 1 else 0) = _
    simp
  · intro k m h
    exact ⟨cont_resG _, fun f α => rfl, fun p => resG_iota _ p⟩
  · intro B _ _ _ _ φ
    obtain ⟨k₀, hk₀⟩ := exists_k hr (fun i => max ‖φ (torusVar K i)‖
      ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖)
    refine ⟨k₀, ?_, ?_⟩
    · intro k hk
      have hM : ∀ i : Fin n, ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ≤ r ^ k ∧
          ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ r ^ k := by
        intro i
        have h1 := (hk₀ i).trans (pow_le_pow_right₀ hr.le hk)
        exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
      have hb : ∀ α, ‖φ (AddMonoidAlgebra.single α 1)‖ ≤
          max ‖(1 : B)‖ 1 ^ (n + 1) * laurentWeight (r ^ k) α :=
        fun α => mono_bound φ (by positivity) hM α
      have hC : 0 ≤ max ‖(1 : B)‖ 1 ^ (n + 1) := by positivity
      refine ⟨extA φ hC hb, ⟨extA_cont φ hC hb, extA_comp φ hC hb⟩, ?_⟩
      rintro Φ' ⟨hc', hcomp'⟩
      exact alg_uniq Φ' _ hc' (extA_cont φ hC hb) (hcomp'.trans (extA_comp φ hC hb).symm)
    · intro k m hkm Φk Φm hck hk hcm hm
      refine alg_uniq _ Φm ?_ hcm ?_
      · exact hck.comp (cont_resG (pow_le_pow_right₀ hr.le hkm))
      apply AlgHom.ext
      intro p
      simp only [AlgHom.comp_apply, resG_iota]
      rw [← AlgHom.comp_apply, hk, ← AlgHom.comp_apply, hm]
  · intro k φ
    constructor
    · rintro ⟨Φ, hc, hcomp⟩ i
      have e1 : ∀ p, Φ (iota p) = φ p := fun p => by rw [← hcomp]; rfl
      have hu := pt_bound Φ hc (Pi.single i 1) (by rw [lw_single]; simp)
      have hv := pt_bound Φ hc (Pi.single i (-1)) (by rw [lw_single]; simp)
      rw [e1] at hu hv
      have huv : ‖φ (torusVar K i)‖ * ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ = 1 := by
        rw [← norm_mul, ← map_mul, torusVar, xx_inv, map_one, norm_one]
      refine ⟨?_, hu⟩
      have hrk : 0 < r ^ k := by positivity
      rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀' hrk]
      calc (1 : ℝ) = ‖φ (torusVar K i)‖ * ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ :=
            huv.symm
        _ ≤ ‖φ (torusVar K i)‖ * r ^ k := by gcongr
        _ = r ^ k * ‖φ (torusVar K i)‖ := mul_comm _ _
    · intro hbd
      have hM : ∀ i : Fin n, ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ≤ r ^ k ∧
          ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ r ^ k := by
        intro i
        refine ⟨(hbd i).2, ?_⟩
        have huv : ‖φ (torusVar K i)‖ * ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖
            = 1 := by
          rw [← norm_mul, ← map_mul, torusVar, xx_inv, map_one, norm_one]
        have h1 := (hbd i).1
        rw [zpow_neg, zpow_natCast] at h1
        have hrk : 0 < r ^ k := by positivity
        have hu : 0 < ‖φ (torusVar K i)‖ := lt_of_lt_of_le (inv_pos.2 hrk) h1
        have : ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ = ‖φ (torusVar K i)‖⁻¹ := by
          exact (inv_eq_of_mul_eq_one_right huv).symm
        rw [this]
        rw [inv_le_comm₀ hu hrk]
        exact h1
      have hb : ∀ α, ‖φ (AddMonoidAlgebra.single α 1)‖ ≤
          max ‖(1 : K)‖ 1 ^ (n + 1) * laurentWeight (r ^ k) α :=
        fun α => mono_bound φ (by positivity) hM α
      have hC : 0 ≤ max ‖(1 : K)‖ 1 ^ (n + 1) := by positivity
      exact ⟨extA φ hC hb, extA_cont φ hC hb, extA_comp φ hC hb⟩
  · apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    obtain ⟨k, hk⟩ := exists_k hr (fun i => max ‖(x i : K)‖ ‖(x i : K)‖⁻¹)
    refine ⟨k, fun i => ?_⟩
    have hu : 0 < ‖(x i : K)‖ := norm_pos_iff.2 (x i).ne_zero
    have hrk : 0 < r ^ k := by positivity
    refine ⟨?_, (le_max_left _ _).trans (hk i)⟩
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ hrk hu]
    exact (le_max_right _ _).trans (hk i)
  · intro hn
    constructor
    · intro k1 k2 hne
      rw [Set.disjoint_left]
      intro x h1 h2
      have e1 := sph_eq hr k1 (x ⟨0, hn⟩) (h1 ⟨0, hn⟩)
      have e2 := sph_eq hr k2 (x ⟨0, hn⟩) (h2 ⟨0, hn⟩)
      exact hne (pow_right_injective₀ (by linarith) hr.ne' (e1.symm.trans e2))
    · intro h
      obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
      let x : Fin n → Kˣ := fun _ => Units.mk0 c (norm_pos_iff.1 hc0)
      have hx : x ∈ ⋃ k : ℕ, spherePoints K n r k := h ▸ Set.mem_univ x
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      have e := sph_eq hr k (x ⟨0, hn⟩) (hk ⟨0, hn⟩)
      have : (1 : ℝ) ≤ r ^ k := one_le_pow₀ hr.le
      simp only [x, Units.val_mk0] at e
      linarith

end fin

end OMA.P321330

theorem OMA.solution : type_of% @OMA.S_mo_321330.main := OMA.P321330.sol

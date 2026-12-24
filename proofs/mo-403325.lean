import OMAStatements.S_mo_403325
import Mathlib
open OMA.S_mo_403325 Topology Filter Set
namespace HP
section
variable {𝕜 : Type} [RCLike 𝕜]

/-- Isomorphic to a Hilbert space. -/
def Hilb (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H),
    Nonempty (X ≃L[𝕜] H)

/-- `R` factors through a Hilbert space with constant `c`. -/
def G2 {E X : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (R : E →ₗ[𝕜] X) (c : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (L : E →ₗ[𝕜] H),
    ∀ e, ‖R e‖ ≤ ‖L e‖ ∧ ‖L e‖ ≤ c * ‖e‖

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `T^2 - 2 a T + (a^2+b^2)`. -/
def quad (T : X →L[𝕜] X) (a b : ℝ) : X →L[𝕜] X :=
  T.comp T - ((2 * a : ℝ) : 𝕜) • T + ((a ^ 2 + b ^ 2 : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 X

/-- GP estimate for one operator `S`. -/
def GP (S : X →L[𝕜] X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (E : Submodule 𝕜 X), FiniteDimensional 𝕜 E → ∀ (R : E →ₗ[𝕜] X) (ρ g : ℝ),
    0 ≤ ρ → 0 ≤ g → (∀ e, ‖R e‖ ≤ ρ * ‖e‖) → G2 (S.toLinearMap ∘ₗ R) g → G2 R (C * (ρ + g))
end

private theorem fd_ker {𝕜 : Type} [RCLike 𝕜] {X V : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (f : X →ₗ[𝕜] V) :
    FiniteDimensional 𝕜 (X ⧸ LinearMap.ker f) :=
  f.quotKerEquivRange.symm.finiteDimensional

private theorem fd_inf {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A B : Submodule 𝕜 X) (hA : FiniteDimensional 𝕜 (X ⧸ A)) (hB : FiniteDimensional 𝕜 (X ⧸ B)) :
    FiniteDimensional 𝕜 (X ⧸ (A ⊓ B)) := by
  have h : LinearMap.ker (A.mkQ.prod B.mkQ) = A ⊓ B := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [← h]
  exact fd_ker _

private theorem mazur {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : Submodule 𝕜 X) (hG : FiniteDimensional 𝕜 G) :
    ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ M) ∧
      ∀ g ∈ G, ∀ x ∈ M, ‖g‖ ≤ 2 * ‖g + x‖ := by
  haveI : ProperSpace G := FiniteDimensional.proper 𝕜 G
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : G) 1)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  choose f hf1 hf2 using fun x : X => exists_dual_vector'' 𝕜 x
  haveI := htf.fintype
  let Φ : X →L[𝕜] (t → 𝕜) := ContinuousLinearMap.pi fun v => f ((v : G) : X)
  refine ⟨LinearMap.ker Φ.toLinearMap, Φ.isClosed_ker, fd_ker _, ?_⟩
  intro g hg x hx
  by_cases h0 : g = 0
  · subst h0; simp
  have hpos : 0 < ‖g‖ := norm_pos_iff.mpr h0
  let u : G := (((‖g‖⁻¹ : ℝ) : 𝕜)) • ⟨g, hg⟩
  have hu : u ∈ Metric.sphere (0 : G) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, u, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp (hcov hu)
  have hv1 : ‖(v : X)‖ = 1 := by
    have := hts hv
    simpa using this
  have hd : ‖(u : X) - v‖ < 1 / 4 := by
    have := huv
    rw [Metric.mem_ball, dist_eq_norm] at this
    simpa using this
  have hfx : f (v : X) x = 0 := by
    have h1 : Φ x = 0 := hx
    have := congrFun h1 ⟨v, hv⟩
    simpa [Φ] using this
  have hgu : g = ((‖g‖ : ℝ) : 𝕜) • (u : X) := by
    simp only [u, Submodule.coe_smul, smul_smul]
    rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne']
    simp
  have h1 : 3 / 4 ≤ ‖f (v : X) (u : X)‖ := by
    have e : f (v : X) (v : X) = f (v : X) (u : X) - f (v : X) ((u : X) - v) := by
      rw [map_sub]; ring
    have e2 : ‖f (v : X) (v : X)‖ = 1 := by rw [hf2, hv1]; simp
    have e3 : ‖f (v : X) ((u : X) - v)‖ ≤ 1 / 4 :=
      ((f (v : X)).le_of_opNorm_le (hf1 _) _).trans (by linarith)
    have := norm_sub_le (f (v : X) (u : X)) (f (v : X) ((u : X) - v))
    rw [← e, e2] at this
    linarith
  have h2 : ‖f (v : X) (g + x)‖ ≤ ‖g + x‖ := by
    simpa using (f (v : X)).le_of_opNorm_le (hf1 _) (g + x)
  have h3 : ‖f (v : X) (g + x)‖ = ‖g‖ * ‖f (v : X) (u : X)‖ := by
    rw [map_add, hfx, add_zero]
    conv_lhs => rw [hgu]
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_norm]
  nlinarith

theorem glue {𝕜 : Type} [RCLike 𝕜] {X Z : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (A : X →L[𝕜] Z) (P : ℕ → Submodule 𝕜 X → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ X' : Submodule 𝕜 X, IsClosed (X' : Set X) →
      FiniteDimensional 𝕜 (X ⧸ X') → ∃ F : Submodule 𝕜 X, F ≤ X' ∧ FiniteDimensional 𝕜 F ∧ F ≠ ⊥ ∧
        P n F ∧ ∀ f ∈ F, ‖A f‖ ≤ ε * ‖f‖) :
    ∃ W : Submodule 𝕜 X, IsClosed (W : Set X) ∧ ¬ FiniteDimensional 𝕜 W ∧
      (∀ n, ∃ F : Submodule 𝕜 X, F ≤ W ∧ FiniteDimensional 𝕜 F ∧ P n F) ∧
      ∀ w ∈ W, ‖A w‖ ≤ δ * ‖w‖ := by
  let S := {p : Submodule 𝕜 X × Submodule 𝕜 X // FiniteDimensional 𝕜 p.1 ∧
    IsClosed (p.2 : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ p.2) ∧
      ∀ g ∈ p.1, ∀ x ∈ p.2, ‖g‖ ≤ 2 * ‖g + x‖}
  have hε : ∀ n : ℕ, 0 < δ * (1 / 2) ^ (n + 3) := fun n => by positivity
  have step : ∀ (n : ℕ) (s : S), ∃ (s' : S) (F : Submodule 𝕜 X), F ≤ s.1.2 ∧
      FiniteDimensional 𝕜 F ∧ F ≠ ⊥ ∧ P n F ∧ (∀ f ∈ F, ‖A f‖ ≤ δ * (1 / 2) ^ (n + 3) * ‖f‖) ∧
      s'.1.1 = s.1.1 ⊔ F ∧ s'.1.2 ≤ s.1.2 := by
    rintro n ⟨⟨G, X'⟩, hG, hc, hq, hm⟩
    obtain ⟨F, h1, h2, h3, h4, h5⟩ := h n _ (hε n) X' hc hq
    haveI := hG
    haveI := h2
    obtain ⟨M, m1, m2, m3⟩ := mazur (G ⊔ F) inferInstance
    refine ⟨⟨(G ⊔ F, X' ⊓ M), inferInstance, ?_, fd_inf _ _ hq m2, ?_⟩, F, h1, h2, h3, h4, h5,
      rfl, inf_le_left⟩
    · exact hc.inter m1
    · intro g hg x hx
      exact m3 g hg x hx.2
  choose nxt F hF1 hF2 hF3 hF4 hF5 hn1 hn2 using step
  let s0 : S := ⟨(⊥, ⊤), inferInstance, isClosed_univ,
    Module.Finite.of_surjective (0 : (⊥ : Submodule 𝕜 X) →ₗ[𝕜] (X ⧸ (⊤ : Submodule 𝕜 X)))
      (fun y => ⟨0, Subsingleton.elim _ _⟩), by
      intro g hg x _
      rw [Submodule.mem_bot] at hg
      subst hg; simp⟩
  let st : ℕ → S := fun n => Nat.rec s0 (fun n s => nxt n s) n
  have hst : ∀ n, st (n + 1) = nxt n (st n) := fun n => rfl
  let G : ℕ → Submodule 𝕜 X := fun n => (st n).1.1
  have hG : ∀ n, G (n + 1) = G n ⊔ F n (st n) := fun n => by
    simp only [G, hst]; exact hn1 n (st n)
  have hmono : Monotone G := monotone_nat_of_le_succ fun n => by rw [hG]; exact le_sup_left
  have hb : ∀ n, ∀ g ∈ G n, ∀ x ∈ (st n).1.2, ‖A g‖ ≤ δ * (1 - (1 / 2) ^ n) * ‖g + x‖ := by
    intro n
    induction n with
    | zero =>
      intro g hg x _
      have : g = 0 := by simpa [G, st, s0] using hg
      subst this; simp
    | succ n ih =>
      intro z hz x hx
      have hx' : x ∈ (st n).1.2 := hn2 n (st n) (by rw [← hst]; exact hx)
      have hz' := hz
      rw [hG] at hz'
      obtain ⟨g, hg, f, hf, rfl⟩ := Submodule.mem_sup.mp hz'
      have a1 := ih g hg (f + x) (Submodule.add_mem _ (hF1 n _ hf) hx')
      have a2 := hF5 n _ f hf
      have a3 := (st n).2.2.2.2 g hg (f + x) (Submodule.add_mem _ (hF1 n _ hf) hx')
      have a4 := (st (n + 1)).2.2.2.2 (g + f) hz x hx
      rw [← add_assoc] at a1 a3
      have a5 : ‖f‖ ≤ ‖g + f‖ + ‖g‖ := by
        have := norm_sub_le (g + f) g
        simpa using this
      have a6 : ‖f‖ ≤ 4 * ‖g + f + x‖ := by linarith
      have a7 := mul_le_mul_of_nonneg_left a6 (hε n).le
      have a8 : ‖A (g + f)‖ ≤ ‖A g‖ + ‖A f‖ := by rw [map_add]; exact norm_add_le _ _
      calc ‖A (g + f)‖ ≤ δ * (1 - (1 / 2) ^ n) * ‖g + f + x‖
            + δ * (1 / 2) ^ (n + 3) * (4 * ‖g + f + x‖) := by linarith
        _ = _ := by ring
  let W0 : Submodule 𝕜 X := ⨆ n, G n
  have hW0 : ∀ w ∈ W0, ‖A w‖ ≤ δ * ‖w‖ := by
    intro w hw
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hw
    have := hb n w hn 0 (Submodule.zero_mem _)
    rw [add_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    nlinarith
  have hGW : ∀ n, G n ≤ W0.topologicalClosure := fun n =>
    (le_iSup G n).trans W0.le_topologicalClosure
  refine ⟨W0.topologicalClosure, W0.isClosed_topologicalClosure, ?_, ?_, ?_⟩
  · intro hfd
    have hlt : ∀ n, G n < G (n + 1) := by
      intro n
      refine lt_of_le_of_ne (hmono n.le_succ) fun he => hF3 n (st n) ?_
      rw [Submodule.eq_bot_iff]
      intro f hf
      have h1 : f ∈ G n := by
        rw [he, hG]; exact Submodule.mem_sup_right hf
      have := (st n).2.2.2.2 f h1 (-f) (Submodule.neg_mem _ (hF1 n _ hf))
      simpa using this
    have hr : ∀ n, n ≤ Module.finrank 𝕜 (G n) := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        haveI : FiniteDimensional 𝕜 (G (n + 1)) := (st (n + 1)).2.1
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Submodule.finrank_lt_finrank_of_lt (hlt n)))
    have h1 := hr (Module.finrank 𝕜 W0.topologicalClosure + 1)
    have h2 := Submodule.finrank_mono (hGW (Module.finrank 𝕜 W0.topologicalClosure + 1))
    omega
  · intro n
    refine ⟨F n (st n), le_trans ?_ (hGW (n + 1)), hF2 n _, hF4 n _⟩
    rw [hG]; exact le_sup_right
  · intro w hw
    have hcl : IsClosed {w : X | ‖A w‖ ≤ δ * ‖w‖} :=
      isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
    exact closure_minimal (s := (W0 : Set X)) hW0 hcl hw

theorem dich {𝕜 : Type} [RCLike 𝕜] {X Z : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (A : X →L[𝕜] Z) :
    (∃ X0 : Submodule 𝕜 X, IsClosed (X0 : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ X0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X0, c * ‖x‖ ≤ ‖A x‖) ∨
    (∀ ε : ℝ, 0 < ε → ∃ Y : Submodule 𝕜 X, IsClosed (Y : Set X) ∧ ¬ FiniteDimensional 𝕜 Y ∧
      ∀ y ∈ Y, ‖A y‖ ≤ ε * ‖y‖) := by
  by_cases h : ∃ X0 : Submodule 𝕜 X, IsClosed (X0 : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ X0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X0, c * ‖x‖ ≤ ‖A x‖
  · exact Or.inl h
  refine Or.inr fun ε hε => ?_
  obtain ⟨W, h1, h2, -, h3⟩ := glue A (fun _ _ => True) ε hε (by
    intro n e he X' hc hq
    by_contra hcon
    refine h ⟨X', hc, hq, e, he, fun x hx => ?_⟩
    by_contra hlt
    push_neg at hlt
    refine hcon ⟨Submodule.span 𝕜 {x}, ?_, inferInstance, ?_, trivial, ?_⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact hx
    · rw [Ne, Submodule.span_singleton_eq_bot]
      rintro rfl
      simp at hlt
    · intro f hf
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hf
      rw [map_smul, norm_smul, norm_smul]
      nlinarith [norm_nonneg k, mul_le_mul_of_nonneg_left hlt.le (norm_nonneg k)])
  exact ⟨W, h1, h2, h3⟩

private theorem lift_fam {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (B : E →L[𝕜] X)
    (hB : Function.Injective B) {k : ℕ}
    (v : Fin k → X ⧸ LinearMap.range B.toLinearMap) (hv : LinearIndependent 𝕜 v) :
    ∃ L : (Fin k → 𝕜) →L[𝕜] X, Function.Injective (B.coprod L) ∧
      ∀ c, (LinearMap.range B.toLinearMap).mkQ (L c) = ∑ i, c i • v i := by
  choose x hx using fun i => (LinearMap.range B.toLinearMap).mkQ_surjective (v i)
  have hL : ∀ c, (LinearMap.range B.toLinearMap).mkQ
      ((Fintype.linearCombination 𝕜 x).toContinuousLinearMap c) = ∑ i, c i • v i := by
    intro c
    simp only [LinearMap.coe_toContinuousLinearMap', Fintype.linearCombination_apply, map_sum,
      map_smul, hx]
  refine ⟨(Fintype.linearCombination 𝕜 x).toContinuousLinearMap, ?_, hL⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨e, c⟩ h
  rw [ContinuousLinearMap.coprod_apply] at h
  have h1 := congrArg (LinearMap.range B.toLinearMap).mkQ h
  have h0 : (LinearMap.range B.toLinearMap).mkQ (B e) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨e, rfl⟩
  rw [map_add, h0, zero_add, hL, map_zero] at h1
  have hc : c = 0 := funext fun i => Fintype.linearIndependent_iff.mp hv c h1 i
  subst hc
  rw [map_zero, add_zero] at h
  have he : e = 0 := hB (by rw [h, map_zero])
  rw [he]; rfl

/-- Bounded below. -/
private def BB {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (B : E →L[𝕜] X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ e, c * ‖e‖ ≤ ‖B e‖

private theorem pert {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (B C : E →L[𝕜] X) (c : ℝ)
    (e : E) (h : c * ‖e‖ ≤ ‖B e‖) (hC : ‖C - B‖ ≤ c / 2) : c / 2 * ‖e‖ ≤ ‖C e‖ := by
  have h1 : ‖(C - B) e‖ ≤ c / 2 * ‖e‖ := (C - B).le_of_opNorm_le hC e
  have h2 : ‖B e‖ ≤ ‖C e‖ + ‖(C - B) e‖ := by
    have : B e = C e - (C - B) e := by simp
    rw [this]; exact norm_sub_le _ _
  linarith

private theorem bb_open {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsOpen {B : E →L[𝕜] X | BB B} := by
  rw [Metric.isOpen_iff]
  rintro B ⟨c, hc, h⟩
  refine ⟨c / 2, by positivity, fun C hC => ⟨c / 2, by positivity, fun e => ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hC
  exact pert B C c e (h e) hC.le

private theorem bb_coprod {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B : E →L[𝕜] X) (hB : BB B) {k : ℕ} (L : (Fin k → 𝕜) →L[𝕜] X)
    (hL : Function.Injective (B.coprod L)) : BB (B.coprod L) := by
  obtain ⟨c, hc, h⟩ := hB
  have hcl : IsClosed (Set.range B) := by
    have : AntilipschitzWith (⟨c⁻¹, by positivity⟩ : NNReal) B :=
      AddMonoidHomClass.antilipschitz_of_bound B fun x => by
        change ‖x‖ ≤ c⁻¹ * ‖B x‖
        rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
        exact h x
    exact this.isClosed_range B.uniformContinuous
  have hcl2 : IsClosed (Set.range (B.coprod L)) := by
    have h1 := Submodule.isClosed_sup_finiteDimensional (LinearMap.range B.toLinearMap)
      (LinearMap.range L.toLinearMap) hcl
    rw [← LinearMap.range_coprod] at h1
    exact h1
  obtain ⟨K, hK⟩ := (B.coprod L).antilipschitz_of_injective_of_isClosed_range hL hcl2
  refine ⟨((K : ℝ) + 1)⁻¹, by positivity, fun e => ?_⟩
  have h2 := hK.le_mul_dist e 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h2
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (B.coprod L e)]

private theorem alt {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B : E →L[𝕜] X) (hB : BB B) (m : ℕ) :
    (∃ L : (Fin (m + 1) → 𝕜) →L[𝕜] X, BB (B.coprod L)) ∨
    (∃ k : ℕ, k ≤ m ∧ ∃ L : (Fin k → 𝕜) →L[𝕜] X,
      B.coprod L ∈ Set.range ((↑) : ((E × (Fin k → 𝕜)) ≃L[𝕜] X) → _)) := by
  have hinj : Function.Injective B := by
    obtain ⟨c, hc, h⟩ := hB
    rw [injective_iff_map_eq_zero]
    intro e he
    have := h e
    rw [he, norm_zero] at this
    exact norm_le_zero_iff.mp (by nlinarith)
  by_cases hr : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 (X ⧸ LinearMap.range B.toLinearMap)
  · obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hr
    obtain ⟨L, hL, -⟩ := lift_fam B hinj v hv
    exact Or.inl ⟨L, bb_coprod B hB L hL⟩
  · right
    rw [not_le] at hr
    haveI : FiniteDimensional 𝕜 (X ⧸ LinearMap.range B.toLinearMap) :=
      Module.rank_lt_aleph0_iff.mp (hr.trans (Cardinal.natCast_lt_aleph0))
    rw [← Module.finrank_eq_rank, Nat.cast_lt] at hr
    let b := Module.finBasis 𝕜 (X ⧸ LinearMap.range B.toLinearMap)
    obtain ⟨L, hL, hL2⟩ := lift_fam B hinj b b.linearIndependent
    refine ⟨_, Nat.lt_succ_iff.mp hr, L, ContinuousLinearEquiv.ofBijective (B.coprod L)
      (LinearMap.ker_eq_bot.mpr hL) (LinearMap.range_eq_top.mpr ?_), ?_⟩
    · intro x
      have h1 := hL2 (b.repr ((LinearMap.range B.toLinearMap).mkQ x))
      rw [b.sum_repr] at h1
      have h2 : x - L (b.repr ((LinearMap.range B.toLinearMap).mkQ x)) ∈
          LinearMap.range B.toLinearMap := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h1, sub_self]
      obtain ⟨e, he⟩ := h2
      refine ⟨(e, b.repr ((LinearMap.range B.toLinearMap).mkQ x)), ?_⟩
      change B.coprod L _ = x
      rw [ContinuousLinearMap.coprod_apply]
      change B e = _ at he
      rw [he]; simp
    · ext <;> rfl

private theorem codim_big {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (B : E →L[𝕜] X) {n : ℕ} (L : (Fin n → 𝕜) →L[𝕜] X) (h : Function.Injective (B.coprod L))
    [FiniteDimensional 𝕜 (X ⧸ LinearMap.range B.toLinearMap)] :
    n ≤ Module.finrank 𝕜 (X ⧸ LinearMap.range B.toLinearMap) := by
  have h1 : Function.Injective ((LinearMap.range B.toLinearMap).mkQ ∘ₗ L.toLinearMap) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨e, he⟩ := hc
    change B e = L c at he
    have h2 : B.coprod L (-e, c) = B.coprod L 0 := by
      rw [ContinuousLinearMap.coprod_apply, map_neg, he, map_zero]; simp
    exact congrArg Prod.snd (h h2)
  simpa using LinearMap.finrank_le_finrank_of_injective h1

private theorem codim_small {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (B : E →L[𝕜] X) {n : ℕ} (L : (Fin n → 𝕜) →L[𝕜] X) (h : Function.Surjective (B.coprod L)) :
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range B.toLinearMap) ∧
    Module.finrank 𝕜 (X ⧸ LinearMap.range B.toLinearMap) ≤ n := by
  have h1 : Function.Surjective ((LinearMap.range B.toLinearMap).mkQ ∘ₗ L.toLinearMap) := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨⟨e, c⟩, rfl⟩ := h x
    refine ⟨c, ?_⟩
    rw [LinearMap.comp_apply, ContinuousLinearMap.coprod_apply, map_add]
    have h0 : (LinearMap.range B.toLinearMap).mkQ (B e) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨e, rfl⟩
    rw [h0, zero_add]; rfl
  haveI : FiniteDimensional 𝕜 (X ⧸ LinearMap.range B.toLinearMap) :=
    Module.Finite.of_surjective _ h1
  exact ⟨this, by simpa using LinearMap.finrank_le_finrank_of_surjective h1⟩

/-- The codimension of the range is constant along a path of operators bounded below. -/
private theorem path_codim {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B : ℝ → E →L[𝕜] X) (hc : Continuous B) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, BB (B s)) (m : ℕ)
    (h1 : FiniteDimensional 𝕜 (X ⧸ LinearMap.range (B 1).toLinearMap))
    (h1' : Module.finrank 𝕜 (X ⧸ LinearMap.range (B 1).toLinearMap) = m) :
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range (B 0).toLinearMap) ∧
      Module.finrank 𝕜 (X ⧸ LinearMap.range (B 0).toLinearMap) ≤ m := by
  have hcop : ∀ (k : ℕ) (L : (Fin k → 𝕜) →L[𝕜] X), Continuous fun s => (B s).coprod L := by
    intro k L
    have : (fun s => (B s).coprod L) = fun s =>
        (B s).comp (ContinuousLinearMap.fst 𝕜 E (Fin k → 𝕜)) +
          L.comp (ContinuousLinearMap.snd 𝕜 E (Fin k → 𝕜)) := by
      funext s; ext <;> simp
    rw [this]
    exact (hc.clm_comp continuous_const).add continuous_const
  let U : Set ℝ := ⋃ L : (Fin (m + 1) → 𝕜) →L[𝕜] X, {s | BB ((B s).coprod L)}
  let V : Set ℝ := ⋃ k : ℕ, ⋃ _ : k ≤ m, ⋃ L : (Fin k → 𝕜) →L[𝕜] X,
    {s | (B s).coprod L ∈ Set.range ((↑) : ((E × (Fin k → 𝕜)) ≃L[𝕜] X) → _)}
  have hU : IsOpen U := isOpen_iUnion fun L => bb_open.preimage (hcop _ L)
  have hV : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_iUnion fun L =>
    (ContinuousLinearEquiv.isOpen (𝕜 := 𝕜)).preimage (hcop _ L)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
    intro s hs
    rcases alt (B s) (hB s hs) m with ⟨L, hL⟩ | ⟨k, hk, L, hL⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨L, hL⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, Set.mem_iUnion.mpr ⟨L, hL⟩⟩⟩)
  have hVs : ∀ s ∈ V, FiniteDimensional 𝕜 (X ⧸ LinearMap.range (B s).toLinearMap) ∧
      Module.finrank 𝕜 (X ⧸ LinearMap.range (B s).toLinearMap) ≤ m := by
    intro s hs
    obtain ⟨k, hs⟩ := Set.mem_iUnion.mp hs
    obtain ⟨hk, hs⟩ := Set.mem_iUnion.mp hs
    obtain ⟨L, e, he⟩ := Set.mem_iUnion.mp hs
    have h2 := codim_small (B s) L (by rw [← he]; exact e.surjective)
    exact ⟨h2.1, h2.2.trans hk⟩
  have hUs : ∀ s ∈ U, FiniteDimensional 𝕜 (X ⧸ LinearMap.range (B s).toLinearMap) →
      m + 1 ≤ Module.finrank 𝕜 (X ⧸ LinearMap.range (B s).toLinearMap) := by
    intro s hs hfd
    obtain ⟨L, c, hc, hL⟩ := Set.mem_iUnion.mp hs
    refine codim_big (B s) L ?_
    rw [injective_iff_map_eq_zero]
    intro e he
    have := hL e
    rw [he, norm_zero] at this
    exact norm_le_zero_iff.mp (by nlinarith)
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h1V : (1 : ℝ) ∈ V := by
    rcases hcov m1 with h | h
    · have := hUs 1 h h1
      omega
    · exact h
  rcases hcov m0 with h | h
  · obtain ⟨s, -, hsU, hsV⟩ := isPreconnected_Icc U V hU hV hcov ⟨0, m0, h⟩ ⟨1, m1, h1V⟩
    have h3 := hVs s hsV
    have h4 := hUs s hsU h3.1
    omega
  · exact hVs 0 h

theorem index {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional 𝕜 X) (T : X →L[𝕜] X) (c : ℝ) (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (hr : T.range ≠ ⊤)
    (hf : FiniteDimensional 𝕜 (X ⧸ T.range)) (a b : ℝ) :
    ∃ Y : Submodule 𝕜 X, ¬ FiniteDimensional 𝕜 Y ∧ ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ Y, η * ‖y‖ ≤ ‖quad T a b y‖ := by
  by_contra hno
  obtain ⟨w, hw, hwa⟩ : ∃ w : ℝ, |w| = 1 ∧ 0 ≤ w * a := by
    rcases le_total 0 a with h | h
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa using h⟩
  have hw2 : w * w = 1 := by rw [← abs_mul_abs_self, hw, one_mul]
  let A : ℝ → X →L[𝕜] X := fun s =>
    (((1 - s : ℝ)) : 𝕜) • T + ((s * w : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 X
  have hA : ∀ s x, A s x = (((1 - s : ℝ)) : 𝕜) • T x + ((s * w : ℝ) : 𝕜) • x := fun s x => rfl
  have hAc : Continuous A := by
    have h1 : Continuous fun s : ℝ => ((1 - s : ℝ) : 𝕜) :=
      RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun s : ℝ => ((s * w : ℝ) : 𝕜) :=
      RCLike.continuous_ofReal.comp (continuous_id.mul continuous_const)
    exact (h1.smul continuous_const).add (h2.smul continuous_const)
  -- Step 1
  have s1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ X0 : Submodule 𝕜 X, IsClosed (X0 : Set X) ∧
      FiniteDimensional 𝕜 (X ⧸ X0) ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X0, c * ‖x‖ ≤ ‖A s x‖ := by
    rintro s ⟨hs0, hs1⟩
    have htop : FiniteDimensional 𝕜 (X ⧸ (⊤ : Submodule 𝕜 X)) :=
      Module.Finite.of_surjective (0 : (⊥ : Submodule 𝕜 X) →ₗ[𝕜] (X ⧸ (⊤ : Submodule 𝕜 X)))
        (fun y => ⟨0, Subsingleton.elim _ _⟩)
    rcases hs0.eq_or_lt with rfl | hs0
    · exact ⟨⊤, isClosed_univ, htop, c, hc, fun x _ => by simpa [hA] using hT x⟩
    rcases hs1.eq_or_lt with rfl | hs1
    · refine ⟨⊤, isClosed_univ, htop, 1, one_pos, fun x _ => ?_⟩
      rw [hA, sub_self, RCLike.ofReal_zero, zero_smul, zero_add, norm_smul, RCLike.norm_ofReal,
        one_mul, one_mul, hw, one_mul]
    rcases dich (A s) with h | h
    · exact h
    exfalso
    have hp : 0 < 1 - s := by linarith
    have hK : 0 < (s * w + (1 - s) * a) ^ 2 + (1 - s) ^ 2 * b ^ 2 := by
      have h1 : s ^ 2 ≤ (s * w + (1 - s) * a) ^ 2 := by
        have : (s * w + (1 - s) * a) ^ 2 =
          s ^ 2 * (w * w) + 2 * (s * (1 - s) * (w * a)) + ((1 - s) * a) ^ 2 := by ring
        rw [this, hw2]
        have := mul_nonneg (mul_nonneg hs0.le hp.le) hwa
        nlinarith [sq_nonneg ((1 - s) * a)]
      nlinarith [sq_nonneg ((1 - s) * b), pow_pos hs0 2]
    set K := (s * w + (1 - s) * a) ^ 2 + (1 - s) ^ 2 * b ^ 2 with hKdef
    set D := (1 - s) * ‖T‖ + |s * w + 2 * a * (1 - s)| + 1 with hD
    have hDpos : 0 < D := by positivity
    obtain ⟨Y, -, hY, hYb⟩ := h (K / 2 / D) (by positivity)
    refine hno ⟨Y, hY, K / 2 / (1 - s) ^ 2, by positivity, fun y hy => ?_⟩
    have key : (((1 - s) ^ 2 : ℝ) : 𝕜) • quad T a b y = (((1 - s : ℝ)) : 𝕜) • T (A s y)
        - ((s * w + 2 * a * (1 - s) : ℝ) : 𝕜) • A s y + ((K : ℝ) : 𝕜) • y := by
      simp only [quad, hA, hKdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul]
      push_cast
      module
    have e1 := hYb y hy
    have e2 : ‖(((1 - s) ^ 2 : ℝ) : 𝕜) • quad T a b y‖ = (1 - s) ^ 2 * ‖quad T a b y‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have e3 : ‖((K : ℝ) : 𝕜) • y‖ = K * ‖y‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hK.le]
    have e4 : ‖(((1 - s : ℝ)) : 𝕜) • T (A s y)‖ ≤ (1 - s) * ‖T‖ * ‖A s y‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hp.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm _) hp.le
    have e5 : ‖((s * w + 2 * a * (1 - s) : ℝ) : 𝕜) • A s y‖
        = |s * w + 2 * a * (1 - s)| * ‖A s y‖ := by
      rw [norm_smul, RCLike.norm_ofReal]
    have e6 : ‖((K : ℝ) : 𝕜) • y‖ ≤ ‖(((1 - s) ^ 2 : ℝ) : 𝕜) • quad T a b y‖
        + ‖(((1 - s : ℝ)) : 𝕜) • T (A s y)‖
        + ‖((s * w + 2 * a * (1 - s) : ℝ) : 𝕜) • A s y‖ := by
      have : ((K : ℝ) : 𝕜) • y = (((1 - s) ^ 2 : ℝ) : 𝕜) • quad T a b y
          - (((1 - s : ℝ)) : 𝕜) • T (A s y)
          + ((s * w + 2 * a * (1 - s) : ℝ) : 𝕜) • A s y := by rw [key]; abel
      calc _ = _ := congrArg norm this
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have e7 : D * ‖A s y‖ ≤ K / 2 * ‖y‖ := by
      calc D * ‖A s y‖ ≤ D * (K / 2 / D * ‖y‖) := mul_le_mul_of_nonneg_left e1 hDpos.le
        _ = _ := by field_simp
    have e8 : D * ‖A s y‖ = (1 - s) * ‖T‖ * ‖A s y‖ + |s * w + 2 * a * (1 - s)| * ‖A s y‖
        + ‖A s y‖ := by rw [hD]; ring
    have e9 := norm_nonneg (A s y)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [e2, e3, e5] at e6
    linarith
  -- Step 2
  obtain ⟨X0, h0c, h0q, c0, hc0, h0⟩ : ∃ X0 : Submodule 𝕜 X, IsClosed (X0 : Set X) ∧
      FiniteDimensional 𝕜 (X ⧸ X0) ∧ ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ x ∈ X0, c * ‖x‖ ≤ ‖A s x‖ := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ X0 : Submodule 𝕜 X, IsClosed (X0 : Set X) ∧
      FiniteDimensional 𝕜 (X ⧸ X0) ∧ ∃ c : ℝ, 0 < c ∧ ∀ s ∈ S,
        ∀ x ∈ X0, c * ‖x‖ ≤ ‖A s x‖) ?_ ?_ ?_ ?_
    · obtain ⟨X0, h1, h2, -⟩ := s1 0 (by simp)
      exact ⟨X0, h1, h2, 1, one_pos, fun s hs => absurd hs (Set.notMem_empty s)⟩
    · rintro S S' hS ⟨X0, h1, h2, c, h3, h4⟩
      exact ⟨X0, h1, h2, c, h3, fun s hs => h4 s (hS hs)⟩
    · rintro S S' ⟨X0, h1, h2, c, h3, h4⟩ ⟨X0', h1', h2', c', h3', h4'⟩
      refine ⟨X0 ⊓ X0', h1.inter h1', fd_inf _ _ h2 h2', min c c', lt_min h3 h3', ?_⟩
      rintro s (hs | hs) x hx
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h4 s hs x hx.1)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
          (h4' s hs x hx.2)
    · intro s hs
      obtain ⟨X0, h1, h2, c, h3, h4⟩ := s1 s hs
      refine ⟨A ⁻¹' Metric.ball (A s) (c / 2), mem_nhdsWithin_of_mem_nhds
        (hAc.continuousAt (Metric.ball_mem_nhds _ (by positivity))), X0, h1, h2, c / 2,
          by positivity, fun s' hs' x hx => ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hs'
      exact pert (A s) (A s') c x (h4 x hx) hs'.le
  -- Step 3
  haveI : CompleteSpace X0 := h0c.completeSpace_coe
  let B : ℝ → X0 →L[𝕜] X := fun s => (A s).comp X0.subtypeL
  have hB1 : LinearMap.range (B 1).toLinearMap = X0 := by
    have hwne : ((w : ℝ) : 𝕜) ≠ 0 := by
      rw [Ne, RCLike.ofReal_eq_zero]; rintro rfl; simp at hw
    have hB1' : ∀ x : X0, B 1 x = ((w : ℝ) : 𝕜) • (x : X) := fun x => by
      change A 1 (x : X) = _
      rw [hA]; simp
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change B 1 y ∈ X0
      rw [hB1']; exact X0.smul_mem _ y.2
    · intro hx
      refine ⟨((w : ℝ) : 𝕜)⁻¹ • ⟨x, hx⟩, ?_⟩
      change B 1 _ = x
      rw [hB1', Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hwne, one_smul]
  have hB0 : LinearMap.range (B 0).toLinearMap = X0.map T.toLinearMap := by
    have hB0' : ∀ x : X0, B 0 x = T (x : X) := fun x => by
      change A 0 (x : X) = _
      rw [hA]; simp
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, (hB0' y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, hB0' _⟩
  have hfin := path_codim B (hAc.clm_comp continuous_const)
    (fun s hs => ⟨c0, hc0, fun x => h0 s hs x x.2⟩) (Module.finrank 𝕜 (X ⧸ X0))
    (by rw [hB1]; exact h0q) (by rw [hB1])
  rw [hB0] at hfin
  obtain ⟨hfd, hle⟩ := hfin
  have hTinj : ∀ x, T x = 0 → x = 0 := fun x hx => by
    have := hT x
    rw [hx, norm_zero] at this
    exact norm_le_zero_iff.mp (by nlinarith)
  let Φ : (X ⧸ X0) →ₗ[𝕜] (X ⧸ X0.map T.toLinearMap) :=
    X0.mapQ _ T.toLinearMap (Submodule.le_comap_map _ _)
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    change (X0.map T.toLinearMap).mkQ (T x) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨z, hz, hzx⟩ := hy
    have : x - z = 0 := hTinj _ (by rw [map_sub, sub_eq_zero]; exact hzx.symm)
    rw [sub_eq_zero.mp this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hz
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hΦ) hle)).mp hΦ
  refine hr (LinearMap.range_eq_top.mpr fun x => ?_)
  obtain ⟨y, hy⟩ := hs ((X0.map T.toLinearMap).mkQ x)
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  change (X0.map T.toLinearMap).mkQ (T y) = _ at hy
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨z, -, hz⟩ := hy
  refine ⟨y - z, ?_⟩
  change T z = T y - x at hz
  change T (y - z) = x
  rw [map_sub, hz]; abel

namespace H3

-- ===== helper 2 (statements only) =====





-- ===== helper 3 =====
section facts
variable {𝕜 : Type} [RCLike 𝕜] {E X X' : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']

theorem g2_mono {R : E →ₗ[𝕜] X} {c c' : ℝ} (h : G2 R c) (hc : c ≤ c') : G2 R c' := by
  obtain ⟨H, i1, i2, L, hL⟩ := h
  exact ⟨H, i1, i2, L, fun e => ⟨(hL e).1,
    (hL e).2.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩⟩

theorem g2_dom {R : E →ₗ[𝕜] X} {R' : E →ₗ[𝕜] X'} {c k : ℝ} (hk : 0 ≤ k) (h : G2 R' c)
    (hR : ∀ e, ‖R e‖ ≤ k * ‖R' e‖) : G2 R (k * c) := by
  obtain ⟨H, i1, i2, L, hL⟩ := h
  refine ⟨H, i1, i2, (k : 𝕜) • L, fun e => ?_⟩
  have e1 : ‖((k : 𝕜) • L) e‖ = k * ‖L e‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hk]
  rw [e1]
  refine ⟨(hR e).trans (mul_le_mul_of_nonneg_left (hL e).1 hk), ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL e).2 hk

theorem g2_add {R1 R2 : E →ₗ[𝕜] X} {c1 c2 : ℝ} (h1 : G2 R1 c1) (h2 : G2 R2 c2) :
    G2 (R1 + R2) (2 * (c1 + c2)) := by
  obtain ⟨H1, i1, i2, L1, hL1⟩ := h1
  obtain ⟨H2, j1, j2, L2, hL2⟩ := h2
  let N : E →ₗ[𝕜] WithLp 2 (H1 × H2) :=
    (WithLp.linearEquiv 2 𝕜 (H1 × H2)).symm.toLinearMap ∘ₗ
      LinearMap.prod (((√2 : ℝ) : 𝕜) • L1) (((√2 : ℝ) : 𝕜) • L2)
  have hN : ∀ e, ‖N e‖ ^ 2 = 2 * ‖L1 e‖ ^ 2 + 2 * ‖L2 e‖ ^ 2 := by
    intro e
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have a1 : (N e).fst = ((√2 : ℝ) : 𝕜) • L1 e := rfl
    have a2 : (N e).snd = ((√2 : ℝ) : 𝕜) • L2 e := rfl
    rw [a1, a2, norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨WithLp 2 (H1 × H2), inferInstance, inferInstance, N, fun e => ⟨?_, ?_⟩⟩
  · have h0 : ‖(R1 + R2) e‖ ≤ ‖L1 e‖ + ‖L2 e‖ :=
      (norm_add_le _ _).trans (add_le_add (hL1 e).1 (hL2 e).1)
    refine h0.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [hN]
    nlinarith [sq_nonneg (‖L1 e‖ - ‖L2 e‖)]
  · have h0 : ‖N e‖ ≤ 2 * (‖L1 e‖ + ‖L2 e‖) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hN]
      nlinarith [norm_nonneg (L1 e), norm_nonneg (L2 e),
        mul_nonneg (norm_nonneg (L1 e)) (norm_nonneg (L2 e))]
    have := (hL1 e).2
    have := (hL2 e).2
    nlinarith

theorem g2_fin (Q : X →L[𝕜] X') (hQ : FiniteDimensional 𝕜 (LinearMap.range Q.toLinearMap)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (R : E →ₗ[𝕜] X) (ρ : ℝ),
      (∀ e, ‖R e‖ ≤ ρ * ‖e‖) → G2 (Q.toLinearMap ∘ₗ R) (C * ρ) := by
  let V := LinearMap.range Q.toLinearMap
  let H := EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V))
  have hd : Module.finrank 𝕜 V = Module.finrank 𝕜 H := by simp [H]
  let u : V ≃L[𝕜] H := ContinuousLinearEquiv.ofFinrankEq hd
  let a := ‖(u.symm : H →L[𝕜] V)‖
  let b := ‖(u : V →L[𝕜] H)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨a * (b * ‖Q‖), by positivity, fun E _ _ R ρ hR => ?_⟩
  let N : E →ₗ[𝕜] H := (a : 𝕜) • (u.toLinearEquiv.toLinearMap ∘ₗ Q.toLinearMap.rangeRestrict ∘ₗ R)
  have hN : ∀ e, ‖N e‖ = a * ‖u (Q.toLinearMap.rangeRestrict (R e))‖ := by
    intro e
    have : N e = (a : 𝕜) • u (Q.toLinearMap.rangeRestrict (R e)) := rfl
    rw [this, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha]
  refine ⟨H, inferInstance, inferInstance, N, fun e => ?_⟩
  rw [hN]
  have hv : ‖(Q.toLinearMap ∘ₗ R) e‖ = ‖Q.toLinearMap.rangeRestrict (R e)‖ := rfl
  constructor
  · rw [hv]
    have := (u.symm : H →L[𝕜] V).le_opNorm (u (Q.toLinearMap.rangeRestrict (R e)))
    simpa using this
  · have h1 := (u : V →L[𝕜] H).le_opNorm (Q.toLinearMap.rangeRestrict (R e))
    have h2 : ‖Q.toLinearMap.rangeRestrict (R e)‖ ≤ ‖Q‖ * ‖R e‖ := Q.le_opNorm (R e)
    have h3 := hR e
    calc a * ‖u (Q.toLinearMap.rangeRestrict (R e))‖
        ≤ a * (b * (‖Q‖ * (ρ * ‖e‖))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) ha
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hb
          exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = a * (b * ‖Q‖) * ρ * ‖e‖ := by ring

theorem projs [CompleteSpace X] (X0 : Submodule 𝕜 X) (hc : IsClosed (X0 : Set X))
    (hf : FiniteDimensional 𝕜 (X ⧸ X0)) :
    ∃ P Q : X →L[𝕜] X, (∀ x, P x ∈ X0) ∧ (∀ x, P x + Q x = x) ∧
      FiniteDimensional 𝕜 (LinearMap.range Q.toLinearMap) := by
  obtain ⟨f, hfx⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hc
  let P : X →L[𝕜] X := X0.subtypeL.comp f
  let Q : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - P
  refine ⟨P, Q, fun x => (f x).2, fun x => by simp [Q], ?_⟩
  have hk : X0 ≤ LinearMap.ker Q.toLinearMap := by
    intro x hx
    have h1 : P x = x := congrArg Subtype.val (hfx ⟨x, hx⟩)
    simp [Q, h1]
  rw [← Submodule.range_liftQ X0 Q.toLinearMap hk]
  infer_instance

theorem gp_reduce [CompleteSpace X] (S : X →L[𝕜] X) (X0 : Submodule 𝕜 X)
    (hc : IsClosed (X0 : Set X)) (hf : FiniteDimensional 𝕜 (X ⧸ X0))
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (E : Submodule 𝕜 X), FiniteDimensional 𝕜 E →
      ∀ (R : E →ₗ[𝕜] X) (ρ g : ℝ), 0 ≤ ρ → 0 ≤ g → (∀ e, ‖R e‖ ≤ ρ * ‖e‖) → (∀ e, R e ∈ X0) →
        G2 (S.toLinearMap ∘ₗ R) g → G2 R (C * (ρ + g))) : GP S := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨P, Q, hP, hPQ, hQ⟩ := projs X0 hc hf
  obtain ⟨C2, hC2, h2⟩ := g2_fin Q hQ
  have hQ' : FiniteDimensional 𝕜 (LinearMap.range (-(S.comp Q)).toLinearMap) := by
    have : LinearMap.range (-(S.comp Q)).toLinearMap ≤
        (LinearMap.range Q.toLinearMap).map S.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨-Q x, ⟨-x, by simp⟩, by simp⟩
    exact Submodule.finiteDimensional_of_le this
  obtain ⟨C1, hC1, h1⟩ := g2_fin (-(S.comp Q)) hQ'
  refine ⟨2 * (C * (‖P‖ + 2 + 2 * C1) + C2), by positivity, fun E hE R ρ g hρ hg hR hG => ?_⟩
  have e1 : S.toLinearMap ∘ₗ (P.toLinearMap ∘ₗ R) =
      S.toLinearMap ∘ₗ R + (-(S.comp Q)).toLinearMap ∘ₗ R := by
    ext e
    have := congrArg S (hPQ (R e))
    rw [map_add] at this
    simp [← this]
  have g1 : G2 (S.toLinearMap ∘ₗ (P.toLinearMap ∘ₗ R)) (2 * (g + C1 * ρ)) := by
    rw [e1]
    exact g2_add hG (h1 E R ρ hR)
  have g2 : G2 (P.toLinearMap ∘ₗ R) (C * (‖P‖ * ρ + 2 * (g + C1 * ρ))) := by
    refine h E hE _ _ _ (by positivity) (by positivity) (fun e => ?_) (fun e => hP _) g1
    refine (P.le_opNorm (R e)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR e) (norm_nonneg _)
  have e2 : R = P.toLinearMap ∘ₗ R + Q.toLinearMap ∘ₗ R := by
    ext e
    simp [hPQ]
  rw [e2]
  refine g2_mono (g2_add g2 (h2 E R ρ hR)) ?_
  have a1 : 0 ≤ C * ‖P‖ * g := by positivity
  have a2 : 0 ≤ C * C1 * g := by positivity
  have a3 : 0 ≤ C2 * g := by positivity
  have a4 : 0 ≤ C * ρ := by positivity
  nlinarith

theorem hilb_norm (Y : Submodule 𝕜 X) (h : Hilb 𝕜 Y) :
    ∃ K : ℝ, 0 < K ∧ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (u : Y ≃ₗ[𝕜] H), ∀ y, ‖y‖ ≤ ‖u y‖ ∧ ‖u y‖ ≤ K * ‖y‖ := by
  obtain ⟨H, i1, i2, i3, ⟨u⟩⟩ := h
  let a := ‖(u.symm : H →L[𝕜] Y)‖ + 1
  let b := ‖(u : Y →L[𝕜] H)‖ + 1
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have ha' : (a : 𝕜) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨a * b, by positivity, H, i1, i2, u.toLinearEquiv.trans (LinearEquiv.smulOfNeZero 𝕜 H _ ha'),
    fun y => ?_⟩
  have e1 : ‖(u.toLinearEquiv.trans (LinearEquiv.smulOfNeZero 𝕜 H _ ha')) y‖ = a * ‖u y‖ := by
    have : (u.toLinearEquiv.trans (LinearEquiv.smulOfNeZero 𝕜 H _ ha')) y = (a : 𝕜) • u y := rfl
    rw [this, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha.le]
  rw [e1]
  constructor
  · have h1 := (u.symm : H →L[𝕜] Y).le_opNorm (u y)
    have h2 : (u.symm : H →L[𝕜] Y) (u y) = y := by simp
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simp [a]
  · have h1 := (u : Y →L[𝕜] H).le_opNorm y
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) ha.le
    exact mul_le_mul_of_nonneg_right (by simp [b]) (norm_nonneg _)

theorem stepL (S : X →L[𝕜] X) (δ : ℝ) (hδ : 0 < δ)
    (hS : ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 Y →
      (∀ y ∈ Y, ‖S y‖ ≤ δ * ‖y‖) → Hilb 𝕜 Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ X1 : Submodule 𝕜 X, IsClosed (X1 : Set X) ∧
      FiniteDimensional 𝕜 (X ⧸ X1) ∧ ∀ F : Submodule 𝕜 X, F ≤ X1 → FiniteDimensional 𝕜 F →
        (∀ f ∈ F, ‖S f‖ ≤ ε * ‖f‖) → G2 F.subtype M := by
  by_contra hcon
  obtain ⟨W, hW, hWd, hWF, hWS⟩ := glue S (fun n F => ¬ G2 F.subtype (n : ℝ)) δ hδ (by
    intro n ε hε X' hX' hd
    by_contra h2
    refine hcon ⟨ε, hε, n, Nat.cast_nonneg n, X', hX', hd, fun F hF hFd hFS => ?_⟩
    by_contra h3
    refine h2 ⟨F, hF, hFd, ?_, h3, hFS⟩
    rintro rfl
    refine h3 ⟨𝕜, inferInstance, inferInstance, 0, fun e => ?_⟩
    have : e = 0 := Subsingleton.elim _ _
    simp [this])
  obtain ⟨K, hK, H, i1, i2, u, hu⟩ := hilb_norm W (hS W hW hWd hWS)
  obtain ⟨n, hn⟩ := exists_nat_ge K
  obtain ⟨F, hF, hFd, hFn⟩ := hWF n
  refine hFn ⟨H, i1, i2, u.toLinearMap ∘ₗ Submodule.inclusion hF, fun e => ?_⟩
  have := hu (Submodule.inclusion hF e)
  exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))⟩

theorem mazur (G : Submodule 𝕜 X) (hG : FiniteDimensional 𝕜 G) :
    ∃ Z : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ Z) ∧
      ∀ x ∈ G, ∀ y ∈ Z, ‖x‖ ≤ 2 * ‖x + y‖ := by
  classical
  have : ProperSpace G := FiniteDimensional.proper 𝕜 G
  obtain ⟨t, ht, htf, hcov⟩ := (isCompact_sphere (0 : G) 1).finite_cover_balls
    (show (0 : ℝ) < 1 / 2 by norm_num)
  choose f hf1 hf2 using fun x : X => exists_dual_vector'' 𝕜 x
  have : Fintype t := htf.fintype
  let Φ : X →ₗ[𝕜] (t → 𝕜) := LinearMap.pi fun z => (f (z.1 : X)).toLinearMap
  refine ⟨LinearMap.ker Φ, Φ.quotKerEquivRange.symm.finiteDimensional, fun x hx y hy => ?_⟩
  have key : ∀ x : G, ‖x‖ = 1 → ∀ y ∈ LinearMap.ker Φ, 1 ≤ 2 * ‖(x : X) + y‖ := by
    intro x hx y hy
    have hx' : x ∈ Metric.sphere (0 : G) 1 := by simpa using hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov hx')
    have hz1 : ‖(z : X)‖ = 1 := by simpa using ht hz
    have hy0 : f (z : X) y = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨z, hz⟩
    have h1 : ‖f (z : X) ((x : X) + y)‖ ≤ ‖(x : X) + y‖ := by
      refine ((f (z : X)).le_opNorm _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (hf1 _)
    have h2 : f (z : X) ((x : X) + y) = 1 + f (z : X) ((x : X) - z) := by
      rw [map_add, hy0, map_sub, hf2, hz1]
      simp
    have h3 : ‖f (z : X) ((x : X) - z)‖ ≤ 1 / 2 := by
      refine ((f (z : X)).le_opNorm _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (hf1 _)).trans ?_
      have := Metric.mem_ball.mp hxz
      rw [dist_eq_norm] at this
      exact this.le
    have h4 : ‖(1 : 𝕜)‖ ≤ ‖1 + f (z : X) ((x : X) - z)‖ + ‖f (z : X) ((x : X) - z)‖ := by
      have := norm_sub_le (1 + f (z : X) ((x : X) - z)) (f (z : X) ((x : X) - z))
      simpa using this
    rw [h2] at h1
    rw [norm_one] at h4
    linarith
  by_cases h0 : x = 0
  · subst h0
    simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
  let c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
  have hc : ‖c‖ = ‖x‖⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have h1 := key (c • ⟨x, hx⟩) (by
    rw [norm_smul, hc]
    exact inv_mul_cancel₀ hn.ne') (c • y) (Submodule.smul_mem _ _ hy)
  have h2 : ((c • (⟨x, hx⟩ : G) : G) : X) + c • y = c • (x + y) := by
    rw [smul_add]
    rfl
  rw [h2, norm_smul, hc] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hn.le
  have h4 : ‖x‖ * (2 * (‖x‖⁻¹ * ‖x + y‖)) = 2 * ‖x + y‖ := by
    field_simp
  rw [h4, mul_one] at h3
  exact h3

theorem inf_inter (Y Z : Submodule 𝕜 X) (hY : ¬ FiniteDimensional 𝕜 Y)
    (hZ : FiniteDimensional 𝕜 (X ⧸ Z)) : ¬ FiniteDimensional 𝕜 (Y ⊓ Z : Submodule 𝕜 X) := by
  intro h
  refine hY ((Submodule.fg_iff_finiteDimensional _).mp ?_)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker Z.mkQ ?_ ?_
  · exact (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
  · rw [Submodule.ker_mkQ]
    exact (Submodule.fg_iff_finiteDimensional _).mpr h

theorem quot_inf (Y Z : Submodule 𝕜 X) (hY : FiniteDimensional 𝕜 (X ⧸ Y))
    (hZ : FiniteDimensional 𝕜 (X ⧸ Z)) : FiniteDimensional 𝕜 (X ⧸ (Y ⊓ Z)) := by
  have e : LinearMap.ker (Y.mkQ.prod Z.mkQ) = Y ⊓ Z := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [← e]
  exact (Y.mkQ.prod Z.mkQ).quotKerEquivRange.symm.finiteDimensional

theorem emb {H1 H2 : Type} [NormedAddCommGroup H1] [InnerProductSpace 𝕜 H1]
    [NormedAddCommGroup H2] [InnerProductSpace 𝕜 H2] (V : Submodule 𝕜 H1)
    (hV : FiniteDimensional 𝕜 V) (W : Submodule 𝕜 H2) (hW : ¬ FiniteDimensional 𝕜 W) :
    ∃ J : V →ₗ[𝕜] H2, (∀ v, J v ∈ W) ∧ ∀ v, ‖J v‖ = ‖v‖ := by
  have hr : ((Module.finrank 𝕜 V : ℕ) : Cardinal) ≤ Module.rank 𝕜 W := by
    refine (Cardinal.natCast_lt_aleph0).le.trans ?_
    by_contra hlt
    exact hW (Module.rank_lt_aleph0_iff.mp (not_le.mp hlt))
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hr
  have hf' : LinearIndependent 𝕜 (fun i => (f i : H2)) :=
    hf.map' W.subtype (Submodule.ker_subtype W)
  let W' := Submodule.span 𝕜 (Set.range (fun i => (f i : H2)))
  have hW' : W' ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  have : FiniteDimensional 𝕜 W' := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hd : Module.finrank 𝕜 V = Module.finrank 𝕜 W' := by
    rw [finrank_span_eq_card hf']
    simp
  let j : V ≃ₗᵢ[𝕜] W' := (stdOrthonormalBasis 𝕜 V).equiv (stdOrthonormalBasis 𝕜 W') (finCongr hd)
  refine ⟨W'.subtype ∘ₗ j.toLinearEquiv.toLinearMap, fun v => hW' (j v).2, fun v => ?_⟩
  exact j.norm_map v

end facts

theorem gp {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S : X →L[𝕜] X) (δ : ℝ) (hδ : 0 < δ)
    (hS : ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 Y →
      (∀ y ∈ Y, ‖S y‖ ≤ δ * ‖y‖) → Hilb 𝕜 Y) : GP S := by
  rcases dich S with ⟨X0, hc, hf, c, hc0, hb⟩ | hY
  · refine gp_reduce S X0 hc hf ⟨c⁻¹, by positivity, fun E hE R ρ g hρ hg hR hRX hG => ?_⟩
    refine g2_mono (g2_dom (k := c⁻¹) (by positivity) hG fun e => ?_)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rw [inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
    exact hb _ (hRX e)
  obtain ⟨ε, hε, M, hM, X1, hX1, hX1f, hL⟩ := stepL S δ hδ hS
  obtain ⟨Y, hYc, hYd, hYS⟩ := hY (min ε δ / 12) (by positivity)
  have hYS' : ∀ y ∈ Y, ‖S y‖ ≤ ε / 12 * ‖y‖ := fun y hy => (hYS y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε δ]) (norm_nonneg _))
  obtain ⟨K, hK, H, i1, i2, u, hu⟩ := hilb_norm Y (hS Y hYc hYd fun y hy => (hYS y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith [min_le_right ε δ]) (norm_nonneg _)))
  let t : ℝ := 12 * K / ε
  have ht : 0 < t := by positivity
  have hKt : K = t * (ε / 12) := by
    simp only [t]
    field_simp
  refine gp_reduce S X1 hX1 hX1f ⟨2 * M * (1 + t) + 1, by positivity,
    fun E hE R ρ g hρ hg hR hRX hG => ?_⟩
  obtain ⟨H1, j1, j2, L, hLb⟩ := hG
  obtain ⟨XG, hXG, hsep⟩ := mazur (LinearMap.range R) inferInstance
  have hZ := inf_inter Y (X1 ⊓ XG) hYd (quot_inf X1 XG hX1f hXG)
  let back : H →ₗ[𝕜] X := Y.subtype ∘ₗ u.symm.toLinearMap
  let W : Submodule 𝕜 H := (Y ⊓ (X1 ⊓ XG)).comap back
  have hW : ¬ FiniteDimensional 𝕜 W := by
    intro h
    refine hZ (Submodule.finiteDimensional_of_le (S₂ := W.map back) ?_)
    intro z hz
    have e : back (u ⟨z, hz.1⟩) = z := by simp [back]
    exact ⟨u ⟨z, hz.1⟩, by change back (u ⟨z, hz.1⟩) ∈ Y ⊓ (X1 ⊓ XG); rw [e]; exact hz, e⟩
  obtain ⟨J, hJW, hJ⟩ := emb (LinearMap.range L) inferInstance W hW
  let y : E →ₗ[𝕜] X := back ∘ₗ J ∘ₗ L.rangeRestrict
  have hy : ∀ e, y e ∈ Y ⊓ (X1 ⊓ XG) := fun e => hJW _
  have hy1 : ∀ e, ‖y e‖ ≤ ‖L e‖ ∧ ‖L e‖ ≤ K * ‖y e‖ := by
    intro e
    have h1 := hu (u.symm (J (L.rangeRestrict e)))
    rw [u.apply_symm_apply, hJ] at h1
    exact h1
  let A : E →ₗ[𝕜] X := (t : 𝕜) • y
  have hA : ∀ e, ‖A e‖ = t * ‖y e‖ := by
    intro e
    have : A e = (t : 𝕜) • y e := rfl
    rw [this, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.le]
  have hAm : ∀ e, A e ∈ Y ⊓ (X1 ⊓ XG) := fun e => Submodule.smul_mem _ _ (hy e)
  have h2 : ∀ e, ‖R e‖ ≤ 2 * ‖(R + A) e‖ := fun e => hsep (R e) (LinearMap.mem_range_self R e) (A e) (hAm e).2.2
  have h3 : ∀ e, ‖A e‖ ≤ 3 * ‖(R + A) e‖ := by
    intro e
    have h := norm_sub_le ((R + A) e) (R e)
    have e1 : (R + A) e - R e = A e := by simp
    rw [e1] at h
    linarith [h2 e]
  obtain ⟨H2, k1, k2, N, hN⟩ := hL (LinearMap.range (R + A)) (by
    rintro _ ⟨e, rfl⟩
    exact X1.add_mem (hRX e) (hAm e).2.1) inferInstance (by
    rintro _ ⟨e, rfl⟩
    have a1 : ‖S ((R + A) e)‖ ≤ ‖S (R e)‖ + ‖S (A e)‖ := by
      rw [LinearMap.add_apply, map_add]
      exact norm_add_le _ _
    have a2 : ‖S (R e)‖ ≤ ‖L e‖ := (hLb e).1
    have a3 := (hy1 e).2
    have a4 := hYS' _ (hAm e).1
    have a5 := hA e
    have a6 := h3 e
    have a7 : K * ‖y e‖ = ε / 12 * ‖A e‖ := by rw [a5, hKt]; ring
    have a8 := mul_le_mul_of_nonneg_left a6 hε.le
    nlinarith [mul_nonneg hε.le (norm_nonneg ((R + A) e))])
  refine ⟨H2, k1, k2, ((2 : ℝ) : 𝕜) • (N ∘ₗ (R + A).rangeRestrict), fun e => ?_⟩
  have e1 : ‖(((2 : ℝ) : 𝕜) • (N ∘ₗ (R + A).rangeRestrict)) e‖ =
      2 * ‖N ((R + A).rangeRestrict e)‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
    rfl
  rw [e1]
  have b1 : ‖(R + A) e‖ ≤ ‖N ((R + A).rangeRestrict e)‖ := (hN ((R + A).rangeRestrict e)).1
  have b2 : ‖N ((R + A).rangeRestrict e)‖ ≤ M * ‖(R + A) e‖ := (hN ((R + A).rangeRestrict e)).2
  refine ⟨(h2 e).trans (by linarith), ?_⟩
  have b3 : ‖(R + A) e‖ ≤ ‖R e‖ + ‖A e‖ := norm_add_le _ _
  have b4 : ‖A e‖ ≤ t * (g * ‖e‖) := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left ((hy1 e).1.trans (hLb e).2) ht.le
  have b5 : ‖(R + A) e‖ ≤ ((1 + t) * (ρ + g)) * ‖e‖ := by
    have c1 : 0 ≤ g * ‖e‖ := by positivity
    have c2 : 0 ≤ t * (ρ * ‖e‖) := by positivity
    have := hR e
    nlinarith
  have b6 := mul_le_mul_of_nonneg_left b5 hM
  have b7 : 0 ≤ (ρ + g) * ‖e‖ := by positivity
  nlinarith

-- ===== split =====
-- Source: https://github.com/lefttosolve2/open-math-agents (reduction mo-403325.R1, via LTS Wiki)
section reduction
open TopologicalSpace
section
variable {𝕜 X E F : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

lemma retract_iso [CompleteSpace X] [CompleteSpace E] [CompleteSpace F]
    (iso : E ≃L[𝕜] X) (prime : IsPrimeSpace 𝕜 X)
    (i : F →L[𝕜] E) (r : E →L[𝕜] F) (hi : Function.LeftInverse r i)
    (inf : ¬ FiniteDimensional 𝕜 F) : Nonempty (F ≃L[𝕜] E) := by
  let j := iso.toContinuousLinearMap.comp i
  have left : j.HasLeftInverse := by
    refine ⟨r.comp iso.symm.toContinuousLinearMap,?_⟩
    intro y
    change r (iso.symm (iso (i y))) = y
    rw [iso.symm_apply_apply,hi y]
  let e : F ≃L[𝕜] j.range :=
    ContinuousLinearMap.equivRange left.leftInverse_leftInverse.injective left.isClosed_range
  have dim : ¬ FiniteDimensional 𝕜 j.range := by
    intro hd
    exact inf (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)
  obtain ⟨f⟩ := prime j.range left.closedComplemented_range dim
  exact ⟨(e.trans f).trans iso.symm⟩

lemma prime_embedded [CompleteSpace X] [CompleteSpace E]
    (hp : IsHereditarilyPrime 𝕜 X) (i : E →L[𝕜] X)
    (ic : IsClosedEmbedding i) (inf : ¬ FiniteDimensional 𝕜 E) : IsPrimeSpace 𝕜 E := by
  have closed : IsClosed (i.range : Set X) := ic.isClosed_range
  have : CompleteSpace i.range := closed.completeSpace_coe
  let e : E ≃L[𝕜] i.range := ContinuousLinearMap.equivRange ic.injective ic.isClosed_range
  have dim : ¬ FiniteDimensional 𝕜 i.range := by
    intro h
    exact inf (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)
  intro Y hy ny
  have : CompleteSpace Y := hy.isClosed.completeSpace_coe
  obtain ⟨r,hr⟩ := hy
  exact retract_iso e (hp i.range closed dim) Y.subtypeL r hr ny

lemma inherited [CompleteSpace X] (hp : IsHereditarilyPrime 𝕜 X)
    (V : Submodule 𝕜 X) (hV : IsClosed (V : Set X)) : IsHereditarilyPrime 𝕜 V := by
  have : CompleteSpace V := hV.completeSpace_coe
  intro W hW dim
  have : CompleteSpace W := hW.completeSpace_coe
  exact prime_embedded hp (V.subtypeL.comp W.subtypeL)
    ((V.isClosedEmbedding_subtype hV).comp (W.isClosedEmbedding_subtype hW)) dim

lemma factors [CompleteSpace E] [CompleteSpace F] (hp : IsPrimeSpace 𝕜 (E × F))
    (ne : ¬ FiniteDimensional 𝕜 E) (nf : ¬ FiniteDimensional 𝕜 F) :
    Nonempty (E ≃L[𝕜] F) := by
  obtain ⟨e⟩ := retract_iso (ContinuousLinearEquiv.refl 𝕜 (E × F)) hp
    (ContinuousLinearMap.inl 𝕜 E F) (ContinuousLinearMap.fst 𝕜 E F) (fun _ => rfl) ne
  obtain ⟨f⟩ := retract_iso (ContinuousLinearEquiv.refl 𝕜 (E × F)) hp
    (ContinuousLinearMap.inr 𝕜 E F) (ContinuousLinearMap.snd 𝕜 E F) (fun _ => rfl) nf
  exact ⟨e.trans f.symm⟩

lemma argyros [CompleteSpace X] [CompleteSpace E] [CompleteSpace F]
    (hp : IsHereditarilyPrime 𝕜 X) (e : X ≃L[𝕜] (E × F))
    (ne : ¬ FiniteDimensional 𝕜 E) (nf : ¬ FiniteDimensional 𝕜 F) :
    Nonempty (X ≃L[𝕜] F) ∧
    ∀ W : Submodule 𝕜 F, IsClosed (W : Set F) → ¬ FiniteDimensional 𝕜 W →
      Nonempty (W ≃L[𝕜] F) := by
  have go {G : Type} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
      (j : G →L[𝕜] F) (hj : IsClosedEmbedding j) (ng : ¬ FiniteDimensional 𝕜 G) :
      Nonempty (E ≃L[𝕜] G) := by
    let i := e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.id 𝕜 E).prodMap j)
    have ic : IsClosedEmbedding i :=
      e.symm.toHomeomorph.isClosedEmbedding.comp (IsClosedEmbedding.id.prodMap hj)
    have d : ¬ FiniteDimensional 𝕜 (E × G) := by
      intro h
      exact ne (FiniteDimensional.of_injective (LinearMap.inl 𝕜 E G)
        (fun a b h => congrArg Prod.fst h))
    exact factors (prime_embedded hp i ic d) ne ng
  obtain ⟨ef⟩ := go (ContinuousLinearMap.id 𝕜 F) IsClosedEmbedding.id nf
  have nx : ¬ FiniteDimensional 𝕜 X := by
    intro h
    let i := e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl 𝕜 E F)
    exact ne (FiniteDimensional.of_injective i (fun a b t => congrArg Prod.fst (e.symm.injective t)))
  have prime := prime_embedded hp (ContinuousLinearMap.id 𝕜 X) IsClosedEmbedding.id nx
  obtain ⟨fx⟩ := retract_iso e.symm prime (ContinuousLinearMap.inr 𝕜 E F)
    (ContinuousLinearMap.snd 𝕜 E F) (fun _ => rfl) nf
  refine ⟨⟨e.trans fx.symm⟩,?_⟩
  intro W hc nw
  have : CompleteSpace W := hc.completeSpace_coe
  obtain ⟨ew⟩ := go W.subtypeL (W.isClosedEmbedding_subtype hc) nw
  exact ⟨ew.symm.trans ef⟩

end

/-- The homogeneous Banach space theorem, in its separable form. -/
def H1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [SeparableSpace Y],
    ¬ FiniteDimensional 𝕜 Y →
    (∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → ¬ FiniteDimensional 𝕜 Z →
      Nonempty (Z ≃L[𝕜] Y)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (Y ≃L[𝕜] H)

end reduction

theorem split_hilb {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (h1 : H1) (hp : IsHereditarilyPrime 𝕜 X)
    (S : X →L[𝕜] X) (Y' : Submodule 𝕜 X) (hY' : ¬ FiniteDimensional 𝕜 Y') (η : ℝ) (hη : 0 < η)
    (hb : ∀ y ∈ Y', η * ‖y‖ ≤ ‖S y‖) :
    ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 Y →
      (∀ y ∈ Y, ‖S y‖ ≤ (η/2) * ‖y‖) → Hilb 𝕜 Y := by
  intro Y hY hYd hYS
  let V := Y'.topologicalClosure
  have hV : IsClosed (V : Set X) := Y'.isClosed_topologicalClosure
  have hVd : ¬ FiniteDimensional 𝕜 V := fun h =>
    hY' (Submodule.finiteDimensional_of_le Y'.le_topologicalClosure)
  have hVb : ∀ y ∈ V, η * ‖y‖ ≤ ‖S y‖ := by
    have hcl : IsClosed {y : X | η * ‖y‖ ≤ ‖S y‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact fun y hy => closure_minimal (s := (Y' : Set X)) hb hcl hy
  have : CompleteSpace V := hV.completeSpace_coe
  have : CompleteSpace Y := hY.completeSpace_coe
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let j : (V × Y) →L[𝕜] X := V.subtypeL.coprod Y.subtypeL
  let K : ℝ := 2 * ‖S‖ / η + 2
  have hK : 0 ≤ K := by positivity
  have hjb : ∀ p : V × Y, ‖p‖ ≤ K * ‖j p‖ := by
    rintro ⟨v, y⟩
    have ej : j (v, y) = (v : X) + y := by simp [j]
    rw [ej]
    have a1 := hVb _ v.2
    have a2 := hYS _ y.2
    have a3 : ‖S (v : X)‖ ≤ ‖S‖ * ‖(v : X) + y‖ + ‖S (y : X)‖ := by
      have h := norm_sub_le (S ((v : X) + y)) (S (y : X))
      have e1 : S ((v : X) + y) - S (y : X) = S (v : X) := by rw [map_add]; abel
      rw [e1] at h
      linarith [S.le_opNorm ((v : X) + y)]
    have a4 : ‖(y : X)‖ ≤ ‖(v : X) + y‖ + ‖(v : X)‖ := by
      have h := norm_sub_le ((v : X) + y) (v : X)
      have e1 : (v : X) + y - v = y := by abel
      rwa [e1] at h
    have a5 : ‖(v : X)‖ ≤ (2 * ‖S‖ / η + 1) * ‖(v : X) + y‖ := by
      have e1 : (2 * ‖S‖ / η + 1) * ‖(v : X) + y‖ =
          (2 * ‖S‖ * ‖(v : X) + y‖ + η * ‖(v : X) + y‖) / η := by
        field_simp
      rw [e1, le_div_iff₀ hη]
      nlinarith
    have a6 : K * ‖(v : X) + y‖ = (2 * ‖S‖ / η + 1) * ‖(v : X) + y‖ + ‖(v : X) + y‖ := by
      simp only [K]
      ring
    rw [Prod.norm_def, a6]
    refine max_le ?_ ?_
    · exact a5.trans (by linarith [norm_nonneg ((v : X) + y)])
    · exact a4.trans (by linarith)
  have hanti := j.antilipschitz_of_bound (K := ⟨K, hK⟩) hjb
  have hce : IsClosedEmbedding j := hanti.isClosedEmbedding j.uniformContinuous
  let e : (V × Y) ≃L[𝕜] j.range := ContinuousLinearMap.equivRange hce.injective hce.isClosed_range
  have hU : IsClosed (j.range : Set X) := hce.isClosed_range
  have : CompleteSpace j.range := hU.completeSpace_coe
  have hom := (argyros (inherited hp j.range hU) e.symm hVd hYd).2
  exact h1 𝕜 Y hYd hom

section
open TopologicalSpace
open scoped InnerProductSpace ComplexConjugate
-- Source: https://github.com/lefttosolve2/open-math-agents (reduction mo-403325.R1, via LTS Wiki)
variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
lemma equip {𝕜 X H : Type} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (e : X ≃ₗ[𝕜] H) (K : ℝ)
    (hi : ∀ x : X, ‖e x‖ ≤ K*‖x‖) (lo : ∀ x : X, ‖x‖ ≤ K*‖e x‖) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  let r := e.toContinuousLinearEquivOfBounds K K hi (by
    intro x
    simpa only [e.apply_symm_apply] using lo (e.symm x))
  let u : X ≃ᵤ H := {
    toEquiv := e.toEquiv
    uniformContinuous_toFun := r.lipschitz.uniformContinuous
    uniformContinuous_invFun := r.symm.lipschitz.uniformContinuous }
  exact ⟨H,_,_,u.completeSpace_iff.mp inferInstance,⟨r⟩⟩

lemma renorm {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (K : ℝ) (hk : 0<K)
    (c : InnerProductSpace.Core 𝕜 X)
    (hi : ∀ x : X, RCLike.re (c.inner x x) ≤ (K*‖x‖)^2)
    (lo : ∀ x : X, ‖x‖^2 ≤ K^2 * RCLike.re (c.inner x x)) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  refine @equip 𝕜 X X _ _ _ _ (@InnerProductSpace.Core.toNormedAddCommGroup 𝕜 X _ _ _ c)
    (InnerProductSpace.ofCore c.toCore) (LinearEquiv.refl 𝕜 X) K ?_ ?_
  · intro x
    change Real.sqrt (RCLike.re (c.inner x x)) ≤ K*‖x‖
    exact (Real.sqrt_le_left (by positivity)).mpr (hi x)
  · intro x
    change ‖x‖ ≤ K * Real.sqrt (RCLike.re (c.inner x x))
    have h0 := lo x
    have eq := Real.sq_sqrt (c.re_inner_nonneg x)
    have h1 : ‖x‖^2 ≤ (K * Real.sqrt (RCLike.re (c.inner x x)))^2 := by
      rw [mul_pow,eq]
      exact h0
    exact le_of_sq_le_sq h1 (by positivity)


lemma uniform (hs : ∀ V : Submodule 𝕜 X, IsClosed (V : Set X) →
    SeparableSpace V →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (V ≃L[𝕜] Y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : Finset X, ∃ b : PreInnerProductSpace.Core 𝕜 X,
      (∀ x ∈ s, ∀ y ∈ s, ‖b.inner x y‖ ≤ (K*‖x‖)*(K*‖y‖)) ∧
      (∀ x ∈ s, ‖x‖^2 ≤ K^2 * RCLike.re (b.inner x x)) := by
  classical
  by_contra! bad
  have each (k : ℕ) := bad (k+1) (by positivity)
  choose s fail using each
  let S := ⋃ k : ℕ, (s k : Set X)
  have count : S.Countable := Set.countable_iUnion (fun i => (s i).countable_toSet)
  let V := (Submodule.span 𝕜 S).topologicalClosure
  have sep : IsSeparable (V : Set X) := count.isSeparable.span.closure
  obtain ⟨Y,yn,yi,yc,⟨e⟩⟩ := hs V (Submodule.isClosed_topologicalClosure _) sep.separableSpace
  obtain ⟨g,hg⟩ := e.toLinearEquiv.toLinearMap.exists_extend
  let b : PreInnerProductSpace.Core 𝕜 X := {
    inner := fun x y => ⟪g x,g y⟫_𝕜
    conj_inner_symm := fun x y => inner_conj_symm _ _
    re_inner_nonneg := fun x => inner_self_nonneg
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
  obtain ⟨k,hk⟩ := exists_nat_gt (max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖)
  have l : ‖e.toContinuousLinearMap‖ ≤ (k:ℝ)+1 := by have := (max_lt_iff.mp hk).1;linarith
  have r : ‖e.symm.toContinuousLinearMap‖ ≤ (k:ℝ)+1 := by have := (max_lt_iff.mp hk).2;linarith
  have mem {x : X} (h : x ∈ s k) : x ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k,h⟩))
  have eq {x : X} (h : x ∈ s k) : g x = e ⟨x,mem h⟩ :=
    DFunLike.congr_fun hg ⟨x,mem h⟩
  have upper {x : X} (h : x ∈ s k) : ‖g x‖ ≤ (k+1:ℝ)*‖x‖ := by
    rw [eq h]
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  have lower {x : X} (h : x ∈ s k) : ‖x‖ ≤ (k+1:ℝ)*‖g x‖ := by
    have f : ‖e.symm (g x)‖ ≤ (k+1:ℝ)*‖g x‖ :=
      (e.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right r (norm_nonneg _))
    rw [eq h,e.symm_apply_apply] at f
    rwa [eq h]
  have u : ∀ x ∈ s k, ∀ y ∈ s k, ‖b.inner x y‖ ≤ ((k:ℝ)+1)*‖x‖*(((k:ℝ)+1)*‖y‖) := by
    intro x hx y hy
    exact (norm_inner_le_norm (𝕜:=𝕜) (g x) (g y)).trans
      (mul_le_mul (upper hx) (upper hy) (norm_nonneg _) (by positivity))
  obtain ⟨x,hx,lt⟩ := fail k b u
  change ((k:ℝ)+1)^2 * RCLike.re ⟪g x,g x⟫_𝕜 < ‖x‖^2 at lt
  rw [inner_self_eq_norm_sq,←mul_pow] at lt
  exact lt.not_ge (pow_le_pow_left₀ (norm_nonneg _) (lower hx) 2)


lemma separated [CompleteSpace X] (hs : ∀ V : Submodule 𝕜 X, IsClosed (V : Set X) →
    SeparableSpace V →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (V ≃L[𝕜] Y)) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  classical
  obtain ⟨K,hk,localB⟩ := uniform hs
  choose b hb using localB
  let U : Ultrafilter (Finset X) := Ultrafilter.of atTop
  let L := (U : Filter (Finset X))
  have ev (x : X) : ∀ᶠ s in L, x ∈ s :=
    (eventually_ge_atTop ({x} : Finset X) |>.filter_mono (Ultrafilter.of_le _)).mono
      (fun _ h => h (Finset.mem_singleton_self _))
  let f := fun (x y : X) (s : Finset X) => (b s).inner x y
  have upper (x y : X) : ∀ᶠ s in L, ‖f x y s‖ ≤ (K*‖x‖)*(K*‖y‖) := by
    filter_upwards [ev x,ev y] with s hx hy
    exact (hb s).1 x hx y hy
  have conv (x y : X) : ∃ t : 𝕜, Tendsto (f x y) L (𝓝 t) := by
    have cmp := isCompact_closedBall (0:𝕜) ((K*‖x‖)*(K*‖y‖))
    obtain ⟨t,_,ht⟩ := cmp.ultrafilter_le_nhds (U.map (f x y)) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (upper x y).mono (fun s h => by simpa only [mem_preimage,Metric.mem_closedBall,
        dist_zero_right] using h))
    exact ⟨t,by rw [Ultrafilter.coe_map] at ht;exact ht⟩
  choose a ha using conv
  have up (x : X) : RCLike.re (a x x) ≤ (K*‖x‖)^2 := by
    rw [sq]
    exact (RCLike.re_le_norm _).trans (le_of_tendsto (ha x x).norm (upper x x))
  have low (x : X) : ‖x‖^2 ≤ K^2 * RCLike.re (a x x) := by
    apply ge_of_tendsto (tendsto_const_nhds.mul
      (RCLike.continuous_re.continuousAt.tendsto.comp (ha x x)))
    filter_upwards [ev x] with s hx
    exact (hb s).2 x hx
  let c : InnerProductSpace.Core 𝕜 X := {
    inner := a
    conj_inner_symm := fun x y => tendsto_nhds_unique_of_eventuallyEq
      (RCLike.continuous_conj.continuousAt.tendsto.comp (ha y x)) (ha x y)
      (Eventually.of_forall fun s => (b s).conj_inner_symm x y)
    re_inner_nonneg := fun x => ge_of_tendsto
      (RCLike.continuous_re.continuousAt.tendsto.comp (ha x x))
      (Eventually.of_forall fun s => (b s).re_inner_nonneg x)
    add_left := fun x y z => tendsto_nhds_unique_of_eventuallyEq
      (ha (x+y) z) ((ha x z).add (ha y z))
      (Eventually.of_forall fun s => (b s).add_left x y z)
    smul_left := fun x y r => tendsto_nhds_unique_of_eventuallyEq
      (ha (r • x) y) (tendsto_const_nhds.mul (ha x y))
      (Eventually.of_forall fun s => (b s).smul_left x y r)
    definite := fun x h => by
      have d := low x
      rw [h,map_zero,mul_zero] at d
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x]) }
  exact renorm K hk c up low


end
end H3

namespace H1x

private lemma banach_false {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [Nontrivial B] (t : B)
    (h : ∀ z : ℂ, ∃ D : ℝ, ∀ b : B, ‖b‖ ≤ D * ‖(algebraMap ℂ B z - t) * b‖) : False := by
  have hne : (frontier (spectrum ℂ t)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨spectrum.nonempty t, fun hu => ?_⟩
    have hc := spectrum.isCompact (𝕜 := ℂ) t
    rw [hu] at hc
    exact noncompact_univ ℂ hc
  obtain ⟨z, hz⟩ := hne
  rw [frontier_eq_closure_inter_closure, (spectrum.isClosed (𝕜 := ℂ) t).closure_eq] at hz
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨D0, hD0⟩ := h z
  obtain ⟨D, hD, hDb⟩ : ∃ D : ℝ, 0 < D ∧ ∀ b : B, ‖b‖ ≤ D * ‖(algebraMap ℂ B z - t) * b‖ :=
    ⟨max D0 1, by positivity, fun b => (hD0 b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have hN : 0 ≤ ‖(1 : B)‖ := norm_nonneg _
  have hpos : 0 < 2 * D * (‖(1 : B)‖ + 1) := by positivity
  obtain ⟨z', hz', hd⟩ := Metric.mem_closure_iff.1 hz2 (1 / (2 * D * (‖(1 : B)‖ + 1)))
    (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ hpos] at hd
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.1 hz'
  have hv : (algebraMap ℂ B z - t) * (↑u⁻¹ : B) = 1 + (z - z') • (↑u⁻¹ : B) := by
    have : algebraMap ℂ B z - t = ↑u + algebraMap ℂ B (z - z') := by
      rw [hu, map_sub]; abel
    rw [this, add_mul, Units.mul_inv, Algebra.smul_def]
  have h1 := hDb (↑u⁻¹ : B)
  rw [hv] at h1
  have h2 : ‖(1 : B) + (z - z') • (↑u⁻¹ : B)‖ ≤ ‖(1 : B)‖ + ‖z - z'‖ * ‖(↑u⁻¹ : B)‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul])
  set v := ‖(↑u⁻¹ : B)‖ with hvdef
  set N := ‖(1 : B)‖
  set e := ‖z - z'‖
  have hv0 : 0 ≤ v := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have h3 : v ≤ D * (N + e * v) := h1.trans (mul_le_mul_of_nonneg_left h2 hD.le)
  have h4 : 2 * (D * e) ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg he0 hD.le) hN]
  have h5 : v ≤ 2 * D * N := by nlinarith [mul_le_mul_of_nonneg_right h4 hv0]
  have h6 : e * v < 1 := by
    have := mul_le_mul_of_nonneg_left h5 he0
    nlinarith [mul_nonneg he0 hD.le, mul_nonneg (mul_nonneg he0 hD.le) hN]
  have h7 : IsUnit (1 + (z - z') • (↑u⁻¹ : B)) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -((z - z') • (↑u⁻¹ : B)))
      (by rw [norm_neg, norm_smul]; exact h6)
    rwa [sub_neg_eq_add] at this
  rw [← hv] at h7
  have h8 : IsUnit (algebraMap ℂ B z - t) := by
    have := h7.mul u.isUnit
    rwa [mul_assoc, Units.inv_mul, mul_one] at this
  exact (spectrum.mem_iff.1 hz1) h8

/-- Complexification of a real seminormed space. -/
private def VC (V : Type) [SeminormedAddCommGroup V] [NormedSpace ℝ V] : Type := ℂ →L[ℝ] V

section VCsec
variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable instance : SeminormedAddCommGroup (VC V) :=
  inferInstanceAs (SeminormedAddCommGroup (ℂ →L[ℝ] V))

private noncomputable def VC.ap (f : VC V) (w : ℂ) : V := (show ℂ →L[ℝ] V from f) w

private lemma VC.ext {f g : VC V} (h : ∀ w, f.ap w = g.ap w) : f = g :=
  ContinuousLinearMap.ext h

private lemma VC.ap_le (f : VC V) (w : ℂ) : ‖f.ap w‖ ≤ ‖f‖ * ‖w‖ :=
  ContinuousLinearMap.le_opNorm (show ℂ →L[ℝ] V from f) w

private lemma VC.le_of (f : VC V) (C : ℝ) (hC : 0 ≤ C) (h : ∀ w, ‖f.ap w‖ ≤ C * ‖w‖) : ‖f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound (show ℂ →L[ℝ] V from f) hC h

private noncomputable instance : SMul ℂ (VC V) :=
  ⟨fun z f => (show ℂ →L[ℝ] V from f).comp (ContinuousLinearMap.mul ℝ ℂ z)⟩

private lemma VC.smul_ap (z : ℂ) (f : VC V) (w : ℂ) : (z • f).ap w = f.ap (z * w) := rfl
private lemma VC.add_ap (f g : VC V) (w : ℂ) : (f + g).ap w = f.ap w + g.ap w := rfl
private lemma VC.sub_ap (f g : VC V) (w : ℂ) : (f - g).ap w = f.ap w - g.ap w := rfl
private lemma VC.zero_ap (w : ℂ) : (0 : VC V).ap w = 0 := rfl
private lemma VC.ap_add (f : VC V) (w w' : ℂ) : f.ap (w + w') = f.ap w + f.ap w' :=
  map_add (show ℂ →L[ℝ] V from f) w w'
private lemma VC.ap_zero (f : VC V) : f.ap 0 = 0 := map_zero (show ℂ →L[ℝ] V from f)
private lemma VC.ap_smul (f : VC V) (r : ℝ) (w : ℂ) : f.ap (r • w) = r • f.ap w :=
  map_smul (show ℂ →L[ℝ] V from f) r w

private noncomputable instance : Module ℂ (VC V) where
  one_smul f := VC.ext fun w => by rw [VC.smul_ap, one_mul]
  mul_smul z z' f := VC.ext fun w => by
    rw [VC.smul_ap, VC.smul_ap, VC.smul_ap]; congr 1; ring
  smul_zero z := VC.ext fun w => by rw [VC.smul_ap, VC.zero_ap, VC.zero_ap]
  smul_add z f g := VC.ext fun w => by simp only [VC.smul_ap, VC.add_ap]
  add_smul z z' f := VC.ext fun w => by simp only [VC.smul_ap, VC.add_ap, add_mul, VC.ap_add]
  zero_smul f := VC.ext fun w => by rw [VC.smul_ap, zero_mul, VC.ap_zero, VC.zero_ap]

private noncomputable instance : NormedSpace ℂ (VC V) where
  norm_smul_le z f := VC.le_of _ _ (by positivity) fun w => by
    rw [VC.smul_ap]
    refine (VC.ap_le f _).trans (le_of_eq ?_)
    rw [norm_mul]; ring

private noncomputable def VC.op (T : V →L[ℝ] V) : VC V →L[ℂ] VC V :=
  LinearMap.mkContinuous
    { toFun := fun f => (T.comp (show ℂ →L[ℝ] V from f) : ℂ →L[ℝ] V)
      map_add' := fun f g => VC.ext fun w => map_add T (f.ap w) (g.ap w)
      map_smul' := fun _ _ => VC.ext fun _ => rfl } ‖T‖
    (fun f => ContinuousLinearMap.opNorm_comp_le T (show ℂ →L[ℝ] V from f))

private lemma VC.op_ap (T : V →L[ℝ] V) (f : VC V) (w : ℂ) : (VC.op T f).ap w = T (f.ap w) := rfl

private lemma VC.lower (T : V →L[ℝ] V) (a b C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖x‖ ≤ C * ‖T (T x) - (2 * a) • T x + (a ^ 2 + b ^ 2) • x‖) (f : VC V) :
    ‖f‖ ≤ (C * (‖T‖ + ‖(⟨a, b⟩ : ℂ)‖)) * ‖(⟨a, b⟩ : ℂ) • f - VC.op T f‖ := by
  set z : ℂ := ⟨a, b⟩ with hz
  set g := z • f - VC.op T f with hg
  refine VC.le_of _ _ (by positivity) fun w => ?_
  have e1 : T (T (f.ap w)) - (2 * a) • T (f.ap w) + (a ^ 2 + b ^ 2) • f.ap w =
      g.ap ((starRingEnd ℂ) z * w) - T (g.ap w) := by
    rw [hg, VC.sub_ap, VC.sub_ap, VC.smul_ap, VC.smul_ap, VC.op_ap, VC.op_ap, map_sub]
    have e2 : z * ((starRingEnd ℂ) z * w) = (a ^ 2 + b ^ 2 : ℝ) • w := by
      apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, smul_eq_mul, hz] <;> ring
    have e3 : (starRingEnd ℂ) z * w = (2 * a : ℝ) • w + (-1 : ℝ) • (z * w) := by
      apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        smul_eq_mul, hz] <;> ring
    rw [e2, e3, VC.ap_add, VC.ap_smul, VC.ap_smul, VC.ap_smul, map_add, map_smul, map_smul]
    module
  have h1 := h (f.ap w)
  rw [e1] at h1
  have h2 : ‖g.ap ((starRingEnd ℂ) z * w) - T (g.ap w)‖ ≤ (‖T‖ + ‖z‖) * ‖g‖ * ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h3 := VC.ap_le g ((starRingEnd ℂ) z * w)
    rw [norm_mul, RCLike.norm_conj] at h3
    have h4 := (T.le_opNorm (g.ap w)).trans
      (mul_le_mul_of_nonneg_left (VC.ap_le g w) (norm_nonneg T))
    linarith
  calc ‖f.ap w‖ ≤ C * ((‖T‖ + ‖z‖) * ‖g‖ * ‖w‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    _ = _ := by ring
end VCsec

open UniformSpace in
private lemma semi_false {A : Type} [SeminormedRing A] [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≠ 0)
    (t : A) (low : ∀ z : ℂ, ∃ D : ℝ, ∀ x : A, ‖x‖ ≤ D * ‖(z • (1 : A) - t) * x‖) : False := by
  have s1 (r : ℂ) (x y : Completion A) : r • x * y = r • (x * y) := by
    refine Completion.induction_on₂ x y (isClosed_eq
      ((continuous_fst.const_smul r).mul continuous_snd)
      ((continuous_fst.mul continuous_snd).const_smul r)) fun a b => ?_
    rw [← Completion.coe_smul, ← Completion.coe_mul, ← Completion.coe_mul, ← Completion.coe_smul,
      smul_mul_assoc]
  have s2 (r : ℂ) (x y : Completion A) : x * r • y = r • (x * y) := by
    refine Completion.induction_on₂ x y (isClosed_eq
      (continuous_fst.mul (continuous_snd.const_smul r))
      ((continuous_fst.mul continuous_snd).const_smul r)) fun a b => ?_
    rw [← Completion.coe_smul, ← Completion.coe_mul, ← Completion.coe_mul, ← Completion.coe_smul,
      mul_smul_comm]
  let alg : Algebra ℂ (Completion A) := Algebra.ofModule s1 s2
  let nalg : NormedAlgebra ℂ (Completion A) :=
    { alg with norm_smul_le := fun r x => norm_smul_le r x }
  have hnt : Nontrivial (Completion A) := by
    refine ⟨1, 0, fun h10 => h1 ?_⟩
    rw [← Completion.norm_coe, Completion.coe_one, h10, norm_zero]
  refine banach_false (t : Completion A) fun z => ?_
  obtain ⟨D, hD⟩ := low z
  refine ⟨D, fun b => ?_⟩
  refine Completion.induction_on b (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  have e : algebraMap ℂ (Completion A) z = ((z • (1 : A) : A) : Completion A) := by
    rw [Algebra.algebraMap_eq_smul_one, Completion.coe_smul, Completion.coe_one]
  rw [e, ← Completion.coe_sub, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe]
  exact hD x

private theorem spec1 {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (T : V →L[ℝ] V)
    (h : ∀ a b : ℝ, ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖T (T x) - (2 * a) • T x + (a ^ 2 + b ^ 2) • x‖)
    (x0 : V) : ‖x0‖ = 0 := by
  by_contra hx0
  refine semi_false (A := VC V →L[ℂ] VC V) (fun h1 => hx0 ?_) (VC.op T) fun z => ?_
  · let f : VC V := (Complex.reCLM.smulRight x0 : ℂ →L[ℝ] V)
    have h2 : ‖f‖ ≤ ‖(1 : VC V →L[ℂ] VC V)‖ * ‖f‖ :=
      ContinuousLinearMap.le_opNorm (1 : VC V →L[ℂ] VC V) f
    rw [h1, zero_mul] at h2
    have h3 : ‖f.ap 1‖ ≤ ‖f‖ * ‖(1 : ℂ)‖ := VC.ap_le f 1
    have h4 : f.ap 1 = x0 := by
      change (Complex.re 1) • x0 = x0
      simp
    rw [h4, norm_one, mul_one] at h3
    exact le_antisymm (h3.trans h2) (norm_nonneg _)
  · obtain ⟨C0, hC0⟩ := h z.re z.im
    have hC : ∀ x, ‖x‖ ≤ (max C0 0) *
        ‖T (T x) - (2 * z.re) • T x + (z.re ^ 2 + z.im ^ 2) • x‖ := fun x =>
      (hC0 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hl := VC.lower T z.re z.im (max C0 0) (le_max_right _ _) hC
    refine ⟨max C0 0 * (‖T‖ + ‖z‖), fun x => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have hk : 0 ≤ max C0 0 * (‖T‖ + ‖z‖) := by positivity
    have h1 := ContinuousLinearMap.le_opNorm ((z • (1 : VC V →L[ℂ] VC V) - VC.op T) * x) f
    exact (hl (x f)).trans ((mul_le_mul_of_nonneg_left h1 hk).trans
      (le_of_eq (mul_assoc _ _ _).symm))

private theorem spec2 {V : Type} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V) (T : V →ₗ[ℝ] V)
    (K : ℝ) (hT : ∀ x, p (T x) ≤ K * p x)
    (h : ∀ a b : ℝ, ∃ C : ℝ, ∀ x, p x ≤ C * p (T (T x) - (2 * a) • T x + (a ^ 2 + b ^ 2) • x))
    (x0 : V) : p x0 = 0 := by
  let _ : SeminormedAddCommGroup V := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ V := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  exact spec1 (T.mkContinuous K hT) h x0

theorem spec {V : Type} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V) (T : V →ₗ[ℝ] V) (K : ℝ)
    (hT : ∀ x, p (T x) ≤ K * p x) (x0 : V) (hx0 : p x0 ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ (a b : ℝ) (x : V), p (T (T x) - (2 * a) • T x + (a ^ 2 + b ^ 2) • x) < c * p x := by
  by_contra! H
  refine hx0 (spec2 p T K hT (fun a b => ⟨c⁻¹, fun x => ?_⟩) x0)
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact H a b x

section G2sec
variable {𝕜 : Type} [RCLike 𝕜] {E X : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma _root_.HP.G2.mono {R : E →ₗ[𝕜] X} {c c' : ℝ} (h : G2 R c) (hc : c ≤ c') : G2 R c' := by
  obtain ⟨H, _, _, L, hL⟩ := h
  exact ⟨H, _, _, L, fun e => ⟨(hL e).1,
    (hL e).2.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩⟩

lemma _root_.HP.G2.scale {R R' : E →ₗ[𝕜] X} {c : ℝ} (K : ℝ) (hK : 0 ≤ K) (h : G2 R c)
    (hR : ∀ e, ‖R' e‖ ≤ K * ‖R e‖) : G2 R' (K * c) := by
  obtain ⟨H, _, _, L, hL⟩ := h
  refine ⟨H, _, _, (K : 𝕜) • L, fun e => ?_⟩
  have e1 : ‖((K : 𝕜) • L) e‖ = K * ‖L e‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hK]
  rw [e1, mul_assoc]
  exact ⟨(hR e).trans (mul_le_mul_of_nonneg_left (hL e).1 hK),
    mul_le_mul_of_nonneg_left (hL e).2 hK⟩

lemma _root_.HP.G2.add {R1 R2 : E →ₗ[𝕜] X} {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2)
    (g1 : G2 R1 c1) (g2 : G2 R2 c2) : G2 (R1 + R2) (c1 + c2) := by
  obtain ⟨H1, _, _, L1, hL1⟩ := g1
  obtain ⟨H2, _, _, L2, hL2⟩ := g2
  set s1 := √((c1 + c2) / c1) with hs1
  set s2 := √((c1 + c2) / c2) with hs2
  have q1 : s1 ^ 2 = (c1 + c2) / c1 := Real.sq_sqrt (by positivity)
  have q2 : s2 ^ 2 = (c1 + c2) / c2 := Real.sq_sqrt (by positivity)
  let L : E →ₗ[𝕜] WithLp 2 (H1 × H2) :=
    (WithLp.linearEquiv 2 𝕜 (H1 × H2)).symm.toLinearMap ∘ₗ
      (((s1 : 𝕜) • L1).prod ((s2 : 𝕜) • L2))
  refine ⟨WithLp 2 (H1 × H2), inferInstance, inferInstance, L, fun e => ?_⟩
  have hL : ‖L e‖ ^ 2 = (c1 + c2) / c1 * ‖L1 e‖ ^ 2 + (c1 + c2) / c2 * ‖L2 e‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(s1 : 𝕜) • L1 e‖ ^ 2 + ‖(s2 : 𝕜) • L2 e‖ ^ 2 = _
    rw [norm_smul, norm_smul, mul_pow, mul_pow, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs,
      sq_abs, q1, q2]
  obtain ⟨a1, b1⟩ := hL1 e
  obtain ⟨a2, b2⟩ := hL2 e
  constructor
  · refine ((norm_add_le (R1 e) (R2 e)).trans (add_le_add a1 a2)).trans ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hL]
    have : (c1 + c2) / c1 * ‖L1 e‖ ^ 2 + (c1 + c2) / c2 * ‖L2 e‖ ^ 2 - (‖L1 e‖ + ‖L2 e‖) ^ 2 =
        (c2 * ‖L1 e‖ - c1 * ‖L2 e‖) ^ 2 / (c1 * c2) := by
      field_simp
      ring
    have h0 : 0 ≤ (c2 * ‖L1 e‖ - c1 * ‖L2 e‖) ^ 2 / (c1 * c2) := by positivity
    linarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hL]
    calc _ ≤ (c1 + c2) / c1 * (c1 * ‖e‖) ^ 2 + (c1 + c2) / c2 * (c2 * ‖e‖) ^ 2 := by gcongr
      _ = _ := by field_simp

lemma _root_.HP.G2.fin (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E] : ∃ c, G2 E.subtype c := by
  let φ : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have g : G2 φ.toLinearEquiv.toLinearMap ‖φ.toContinuousLinearMap‖ :=
    ⟨_, _, _, φ.toLinearEquiv.toLinearMap, fun e => ⟨le_rfl, φ.toContinuousLinearMap.le_opNorm e⟩⟩
  obtain ⟨H, _, _, L, hL⟩ := g
  refine ⟨‖φ.symm.toContinuousLinearMap‖ * ‖φ.toContinuousLinearMap‖, H, _, _,
    ((‖φ.symm.toContinuousLinearMap‖ : ℝ) : 𝕜) • L, fun e => ?_⟩
  have h1 : ‖(e : X)‖ ≤ ‖φ.symm.toContinuousLinearMap‖ * ‖φ e‖ := by
    have := φ.symm.toContinuousLinearMap.le_opNorm (φ e)
    simpa using this
  rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), mul_assoc]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left (hL e).1 (norm_nonneg _)),
    mul_le_mul_of_nonneg_left (hL e).2 (norm_nonneg _)⟩

private lemma pick (hbad : ∀ M : ℝ, ∃ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E ∧ ¬ G2 E.subtype M)
    (n : ℕ) : ∃ (E : Submodule 𝕜 X) (Λ : ℝ), FiniteDimensional 𝕜 E ∧ (n : ℝ) + 1 ≤ Λ ∧ ¬ G2 E.subtype Λ ∧
      G2 E.subtype (2 * Λ) := by
  classical
  obtain ⟨E, hE, hn⟩ := hbad ((n : ℝ) + 1)
  obtain ⟨c, hc⟩ := G2.fin E
  have hex : ∃ k : ℕ, G2 E.subtype ((n : ℝ) + 1 + k) := by
    obtain ⟨k, hk⟩ := exists_nat_ge c
    exact ⟨k, hc.mono (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h0 => hn (by rw [h0] at h1; simpa using h1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 := Nat.find_min hex (m := j) (by omega)
  rw [hj] at h1
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h5 : (0 : ℝ) ≤ j := j.cast_nonneg
  refine ⟨E, (n : ℝ) + 1 + j, hE, by linarith, h3, h1.mono ?_⟩
  push_cast
  linarith
end G2sec

section Gauge
variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (E : ℕ → Submodule 𝕜 X) (Λ : ℕ → ℝ)

private def SS (R : ∀ n, E n →ₗ[𝕜] X) : Set ℝ :=
  {c | 0 < c ∧ ∀ᶠ n in atTop, G2 (R n) (c * Λ n)}

private def Sm (R : ∀ n, E n →ₗ[𝕜] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ e, ‖R n e‖ ≤ ε * Λ n * ‖e‖

private noncomputable def pp (R : ∀ n, E n →ₗ[𝕜] X) : ℝ := sInf (SS E Λ R)

variable {E Λ}

private lemma pp_nonneg (R : ∀ n, E n →ₗ[𝕜] X) : 0 ≤ pp E Λ R :=
  Real.sInf_nonneg fun _ hc => hc.1.le

private lemma pp_le {R : ∀ n, E n →ₗ[𝕜] X} {c : ℝ} (hc : c ∈ SS E Λ R) : pp E Λ R ≤ c :=
  csInf_le ⟨0, fun _ hc => hc.1.le⟩ hc

private lemma pp_lt {R : ∀ n, E n →ₗ[𝕜] X} (hR : (SS E Λ R).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ SS E Λ R, c < pp E Λ R + ε :=
  exists_lt_of_csInf_lt hR (by unfold pp; linarith)

private lemma SS_scale {R R' : ∀ n, E n →ₗ[𝕜] X} {K : ℝ} (hK : 0 < K)
    (h : ∀ n e, ‖R' n e‖ ≤ K * ‖R n e‖) {c : ℝ} (hc : c ∈ SS E Λ R) : K * c ∈ SS E Λ R' := by
  refine ⟨mul_pos hK hc.1, hc.2.mono fun n hn => ?_⟩
  rw [mul_assoc]
  exact hn.scale K hK.le (h n)

private lemma pp_scale {R R' : ∀ n, E n →ₗ[𝕜] X} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n e, ‖R' n e‖ ≤ K * ‖R n e‖) (hR : (SS E Λ R).Nonempty) :
    pp E Λ R' ≤ K * pp E Λ R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp := pp_nonneg (E := E) (Λ := Λ) R
  set p := pp E Λ R with hpdef
  set δ := min 1 (ε / (p + K + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (p + K + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨c, hc, hlt⟩ := pp_lt hR hδ
  have h1 := pp_le (SS_scale (K := K + δ) (by positivity)
    (fun n e => (h n e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hc)
  have h2 : (K + δ) * c ≤ (K + δ) * (p + δ) := by gcongr
  nlinarith

private lemma SS_add (hΛ : ∀ n, 0 < Λ n) {R R' : ∀ n, E n →ₗ[𝕜] X} {c c' : ℝ}
    (hc : c ∈ SS E Λ R) (hc' : c' ∈ SS E Λ R') : c + c' ∈ SS E Λ (R + R') := by
  refine ⟨add_pos hc.1 hc'.1, ?_⟩
  filter_upwards [hc.2, hc'.2] with n h1 h2
  rw [add_mul]
  exact G2.add (mul_pos hc.1 (hΛ n)) (mul_pos hc'.1 (hΛ n)) h1 h2

private lemma pp_add (hΛ : ∀ n, 0 < Λ n) {R R' : ∀ n, E n →ₗ[𝕜] X} (hR : (SS E Λ R).Nonempty)
    (hR' : (SS E Λ R').Nonempty) : pp E Λ (R + R') ≤ pp E Λ R + pp E Λ R' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, h1⟩ := pp_lt hR (half_pos hε)
  obtain ⟨c', hc', h2⟩ := pp_lt hR' (half_pos hε)
  have := pp_le (SS_add hΛ hc hc')
  linarith

private lemma Sm_scale {R R' : ∀ n, E n →ₗ[𝕜] X} {K : ℝ} (hK : 0 < K)
    (h : ∀ n e, ‖R' n e‖ ≤ K * ‖R n e‖) (hR : Sm E Λ R) : Sm E Λ R' := by
  intro ε hε
  refine (hR (ε / K) (by positivity)).mono fun n hn e => (h n e).trans ?_
  refine (mul_le_mul_of_nonneg_left (hn e) hK.le).trans (le_of_eq ?_)
  field_simp

private lemma Sm_add {R R' : ∀ n, E n →ₗ[𝕜] X} (hR : Sm E Λ R) (hR' : Sm E Λ R') :
    Sm E Λ (R + R') := by
  intro ε hε
  filter_upwards [hR (ε / 2) (by positivity), hR' (ε / 2) (by positivity)] with n h1 h2 e
  refine (norm_add_le (R n e) (R' n e)).trans ((add_le_add (h1 e) (h2 e)).trans (le_of_eq ?_))
  ring

/-- The GP estimate passes to the gauge. -/
private lemma pp_GP (hΛ : ∀ n, 0 < Λ n) [∀ n, FiniteDimensional 𝕜 (E n)] {S : X →L[𝕜] X}
    {C : ℝ} (hC : 0 < C)
    (h : ∀ (E : Submodule 𝕜 X), FiniteDimensional 𝕜 E → ∀ (R : E →ₗ[𝕜] X) (ρ g : ℝ),
      0 ≤ ρ → 0 ≤ g → (∀ e, ‖R e‖ ≤ ρ * ‖e‖) → G2 (S.toLinearMap ∘ₗ R) g → G2 R (C * (ρ + g)))
    {R : ∀ n, E n →ₗ[𝕜] X} (hS : (SS E Λ fun n => S.toLinearMap ∘ₗ R n).Nonempty)
    (hR : Sm E Λ R) : pp E Λ R ≤ C * pp E Λ (fun n => S.toLinearMap ∘ₗ R n) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (2 * C) := by positivity
  obtain ⟨c, hc, hlt⟩ := pp_lt hS hδ
  have hmem : C * (ε / (2 * C) + c) ∈ SS E Λ R := by
    refine ⟨mul_pos hC (add_pos hδ hc.1), ?_⟩
    filter_upwards [hc.2, hR _ hδ] with n h1 h2
    have := h (E n) inferInstance (R n) (ε / (2 * C) * Λ n) (c * Λ n)
      (mul_pos hδ (hΛ n)).le (mul_pos hc.1 (hΛ n)).le h2 h1
    rwa [← add_mul, ← mul_assoc] at this
  refine (pp_le hmem).trans ?_
  have h3 : C * (ε / (2 * C) + c) ≤ C * (ε / (2 * C) + (pp E Λ (fun n => S.toLinearMap ∘ₗ R n)
      + ε / (2 * C))) := by gcongr
  refine h3.trans (le_of_eq ?_)
  field_simp
  ring
end Gauge

theorem endgame {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) (h : ∀ a b : ℝ, GP (quad T a b)) :
    ∃ M : ℝ, ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E → G2 E.subtype M := by
  by_contra! hbad
  have hbad' : ∀ n : ℕ, ∃ (E : Submodule 𝕜 X) (Λ : ℝ), FiniteDimensional 𝕜 E ∧ (n : ℝ) + 1 ≤ Λ ∧
      ¬ G2 E.subtype Λ ∧ G2 E.subtype (2 * Λ) := pick hbad
  choose E Λ hfd hΛn hno hyes using hbad'
  have hΛ : ∀ n, 0 < Λ n := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith [hΛn n]
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hsm (r : ℝ) (x : X) : r • x = (r : 𝕜) • x := (algebraMap_smul 𝕜 r x).symm
  have : SMulCommClass 𝕜 ℝ X := ⟨fun z r x => by rw [hsm, hsm, smul_comm]⟩
  -- the space of admissible sequences
  have hne_smul (r : ℝ) (R : ∀ n, E n →ₗ[𝕜] X) (n : ℕ) (e : E n) :
      ‖(r • R) n e‖ = |r| * ‖R n e‖ := by
    change ‖r • R n e‖ = _
    rw [norm_smul, Real.norm_eq_abs]
  let V : Submodule ℝ (∀ n, E n →ₗ[𝕜] X) :=
    { carrier := {R | (SS E Λ R).Nonempty ∧ Sm E Λ R}
      add_mem' := by
        rintro R R' ⟨⟨c, hc⟩, h1⟩ ⟨⟨c', hc'⟩, h2⟩
        exact ⟨⟨_, SS_add hΛ hc hc'⟩, Sm_add h1 h2⟩
      zero_mem' := by
        refine ⟨⟨1, one_pos, Eventually.of_forall fun n => ?_⟩, fun ε hε =>
          Eventually.of_forall fun n e => ?_⟩
        · refine ⟨𝕜, inferInstance, inferInstance, 0, fun e => ?_⟩
          have := (hΛ n).le
          constructor
          · simp
          · simp only [LinearMap.zero_apply, norm_zero]; positivity
        · have := (hΛ n).le
          simp only [Pi.zero_apply, LinearMap.zero_apply, norm_zero]; positivity
      smul_mem' := by
        rintro r R ⟨⟨c, hc⟩, h1⟩
        have hb : ∀ n e, ‖(r • R) n e‖ ≤ (|r| + 1) * ‖R n e‖ := fun n e => by
          rw [hne_smul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        exact ⟨⟨_, SS_scale (by positivity) hb hc⟩, Sm_scale (by positivity) hb h1⟩ }
  let p : Seminorm ℝ V := Seminorm.ofSMulLE (fun R => pp E Λ R.1)
    (le_antisymm (by
      have := pp_scale (E := E) (Λ := Λ) (R := 0) (R' := 0) le_rfl
        (fun n e => by simp) (V.zero_mem).1
      simpa using this) (pp_nonneg _))
    (fun R R' => pp_add hΛ R.2.1 R'.2.1)
    (fun r R => pp_scale (norm_nonneg r) (fun n e => (hne_smul r R.1 n e).le) R.2.1)
  have hTb (S : X →L[𝕜] X) (R : ∀ n, E n →ₗ[𝕜] X) (n : ℕ) (e : E n) :
      ‖(S.toLinearMap ∘ₗ R n) e‖ ≤ ‖S‖ * ‖R n e‖ := S.le_opNorm _
  have hmem (S : X →L[𝕜] X) (R : ∀ n, E n →ₗ[𝕜] X) (hR : R ∈ V) :
      (fun n => S.toLinearMap ∘ₗ R n) ∈ V := by
    obtain ⟨⟨c, hc⟩, h1⟩ := hR
    have hb : ∀ n e, ‖(S.toLinearMap ∘ₗ R n) e‖ ≤ (‖S‖ + 1) * ‖R n e‖ := fun n e =>
      (hTb S R n e).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    exact ⟨⟨_, SS_scale (by positivity) hb hc⟩, Sm_scale (by positivity) hb h1⟩
  let T' : V →ₗ[ℝ] V :=
    { toFun := fun R => ⟨fun n => T.toLinearMap ∘ₗ R.1 n, hmem T R.1 R.2⟩
      map_add' := fun R R' => Subtype.ext (funext fun n => LinearMap.ext fun e =>
        map_add T (R.1 n e) (R'.1 n e))
      map_smul' := fun r R => Subtype.ext (funext fun n => LinearMap.ext fun e => by
        change T (r • R.1 n e) = r • T (R.1 n e)
        rw [hsm, hsm, map_smul]) }
  have hι : (fun n => (E n).subtype) ∈ V := by
    refine ⟨⟨2, two_pos, Eventually.of_forall hyes⟩, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn e
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 1 ≤ ε * Λ n := by
      rw [div_le_iff₀ hε] at hN
      nlinarith [hΛn n]
    exact le_mul_of_one_le_left (norm_nonneg e) h2
  have h0 := spec2 p T' ‖T‖ (fun R => pp_scale (norm_nonneg T) (hTb T R.1) R.2.1)
    (fun a b => by
      obtain ⟨C, hC, hCb⟩ := h a b
      refine ⟨C, fun R => ?_⟩
      have h1 := pp_GP hΛ hC hCb (hmem (quad T a b) R.1 R.2).1 R.2.2
      have h2 : (T' (T' R) - (2 * a) • T' R + (a ^ 2 + b ^ 2) • R : V).1 =
          fun n => (quad T a b).toLinearMap ∘ₗ R.1 n := by
        funext n
        refine LinearMap.ext fun e => ?_
        change T (T (R.1 n e)) - (2 * a) • T (R.1 n e) + (a ^ 2 + b ^ 2) • R.1 n e =
          T (T (R.1 n e)) - ((2 * a : ℝ) : 𝕜) • T (R.1 n e) + ((a ^ 2 + b ^ 2 : ℝ) : 𝕜) • R.1 n e
        rw [hsm, hsm]
      change pp E Λ R.1 ≤ C * pp E Λ (T' (T' R) - (2 * a) • T' R + (a ^ 2 + b ^ 2) • R : V).1
      rw [h2]
      exact h1) ⟨_, hι⟩
  obtain ⟨c, hc, hlt⟩ := pp_lt hι.1 one_pos
  have h0' : pp E Λ (fun n => (E n).subtype) = 0 := h0
  rw [h0', zero_add] at hlt
  obtain ⟨n, hn⟩ := hc.2.exists
  exact hno n (hn.mono (by nlinarith [hΛ n]))

-- Source: https://github.com/lefttosolve2/open-math-agents (reductions mo-403325.R1 and R1.H1.R1, via LTS Wiki)
private lemma equip {𝕜 X H : Type} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (e : X ≃ₗ[𝕜] H) (K : ℝ)
    (hi : ∀ x : X, ‖e x‖ ≤ K*‖x‖) (lo : ∀ x : X, ‖x‖ ≤ K*‖e x‖) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  let r := e.toContinuousLinearEquivOfBounds K K hi (by
    intro x
    simpa only [e.apply_symm_apply] using lo (e.symm x))
  let u : X ≃ᵤ H := {
    toEquiv := e.toEquiv
    uniformContinuous_toFun := r.lipschitz.uniformContinuous
    uniformContinuous_invFun := r.symm.lipschitz.uniformContinuous }
  exact ⟨H,_,_,u.completeSpace_iff.mp inferInstance,⟨r⟩⟩

private lemma renorm {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (K : ℝ) (hk : 0<K)
    (c : InnerProductSpace.Core 𝕜 X)
    (hi : ∀ x : X, RCLike.re (c.inner x x) ≤ (K*‖x‖)^2)
    (lo : ∀ x : X, ‖x‖^2 ≤ K^2 * RCLike.re (c.inner x x)) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace 𝕜 Y)
        (_ : CompleteSpace Y), Nonempty (X ≃L[𝕜] Y) := by
  refine @equip 𝕜 X X _ _ _ _ (@InnerProductSpace.Core.toNormedAddCommGroup 𝕜 X _ _ _ c)
    (InnerProductSpace.ofCore c.toCore) (LinearEquiv.refl 𝕜 X) K ?_ ?_
  · intro x
    change Real.sqrt (RCLike.re (c.inner x x)) ≤ K*‖x‖
    exact (Real.sqrt_le_left (by positivity)).mpr (hi x)
  · intro x
    change ‖x‖ ≤ K * Real.sqrt (RCLike.re (c.inner x x))
    have h0 := lo x
    have eq := Real.sq_sqrt (c.re_inner_nonneg x)
    have h1 : ‖x‖^2 ≤ (K * Real.sqrt (RCLike.re (c.inner x x)))^2 := by
      rw [mul_pow,eq]
      exact h0
    exact le_of_sq_le_sq h1 (by positivity)

open scoped InnerProductSpace in
theorem local_global {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X]
    (h : ∃ M : ℝ, ∀ E : Submodule 𝕜 X, FiniteDimensional 𝕜 E → G2 E.subtype M) : Hilb 𝕜 X := by
  classical
  obtain ⟨M, hM⟩ := h
  obtain ⟨K, hK1, hKM⟩ : ∃ K : ℝ, 1 ≤ K ∧ M ≤ K := ⟨max M 1, le_max_right _ _, le_max_left _ _⟩
  have hk : 0 < K := by linarith
  have localB (s : Finset X) : ∃ b : PreInnerProductSpace.Core 𝕜 X,
      (∀ x ∈ s, ∀ y ∈ s, ‖b.inner x y‖ ≤ (K*‖x‖)*(K*‖y‖)) ∧
      (∀ x ∈ s, ‖x‖^2 ≤ K^2 * RCLike.re (b.inner x x)) := by
    let E := Submodule.span 𝕜 (s : Set X)
    obtain ⟨H,_,_,T,hT⟩ := hM E (FiniteDimensional.span_of_finite 𝕜 s.finite_toSet)
    obtain ⟨g,hg⟩ := T.exists_extend
    have bounds (x : X) (hx : x ∈ s) :
        ‖g x‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖g x‖ := by
      let v : E := ⟨x, Submodule.subset_span hx⟩
      have eq : g x = T v := DFunLike.congr_fun hg v
      rw [eq]
      have h1 : ‖x‖ ≤ ‖T v‖ := (hT v).1
      have h2 : ‖T v‖ ≤ M * ‖x‖ := (hT v).2
      constructor
      · exact h2.trans (mul_le_mul_of_nonneg_right hKM (norm_nonneg _))
      · nlinarith [norm_nonneg (T v)]
    let b : PreInnerProductSpace.Core 𝕜 X := {
      inner := fun x y => ⟪g x,g y⟫_𝕜
      conj_inner_symm := fun x y => inner_conj_symm _ _
      re_inner_nonneg := fun x => inner_self_nonneg
      add_left := fun x y z => by rw [map_add,inner_add_left]
      smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
    refine ⟨b, ?_, ?_⟩
    · intro x hx y hy
      exact (norm_inner_le_norm (𝕜:=𝕜) (g x) (g y)).trans
        (mul_le_mul (bounds x hx).1 (bounds y hy).1 (norm_nonneg _) (by positivity))
    · intro x hx
      change ‖x‖^2 ≤ K^2 * RCLike.re ⟪g x,g x⟫_𝕜
      rw [inner_self_eq_norm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bounds x hx).2 2
  choose b hb using localB
  let U : Ultrafilter (Finset X) := Ultrafilter.of atTop
  let L := (U : Filter (Finset X))
  have ev (x : X) : ∀ᶠ s in L, x ∈ s :=
    (eventually_ge_atTop ({x} : Finset X) |>.filter_mono (Ultrafilter.of_le _)).mono
      (fun _ h => h (Finset.mem_singleton_self _))
  let f := fun (x y : X) (s : Finset X) => (b s).inner x y
  have upper (x y : X) : ∀ᶠ s in L, ‖f x y s‖ ≤ (K*‖x‖)*(K*‖y‖) := by
    filter_upwards [ev x,ev y] with s hx hy
    exact (hb s).1 x hx y hy
  have conv (x y : X) : ∃ t : 𝕜, Tendsto (f x y) L (𝓝 t) := by
    have cmp := isCompact_closedBall (0:𝕜) ((K*‖x‖)*(K*‖y‖))
    obtain ⟨t,_,ht⟩ := cmp.ultrafilter_le_nhds (U.map (f x y)) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (upper x y).mono (fun s h => by simpa only [mem_preimage,Metric.mem_closedBall,
        dist_zero_right] using h))
    exact ⟨t,by rw [Ultrafilter.coe_map] at ht;exact ht⟩
  choose a ha using conv
  have up (x : X) : RCLike.re (a x x) ≤ (K*‖x‖)^2 := by
    rw [sq]
    exact (RCLike.re_le_norm _).trans (le_of_tendsto (ha x x).norm (upper x x))
  have low (x : X) : ‖x‖^2 ≤ K^2 * RCLike.re (a x x) := by
    apply ge_of_tendsto (tendsto_const_nhds.mul
      (RCLike.continuous_re.continuousAt.tendsto.comp (ha x x)))
    filter_upwards [ev x] with s hx
    exact (hb s).2 x hx
  let c : InnerProductSpace.Core 𝕜 X := {
    inner := a
    conj_inner_symm := fun x y => tendsto_nhds_unique_of_eventuallyEq
      (RCLike.continuous_conj.continuousAt.tendsto.comp (ha y x)) (ha x y)
      (Eventually.of_forall fun s => (b s).conj_inner_symm x y)
    re_inner_nonneg := fun x => ge_of_tendsto
      (RCLike.continuous_re.continuousAt.tendsto.comp (ha x x))
      (Eventually.of_forall fun s => (b s).re_inner_nonneg x)
    add_left := fun x y z => tendsto_nhds_unique_of_eventuallyEq
      (ha (x+y) z) ((ha x z).add (ha y z))
      (Eventually.of_forall fun s => (b s).add_left x y z)
    smul_left := fun x y r => tendsto_nhds_unique_of_eventuallyEq
      (ha (r • x) y) (tendsto_const_nhds.mul (ha x y))
      (Eventually.of_forall fun s => (b s).smul_left x y r)
    definite := fun x h => by
      have d := low x
      rw [h,map_zero,mul_zero] at d
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x]) }
  exact renorm K hk c up low

end H1x

/-- Every closed infinite-dimensional subspace is isomorphic to the whole space. -/
def Homog (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z → Nonempty (Z ≃L[𝕜] X)

/-- Unconditional family with constant `K`. -/
def Uncond (𝕜 : Type) [RCLike 𝕜] {X ι : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ι → X) (K : ℝ) : Prop :=
  ∀ (s : Finset ι) (a ε : ι → 𝕜), (∀ i, ‖ε i‖ ≤ 1) →
    ‖∑ i ∈ s, (ε i * a i) • e i‖ ≤ K * ‖∑ i ∈ s, a i • e i‖

/-- Every closed infinite-dimensional subspace has an unconditional basis. -/
def UB (𝕜 : Type) [RCLike 𝕜] (Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → ¬ FiniteDimensional 𝕜 Z →
    ∃ (u : ℕ → Y) (K : ℝ), (∀ i, u i ≠ 0) ∧ Uncond 𝕜 u K ∧
      (Submodule.span 𝕜 (Set.range u)).topologicalClosure = Z

/-- Linear combinations. -/
noncomputable abbrev LC {𝕜 : Type} [RCLike 𝕜] {V : Type} [AddCommGroup V] [Module 𝕜 V]
    (F : ℕ → V) : (ℕ →₀ 𝕜) →ₗ[𝕜] V := Finsupp.linearCombination 𝕜 F

/-- Normalized lattice norm on finite sequences, invariant under spreading. -/
structure SNorm {𝕜 : Type} [RCLike 𝕜] (S : (ℕ →₀ 𝕜) → ℝ) : Prop where
  add : ∀ s t, S (s + t) ≤ S s + S t
  smul : ∀ (c : 𝕜) t, S (c • t) = ‖c‖ * S t
  mono : ∀ s t : ℕ →₀ 𝕜, (∀ i, ‖s i‖ ≤ ‖t i‖) → S s ≤ S t
  one : ∀ i, S (Finsupp.single i 1) = 1
  spread : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t, S (t.mapDomain φ) = S t

/-- Unconditional sequence for the norm function `N`. -/
def UC (𝕜 : Type) [RCLike 𝕜] {V : Type} [AddCommGroup V] [Module 𝕜 V] (N : V → ℝ) (F : ℕ → V)
    (K : ℝ) : Prop :=
  ∀ s t : ℕ →₀ 𝕜, (∀ i, ‖s i‖ ≤ ‖t i‖) → N (LC F s) ≤ K * N (LC F t)

/-- Two-sided estimate. -/
def Eqv (𝕜 : Type) [RCLike 𝕜] {V : Type} [AddCommGroup V] [Module 𝕜 V] (N : V → ℝ) (F : ℕ → V)
    (S : (ℕ →₀ 𝕜) → ℝ) (K : ℝ) : Prop :=
  ∀ t : ℕ →₀ 𝕜, S t ≤ K * N (LC F t) ∧ N (LC F t) ≤ K * S t

/-- Provider of rows whose cells look like `S` and whose transversals look like subsequences of one
fixed sequence `g`. -/
def Prov {𝕜 : Type} [RCLike 𝕜] {V : Type} [AddCommGroup V] [Module 𝕜 V] (N : V → ℝ)
    (S : (ℕ →₀ 𝕜) → ℝ) : Prop :=
  ∃ (K : ℝ) (g : ℕ → V), 1 ≤ K ∧ ∀ l : ℕ → ℕ, StrictMono l → ∀ q : ℕ → ℕ, StrictMono q → q 0 = 0 →
    ∃ F : ℕ → V, UC 𝕜 N F K ∧
      (∀ (m : ℕ) (t : ℕ →₀ 𝕜), (∀ i ∈ t.support, q m ≤ i ∧ i < q (m + 1)) →
        S t ≤ K * N (LC F t) ∧ N (LC F t) ≤ K * S t) ∧
      ∀ (p : ℕ) (σ : ℕ → ℕ), (∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ t : ℕ →₀ 𝕜,
          N (LC (F ∘ σ) t) ≤ K * N (LC (g ∘ l ∘ τ) t) ∧
          N (LC (g ∘ l ∘ τ) t) ≤ K * N (LC (F ∘ σ) t)

/-- Euclidean norm of a finite sequence. -/
noncomputable def ell2 {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) : ℝ := √(∑ i ∈ t.support, ‖t i‖ ^ 2)

/-- Supremum norm of a finite sequence. -/
noncomputable def supn {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) : ℝ := ⨆ i, ‖t i‖

/-- `n` interlaced copies of `x`. -/
noncomputable def dil {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (x : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  ∑ r ∈ Finset.range n, x.mapDomain fun i => n * i + r

namespace G1
theorem fd_ker {𝕜 : Type} [RCLike 𝕜] {X V : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (f : X →ₗ[𝕜] V) :
    FiniteDimensional 𝕜 (X ⧸ LinearMap.ker f) :=
  f.quotKerEquivRange.symm.finiteDimensional

theorem fd_inf {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A B : Submodule 𝕜 X) (hA : FiniteDimensional 𝕜 (X ⧸ A)) (hB : FiniteDimensional 𝕜 (X ⧸ B)) :
    FiniteDimensional 𝕜 (X ⧸ (A ⊓ B)) := by
  have h : LinearMap.ker (A.mkQ.prod B.mkQ) = A ⊓ B := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [← h]
  exact fd_ker _

theorem mazur {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : Submodule 𝕜 X) (hG : FiniteDimensional 𝕜 G) :
    ∃ M : Submodule 𝕜 X, IsClosed (M : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ M) ∧
      ∀ g ∈ G, ∀ x ∈ M, ‖g‖ ≤ 2 * ‖g + x‖ := by
  haveI : ProperSpace G := FiniteDimensional.proper 𝕜 G
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : G) 1)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  choose f hf1 hf2 using fun x : X => exists_dual_vector'' 𝕜 x
  haveI := htf.fintype
  let Φ : X →L[𝕜] (t → 𝕜) := ContinuousLinearMap.pi fun v => f ((v : G) : X)
  refine ⟨LinearMap.ker Φ.toLinearMap, Φ.isClosed_ker, fd_ker _, ?_⟩
  intro g hg x hx
  by_cases h0 : g = 0
  · subst h0; simp
  have hpos : 0 < ‖g‖ := norm_pos_iff.mpr h0
  let u : G := (((‖g‖⁻¹ : ℝ) : 𝕜)) • ⟨g, hg⟩
  have hu : u ∈ Metric.sphere (0 : G) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, u, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp (hcov hu)
  have hv1 : ‖(v : X)‖ = 1 := by
    have := hts hv
    simpa using this
  have hd : ‖(u : X) - v‖ < 1 / 4 := by
    have := huv
    rw [Metric.mem_ball, dist_eq_norm] at this
    simpa using this
  have hfx : f (v : X) x = 0 := by
    have h1 : Φ x = 0 := hx
    have := congrFun h1 ⟨v, hv⟩
    simpa [Φ] using this
  have hgu : g = ((‖g‖ : ℝ) : 𝕜) • (u : X) := by
    simp only [u, Submodule.coe_smul, smul_smul]
    rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne']
    simp
  have h1 : 3 / 4 ≤ ‖f (v : X) (u : X)‖ := by
    have e : f (v : X) (v : X) = f (v : X) (u : X) - f (v : X) ((u : X) - v) := by
      rw [map_sub]; ring
    have e2 : ‖f (v : X) (v : X)‖ = 1 := by rw [hf2, hv1]; simp
    have e3 : ‖f (v : X) ((u : X) - v)‖ ≤ 1 / 4 :=
      ((f (v : X)).le_of_opNorm_le (hf1 _) _).trans (by linarith)
    have := norm_sub_le (f (v : X) (u : X)) (f (v : X) ((u : X) - v))
    rw [← e, e2] at this
    linarith
  have h2 : ‖f (v : X) (g + x)‖ ≤ ‖g + x‖ := by
    simpa using (f (v : X)).le_of_opNorm_le (hf1 _) (g + x)
  have h3 : ‖f (v : X) (g + x)‖ = ‖g‖ * ‖f (v : X) (u : X)‖ := by
    rw [map_add, hfx, add_zero]
    conv_lhs => rw [hgu]
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_norm]
  nlinarith

section
variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem inf_inter (Y Z G : Submodule 𝕜 X) (hG : FiniteDimensional 𝕜 G) (hY : ¬ FiniteDimensional 𝕜 Y)
    (h : Y ≤ G ⊔ Z) : ¬ FiniteDimensional 𝕜 (Y ⊓ Z : Submodule 𝕜 X) := by
  intro h1
  refine hY ((Submodule.fg_iff_finiteDimensional _).mp ?_)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker Z.mkQ ?_ ?_
  · refine (Submodule.fg_iff_finiteDimensional _).mpr ?_
    have h2 : Y.map Z.mkQ ≤ G.map Z.mkQ := by
      refine (Submodule.map_mono h).trans ?_
      rw [Submodule.map_sup]
      refine sup_le le_rfl ?_
      rw [Submodule.mkQ_map_self]
      exact bot_le
    exact Submodule.finiteDimensional_of_le h2
  · rw [Submodule.ker_mkQ]
    exact (Submodule.fg_iff_finiteDimensional _).mpr h1

theorem inf_cod (Y Z : Submodule 𝕜 X) (hY : ¬ FiniteDimensional 𝕜 Y)
    (hZ : FiniteDimensional 𝕜 (X ⧸ Z)) : ¬ FiniteDimensional 𝕜 (Y ⊓ Z : Submodule 𝕜 X) := by
  intro h
  refine hY ((Submodule.fg_iff_finiteDimensional _).mp ?_)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker Z.mkQ ?_ ?_
  · exact (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
  · rw [Submodule.ker_mkQ]
    exact (Submodule.fg_iff_finiteDimensional _).mpr h

theorem closed_sup (G W : Submodule 𝕜 X) (hG : FiniteDimensional 𝕜 G) (hW : IsClosed (W : Set X)) :
    IsClosed ((G ⊔ W : Submodule 𝕜 X) : Set X) := by
  have hW' : IsClosed (W : Set X) := hW
  have h1 : IsClosed ((G.map W.mkQ : Submodule 𝕜 (X ⧸ W)) : Set (X ⧸ W)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 := h1.preimage (continuous_quot_mk : Continuous (W.mkQ : X → X ⧸ W))
  have h3 : (G ⊔ W : Submodule 𝕜 X) = (G.map W.mkQ).comap W.mkQ := by
    rw [Submodule.comap_map_mkQ, sup_comm]
  rw [h3]
  exact h2

/-- Closed and infinite dimensional. -/
def CI (W : Submodule 𝕜 X) : Prop := IsClosed (W : Set X) ∧ ¬ FiniteDimensional 𝕜 W

theorem CI.cl {U W : Submodule 𝕜 X} (hU : ¬ FiniteDimensional 𝕜 U) (hW : CI W) (h : U ≤ W) :
    CI U.topologicalClosure ∧ U.topologicalClosure ≤ W :=
  ⟨⟨U.isClosed_topologicalClosure, fun _ =>
    hU (Submodule.finiteDimensional_of_le U.le_topologicalClosure)⟩,
    U.topologicalClosure_minimal h hW.1⟩

theorem diag (W : ℕ → Submodule 𝕜 X) (hW : ∀ n, CI (W n)) (hm : Antitone W) :
    ∃ V : Submodule 𝕜 X, CI V ∧ V ≤ W 0 ∧
      ∀ n, ∀ U ≤ V, ¬ FiniteDimensional 𝕜 U → ¬ FiniteDimensional 𝕜 (U ⊓ W n : Submodule 𝕜 X) := by
  have h : ∀ (n : ℕ) (G : {G : Submodule 𝕜 X // FiniteDimensional 𝕜 G}), ∃ w ∈ W n, w ∉ G.1 := by
    intro n G
    by_contra! h
    have := G.2
    exact (hW n).2 (Submodule.finiteDimensional_of_le (S₂ := G.1) h)
  choose w hw1 hw2 using h
  let S (n : ℕ) (G : {G : Submodule 𝕜 X // FiniteDimensional 𝕜 G}) :
      {G : Submodule 𝕜 X // FiniteDimensional 𝕜 G} :=
    ⟨G.1 ⊔ Submodule.span 𝕜 {w n G}, by have := G.2; infer_instance⟩
  let G : ℕ → {G : Submodule 𝕜 X // FiniteDimensional 𝕜 G} :=
    fun n => Nat.rec ⟨⊥, inferInstance⟩ S n
  have hG0 : (G 0).1 = ⊥ := rfl
  have hGs : ∀ n, (G (n+1)).1 = (G n).1 ⊔ Submodule.span 𝕜 {w n (G n)} := fun n => rfl
  have hmono : Monotone fun n => (G n).1 := monotone_nat_of_le_succ fun n => by
    change (G n).1 ≤ (G (n+1)).1
    rw [hGs]; exact le_sup_left
  have hrank : ∀ n, n ≤ Module.finrank 𝕜 (G n).1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := (G (n+1)).2
      have hlt : (G n).1 < (G (n+1)).1 := by
        refine lt_of_le_of_ne (hmono (Nat.le_succ n)) fun e => hw2 n (G n) ?_
        rw [e, hGs]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hsp : ∀ n m, n ≤ m → (G m).1 ≤ (G n).1 ⊔ W n := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact le_sup_left
    | succ m h ih =>
      rw [hGs]
      refine sup_le ih ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (hm h (hw1 _ _))
  have hle : ∀ n, (⨆ m, (G m).1).topologicalClosure ≤ (G n).1 ⊔ W n := by
    intro n
    have := (G n).2
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun m => ?_) ?_
    · rcases le_total n m with h | h
      · exact hsp n m h
      · exact (hmono h).trans le_sup_left
    · exact closed_sup _ _ (G n).2 (hW n).1
  refine ⟨(⨆ m, (G m).1).topologicalClosure, ⟨Submodule.isClosed_topologicalClosure _, ?_⟩, ?_, ?_⟩
  · intro hfd
    have h1 := hrank (Module.finrank 𝕜 (⨆ m, (G m).1).topologicalClosure + 1)
    have h2 := Submodule.finrank_mono
      ((le_iSup (fun m => (G m).1) (Module.finrank 𝕜 (⨆ m, (G m).1).topologicalClosure + 1)).trans
        (Submodule.le_topologicalClosure _))
    omega
  · have := hle 0
    rwa [hG0, bot_sup_eq] at this
  · intro n U hU hUd
    exact inf_inter U (W n) (G n).1 (G n).2 hUd (hU.trans (hle n))

theorem stab (P : ℕ → Submodule 𝕜 X → Prop)
    (hP : ∀ k W W', P k W → (∀ U : Submodule 𝕜 X, U ≤ W' → ¬ FiniteDimensional 𝕜 U →
      ¬ FiniteDimensional 𝕜 (U ⊓ W : Submodule 𝕜 X)) → P k W')
    (W0 : Submodule 𝕜 X) (hW0 : CI W0) :
    ∃ V : Submodule 𝕜 X, CI V ∧ V ≤ W0 ∧ ∀ k, (∃ U : Submodule 𝕜 X, U ≤ V ∧ CI U ∧ P k U) → P k V := by
  have h : ∀ (k : ℕ) (W : {W : Submodule 𝕜 X // CI W}), ∃ W' : {W : Submodule 𝕜 X // CI W},
      W'.1 ≤ W.1 ∧ ((∃ U : Submodule 𝕜 X, U ≤ W.1 ∧ CI U ∧ P k U) → P k W'.1) := by
    intro k W
    by_cases h : ∃ U : Submodule 𝕜 X, U ≤ W.1 ∧ CI U ∧ P k U
    · obtain ⟨U, h1, h2, h3⟩ := h
      exact ⟨⟨U, h2⟩, h1, fun _ => h3⟩
    · exact ⟨W, le_rfl, fun h' => absurd h' h⟩
  choose f hf1 hf2 using h
  let W : ℕ → {W : Submodule 𝕜 X // CI W} := fun n => Nat.rec ⟨W0, hW0⟩ f n
  have hWs : ∀ n, W (n+1) = f n (W n) := fun n => rfl
  obtain ⟨V, hV1, hV2, hV3⟩ := diag (fun n => (W n).1) (fun n => (W n).2)
    (antitone_nat_of_succ_le fun n => by
      change (W (n+1)).1 ≤ (W n).1
      rw [hWs]; exact hf1 _ _)
  refine ⟨V, hV1, hV2, fun k ⟨U, hU1, hU2, hU3⟩ => ?_⟩
  refine hP k (W (k+1)).1 V ?_ (hV3 (k+1))
  rw [hWs]
  refine hf2 _ _ ⟨U ⊓ (W k).1, inf_le_right, ⟨?_, hV3 k U hU1 hU2.2⟩, ?_⟩
  · exact hU2.1.inter (W k).2.1
  · refine hP k U _ hU3 fun Q hQ hQd => ?_
    rwa [inf_eq_left.mpr (hQ.trans inf_le_left)]

def good (ε : ℝ) (E F W : Submodule 𝕜 X) : Prop :=
  ∀ U V : Submodule 𝕜 X, U ≤ W → V ≤ W → ¬ FiniteDimensional 𝕜 U → ¬ FiniteDimensional 𝕜 V →
    ∃ u ∈ E ⊔ U, ∃ v ∈ F ⊔ V, ‖u - v‖ < ε * ‖u + v‖

theorem good_symm {ε : ℝ} {E F W : Submodule 𝕜 X} (h : good ε E F W) : good ε F E W := by
  intro U V hU hV hUd hVd
  obtain ⟨u, hu, v, hv, huv⟩ := h V U hV hU hVd hUd
  exact ⟨v, hv, u, hu, by rwa [norm_sub_rev, add_comm v u]⟩

theorem good_pass {ε : ℝ} {E F W W' : Submodule 𝕜 X} (h : good ε E F W)
    (hW : ∀ U : Submodule 𝕜 X, U ≤ W' → ¬ FiniteDimensional 𝕜 U → ¬ FiniteDimensional 𝕜 (U ⊓ W : Submodule 𝕜 X)) :
    good ε E F W' := by
  intro U V hU hV hUd hVd
  obtain ⟨u, hu, v, hv, huv⟩ := h (U ⊓ W) (V ⊓ W) inf_le_right inf_le_right (hW U hU hUd) (hW V hV hVd)
  exact ⟨u, (sup_le_sup_left inf_le_left _ : _ ≤ E ⊔ U) hu, v, (sup_le_sup_left inf_le_left _ : _ ≤ F ⊔ V) hv, huv⟩

def hbad (ε : ℝ) (E F W : Submodule 𝕜 X) : Prop :=
  ∀ W' : Submodule 𝕜 X, CI W' → W' ≤ W → ¬ good ε E F W'

theorem hbad_symm {ε : ℝ} {E F W : Submodule 𝕜 X} (h : hbad ε E F W) : hbad ε F E W :=
  fun W' h1 h2 h3 => h W' h1 h2 (good_symm h3)

theorem hbad_mono {ε : ℝ} {E F W W' : Submodule 𝕜 X} (h : hbad ε E F W) (hW : W' ≤ W) :
    hbad ε E F W' := fun W'' h1 h2 => h W'' h1 (h2.trans hW)
end
theorem uncond_of_signs {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (K : ℝ)
    (h : ∀ (s : Finset ℕ) (a θ : ℕ → 𝕜), (∀ i, θ i = 1 ∨ θ i = -1) →
      ‖∑ i ∈ s, (θ i * a i) • e i‖ ≤ K * ‖∑ i ∈ s, a i • e i‖) : Uncond 𝕜 e (2 * K) := by
  intro s a ε hε
  obtain ⟨f, hf1, hf2⟩ := exists_dual_vector'' 𝕜 (∑ i ∈ s, (ε i * a i) • e i)
  set M := K * ‖∑ i ∈ s, a i • e i‖
  have key : ∀ g : 𝕜 → ℝ, (∀ x y, g (x + y) = g x + g y) → g 0 = 0 → (∀ x, g (-x) = - g x) →
      (∀ x, g x ≤ ‖x‖) → ∑ i ∈ s, |g (f (a i • e i))| ≤ M := by
    intro g g1 g0 g2 g3
    classical
    let θ : ℕ → 𝕜 := fun i => if 0 ≤ g (f (a i • e i)) then 1 else -1
    have e1 : ∀ i, |g (f (a i • e i))| = g (f ((θ i * a i) • e i)) := by
      intro i
      by_cases h0 : 0 ≤ g (f (a i • e i))
      · simp only [θ, if_pos h0, one_mul, abs_of_nonneg h0]
      · simp only [θ, if_neg h0, neg_mul, one_mul, neg_smul, map_neg, g2]
        exact abs_of_neg (not_le.mp h0)
    let G : 𝕜 →+ ℝ := { toFun := g, map_zero' := g0, map_add' := g1 }
    have e2 : ∑ i ∈ s, |g (f (a i • e i))| = g (f (∑ i ∈ s, (θ i * a i) • e i)) := by
      rw [Finset.sum_congr rfl fun i _ => e1 i, map_sum]
      exact (map_sum G _ _).symm
    rw [e2]
    refine (g3 _).trans ((f.le_opNorm _).trans ?_)
    refine (mul_le_of_le_one_left (norm_nonneg _) hf1).trans (h s a θ fun i => ?_)
    by_cases h0 : 0 ≤ g (f (a i • e i))
    · exact Or.inl (if_pos h0)
    · exact Or.inr (if_neg h0)
  have k1 := key RCLike.re (fun x y => map_add _ x y) (map_zero _) (fun x => map_neg _ x)
    fun x => RCLike.re_le_norm x
  have k2 := key RCLike.im (fun x y => map_add _ x y) (map_zero _) (fun x => map_neg _ x)
    fun x => (le_abs_self _).trans (RCLike.abs_im_le_norm x)
  have h1 : ‖∑ i ∈ s, (ε i * a i) • e i‖ ≤ ∑ i ∈ s, ‖f (a i • e i)‖ := by
    have h2 : ‖∑ i ∈ s, (ε i * a i) • e i‖ = ‖f (∑ i ∈ s, (ε i * a i) • e i)‖ := by
      rw [hf2, RCLike.norm_ofReal, abs_norm]
    rw [h2, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_smul, map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε i)
  have h3 : ∑ i ∈ s, ‖f (a i • e i)‖ ≤
      ∑ i ∈ s, |RCLike.re (f (a i • e i))| + ∑ i ∈ s, |RCLike.im (f (a i • e i))| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    generalize f (a i • e i) = z
    conv_lhs => rw [← RCLike.re_add_im z]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (by
      rcases RCLike.I_mul_I_ax (K := 𝕜) with h | h
      · simp [h]
      · have h1 := congrArg norm h
        rw [norm_mul, norm_neg, norm_one] at h1
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]))
  calc _ ≤ _ := h1
    _ ≤ M + M := h3.trans (add_le_add k1 k2)
    _ = 2 * K * ‖∑ i ∈ s, a i • e i‖ := by simp only [M]; ring

theorem step {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {ε ε' : ℝ} (hε' : 0 < ε') (hεε : ε' < ε)
    (E F W : Submodule 𝕜 X) (hE : FiniteDimensional 𝕜 E) (hW : CI W) (h : hbad ε E F W) :
    ∃ W' ≤ W, CI W' ∧ ∀ z ∈ W', z ≠ 0 → hbad ε' (E ⊔ Submodule.span 𝕜 {z}) F W' := by
  by_contra! hcon
  have hε : 0 < ε := hε'.trans hεε
  let D : ℕ → X := TopologicalSpace.denseSeq X
  let P : ℕ → Submodule 𝕜 X → Prop := fun k W' =>
    ∃ z, ‖z - D k.unpair.1‖ < 1 / ((k.unpair.2 : ℝ) + 1) ∧ good ε' (E ⊔ Submodule.span 𝕜 {z}) F W'
  obtain ⟨V, hV1, hV2, hV3⟩ := stab P
    (fun k W W' ⟨z, h1, h2⟩ h3 => ⟨z, h1, good_pass h2 h3⟩) W hW
  refine h V hV1 hV2 ?_
  intro U1 U2 hU1 hU2 hd1 hd2
  obtain ⟨hc1, hc2⟩ := CI.cl hd1 hV1 hU1
  obtain ⟨ME, hM1, hM2, hM3⟩ := mazur E hE
  obtain ⟨z, hz, hz0, hz2⟩ := hcon (U1.topologicalClosure ⊓ ME)
    (inf_le_left.trans (hc2.trans hV2)) ⟨hc1.1.inter hM1, inf_cod _ _ hc1.2 hM2⟩
  obtain ⟨W2, hW2, hW2', hg⟩ : ∃ W2 : Submodule 𝕜 X, CI W2 ∧ W2 ≤ U1.topologicalClosure ⊓ ME ∧
      good ε' (E ⊔ Submodule.span 𝕜 {z}) F W2 := by
    by_contra hno
    exact hz2 fun W2 a1 a2 a3 => hno ⟨W2, a1, a2, a3⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ 24 * r ≤ ‖z‖ ∧
      18 * r * ((1 + ε') * (1 + ε)) ≤ (ε - ε') * ‖z‖ := by
    have h1 : 0 < 18 * ((1 + ε') * (1 + ε)) := by positivity
    refine ⟨min (‖z‖ / 24) ((ε - ε') * ‖z‖ / (18 * ((1 + ε') * (1 + ε)))),
      lt_min (by positivity) (div_pos (mul_pos (by linarith) hzn) h1), ?_, ?_⟩
    · have := min_le_left (‖z‖ / 24) ((ε - ε') * ‖z‖ / (18 * ((1 + ε') * (1 + ε))))
      linarith
    · have := min_le_right (‖z‖ / 24) ((ε - ε') * ‖z‖ / (18 * ((1 + ε') * (1 + ε))))
      rw [le_div_iff₀ h1] at this
      linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨d, hd⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt z hm0
  have hk : P (Nat.pair d m) V := by
    refine hV3 _ ⟨W2, hW2'.trans (inf_le_left.trans hc2), hW2, z, ?_, hg⟩
    rw [Nat.unpair_pair, ← dist_eq_norm]
    exact hd
  obtain ⟨z1, hz1, hg1⟩ := hk
  rw [Nat.unpair_pair] at hz1
  replace hz1 : ‖z1 - D d‖ < 1 / ((m : ℝ) + 1) := hz1
  replace hd : ‖z - D d‖ < 1 / ((m : ℝ) + 1) := by rw [← dist_eq_norm]; exact hd
  have hzc : z ∈ closure (U1 : Set X) := hz.1
  obtain ⟨z', hz', hzz⟩ := Metric.mem_closure_iff.mp hzc r hr
  rw [dist_eq_norm] at hzz
  obtain ⟨MG, hG1, hG2, hG3⟩ := mazur (E ⊔ Submodule.span 𝕜 {z}) inferInstance
  obtain ⟨u, hu, v, hv, huv⟩ := hg1 (U1 ⊓ MG) U2 (inf_le_left.trans hU1) hU2
    (inf_cod _ _ hd1 hG2) hd2
  obtain ⟨a, ha, u', hu', rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨e, he, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨e + l • z' + u', ?_, v, hv, ?_⟩
  · exact add_mem (add_mem (Submodule.mem_sup_left he)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hz'))) (Submodule.mem_sup_right hu'.1)
  have n1 : ‖z1 - z‖ ≤ 2 * r := by
    have h1 := norm_sub_le (z1 - D d) (z - D d)
    rw [sub_sub_sub_cancel_right] at h1
    linarith
  have n2 : ‖z' - z1‖ ≤ 3 * r := by
    have h1 := norm_add_le (z1 - z) (z - z')
    rw [sub_add_sub_cancel, norm_sub_rev] at h1
    linarith
  have b1 : ‖e‖ ≤ 2 * ‖e + l • z‖ := hM3 e he _ (Submodule.smul_mem _ _ hz.2)
  have b2 : ‖l‖ * ‖z‖ ≤ ‖e + l • z‖ + ‖e‖ := by
    have h1 := norm_sub_le (e + l • z) e
    rwa [add_sub_cancel_left, norm_smul] at h1
  have b3 : ‖e + l • z‖ ≤ 2 * ‖e + l • z + u'‖ := hG3 _ (add_mem (Submodule.mem_sup_left he)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))) _ hu'.2
  have b4 : ‖e + l • z + u'‖ ≤ ‖e + l • z1 + u'‖ + ‖l‖ * (2 * r) := by
    have h1 := norm_sub_le (e + l • z1 + u') (l • (z1 - z))
    have h2 : e + l • z1 + u' - l • (z1 - z) = e + l • z + u' := by rw [smul_sub]; abel
    rw [h2, norm_smul] at h1
    exact h1.trans (by gcongr)
  have b5 : ‖l‖ * ‖z‖ ≤ 12 * ‖e + l • z1 + u'‖ := by
    have := mul_le_mul_of_nonneg_left hr1 (norm_nonneg l)
    nlinarith
  have b6 : 2 * ‖e + l • z1 + u'‖ ≤ ‖e + l • z1 + u' - v‖ + ‖e + l • z1 + u' + v‖ := by
    have h1 := norm_add_le (e + l • z1 + u' - v) (e + l • z1 + u' + v)
    have h2 : (e + l • z1 + u' - v) + (e + l • z1 + u' + v) = (2 : 𝕜) • (e + l • z1 + u') := by
      rw [two_smul]; abel
    rw [h2, norm_smul, RCLike.norm_ofNat] at h1
    exact h1
  have c1 : ‖e + l • z' + u' - v‖ ≤ ‖e + l • z1 + u' - v‖ + ‖l‖ * (3 * r) := by
    have h1 := norm_add_le (e + l • z1 + u' - v) (l • (z' - z1))
    have h2 : e + l • z1 + u' - v + l • (z' - z1) = e + l • z' + u' - v := by rw [smul_sub]; abel
    rw [h2, norm_smul] at h1
    exact h1.trans (by gcongr)
  have c2 : ‖e + l • z1 + u' + v‖ ≤ ‖e + l • z' + u' + v‖ + ‖l‖ * (3 * r) := by
    have h1 := norm_sub_le (e + l • z' + u' + v) (l • (z' - z1))
    have h2 : e + l • z' + u' + v - l • (z' - z1) = e + l • z1 + u' + v := by rw [smul_sub]; abel
    rw [h2, norm_smul] at h1
    exact h1.trans (by gcongr)
  generalize ‖e + l • z1 + u' + v‖ = S at *
  generalize ‖e + l • z1 + u' - v‖ = S' at *
  generalize ‖e + l • z1 + u'‖ = N at *
  have hS : 0 ≤ S := by
    by_contra hS
    nlinarith [norm_nonneg l, norm_nonneg (e + l • z' + u' - v), mul_pos hε' (neg_pos.mpr (not_le.mp hS)), mul_nonneg (norm_nonneg l) hzn.le]
  have b7 : N ≤ (1 + ε') / 2 * S := by linarith
  have c3 : ‖l‖ * (3 * r) * (1 + ε) ≤ (ε - ε') * S := by
    refine le_of_mul_le_mul_right ?_ hzn
    calc ‖l‖ * (3 * r) * (1 + ε) * ‖z‖ = (3 * r * (1 + ε)) * (‖l‖ * ‖z‖) := by ring
      _ ≤ (3 * r * (1 + ε)) * (12 * ((1 + ε') / 2 * S)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 18 * r * ((1 + ε') * (1 + ε)) * S := by ring
      _ ≤ (ε - ε') * ‖z‖ * S := by gcongr
      _ = (ε - ε') * S * ‖z‖ := by ring
  have c4 := mul_le_mul_of_nonneg_left c2 hε.le
  linarith

theorem stepAll {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {ε ε' : ℝ} (hε' : 0 < ε') (hεε : ε' < ε)
    (W : Submodule 𝕜 X) (hW : CI W) (Q : Set (Submodule 𝕜 X × Submodule 𝕜 X)) (hQ : Q.Finite) :
    (∀ p ∈ Q, FiniteDimensional 𝕜 p.1 ∧ FiniteDimensional 𝕜 p.2 ∧ hbad ε p.1 p.2 W) →
    ∃ W' ≤ W, CI W' ∧ ∀ p ∈ Q, ∀ z ∈ W', z ≠ 0 →
      hbad ε' (p.1 ⊔ Submodule.span 𝕜 {z}) p.2 W' ∧ hbad ε' p.1 (p.2 ⊔ Submodule.span 𝕜 {z}) W' := by
  refine Set.Finite.induction_on Q hQ ?_ ?_
  · intro _
    exact ⟨W, le_rfl, hW, fun p hp => absurd hp (Set.notMem_empty p)⟩
  · intro p Q _ _ ih h
    obtain ⟨W1, h1, h2, h3⟩ := ih fun q hq => h q (Set.mem_insert_of_mem _ hq)
    obtain ⟨p1, p2, p3⟩ := h p (Set.mem_insert _ _)
    obtain ⟨W2, h4, h5, h6⟩ := step hε' hεε p.1 p.2 W1 p1 h2 (hbad_mono p3 h1)
    obtain ⟨W3, h7, h8, h9⟩ := step hε' hεε p.2 p.1 W2 p2 h5
      (hbad_symm (hbad_mono p3 (h4.trans h1)))
    refine ⟨W3, h7.trans (h4.trans h1), h8, fun q hq z hz hz0 => ?_⟩
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨hbad_mono (h6 z (h7 hz) hz0) h7, hbad_symm (h9 z hz hz0)⟩
    · have := h3 q hq z (h4 (h7 hz)) hz0
      exact ⟨hbad_mono this.1 (h7.trans h4), hbad_mono this.2 (h7.trans h4)⟩

theorem caseB {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] {ε : ℝ} (hε : 0 < ε)
    (W : Submodule 𝕜 X) (hW : CI W) (h : hbad ε ⊥ ⊥ W) :
    ∃ e : ℕ → X, (∀ i, e i ≠ 0) ∧ ∀ (n : ℕ) (σ : ℕ → Prop), ∃ E F : Submodule 𝕜 X,
      (∀ i < n, (σ i → e i ∈ E) ∧ (¬ σ i → e i ∈ F)) ∧
      ∀ x ∈ E, ∀ y ∈ F, ε / 2 * ‖x + y‖ ≤ ‖x - y‖ := by
  let Inv : ℝ × Submodule 𝕜 X × Set (Submodule 𝕜 X × Submodule 𝕜 X) → Prop := fun s =>
    ε / 2 < s.1 ∧ CI s.2.1 ∧ s.2.2.Finite ∧
      ∀ p ∈ s.2.2, FiniteDimensional 𝕜 p.1 ∧ FiniteDimensional 𝕜 p.2 ∧ hbad s.1 p.1 p.2 s.2.1
  have hst : ∀ s, ∃ t : X × (ℝ × Submodule 𝕜 X × Set (Submodule 𝕜 X × Submodule 𝕜 X)), Inv s →
      t.1 ≠ 0 ∧ Inv t.2 ∧ ∀ p ∈ s.2.2, (p.1 ⊔ Submodule.span 𝕜 {t.1}, p.2) ∈ t.2.2.2 ∧
        (p.1, p.2 ⊔ Submodule.span 𝕜 {t.1}) ∈ t.2.2.2 := by
    rintro ⟨δ, V, Q⟩
    by_cases hs : Inv (δ, V, Q)
    swap
    · exact ⟨(0, δ, V, Q), fun h => absurd h hs⟩
    obtain ⟨h1, h2, h3, h4⟩ := hs
    simp only at h1 h2 h3 h4
    obtain ⟨V', h5, h6, h7⟩ := stepAll (ε := δ) (ε' := (δ + ε / 2) / 2) (by linarith) (by linarith)
      V h2 Q h3 h4
    have hne : V' ≠ ⊥ := by
      rintro rfl
      exact h6.2 inferInstance
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨(z, (δ + ε / 2) / 2, V', (fun p => (p.1 ⊔ Submodule.span 𝕜 {z}, p.2)) '' Q ∪
      (fun p => (p.1, p.2 ⊔ Submodule.span 𝕜 {z})) '' Q), fun _ => ⟨hz0, ⟨?_, h6, ?_, ?_⟩, ?_⟩⟩
    · change ε / 2 < (δ + ε / 2) / 2
      linarith
    · exact (h3.image _).union (h3.image _)
    · rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨a1, a2, a3⟩ := h4 p hp
        exact ⟨by dsimp only; infer_instance, a2, (h7 p hp z hz hz0).1⟩
      · obtain ⟨a1, a2, a3⟩ := h4 p hp
        exact ⟨a1, by dsimp only; infer_instance, (h7 p hp z hz hz0).2⟩
    · exact fun p hp => ⟨Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩⟩
  choose f hf using hst
  let g : ℕ → ℝ × Submodule 𝕜 X × Set (Submodule 𝕜 X × Submodule 𝕜 X) :=
    fun n => Nat.rec (ε, W, {(⊥, ⊥)}) (fun _ s => (f s).2) n
  have hgs : ∀ n, g (n+1) = (f (g n)).2 := fun n => rfl
  have hI : ∀ n, Inv (g n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by change ε / 2 < ε; linarith, hW, Set.finite_singleton _, ?_⟩
      intro p hp
      have hp' : p = (⊥, ⊥) := hp
      subst hp'
      exact ⟨by dsimp only; infer_instance, by dsimp only; infer_instance, h⟩
    | succ n ih => rw [hgs]; exact (hf _ ih).2.1
  refine ⟨fun n => (f (g n)).1, fun n => (hf _ (hI n)).1, fun n σ => ?_⟩
  have key : ∀ n, ∃ p ∈ (g n).2.2, ∀ i < n, (σ i → (f (g i)).1 ∈ p.1) ∧
      (¬ σ i → (f (g i)).1 ∈ p.2) := by
    intro n
    induction n with
    | zero => exact ⟨(⊥, ⊥), rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨p, hp, hpi⟩ := ih
      have hq := (hf _ (hI n)).2.2 p hp
      rw [← hgs] at hq
      by_cases hσ : σ n
      · refine ⟨_, hq.1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact ⟨fun h => Submodule.mem_sup_left ((hpi i hi).1 h), (hpi i hi).2⟩
        · exact ⟨fun _ => Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
            fun h => absurd hσ h⟩
      · refine ⟨_, hq.2, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact ⟨(hpi i hi).1, fun h => Submodule.mem_sup_left ((hpi i hi).2 h)⟩
        · exact ⟨fun h => absurd h hσ,
            fun _ => Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  obtain ⟨p, hp, hpi⟩ := key n
  obtain ⟨h1, h2, _, h4⟩ := hI n
  have h5 := (h4 p hp).2.2 _ h2 le_rfl
  refine ⟨p.1, p.2, hpi, fun x hx y hy => ?_⟩
  by_contra hlt
  refine h5 fun U V hU hV _ _ => ⟨x, Submodule.mem_sup_left hx, y, Submodule.mem_sup_left hy, ?_⟩
  exact (not_le.mp hlt).trans_le (by gcongr)

theorem dichotomy {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X) :
    (∃ (e : ℕ → X) (K : ℝ), (∀ i, e i ≠ 0) ∧ Uncond 𝕜 e K) ∨
    (∃ W : Submodule 𝕜 X, IsClosed (W : Set X) ∧ ¬ FiniteDimensional 𝕜 W ∧
      ∀ Y Z : Submodule 𝕜 X, Y ≤ W → Z ≤ W → IsClosed (Y : Set X) → IsClosed (Z : Set X) →
        ¬ FiniteDimensional 𝕜 Y → ¬ FiniteDimensional 𝕜 Z → ∀ c : ℝ, 0 < c →
        ∃ y ∈ Y, ∃ z ∈ Z, ‖y - z‖ < c * ‖y + z‖) := by
  by_cases hA : ∀ W : Submodule 𝕜 X, CI W → ∀ ε : ℝ, 0 < ε → ∃ W' ≤ W, CI W' ∧ good ε ⊥ ⊥ W'
  · right
    have htop : CI (⊤ : Submodule 𝕜 X) :=
      ⟨isClosed_univ, fun h => hX (Submodule.topEquiv.finiteDimensional)⟩
    obtain ⟨V, hV1, _, hV3⟩ := stab (fun n W => good (1 / ((n : ℝ) + 1)) ⊥ ⊥ W)
      (fun k W W' h1 h2 => good_pass h1 h2) ⊤ htop
    refine ⟨V, hV1.1, hV1.2, fun Y Z hY hZ _ _ hYd hZd c hc => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    obtain ⟨u, hu, v, hv, huv⟩ := hV3 n (hA V hV1 _ (by positivity)) Y Z hY hZ hYd hZd
    rw [bot_sup_eq] at hu hv
    exact ⟨u, hu, v, hv, huv.trans_le (by gcongr)⟩
  · left
    push_neg at hA
    obtain ⟨W, hW, ε, hε, hb⟩ := hA
    obtain ⟨e, he0, he⟩ := caseB hε W hW fun W' h1 h2 => hb W' h2 h1
    refine ⟨e, 2 * (ε / 2)⁻¹, he0, uncond_of_signs e _ fun s a θ hθ => ?_⟩
    classical
    obtain ⟨E, F, h1, h2⟩ := he (s.sup id + 1) fun i => θ i = 1
    have hs : ∀ i ∈ s, i < s.sup id + 1 := fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have h3 := h2 (∑ i ∈ s with θ i = 1, (θ i * a i) • e i)
      (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        ((h1 i (hs i (Finset.mem_filter.mp hi).1)).1 (Finset.mem_filter.mp hi).2))
      (∑ i ∈ s with ¬ θ i = 1, (θ i * a i) • e i)
      (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        ((h1 i (hs i (Finset.mem_filter.mp hi).1)).2 (Finset.mem_filter.mp hi).2))
    have e1 : (∑ i ∈ s with θ i = 1, (θ i * a i) • e i) = ∑ i ∈ s with θ i = 1, a i • e i :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    have e2 : (∑ i ∈ s with ¬ θ i = 1, (θ i * a i) • e i) =
        - ∑ i ∈ s with ¬ θ i = 1, a i • e i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(hθ i).resolve_left (Finset.mem_filter.mp hi).2, neg_one_mul, neg_smul]
    rw [Finset.sum_filter_add_sum_filter_not, e1, e2, sub_neg_eq_add,
      Finset.sum_filter_add_sum_filter_not] at h3
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h3

end G1
namespace KH
theorem four {𝕜 : Type} [RCLike 𝕜] (x y : 𝕜) :
    ‖x - y‖ ^ 4 + ‖x + y‖ ^ 4 ≤ 2 * ‖x‖ ^ 4 + 12 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + 2 * ‖y‖ ^ 4 := by
  have h := parallelogram_law_with_norm 𝕜 x y
  have h1 := norm_add_le x y
  have h2 := norm_sub_le x y
  have p1 := norm_nonneg (x + y)
  have p2 := norm_nonneg (x - y)
  have p3 := norm_nonneg x
  have p4 := norm_nonneg y
  generalize ‖x + y‖ = A at *
  generalize ‖x - y‖ = B at *
  generalize ‖x‖ = a at *
  generalize ‖y‖ = b at *
  have hA : A ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ p1 h1 2
  have hB : B ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ p2 h2 2
  have e : A ^ 2 + B ^ 2 = 2 * (a ^ 2 + b ^ 2) := by linarith
  have h3 : (A ^ 2 - B ^ 2) ^ 2 ≤ (4 * a * b) ^ 2 := by
    apply sq_le_sq' <;> nlinarith
  have e2 : (A ^ 2 + B ^ 2) ^ 2 = (2 * (a ^ 2 + b ^ 2)) ^ 2 := by rw [e]
  nlinarith

/-- signed sum -/
def Sg {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s t : Finset ℕ) : 𝕜 :=
  ∑ k ∈ s, (if k ∈ t then (1 : 𝕜) else -1) * c k

theorem Sg1 {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s t : Finset ℕ) (a : ℕ) (ha : a ∉ s)
    (ht : t ∈ s.powerset) : Sg c (insert a s) t = Sg c s t - c a := by
  have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
  unfold Sg
  rw [Finset.sum_insert ha, if_neg hat]
  ring

theorem Sg2 {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s t : Finset ℕ) (a : ℕ) (ha : a ∉ s) :
    Sg c (insert a s) (insert a t) = Sg c s t + c a := by
  unfold Sg
  rw [Finset.sum_insert ha, if_pos (Finset.mem_insert_self a t), add_comm, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have : k ≠ a := fun h => ha (h ▸ hk)
  simp [Finset.mem_insert, this]

theorem kh2 {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s : Finset ℕ) :
    ∑ t ∈ s.powerset, ‖Sg c s t‖ ^ 2 = 2 ^ s.card * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Sg]
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have : ∀ t ∈ s.powerset, ‖Sg c (insert a s) t‖ ^ 2 + ‖Sg c (insert a s) (insert a t)‖ ^ 2 =
        2 * ‖Sg c s t‖ ^ 2 + 2 * ‖c a‖ ^ 2 := by
      intro t ht
      rw [Sg1 c s t a ha ht, Sg2 c s t a ha]
      have := parallelogram_law_with_norm 𝕜 (Sg c s t) (c a)
      linarith
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
      Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring

theorem kh4 {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s : Finset ℕ) :
    ∑ t ∈ s.powerset, ‖Sg c s t‖ ^ 4 ≤ 3 * 2 ^ s.card * (∑ k ∈ s, ‖c k‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Sg]
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have h1 : ∀ t ∈ s.powerset, ‖Sg c (insert a s) t‖ ^ 4 + ‖Sg c (insert a s) (insert a t)‖ ^ 4 ≤
        2 * ‖Sg c s t‖ ^ 4 + 12 * ‖c a‖ ^ 2 * ‖Sg c s t‖ ^ 2 + 2 * ‖c a‖ ^ 4 := by
      intro t ht
      rw [Sg1 c s t a ha ht, Sg2 c s t a ha]
      have := four (Sg c s t) (c a)
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, kh2,
      Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    have hN : (0 : ℝ) < 2 ^ s.card := by positivity
    have h5 : (0 : ℝ) ≤ 2 ^ s.card * ‖c a‖ ^ 4 := by positivity
    have h6 : (0 : ℝ) ≤ ∑ k ∈ s, ‖c k‖ ^ 2 := by positivity
    rw [pow_succ (2 : ℝ) s.card]
    generalize ∑ k ∈ s, ‖c k‖ ^ 2 = S at *
    generalize (2 : ℝ) ^ s.card = N at *
    have e : 3 * (N * 2) * (‖c a‖ ^ 2 + S) ^ 2 =
      2 * (3 * N * S ^ 2) + 12 * ‖c a‖ ^ 2 * (N * S) + N * (2 * ‖c a‖ ^ 4) + 4 * (N * ‖c a‖ ^ 4) := by
      ring
    linarith

theorem kh {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s : Finset ℕ) :
    2 ^ s.card * √(∑ k ∈ s, ‖c k‖ ^ 2) ≤ 4 * ∑ t ∈ s.powerset, ‖Sg c s t‖ := by
  have hσ : √(∑ k ∈ s, ‖c k‖ ^ 2) ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 := kh2 c s
  have h4 := kh4 c s
  rw [← hσ] at h2 h4
  rcases (Real.sqrt_nonneg (∑ k ∈ s, ‖c k‖ ^ 2)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    positivity
  generalize √(∑ k ∈ s, ‖c k‖ ^ 2) = σ at *
  have key : ∀ t ∈ s.powerset, 4 * σ ^ 2 * ‖Sg c s t‖ ^ 2 - ‖Sg c s t‖ ^ 4 ≤
      4 * σ ^ 3 * ‖Sg c s t‖ := by
    intro t _
    have hy := norm_nonneg (Sg c s t)
    generalize ‖Sg c s t‖ = y at *
    have h3 : 0 ≤ y ^ 3 - 4 * σ ^ 2 * y + 4 * σ ^ 3 := by
      nlinarith [mul_nonneg hy (sq_nonneg (y - σ)), mul_nonneg h.le (sq_nonneg (y - 5 / 4 * σ)),
        pow_pos h 3]
    nlinarith [mul_nonneg hy h3]
  have h5 := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2] at h5
  have h6 : σ ^ 3 * (2 ^ s.card * σ) ≤ σ ^ 3 * (4 * ∑ t ∈ s.powerset, ‖Sg c s t‖) := by
    nlinarith
  exact le_of_mul_le_mul_left h6 (by positivity)

theorem skey {𝕜 : Type} [RCLike 𝕜] (I s : Finset ℕ) (F H : ℕ → ℕ → 𝕜) (M : ℝ)
    (h : ∀ ε ε' : ℕ → 𝕜, (∀ k, ‖ε k‖ ≤ 1) → (∀ k, ‖ε' k‖ ≤ 1) →
      ∑ i ∈ I, ‖∑ k ∈ s, ε k * F i k‖ * ‖∑ k ∈ s, ε' k * H i k‖ ≤ M) :
    ∑ i ∈ I, ∑ k ∈ s, ‖F i k‖ * ‖H i k‖ ≤ 16 * M := by
  have hN : (0 : ℝ) < 2 ^ s.card := by positivity
  have h1 : ∀ i ∈ I, (2 ^ s.card * 2 ^ s.card) * ∑ k ∈ s, ‖F i k‖ * ‖H i k‖ ≤
      16 * ∑ t ∈ s.powerset, ∑ t' ∈ s.powerset, ‖Sg (F i) s t‖ * ‖Sg (H i) s t'‖ := by
    intro i _
    have a1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => ‖F i k‖) (fun k => ‖H i k‖)
    have a2 := kh (F i) s
    have a3 := kh (H i) s
    have a4 := mul_le_mul a2 a3 (by positivity) (by positivity)
    rw [← Finset.sum_mul_sum]
    calc _ ≤ (2 ^ s.card * 2 ^ s.card) *
          (√(∑ k ∈ s, ‖F i k‖ ^ 2) * √(∑ k ∈ s, ‖H i k‖ ^ 2)) := by gcongr
      _ ≤ _ := by linarith
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h2
  have h3 : ∀ t ∈ s.powerset, ∑ i ∈ I, ∑ t' ∈ s.powerset, ‖Sg (F i) s t‖ * ‖Sg (H i) s t'‖ ≤
      2 ^ s.card * M := by
    intro t _
    rw [Finset.sum_comm]
    have : ∀ t' ∈ s.powerset, ∑ i ∈ I, ‖Sg (F i) s t‖ * ‖Sg (H i) s t'‖ ≤ M := by
      intro t' _
      apply h (fun k => if k ∈ t then 1 else -1) (fun k => if k ∈ t' then 1 else -1)
      · intro k
        by_cases hk : k ∈ t <;> simp [hk]
      · intro k
        by_cases hk : k ∈ t' <;> simp [hk]
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at h4
  push_cast at h4
  rw [Finset.sum_comm] at h4
  have h5 : (2 ^ s.card * 2 ^ s.card) * ∑ i ∈ I, ∑ k ∈ s, ‖F i k‖ * ‖H i k‖ ≤
      (2 ^ s.card * 2 ^ s.card) * (16 * M) := by
    rw [Finset.sum_comm (s := I)]
    linarith
  exact le_of_mul_le_mul_left h5 (by positivity)

theorem choice {𝕜 : Type} [RCLike 𝕜] (I : Finset ℕ) (al be ga de : ℕ → 𝕜)
    (hr : ∀ i, al i * de i = be i * ga i) (h : 1 / 2 ≤ ‖∑ i ∈ I, al i‖) :
    ∃ θ : ℕ → 𝕜, (∀ i, ‖θ i‖ ≤ 1) ∧
      1 / 12 ≤ ‖∑ i ∈ I, θ i * (al i - de i)‖ + ‖∑ i ∈ I, θ i * be i‖ + ‖∑ i ∈ I, θ i * ga i‖ := by
  have hp : ∀ i ∈ I, ‖al i‖ ≤ 2 * (‖al i - de i‖ + ‖be i‖ + ‖ga i‖) := by
    intro i _
    have h1 : ‖al i‖ * ‖de i‖ = ‖be i‖ * ‖ga i‖ := by rw [← norm_mul, hr, norm_mul]
    have h2 : ‖al i‖ ≤ ‖al i - de i‖ + ‖de i‖ := by
      simpa using norm_add_le (al i - de i) (de i)
    have p1 := norm_nonneg (al i)
    have p2 := norm_nonneg (de i)
    have p3 := norm_nonneg (be i)
    have p4 := norm_nonneg (ga i)
    have p5 := norm_nonneg (al i - de i)
    generalize ‖al i‖ = a at *
    generalize ‖de i‖ = d at *
    generalize ‖be i‖ = b at *
    generalize ‖ga i‖ = c at *
    generalize ‖al i - de i‖ = e at *
    by_contra hc
    push_neg at hc
    have q1 : a / 2 < d := by linarith
    have q2 : a * (a / 2) ≤ a * d := by gcongr
    have q3 : b * c ≤ (a / 2) * (a / 2) := by
      apply mul_le_mul <;> linarith
    nlinarith
  have hal : ∀ c : ℕ → 𝕜, ∃ θ : ℕ → 𝕜, (∀ i, ‖θ i‖ ≤ 1) ∧
      ‖∑ i ∈ I, θ i * c i‖ = ∑ i ∈ I, ‖c i‖ := by
    intro c
    choose θ h1 h2 using fun i => RCLike.exists_norm_eq_mul_self (c i)
    refine ⟨θ, fun i => (h1 i).le, ?_⟩
    simp_rw [← h2]
    rw [← RCLike.ofReal_sum, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have h3 : 1 / 2 ≤ 2 * (∑ i ∈ I, ‖al i - de i‖ + ∑ i ∈ I, ‖be i‖ + ∑ i ∈ I, ‖ga i‖) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact h.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum hp))
  by_cases c1 : 1 / 12 ≤ ∑ i ∈ I, ‖al i - de i‖
  · obtain ⟨θ, t1, t2⟩ := hal (fun i => al i - de i)
    refine ⟨θ, t1, ?_⟩
    rw [t2]
    have := norm_nonneg (∑ i ∈ I, θ i * be i)
    have := norm_nonneg (∑ i ∈ I, θ i * ga i)
    linarith
  by_cases c2 : 1 / 12 ≤ ∑ i ∈ I, ‖be i‖
  · obtain ⟨θ, t1, t2⟩ := hal be
    refine ⟨θ, t1, ?_⟩
    rw [t2]
    have := norm_nonneg (∑ i ∈ I, θ i * (al i - de i))
    have := norm_nonneg (∑ i ∈ I, θ i * ga i)
    linarith
  · obtain ⟨θ, t1, t2⟩ := hal ga
    refine ⟨θ, t1, ?_⟩
    rw [t2]
    have := norm_nonneg (∑ i ∈ I, θ i * (al i - de i))
    have := norm_nonneg (∑ i ∈ I, θ i * be i)
    push_neg at c1 c2
    linarith

theorem coord {𝕜 : Type} [RCLike 𝕜] {X ι : Type} [DecidableEq ι] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (u : ι → X) (K : ℝ) (h0 : ∀ i, u i ≠ 0) (hu : Uncond 𝕜 u K) :
    ∃ f : ι → X →L[𝕜] 𝕜, (∀ i j, f i (u j) = if i = j then 1 else 0) ∧
      (∀ v ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure, ∀ (I : Finset ι) (θ : ι → 𝕜),
        (∀ i, ‖θ i‖ ≤ 1) → ‖∑ i ∈ I, (θ i * f i v) • u i‖ ≤ K * ‖v‖) ∧
      (∀ v ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure, ∀ ε : ℝ, 0 < ε →
        ∃ I : Finset ι, ‖v - ∑ i ∈ I, f i v • u i‖ ≤ ε) := by
  have hli : LinearIndependent 𝕜 u := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := hu s g (fun j => if j = i then 1 else 0) (by
      intro j
      by_cases h : j = i <;> simp [h])
    rw [hg, norm_zero, mul_zero] at this
    simp only [ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq', hi, if_true]
      at this
    have := norm_le_zero_iff.1 this
    exact (smul_eq_zero.1 this).resolve_right (h0 i)
  have hrep : ∀ v : Submodule.span 𝕜 (Set.range u),
      ∑ i ∈ (hli.repr v).support, hli.repr v i • u i = (v : X) := by
    intro v
    have := hli.linearCombination_repr v
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at this
  have hB : ∀ (v : Submodule.span 𝕜 (Set.range u)) (I : Finset ι) (θ : ι → 𝕜),
      (∀ i, ‖θ i‖ ≤ 1) → ‖∑ i ∈ I, (θ i * hli.repr v i) • u i‖ ≤ K * ‖(v : X)‖ := by
    intro v I θ hθ
    have h1 := hu (I ∪ (hli.repr v).support) (fun i => hli.repr v i)
      (fun i => if i ∈ I then θ i else 0) (by
        intro i
        by_cases h : i ∈ I <;> simp [h, hθ])
    have h2 : ∑ i ∈ I ∪ (hli.repr v).support, hli.repr v i • u i = (v : X) := by
      rw [← hrep v]
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i _ hi
      rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
    have h3 : ∑ i ∈ I ∪ (hli.repr v).support, ((if i ∈ I then θ i else 0) * hli.repr v i) • u i =
        ∑ i ∈ I, (θ i * hli.repr v i) • u i := by
      symm
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := I) (s₂ := (hli.repr v).support))]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos hi]
      · intro i _ hi
        rw [if_neg hi, zero_mul, zero_smul]
    rw [h2, h3] at h1
    exact h1
  have hf : ∀ i, ∃ g : X →L[𝕜] 𝕜, ∀ v : Submodule.span 𝕜 (Set.range u),
      g (v : X) = hli.repr v i := by
    intro i
    let f0 : Submodule.span 𝕜 (Set.range u) →L[𝕜] 𝕜 :=
      LinearMap.mkContinuous ((Finsupp.lapply i).comp hli.repr) (K / ‖u i‖) (by
        intro v
        have h1 := hB v {i} (fun _ => 1) (by simp)
        rw [Finset.sum_singleton, one_mul, norm_smul] at h1
        have h2 : 0 < ‖u i‖ := norm_pos_iff.2 (h0 i)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact h1)
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq _ f0
    exact ⟨g, fun v => hg v⟩
  choose f hf using hf
  have hcl : ∀ v ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure,
      ∀ (I : Finset ι) (θ : ι → 𝕜),
        (∀ i, ‖θ i‖ ≤ 1) → ‖∑ i ∈ I, (θ i * f i v) • u i‖ ≤ K * ‖v‖ := by
    intro v hv I θ hθ
    have hc : IsClosed {v : X | ‖∑ i ∈ I, (θ i * f i v) • u i‖ ≤ K * ‖v‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hs : ((Submodule.span 𝕜 (Set.range u) : Submodule 𝕜 X) : Set X) ⊆
        {v : X | ‖∑ i ∈ I, (θ i * f i v) • u i‖ ≤ K * ‖v‖} := by
      intro v hv
      have := hB ⟨v, hv⟩ I θ hθ
      simp only [← hf] at this
      exact this
    exact closure_minimal hs hc hv
  refine ⟨f, ?_, hcl, ?_⟩
  · intro i j
    have h1 := hf i ⟨u j, Submodule.subset_span ⟨j, rfl⟩⟩
    rw [hli.repr_eq_single j ⟨u j, Submodule.subset_span ⟨j, rfl⟩⟩ rfl] at h1
    simp only at h1
    rw [h1, Finsupp.single_apply]
    simp only [eq_comm]
  · intro v hv ε hε
    have hpos : 0 < 1 + |K| := by positivity
    obtain ⟨v', hv', hd⟩ := Metric.mem_closure_iff.1 hv (ε / (1 + |K|)) (by positivity)
    refine ⟨(hli.repr ⟨v', hv'⟩).support, ?_⟩
    have h1 := hrep ⟨v', hv'⟩
    simp only [← hf] at h1
    have h2 := hcl (v - v') (Submodule.sub_mem _ hv
      (Submodule.le_topologicalClosure _ hv')) (hli.repr ⟨v', hv'⟩).support (fun _ => 1) (by simp)
    have h3 : v - ∑ i ∈ (hli.repr ⟨v', hv'⟩).support, f i v • u i = (v - v') -
        ∑ i ∈ (hli.repr ⟨v', hv'⟩).support, ((fun _ => (1 : 𝕜)) i * f i (v - v')) • u i := by
      simp only [one_mul, map_sub, sub_smul, Finset.sum_sub_distrib]
      rw [h1]
      abel
    rw [h3]
    rw [dist_eq_norm, lt_div_iff₀ hpos] at hd
    have h4 := norm_sub_le (v - v')
      (∑ i ∈ (hli.repr ⟨v', hv'⟩).support, ((fun _ => (1 : 𝕜)) i * f i (v - v')) • u i)
    have h5 : K * ‖v - v'‖ ≤ |K| * ‖v - v'‖ := by
      gcongr
      exact le_abs_self K
    linarith

theorem keyop {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Z : Submodule 𝕜 X) (P : ℕ → X →L[𝕜] X) (u : ℕ → X) (f : ℕ → X →L[𝕜] 𝕜)
    (K K0 : ℝ) (hK : 0 ≤ K) (hK0 : 0 ≤ K0) (hu : ∀ i, u i ∈ Z)
    (hP : ∀ (s : Finset ℕ) (ε : ℕ → 𝕜), (∀ k, ‖ε k‖ ≤ 1) → ∀ v ∈ Z,
      ‖∑ k ∈ s, ε k • P k v‖ ≤ K0 * ‖v‖)
    (hf : ∀ v ∈ Z, ∀ (I : Finset ℕ) (θ : ℕ → 𝕜), (∀ i, ‖θ i‖ ≤ 1) →
      ‖∑ i ∈ I, (θ i * f i v) • u i‖ ≤ K * ‖v‖)
    (v : ℕ → X) (hv : ∀ k, v k ∈ Z) (s : Finset ℕ)
    (hvs : ∀ ε : ℕ → 𝕜, (∀ k, ‖ε k‖ ≤ 1) → ‖∑ k ∈ s, ε k • v k‖ ≤ K0 * ‖∑ k ∈ s, v k‖)
    (I : Finset ℕ) (θ : ℕ → ℕ → 𝕜) (hθ : ∀ i k, ‖θ i k‖ ≤ 1) :
    ‖∑ k ∈ s, ∑ i ∈ I, (θ i k * f i (v k)) • P k (u i)‖ ≤
      16 * (K0 * (K * (K0 * ‖∑ k ∈ s, v k‖))) := by
  obtain ⟨h, hh1, hh2⟩ := exists_dual_vector'' 𝕜
    (∑ k ∈ s, ∑ i ∈ I, (θ i k * f i (v k)) • P k (u i))
  have e1 : ‖∑ k ∈ s, ∑ i ∈ I, (θ i k * f i (v k)) • P k (u i)‖ =
      ‖h (∑ k ∈ s, ∑ i ∈ I, (θ i k * f i (v k)) • P k (u i))‖ := by
    rw [hh2, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have e2 : ‖h (∑ k ∈ s, ∑ i ∈ I, (θ i k * f i (v k)) • P k (u i))‖ ≤
      ∑ i ∈ I, ∑ k ∈ s, ‖f i (v k)‖ * ‖h (P k (u i))‖ := by
    rw [Finset.sum_comm, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_smul, smul_eq_mul, norm_mul, norm_mul]
    have := hθ i k
    have a1 := norm_nonneg (f i (v k))
    gcongr
    nlinarith
  rw [e1]
  refine e2.trans (skey I s (fun i k => f i (v k)) (fun i k => h (P k (u i))) _ ?_)
  intro ε ε' hε hε'
  choose φ hφ1 hφ2 using fun i => RCLike.exists_norm_eq_mul_self
    ((∑ k ∈ s, ε k * f i (v k)) * (∑ k ∈ s, ε' k * h (P k (u i))))
  have hv' : ∑ k ∈ s, ε k • v k ∈ Z := Submodule.sum_mem _ fun k _ => Z.smul_mem _ (hv k)
  have hw := hf _ hv' I φ (fun i => (hφ1 i).le)
  have hwZ : ∑ i ∈ I, (φ i * f i (∑ k ∈ s, ε k • v k)) • u i ∈ Z :=
    Submodule.sum_mem _ fun i _ => Z.smul_mem _ (hu i)
  have hT := hP s ε' hε' _ hwZ
  have hh := h.le_opNorm (∑ k ∈ s, ε' k • P k (∑ i ∈ I, (φ i * f i (∑ k ∈ s, ε k • v k)) • u i))
  have e3 : ((∑ i ∈ I, ‖∑ k ∈ s, ε k * f i (v k)‖ * ‖∑ k ∈ s, ε' k * h (P k (u i))‖ : ℝ) : 𝕜) =
      h (∑ k ∈ s, ε' k • P k (∑ i ∈ I, (φ i * f i (∑ k ∈ s, ε k • v k)) • u i)) := by
    have : ∀ i, f i (∑ k ∈ s, ε k • v k) = ∑ k ∈ s, ε k * f i (v k) := by
      intro i
      simp [map_sum]
    simp only [this]
    rw [RCLike.ofReal_sum]
    simp only [← norm_mul, hφ2]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [Finset.mul_sum (s := I)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Finset.mul_sum s _ (φ i * _)]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← e3, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hh
  have h7 : K0 * (K * ‖∑ k ∈ s, ε k • v k‖) ≤ K0 * (K * (K0 * ‖∑ k ∈ s, v k‖)) := by
    gcongr
    exact hvs ε hε
  have h8 := mul_le_mul_of_nonneg_left hw hK0
  have h9 : ‖h‖ * ‖∑ k ∈ s, ε' k • P k (∑ i ∈ I, (φ i * f i (∑ k ∈ s, ε k • v k)) • u i)‖ ≤
      1 * ‖∑ k ∈ s, ε' k • P k (∑ i ∈ I, (φ i * f i (∑ k ∈ s, ε k • v k)) • u i)‖ := by
    gcongr
  linarith

/-- The four functionals `a, b, a+b, a+2b`. -/
def ell {𝕜 : Type} [RCLike 𝕜] (j : Fin 4) (a b : 𝕜) : 𝕜 := ![a, b, a + b, a + 2 * b] j

theorem one_le {𝕜 : Type} [RCLike 𝕜] {X ι : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ι → X) (K : ℝ) (h : Uncond 𝕜 e K) (i : ι) (hi : e i ≠ 0) : 1 ≤ K := by
  have h1 := h {i} (fun _ => 1) (fun _ => 1) (by simp)
  simp only [Finset.sum_singleton, one_mul, one_smul] at h1
  have h2 : 0 < ‖e i‖ := norm_pos_iff.2 hi
  by_contra hc
  push_neg at hc
  nlinarith

/-- block vectors -/
def zz {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) (k : ℕ) (a b : 𝕜) : X :=
  ∑ j : Fin 4, ((w j k : 𝕜) * ell j a b) • x (j, k)

theorem zz_lin {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) (k : ℕ) (a b : 𝕜) :
    zz x w k a b = a • zz x w k (1 : 𝕜) 0 + b • zz x w k (0 : 𝕜) 1 := by
  simp only [zz, Fin.sum_univ_four, ell, Matrix.cons_val]
  module

theorem block {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (K0 : ℝ) (hx : Uncond 𝕜 x K0) (s : Finset ℕ) (c ε : Fin 4 → ℕ → 𝕜)
    (hε : ∀ j k, ‖ε j k‖ ≤ 1) :
    ‖∑ k ∈ s, ∑ j : Fin 4, (ε j k * c j k) • x (j, k)‖ ≤
      K0 * ‖∑ k ∈ s, ∑ j : Fin 4, c j k • x (j, k)‖ := by
  have h := hx (Finset.univ ×ˢ s) (fun p => c p.1 p.2) (fun p => ε p.1 p.2) (fun p => hε _ _)
  rw [Finset.sum_product_right, Finset.sum_product_right] at h
  exact h

/-- block projections -/
noncomputable def PP {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (g : Fin 4 × ℕ → X →L[𝕜] 𝕜) (k : ℕ) : X →L[𝕜] X :=
  ∑ j : Fin 4, (g (j, k)).smulRight (x (j, k))

theorem PP_apply {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (g : Fin 4 × ℕ → X →L[𝕜] 𝕜) (k : ℕ) (v : X) :
    PP x g k v = ∑ j : Fin 4, g (j, k) v • x (j, k) := by
  simp [PP, ContinuousLinearMap.sum_apply]

theorem gzz {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) (g : Fin 4 × ℕ → X →L[𝕜] 𝕜)
    (gd : ∀ i j, g i (x j) = if i = j then 1 else 0) (j : Fin 4) (k m : ℕ) (a b : 𝕜) :
    g (j, k) (zz x w m a b) = if m = k then (w j k : 𝕜) * ell j a b else 0 := by
  simp only [zz, map_sum, map_smul, gd, smul_eq_mul, Prod.mk.injEq]
  by_cases h : m = k
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- the span of the blocks -/
def ZZ {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (Set.range fun t : ℕ × 𝕜 × 𝕜 => zz x w t.1 t.2.1 t.2.2)).topologicalClosure

theorem zz_mem {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) (k : ℕ) (a b : 𝕜) :
    zz x w k a b ∈ (ZZ x w : Submodule 𝕜 X) :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, a, b), rfl⟩)

theorem ZZ_le {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) :
    (ZZ x w : Submodule 𝕜 X) ≤ (Submodule.span 𝕜 (Set.range x)).topologicalClosure := by
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem PP_ZZ {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) (hw0 : ∀ k, w 0 k = 1) (hpos : ∀ j k, 0 < w j k)
    (g : Fin 4 × ℕ → X →L[𝕜] 𝕜) (gd : ∀ i j, g i (x j) = if i = j then 1 else 0) (k : ℕ)
    (v : X) (hv : v ∈ (ZZ x w : Submodule 𝕜 X)) :
    PP x g k v = g (0, k) v • zz x w k (1 : 𝕜) 0 +
      ((w 1 k : 𝕜)⁻¹ * g (1, k) v) • zz x w k (0 : 𝕜) 1 := by
  have hne : (w 1 k : 𝕜) ≠ 0 := by exact_mod_cast (hpos 1 k).ne'
  let Q : X →L[𝕜] X := (g (0, k)).smulRight (zz x w k (1 : 𝕜) 0) +
    ((w 1 k : 𝕜)⁻¹ • g (1, k)).smulRight (zz x w k (0 : 𝕜) 1)
  have hle : (ZZ x w : Submodule 𝕜 X) ≤ LinearMap.ker (PP x g k - Q : X →L[𝕜] X).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨⟨m, a, b⟩, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      change PP x g k (zz x w m a b) - (g (0, k) (zz x w m a b) • zz x w k (1 : 𝕜) 0 +
        ((w 1 k : 𝕜)⁻¹ * g (1, k) (zz x w m a b)) • zz x w k (0 : 𝕜) 1) = 0
      rw [PP_apply]
      simp only [gzz x w g gd]
      by_cases h : m = k
      · simp only [h, if_true]
        have e0 : (w 0 k : 𝕜) * ell 0 a b = a := by simp [hw0, ell]
        have e1 : (w 1 k : 𝕜)⁻¹ * ((w 1 k : 𝕜) * ell 1 a b) = b := by
          rw [inv_mul_cancel_left₀ hne]
          simp [ell]
        rw [e0, e1, ← zz_lin]
        exact sub_self _
      · simp [h]
    · exact ContinuousLinearMap.isClosed_ker _
  have := hle hv
  rw [LinearMap.mem_ker] at this
  exact sub_eq_zero.1 this

theorem ZZ_inf {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (w : Fin 4 → ℕ → ℝ) (hw0 : ∀ k, w 0 k = 1)
    (g : Fin 4 × ℕ → X →L[𝕜] 𝕜) (gd : ∀ i j, g i (x j) = if i = j then 1 else 0) :
    ¬ FiniteDimensional 𝕜 (ZZ x w : Submodule 𝕜 X) := by
  intro hfd
  have hli : LinearIndependent 𝕜
      (fun k => (⟨zz x w k (1 : 𝕜) 0, zz_mem x w k 1 0⟩ : (ZZ x w : Submodule 𝕜 X))) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h1 := congrArg (fun v : (ZZ x w : Submodule 𝕜 X) => g (0, i) (v : X)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, gzz x w g gd,
      Submodule.coe_zero, map_zero, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', hi,
      if_true, hw0] at h1
    simpa [ell] using h1
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

theorem pick {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : Fin 4 × ℕ → X) (K0 : ℝ) (hK0 : 1 ≤ K0) (hn : ∀ p, ‖x p‖ = 1)
    (w : Fin 4 → ℕ → ℝ) (hw0 : ∀ k, w 0 k = 1)
    (g : Fin 4 × ℕ → X →L[𝕜] 𝕜) (gd : ∀ i j, g i (x j) = if i = j then 1 else 0)
    (gb : ∀ v ∈ (Submodule.span 𝕜 (Set.range x)).topologicalClosure,
      ∀ (I : Finset (Fin 4 × ℕ)) (θ : Fin 4 × ℕ → 𝕜),
        (∀ i, ‖θ i‖ ≤ 1) → ‖∑ i ∈ I, (θ i * g i v) • x i‖ ≤ K0 * ‖v‖)
    (u : ℕ → X) (f : ℕ → X →L[𝕜] 𝕜) (hu : ∀ i, u i ∈ (ZZ x w : Submodule 𝕜 X))
    (fa : ∀ v ∈ (ZZ x w : Submodule 𝕜 X), ∀ ε : ℝ, 0 < ε →
        ∃ I : Finset ℕ, ‖v - ∑ i ∈ I, f i v • u i‖ ≤ ε) (k : ℕ) (q : X) :
    ∃ (I : Finset ℕ) (θ : ℕ → 𝕜), (∀ i, ‖θ i‖ ≤ 1) ∧
      1 / 12 ≤ ‖∑ i ∈ I, θ i * (f i (zz x w k (1 : 𝕜) 0) * g (0, k) (u i) -
          f i q * g (1, k) (u i))‖ +
        ‖∑ i ∈ I, θ i * (f i q * g (0, k) (u i))‖ +
        ‖∑ i ∈ I, θ i * (f i (zz x w k (1 : 𝕜) 0) * g (1, k) (u i))‖ := by
  have hp := zz_mem (𝕜 := 𝕜) x w k 1 0
  have hK : 0 < K0 := by linarith
  obtain ⟨I, hI⟩ := fa _ hp (1 / (2 * K0)) (by positivity)
  refine ⟨I, choice I _ _ _ _ (fun i => by ring) ?_⟩
  have hm : zz x w k (1 : 𝕜) 0 - ∑ i ∈ I, f i (zz x w k (1 : 𝕜) 0) • u i ∈
      (ZZ x w : Submodule 𝕜 X) :=
    Submodule.sub_mem _ hp (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i))
  have h1 := gb _ (ZZ_le x w hm) {(0, k)} (fun _ => 1) (by simp)
  rw [Finset.sum_singleton, one_mul, norm_smul, hn, mul_one, map_sub, gzz x w g gd, if_pos rfl,
    map_sum] at h1
  have e0 : (w 0 k : 𝕜) * ell 0 1 0 = 1 := by simp [hw0, ell]
  rw [e0] at h1
  simp only [map_smul, smul_eq_mul] at h1
  have h2 : K0 * ‖zz x w k (1 : 𝕜) 0 - ∑ i ∈ I, f i (zz x w k (1 : 𝕜) 0) • u i‖ ≤ 1 / 2 := by
    calc _ ≤ K0 * (1 / (2 * K0)) := by gcongr
      _ = 1 / 2 := by field_simp
  have h3 := norm_sub_norm_le (1 : 𝕜) (∑ i ∈ I, f i (zz x w k (1 : 𝕜) 0) * g (0, k) (u i))
  rw [norm_one] at h3
  linarith

theorem ktj {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (x : Fin 4 × ℕ → X) (K0 : ℝ) (hx : Uncond 𝕜 x K0) (hn : ∀ p, ‖x p‖ = 1)
    (w : Fin 4 → ℕ → ℝ) (hw0 : ∀ k, w 0 k = 1) (hpos : ∀ j k, 0 < w j k)
    (hw : ∀ k, w 1 k ≤ 1 ∧ w 2 k ≤ w 1 k ∧ w 3 k ≤ w 2 k)
    (hb : ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
      ∃ (u : ℕ → X) (K : ℝ), (∀ i, u i ≠ 0) ∧ Uncond 𝕜 u K ∧
        (Submodule.span 𝕜 (Set.range u)).topologicalClosure = Z) :
    ∃ (C : ℝ) (α β γ δ : ℕ → 𝕜),
      (∀ k, 1 ≤ ‖α k - δ k‖ + ‖β k‖ / w 1 k + ‖γ k‖ * w 1 k) ∧
      ∀ (s : Finset ℕ) (a b : ℕ → 𝕜) (j : Fin 4),
        ‖∑ k ∈ s, ((w j k : 𝕜) * ell j (α k * a k + β k * b k) (γ k * a k + δ k * b k)) • x (j, k)‖
          ≤ C * ∑ i : Fin 4, ‖∑ k ∈ s, ((w i k : 𝕜) * ell i (a k) (b k)) • x (i, k)‖ := by
  classical
  have hx0 : ∀ p, x p ≠ 0 := by
    intro p h
    have := hn p
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hK0 : 1 ≤ K0 := one_le x K0 hx (0, 0) (hx0 _)
  obtain ⟨g, gd, gb, _⟩ := coord x K0 hx0 hx
  obtain ⟨u, K, hu0, hu, huZ⟩ := hb (ZZ x w) (Submodule.isClosed_topologicalClosure _)
    (ZZ_inf x w hw0 g gd)
  have hK : 1 ≤ K := one_le u K hu 0 (hu0 0)
  obtain ⟨f, _, fb, fa⟩ := coord u K hu0 hu
  rw [huZ] at fb fa
  have huz : ∀ i, u i ∈ (ZZ x w : Submodule 𝕜 X) := by
    intro i
    rw [← huZ]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hP : ∀ (s : Finset ℕ) (ε : ℕ → 𝕜), (∀ k, ‖ε k‖ ≤ 1) → ∀ v ∈ (ZZ x w : Submodule 𝕜 X),
      ‖∑ k ∈ s, ε k • PP x g k v‖ ≤ K0 * ‖v‖ := by
    intro s ε hε v hv
    have h := gb v (ZZ_le x w hv) (Finset.univ ×ˢ s) (fun p => ε p.2) (fun p => hε _)
    rw [Finset.sum_product_right] at h
    simpa only [PP_apply, Finset.smul_sum, smul_smul] using h
  have hne : ∀ k, (w 1 k : 𝕜) ≠ 0 := fun k => by exact_mod_cast (hpos 1 k).ne'
  choose I θ hθ hc using fun k => pick x K0 hK0 hn w hw0 g gd gb u f huz fa k
    ((w 1 k : 𝕜)⁻¹ • zz x w k (0 : 𝕜) 1)
  let p : ℕ → X := fun k => zz x w k (1 : 𝕜) 0
  let q : ℕ → X := fun k => zz x w k (0 : 𝕜) 1
  let q' : ℕ → X := fun k => (w 1 k : 𝕜)⁻¹ • q k
  let α : ℕ → 𝕜 := fun k => 12 * ∑ i ∈ I k, θ k i * (f i (p k) * g (0, k) (u i))
  let β : ℕ → 𝕜 := fun k => (w 1 k : 𝕜) * (12 * ∑ i ∈ I k, θ k i * (f i (q' k) * g (0, k) (u i)))
  let γ : ℕ → 𝕜 := fun k => (w 1 k : 𝕜)⁻¹ * (12 * ∑ i ∈ I k, θ k i * (f i (p k) * g (1, k) (u i)))
  let δ : ℕ → 𝕜 := fun k => 12 * ∑ i ∈ I k, θ k i * (f i (q' k) * g (1, k) (u i))
  have hD : ∀ k a b, zz x w k (α k * a + β k * b) (γ k * a + δ k * b) =
      (12 : 𝕜) • ∑ i ∈ I k, (θ k i * f i (zz x w k a b)) • PP x g k (u i) := by
    intro k a b
    have h1 : ∀ i, f i (zz x w k a b) = a * f i (p k) + b * f i (q k) := by
      intro i
      rw [zz_lin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h2 : ∀ i, f i (q' k) = (w 1 k : 𝕜)⁻¹ * f i (q k) := by
      intro i
      simp only [q', map_smul, smul_eq_mul]
    have h3 : α k * a + β k * b =
        12 * ∑ i ∈ I k, (θ k i * f i (zz x w k a b)) * g (0, k) (u i) := by
      simp only [α, β, h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hne k]
    have h4 : γ k * a + δ k * b =
        12 * ∑ i ∈ I k, (θ k i * f i (zz x w k a b)) * ((w 1 k : 𝕜)⁻¹ * g (1, k) (u i)) := by
      simp only [γ, δ, h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hne k]
    rw [zz_lin, h3, h4]
    simp only [PP_ZZ x w hw0 hpos g gd k _ (huz _), smul_add, Finset.sum_add_distrib, smul_smul,
      ← Finset.sum_smul]
  refine ⟨K0 * (12 * (16 * (K0 * (K * K0)))), α, β, γ, δ, ?_, ?_⟩
  · intro k
    have h12 : ‖(12 : 𝕜)‖ = 12 := RCLike.norm_ofNat 12
    have hw1 := hpos 1 k
    have hwn : ‖(w 1 k : 𝕜)‖ = w 1 k := by rw [RCLike.norm_ofReal, abs_of_pos hw1]
    have e1 : ‖α k - δ k‖ = 12 * ‖∑ i ∈ I k, θ k i * (f i (p k) * g (0, k) (u i) -
        f i (q' k) * g (1, k) (u i))‖ := by
      simp only [α, δ, mul_sub, Finset.sum_sub_distrib]
      rw [← mul_sub, norm_mul, h12]
    have e2 : ‖β k‖ / w 1 k = 12 * ‖∑ i ∈ I k, θ k i * (f i (q' k) * g (0, k) (u i))‖ := by
      simp only [β]
      rw [norm_mul, norm_mul, h12, hwn]
      field_simp
    have e3 : ‖γ k‖ * w 1 k = 12 * ‖∑ i ∈ I k, θ k i * (f i (p k) * g (1, k) (u i))‖ := by
      simp only [γ]
      rw [norm_mul, norm_mul, h12, norm_inv, hwn]
      field_simp
    rw [e1, e2, e3]
    have := hc k
    simp only [p, q', q]
    linarith
  · intro s a b j
    have h1 := keyop (ZZ x w : Submodule 𝕜 X) (PP x g) u f K K0 (by linarith) (by linarith) huz hP
      fb (fun k => zz x w k (a k) (b k)) (fun k => zz_mem x w k _ _) s (by
        intro ε hε
        have := block x K0 hx s (fun j k => (w j k : 𝕜) * ell j (a k) (b k)) (fun _ k => ε k)
          (fun _ k => hε k)
        simpa only [zz, Finset.smul_sum, smul_smul] using this) (s.biUnion I)
      (fun i k => if i ∈ I k then θ k i else 0) (by
        intro i k
        by_cases h : i ∈ I k <;> simp [h, hθ])
    have h2 : ∑ k ∈ s, zz x w k (α k * a k + β k * b k) (γ k * a k + δ k * b k) =
        (12 : 𝕜) • ∑ k ∈ s, ∑ i ∈ s.biUnion I, ((if i ∈ I k then θ k i else 0) *
          f i (zz x w k (a k) (b k))) • PP x g k (u i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hD]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem I hk)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos hi]
      · intro i _ hi
        rw [if_neg hi, zero_mul, zero_smul]
    have h3 := block x K0 hx s (fun j k => (w j k : 𝕜) * ell j (α k * a k + β k * b k)
      (γ k * a k + δ k * b k)) (fun i _ => if i = j then 1 else 0) (by
        intro i _
        by_cases h : i = j <;> simp [h])
    simp only [ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h3
    have h4 : ‖∑ k ∈ s, zz x w k (a k) (b k)‖ ≤
        ∑ i : Fin 4, ‖∑ k ∈ s, ((w i k : 𝕜) * ell i (a k) (b k)) • x (i, k)‖ := by
      simp only [zz]
      rw [Finset.sum_comm]
      exact norm_sum_le _ _
    have h5 := congrArg norm h2
    rw [norm_smul, RCLike.norm_ofNat] at h5
    refine h3.trans ?_
    change K0 * ‖∑ k ∈ s, zz x w k (α k * a k + β k * b k) (γ k * a k + δ k * b k)‖ ≤ _
    rw [h5]
    have hk0 : 0 ≤ K0 := by linarith
    have hk : 0 ≤ K := by linarith
    calc _ ≤ K0 * (12 * (16 * (K0 * (K * (K0 * ‖∑ k ∈ s, zz x w k (a k) (b k)‖))))) := by gcongr
      _ ≤ K0 * (12 * (16 * (K0 * (K * (K0 *
          ∑ i : Fin 4, ‖∑ k ∈ s, ((w i k : 𝕜) * ell i (a k) (b k)) • x (i, k)‖))))) := by gcongr
      _ = _ := by ring


end KH
open G1 KH

theorem h6_uc {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (G : ℕ → X) (K : ℝ) (hG : UC 𝕜 (norm : X → ℝ) G K) (s : Finset ℕ) (f g : ℕ → 𝕜)
    (h : ∀ i ∈ s, ‖f i‖ ≤ ‖g i‖) : ‖∑ i ∈ s, f i • G i‖ ≤ K * ‖∑ i ∈ s, g i • G i‖ := by
  classical
  have e1 : ∀ f : ℕ → 𝕜, LC G (∑ i ∈ s, Finsupp.single i (f i)) = ∑ i ∈ s, f i • G i := by
    intro f
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single _ _ _
  have e2 : ∀ (f : ℕ → 𝕜) (k : ℕ),
      (∑ i ∈ s, Finsupp.single i (f i)) k = if k ∈ s then f k else 0 := by
    intro f k
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  rw [← e1 f, ← e1 g]
  refine hG _ _ fun i => ?_
  rw [e2, e2]
  by_cases hi : i ∈ s
  · simpa [hi] using h i hi
  · simp [hi]

theorem h6_comp {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (y : Fin 4 → ℕ → X) (s : Finset (Fin 4 × ℕ)) (f : Fin 4 × ℕ → 𝕜) (j : Fin 4) :
    (∑ p ∈ s, f p • (Pi.single p.1 (y p.1 p.2) : Fin 4 → X)) j =
      ∑ k ∈ s.image Prod.snd, (if (j, k) ∈ s then f (j, k) else 0) • y j k := by
  classical
  have h1 : s ⊆ Finset.univ ×ˢ s.image Prod.snd := by
    intro p hp
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  have h2 : ∑ p ∈ s, f p • (Pi.single p.1 (y p.1 p.2) : Fin 4 → X) =
      ∑ p ∈ Finset.univ ×ˢ s.image Prod.snd,
        (if p ∈ s then f p else 0) • (Pi.single p.1 (y p.1 p.2) : Fin 4 → X) := by
    rw [← Finset.sum_subset h1]
    · exact Finset.sum_congr rfl fun p hp => by rw [if_pos hp]
    · intro p _ hp
      rw [if_neg hp, zero_smul]
  rw [h2, Finset.sum_product_right, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem h6_uncond {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (y : Fin 4 → ℕ → X) (K : ℝ) (hK : 1 ≤ K) (hy : ∀ (j : Fin 4) (s : Finset ℕ) (f g : ℕ → 𝕜),
      (∀ i ∈ s, ‖f i‖ ≤ ‖g i‖) → ‖∑ i ∈ s, f i • y j i‖ ≤ K * ‖∑ i ∈ s, g i • y j i‖) :
    Uncond 𝕜 (fun p : Fin 4 × ℕ => (Pi.single p.1 (y p.1 p.2) : Fin 4 → X)) K := by
  classical
  intro s a ε hε
  have hK0 : 0 ≤ K := by linarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) hK0)
  rw [h6_comp y s (fun p => ε p * a p) j, h6_comp y s a j]
  refine hy j _ _ _ fun k _ => ?_
  by_cases h : (j, k) ∈ s
  · simp only [h, if_true, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε _)
  · simp [h]

theorem h6_one {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (y : ℕ → X) (j : Fin 4) (s : Finset ℕ) (f : ℕ → 𝕜) :
    ‖∑ k ∈ s, f k • (Pi.single j (y k) : Fin 4 → X)‖ = ‖∑ k ∈ s, f k • y k‖ := by
  have h : ∑ k ∈ s, f k • (Pi.single j (y k) : Fin 4 → X) = Pi.single j (∑ k ∈ s, f k • y k) := by
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i = j
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  rw [h, Pi.norm_single]

theorem h6_num {𝕜 : Type} [RCLike 𝕜] (α β γ δ : 𝕜) (w : ℝ) (hw : 0 < w) (hs : w ≤ 1 / 32)
    (h : 1 ≤ ‖α - δ‖ + ‖β‖ / w + ‖γ‖ * w) (h1 : ‖γ‖ < w ^ 2) (h2 : ‖α - β + γ - δ‖ < w ^ 2)
    (h3 : ‖2 * α - β + 4 * γ - 2 * δ‖ < w ^ 2) : False := by
  have e1 : α - δ = (2 * α - β + 4 * γ - 2 * δ) - (α - β + γ - δ) - 3 * γ := by ring
  have e2 : β = (α - δ) + γ - (α - β + γ - δ) := by ring
  have n3 : ‖(3 : 𝕜) * γ‖ = 3 * ‖γ‖ := by rw [norm_mul, RCLike.norm_ofNat]
  have a1 : ‖α - δ‖ ≤ 5 * w ^ 2 := by
    have b1 := norm_sub_le ((2 * α - β + 4 * γ - 2 * δ) - (α - β + γ - δ)) (3 * γ)
    have b2 := norm_sub_le (2 * α - β + 4 * γ - 2 * δ) (α - β + γ - δ)
    rw [← e1, n3] at b1
    linarith
  have a2 : ‖β‖ ≤ 7 * w ^ 2 := by
    have b1 := norm_sub_le ((α - δ) + γ) (α - β + γ - δ)
    have b2 := norm_add_le (α - δ) γ
    rw [← e2] at b1
    linarith
  have a3 : ‖β‖ / w ≤ 7 * w := by
    rw [div_le_iff₀ hw]
    linarith [a2, sq w]
  have a4 : ‖γ‖ * w ≤ w := by
    have : ‖γ‖ ≤ 1 := by nlinarith
    nlinarith
  nlinarith

/-- the inputs that kill the functional `j` -/
def h6A {𝕜 : Type} [RCLike 𝕜] (j : Fin 4) : 𝕜 := ![0, 1, 1, 2] j
/-- the inputs that kill the functional `j` -/
def h6B {𝕜 : Type} [RCLike 𝕜] (j : Fin 4) : 𝕜 := ![1, 0, -1, -1] j

theorem h6_kill {𝕜 : Type} [RCLike 𝕜] (j : Fin 4) (v : 𝕜) :
    ell j (h6A j * v) (h6B j * v) = 0 := by
  fin_cases j
  · simp [ell, h6A, h6B]
  · simp [ell, h6A, h6B]
  · simp [ell, h6A, h6B]
  · simp [ell, h6A, h6B]

theorem h6_two {𝕜 : Type} [RCLike 𝕜] (i j : Fin 4) (v : 𝕜) :
    ‖ell i (h6A j * v) (h6B j * v)‖ ≤ 2 * ‖v‖ := by
  have hv := norm_nonneg v
  have e : ell i (h6A j * v) (h6B j * v) = ell i (h6A j) (h6B j) * v := by
    fin_cases i
    · simp [ell]
    · simp [ell]
    · simp [ell]
      ring
    · simp [ell]
      ring
  have hc : ‖ell i (h6A j : 𝕜) (h6B j)‖ ≤ 2 := by
    have n2 : ‖(2 : 𝕜)‖ = 2 := RCLike.norm_ofNat 2
    have n3 : (1 + -2 : 𝕜) = -1 := by ring
    have n4 : (2 + -1 : 𝕜) = 1 := by ring
    fin_cases j <;> fin_cases i <;> simp [ell, h6A, h6B, n3, n4]
  rw [e, norm_mul]
  gcongr

theorem crit {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hb : UB 𝕜 (Fin 4 → X)) (G : Fin 4 → ℕ → X) (K : ℝ) (hK : 1 ≤ K)
    (hG : ∀ j, UC 𝕜 (norm : X → ℝ) (G j) K) (hn : ∀ j k, 1 ≤ K * ‖G j k‖ ∧ ‖G j k‖ ≤ K)
    (w : Fin 4 → ℕ → ℝ) (hw0 : ∀ k, w 0 k = 1) (hpos : ∀ j k, 0 < w j k)
    (hw : ∀ k, w 1 k ≤ 1 ∧ w 2 k ≤ w 1 k ∧ w 3 k ≤ w 2 k) (hs : ∀ k, w 1 k ≤ 1 / 32) :
    ∃ (C : ℝ) (c : ℕ → Fin 4), 0 < C ∧ (∀ k, c k ≠ 0) ∧ ∀ (j : Fin 4) (v : ℕ →₀ 𝕜),
      (∀ k ∈ v.support, c k = j) → ∀ (m : ℝ), 0 ≤ m →
      (∀ k ∈ v.support, m ≤ w 1 k ^ 2 * w j k) →
      m * ‖LC (G j) v‖ ≤
        C * ∑ i ∈ Finset.univ.erase j, ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ := by
  classical
  have hK0 : 0 < K := by linarith
  have hGp : ∀ j k, 0 < ‖G j k‖ := by
    intro j k
    have := (hn j k).1
    by_contra h
    have h2 : ‖G j k‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h2, mul_zero] at this
    linarith
  let y : Fin 4 → ℕ → X := fun j k => ((‖G j k‖⁻¹ : ℝ) : 𝕜) • G j k
  have hyn : ∀ j k, ‖y j k‖ = 1 := by
    intro j k
    simp only [y, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (hGp j k).ne'
  have hyu : ∀ (j : Fin 4) (s : Finset ℕ) (f g : ℕ → 𝕜),
      (∀ i ∈ s, ‖f i‖ ≤ ‖g i‖) → ‖∑ i ∈ s, f i • y j i‖ ≤ K * ‖∑ i ∈ s, g i • y j i‖ := by
    intro j s f g h
    simp only [y, smul_smul]
    refine h6_uc (G j) K (hG j) s _ _ fun i hi => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h i hi) (norm_nonneg _)
  obtain ⟨C, α, β, γ, δ, h1, h2⟩ := ktj
    (fun p : Fin 4 × ℕ => (Pi.single p.1 (y p.1 p.2) : Fin 4 → X)) K (h6_uncond y K hK hyu)
    (fun p => by rw [Pi.norm_single]; exact hyn _ _) w hw0 hpos hw hb
  let o : Fin 4 → ℕ → 𝕜 := fun j k => ell j (α k * h6A j + β k * h6B j) (γ k * h6A j + δ k * h6B j)
  have hc : ∀ k, ∃ j : Fin 4, j ≠ 0 ∧ w 1 k ^ 2 ≤ ‖o j k‖ := by
    intro k
    by_contra! hno
    have o1 := hno 1 (by decide)
    have o2 := hno 2 (by decide)
    have o3 := hno 3 (by decide)
    have p1 : o 1 k = γ k := by
      change γ k * 1 + δ k * 0 = _
      ring
    have p2 : o 2 k = α k - β k + γ k - δ k := by
      change (α k * 1 + β k * (-1)) + (γ k * 1 + δ k * (-1)) = _
      ring
    have p3 : o 3 k = 2 * α k - β k + 4 * γ k - 2 * δ k := by
      change (α k * 2 + β k * (-1)) + 2 * (γ k * 2 + δ k * (-1)) = _
      ring
    rw [p1] at o1
    rw [p2] at o2
    rw [p3] at o3
    exact h6_num (α k) (β k) (γ k) (δ k) (w 1 k) (hpos 1 k) (hs k) (h1 k) o1 o2 o3
  choose c hc0 hc1 using hc
  refine ⟨K * K * ((|C| + 1) * (K * (2 * K))), c, by positivity, hc0, ?_⟩
  intro j v hv m hm hmw
  have h3 := h2 v.support (fun k => h6A j * v k) (fun k => h6B j * v k) j
  simp only [h6_one] at h3
  have h4 : ∀ k, ell j (α k * (h6A j * v k) + β k * (h6B j * v k))
      (γ k * (h6A j * v k) + δ k * (h6B j * v k)) = o j k * v k := by
    intro k
    simp only [o]
    fin_cases j <;> simp [ell, h6A, h6B] <;> ring
  simp only [h4] at h3
  -- output
  have h5 : m * ‖LC (G j) v‖ ≤
      K * (K * ‖∑ k ∈ v.support, ((w j k : 𝕜) * (o j k * v k)) • y j k‖) := by
    have e1 : m * ‖LC (G j) v‖ = ‖∑ k ∈ v.support, ((m : 𝕜) * v k) • G j k‖ := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [mul_smul, ← Finset.smul_sum]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hm]
    have e2 : K * ‖∑ k ∈ v.support, ((w j k : 𝕜) * (o j k * v k)) • y j k‖ =
        ‖∑ k ∈ v.support, ((K : 𝕜) * (((w j k : 𝕜) * (o j k * v k)) *
          ((‖G j k‖⁻¹ : ℝ) : 𝕜))) • G j k‖ := by
      simp only [y, smul_smul]
      simp only [mul_smul (K : 𝕜), ← Finset.smul_sum]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hK0]
    rw [e1, e2]
    refine h6_uc (G j) K (hG j) _ _ _ fun k hk => ?_
    have a1 : w 1 k ^ 2 ≤ ‖o j k‖ := by
      have := hc1 k
      rwa [hv k hk] at this
    have a2 := hmw k hk
    have a3 : 1 ≤ K * ‖G j k‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hGp j k), one_mul]
      exact (hn j k).2
    have a4 := hpos j k
    simp only [norm_mul, RCLike.norm_ofReal, abs_inv, abs_norm]
    rw [abs_of_nonneg hm, abs_of_pos hK0, abs_of_pos a4]
    calc m * ‖v k‖ ≤ (‖o j k‖ * w j k) * ‖v k‖ := by
          have : w 1 k ^ 2 * w j k ≤ ‖o j k‖ * w j k := by gcongr
          have := a2.trans this
          gcongr
      _ = 1 * ((‖o j k‖ * w j k) * ‖v k‖) := by ring
      _ ≤ (K * ‖G j k‖⁻¹) * ((‖o j k‖ * w j k) * ‖v k‖) := by gcongr
      _ = _ := by ring
  -- inputs
  have h6 : ∀ i, ‖∑ k ∈ v.support, ((w i k : 𝕜) * ell i (h6A j * v k) (h6B j * v k)) • y i k‖ ≤
      K * (2 * K * ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖) := by
    intro i
    have e2 : 2 * K * ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ =
        ‖∑ k ∈ v.support, (((2 * K : ℝ) : 𝕜) * ((w i k : 𝕜) * v k)) • G i k‖ := by
      simp only [mul_smul ((2 * K : ℝ) : 𝕜), ← Finset.smul_sum]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rw [e2]
    simp only [y, smul_smul]
    refine h6_uc (G i) K (hG i) _ _ _ fun k _ => ?_
    have a1 := h6_two i j (v k)
    have a3 : ‖G i k‖⁻¹ ≤ K := by
      rw [inv_le_iff_one_le_mul₀ (hGp i k)]
      exact (hn i k).1
    have a4 := hpos i k
    simp only [norm_mul, RCLike.norm_ofReal, abs_inv, abs_norm]
    rw [abs_of_pos a4, abs_mul, abs_of_pos hK0, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc w i k * ‖ell i (h6A j * v k) (h6B j * v k)‖ * ‖G i k‖⁻¹ ≤ w i k * (2 * ‖v k‖) * K := by
          gcongr
      _ = _ := by ring
  have h7 : ∑ i : Fin 4, ‖∑ k ∈ v.support,
        ((w i k : 𝕜) * ell i (h6A j * v k) (h6B j * v k)) • y i k‖ ≤
      ∑ i ∈ Finset.univ.erase j, K * (2 * K * ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have e0 : ‖∑ k ∈ v.support, ((w j k : 𝕜) * ell j (h6A j * v k) (h6B j * v k)) • y j k‖ = 0 := by
      simp only [h6_kill, mul_zero, zero_smul, Finset.sum_const_zero, norm_zero]
    rw [e0, zero_add]
    exact Finset.sum_le_sum fun i _ => h6 i
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h7
  set I := ∑ i ∈ Finset.univ.erase j, ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ with hI
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h8 : ‖∑ k ∈ v.support, ((w j k : 𝕜) * (o j k * v k)) • y j k‖ ≤
      (|C| + 1) * (K * (2 * K * I)) := by
    refine h3.trans ?_
    refine (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith : |C| ≤ |C| + 1))
      (Finset.sum_nonneg fun i _ => norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  calc _ ≤ _ := h5
    _ ≤ K * (K * ((|C| + 1) * (K * (2 * K * I)))) := by gcongr
    _ = _ := by ring




theorem kt_idx (q : ℕ → ℕ) (hq : StrictMono q) (h0 : q 0 = 0) :
    ∃ c : ℕ → ℕ, ∀ k, q (c k) ≤ k ∧ k < q (c k + 1) := by
  have h : ∀ k, ∃ m, q m ≤ k ∧ k < q (m + 1) := by
    intro k
    have hex : ∃ m, k < q (m + 1) := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hq.id_le (k + 1))⟩
    classical
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, h0]; exact Nat.zero_le _
    · have := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
      rw [Nat.sub_add_cancel h] at this
      exact not_lt.mp this
  choose c hc using h
  exact ⟨c, hc⟩

theorem kt_uniq {q : ℕ → ℕ} (hq : StrictMono q) {a b k : ℕ} (ha : q a ≤ k ∧ k < q (a + 1))
    (hb : q b ≤ k ∧ k < q (b + 1)) : a = b := by
  have h1 : a < b + 1 := hq.lt_iff_lt.mp (ha.1.trans_lt hb.2)
  have h2 : b < a + 1 := hq.lt_iff_lt.mp (hb.1.trans_lt ha.2)
  omega

theorem kt_step {𝕜 : Type} [RCLike 𝕜] (q : ℕ → ℕ) (P : (ℕ →₀ 𝕜) → Prop) (p : ℕ)
    (H : ∀ σ : ℕ → ℕ, (∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) →
      ∃ t : ℕ →₀ 𝕜, P (t.mapDomain σ)) :
    ∃ R : ℕ, 0 < R ∧ ∀ σ : ℕ → ℕ, (∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) →
      ∃ t : ℕ →₀ 𝕜, (∀ i ∈ t.support, i < R) ∧ P (t.mapDomain σ) := by
  by_contra! hcon
  choose s hs1 hs2 using fun R : ℕ => hcon (R + 1) (Nat.succ_pos R)
  have h1 : ∀ i, ∃ a ∈ Set.Ico (q (p + i)) (q (p + i + 1)),
      ∀ᶠ R in (hyperfilter ℕ : Filter ℕ), s R i = a := by
    intro i
    refine (Ultrafilter.eventually_exists_mem_iff (Set.finite_Ico _ _)).mp ?_
    exact Filter.Eventually.of_forall fun R => ⟨s R i, hs1 R i, rfl⟩
  choose σ hσ1 hσ2 using h1
  obtain ⟨t, ht⟩ := H σ fun i => hσ1 i
  have e1 : ∀ᶠ R in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ t.support, s R i = σ i :=
    (Filter.eventually_all_finset t.support).mpr fun i _ => hσ2 i
  have e2 : ∀ᶠ R in (hyperfilter ℕ : Filter ℕ), t.support.sup id ≤ R := by
    refine hyperfilter_le_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    exact eventually_ge_atTop _
  obtain ⟨R, h2, h3⟩ := (e1.and e2).exists
  refine hs2 R t (fun i hi => ?_) ?_
  · exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans h3)
  · rwa [Finsupp.mapDomain_congr h2]

theorem kt_merge {𝕜 : Type} [RCLike 𝕜] (q : ℕ → ℕ) (P : ℕ → (ℕ →₀ 𝕜) → Prop)
    (H : ∀ (r p : ℕ) (σ : ℕ → ℕ), (∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) →
      ∃ t : ℕ →₀ 𝕜, P r (t.mapDomain σ)) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ρ 0 = 0 ∧ ∀ (r : ℕ) (s : ℕ → ℕ),
      (∀ m, q m ≤ s m ∧ s m < q (m + 1)) →
      ∃ v : ℕ →₀ 𝕜, P r v ∧ ∀ k ∈ v.support, ∃ m, ρ r ≤ m ∧ m < ρ (r + 1) ∧ k = s m := by
  choose R hR1 hR2 using fun r p => kt_step q (P r) p (H r p)
  let ρ : ℕ → ℕ := fun n => Nat.rec 0 (fun r p => p + R r p) n
  have hρ : ∀ r, ρ (r + 1) = ρ r + R r (ρ r) := fun r => rfl
  refine ⟨ρ, strictMono_nat_of_lt_succ fun r => ?_, rfl, fun r s hs => ?_⟩
  · rw [hρ]; exact Nat.lt_add_of_pos_right (hR1 _ _)
  · obtain ⟨t, ht1, ht2⟩ := hR2 r (ρ r) (fun i => s (ρ r + i)) fun i => hs _
    refine ⟨_, ht2, fun k hk => ?_⟩
    classical
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
    exact ⟨ρ r + i, Nat.le_add_right _ _, by rw [hρ]; exact Nat.add_lt_add_left (ht1 i hi) _, rfl⟩

/-- pigeonhole on the three levels -/
theorem kt_pigeon {𝕜 : Type} [RCLike 𝕜] (q ρ2 ρ3 : ℕ → ℕ) (hq : StrictMono q)
    (P1 P2 P3 : ℕ → (ℕ →₀ 𝕜) → Prop)
    (H1 : ∀ m, ∃ v : ℕ →₀ 𝕜, P1 m v ∧ ∀ k ∈ v.support, q m ≤ k ∧ k < q (m + 1))
    (H2 : ∀ (r : ℕ) (s : ℕ → ℕ), (∀ m, q m ≤ s m ∧ s m < q (m + 1)) →
      ∃ v : ℕ →₀ 𝕜, P2 r v ∧ ∀ k ∈ v.support, ∃ m, ρ2 r ≤ m ∧ m < ρ2 (r + 1) ∧ k = s m)
    (H3 : ∀ (T : ℕ) (s : ℕ → ℕ), (∀ r, q (ρ2 r) ≤ s r ∧ s r < q (ρ2 (r + 1))) →
      ∃ v : ℕ →₀ 𝕜, P3 T v ∧ ∀ k ∈ v.support, ∃ r, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ k = s r)
    (hρ2 : StrictMono ρ2)
    (c : ℕ → Fin 4) (a b d : Fin 4) (hc : ∀ k, c k = a ∨ c k = b ∨ c k = d) (T : ℕ) :
    (∃ m r v, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ ρ2 r ≤ m ∧ m < ρ2 (r + 1) ∧ P1 m v ∧
      (∀ k ∈ v.support, q m ≤ k ∧ k < q (m + 1)) ∧ ∀ k ∈ v.support, c k = a) ∨
    (∃ r v, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ P2 r v ∧ (∃ s : ℕ → ℕ, (∀ m, q m ≤ s m ∧ s m < q (m + 1)) ∧
      ∀ k ∈ v.support, ∃ m, ρ2 r ≤ m ∧ m < ρ2 (r + 1) ∧ k = s m) ∧ ∀ k ∈ v.support, c k = b) ∨
    (∃ v, P3 T v ∧ (∃ s : ℕ → ℕ, (∀ r, q (ρ2 r) ≤ s r ∧ s r < q (ρ2 (r + 1))) ∧
      ∀ k ∈ v.support, ∃ r, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ k = s r) ∧ ∀ k ∈ v.support, c k = d) := by
  by_cases h1 : ∃ m r, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ ρ2 r ≤ m ∧ m < ρ2 (r + 1) ∧
      ∀ k, q m ≤ k → k < q (m + 1) → c k = a
  · obtain ⟨m, r, a1, a2, a3, a4, a5⟩ := h1
    obtain ⟨v, b1, b2⟩ := H1 m
    exact Or.inl ⟨m, r, v, a1, a2, a3, a4, b1, b2, fun k hk => a5 k (b2 k hk).1 (b2 k hk).2⟩
  right
  have h1' : ∀ m, ∃ k, q m ≤ k ∧ k < q (m + 1) ∧ ∀ r, ρ3 T ≤ r → r < ρ3 (T + 1) → ρ2 r ≤ m →
      m < ρ2 (r + 1) → c k ≠ a := by
    intro m
    by_cases h : ∃ r, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ ρ2 r ≤ m ∧ m < ρ2 (r + 1)
    · obtain ⟨r, a1, a2, a3, a4⟩ := h
      by_contra! hno
      refine h1 ⟨m, r, a1, a2, a3, a4, fun k hk1 hk2 => ?_⟩
      obtain ⟨_, _, _, _, _, h⟩ := hno k hk1 hk2
      exact h
    · exact ⟨q m, le_rfl, hq (Nat.lt_succ_self m), fun r a1 a2 a3 a4 => absurd ⟨r, a1, a2, a3, a4⟩ h⟩
  choose s hs1 hs2 hs3 using h1'
  by_cases h2 : ∃ r, ρ3 T ≤ r ∧ r < ρ3 (T + 1) ∧ ∀ m, ρ2 r ≤ m → m < ρ2 (r + 1) → c (s m) = b
  · obtain ⟨r, a1, a2, a3⟩ := h2
    obtain ⟨v, b1, b2⟩ := H2 r s fun m => ⟨hs1 m, hs2 m⟩
    refine Or.inl ⟨r, v, a1, a2, b1, ⟨s, fun m => ⟨hs1 m, hs2 m⟩, b2⟩, fun k hk => ?_⟩
    obtain ⟨m, c1, c2, rfl⟩ := b2 k hk
    exact a3 m c1 c2
  right
  have h2' : ∀ r, ∃ m, ρ2 r ≤ m ∧ m < ρ2 (r + 1) ∧ (ρ3 T ≤ r → r < ρ3 (T + 1) → c (s m) ≠ b) := by
    intro r
    by_cases h : ρ3 T ≤ r ∧ r < ρ3 (T + 1)
    · by_contra! hno
      exact h2 ⟨r, h.1, h.2, fun m c1 c2 => (hno m c1 c2).2.2⟩
    · exact ⟨ρ2 r, le_rfl, hρ2 (Nat.lt_succ_self r), fun a1 a2 => absurd ⟨a1, a2⟩ h⟩
  choose u hu1 hu2 hu3 using h2'
  have hsu : ∀ r, q (ρ2 r) ≤ s (u r) ∧ s (u r) < q (ρ2 (r + 1)) := fun r =>
    ⟨(hq.monotone (hu1 r)).trans (hs1 _), (hs2 _).trans_le (hq.monotone (hu2 r))⟩
  obtain ⟨v, b1, b2⟩ := H3 T (fun r => s (u r)) hsu
  refine ⟨v, b1, ⟨_, hsu, b2⟩, fun k hk => ?_⟩
  obtain ⟨r, c1, c2, rfl⟩ := b2 k hk
  rcases hc (s (u r)) with h | h | h
  · exact absurd h (hs3 _ r c1 c2 (hu1 r) (hu2 r))
  · exact absurd h (hu3 r c1 c2)
  · exact h



section kt
variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem kt_zero {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) : S 0 = 0 := by
  have h := hS.smul 0 0
  simpa using h

theorem kt_nonneg {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜) : 0 ≤ S t := by
  have h := hS.mono 0 t (by simp)
  rwa [kt_zero hS] at h

theorem kt_coord {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜) (i : ℕ) : ‖t i‖ ≤ S t := by
  classical
  have h1 : S (Finsupp.single i (t i)) = ‖t i‖ := by
    have : Finsupp.single i (t i) = t i • Finsupp.single i (1 : 𝕜) := by simp
    rw [this, hS.smul, hS.one, mul_one]
  rw [← h1]
  refine hS.mono _ _ fun j => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne' h]

theorem kt_pos {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) {t : ℕ →₀ 𝕜} (h : t ≠ 0) : 0 < S t := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
  exact (norm_pos_iff.mpr (by simpa using hi)).trans_le (kt_coord hS t i)

theorem kt_term (F : ℕ → X) (K : ℝ) (hF : UC 𝕜 (norm : X → ℝ) F K) (v : ℕ →₀ 𝕜) (w : ℕ → ℝ) (W : ℝ)
    (hw : ∀ k ∈ v.support, 0 ≤ w k ∧ w k ≤ W) (hW : 0 ≤ W) :
    ‖∑ k ∈ v.support, ((w k : 𝕜) * v k) • F k‖ ≤ K * (W * ‖LC F v‖) := by
  classical
  let s : ℕ →₀ 𝕜 := Finsupp.onFinset v.support (fun k => (w k : 𝕜) * v k) (by
    intro k hk
    rw [Finsupp.mem_support_iff]
    exact right_ne_zero_of_mul hk)
  have e1 : ∑ k ∈ v.support, ((w k : 𝕜) * v k) • F k = LC F s := by
    rw [LC, Finsupp.linearCombination_apply, Finsupp.onFinset_sum]
    intro a; simp
  have e2 : W * ‖LC F v‖ = ‖LC F ((W : 𝕜) • v)‖ := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hW]
  rw [e1, e2]
  refine hF _ _ fun k => ?_
  simp only [s, Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul, norm_mul,
    RCLike.norm_ofReal]
  by_cases hk : k ∈ v.support
  · have := hw k hk
    rw [abs_of_nonneg this.1, abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_right this.2 (norm_nonneg _)
  · rw [Finsupp.notMem_support_iff.mp hk]; simp

theorem kt_sum {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (F : ℕ → X) (K : ℝ) (hF : ∀ k, ‖F k‖ ≤ K)
    (hK : 0 ≤ K) (v : ℕ →₀ 𝕜) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (h : ∑ k ∈ v.support, w k ≤ 1) :
    ‖∑ k ∈ v.support, ((w k : 𝕜) * v k) • F k‖ ≤ K * S v := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ k ∈ v.support, ‖((w k : 𝕜) * v k) • F k‖ ≤ w k * (K * S v) := by
    intro k _
    rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw k)
    rw [mul_comm]
    exact mul_le_mul (hF k) (kt_coord hS v k) (norm_nonneg _) hK
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg hK (kt_nonneg hS v)) h

/-- small weights -/
noncomputable def om (n : ℕ) : ℝ := (1 / 2) ^ (n + 5)

theorem om_pos (n : ℕ) : 0 < om n := by unfold om; positivity

theorem om_anti {m n : ℕ} (h : m ≤ n) : om n ≤ om m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem om_le (n : ℕ) : om n ≤ 1 / 32 :=
  (om_anti (Nat.zero_le n)).trans (by unfold om; norm_num)

theorem om_sum (s : Finset ℕ) (c : ℕ → ℕ) (hc : Set.InjOn c s) : ∑ k ∈ s, om (c k) ≤ 1 := by
  classical
  rw [← Finset.sum_image (f := om) (s := s) (g := c) hc]
  have h1 : Summable fun n : ℕ => om n := by
    unfold om
    simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine (h1.sum_le_tsum _ fun n _ => (om_pos n).le).trans ?_
  unfold om
  simp_rw [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem om_lim (B : ℝ) : ∃ T : ℕ, B * om T < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : om n * 2 ^ n ≤ 1 := by
    unfold om
    rw [pow_add, mul_right_comm, ← mul_pow]
    norm_num
  have h3 := om_pos n
  nlinarith

theorem kt_fin_down [CompleteSpace X] (hb : UB 𝕜 (Fin 4 → X)) (S : (ℕ →₀ 𝕜) → ℝ) (hS : SNorm S)
    (F : Fin 4 → ℕ → X) (K : ℝ) (hK : 1 ≤ K) (hU : ∀ j, UC 𝕜 (norm : X → ℝ) (F j) K)
    (hn : ∀ j k, 1 ≤ K * ‖F j k‖ ∧ ‖F j k‖ ≤ K) (c1 d2 d3 : ℕ → ℕ) (hd2 : ∀ n, d2 n ≤ n)
    (hd3 : ∀ n, d3 n ≤ n)
    (h1 : ∀ m (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, c1 k = m) →
      S v ≤ K * ‖LC (F 1) v‖ ∧ ‖LC (F 1) v‖ ≤ K * S v)
    (h2 : ∀ m (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, d2 (c1 k) = m) →
      S v ≤ K * ‖LC (F 2) v‖ ∧ ‖LC (F 2) v‖ ≤ K * S v)
    (h3 : ∀ m (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, d3 (d2 (c1 k)) = m) →
      S v ≤ K * ‖LC (F 3) v‖ ∧ ‖LC (F 3) v‖ ≤ K * S v)
    (hpig : ∀ c : ℕ → Fin 4, (∀ k, c k ≠ 0) → ∀ T,
      (∃ (m : ℕ) (v : ℕ →₀ 𝕜), v ≠ 0 ∧ d3 (d2 m) = T ∧ (∀ k ∈ v.support, c1 k = m) ∧
        (∀ k ∈ v.support, c k = 1) ∧ ‖LC (F 0) v‖ ≤ om m ^ 10 * S v) ∨
      (∃ (r : ℕ) (v : ℕ →₀ 𝕜), v ≠ 0 ∧ d3 r = T ∧ (∀ k ∈ v.support, d2 (c1 k) = r) ∧
        (∀ k ∈ v.support, c k = 2) ∧ ‖LC (F 0) v‖ ≤ om r ^ 10 * S v ∧
        ‖LC (F 1) v‖ ≤ om r ^ 10 * S v) ∨
      (∃ (v : ℕ →₀ 𝕜), v ≠ 0 ∧ (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) ∧
        (∀ k ∈ v.support, c k = 3) ∧ ‖LC (F 0) v‖ ≤ om T ^ 10 * S v ∧
        ‖LC (F 1) v‖ ≤ om T ^ 10 * S v ∧ ‖LC (F 2) v‖ ≤ om T ^ 10 * S v)) : False := by
  let e : ℕ → ℝ := fun k => om (d3 (d2 (c1 k)))
  have he0 : ∀ k, 0 < e k := fun k => om_pos _
  have he1 : ∀ k, e k ≤ 1 / 32 := fun k => om_le _
  have he2 : ∀ k, e k ≤ 1 := fun k => (he1 k).trans (by norm_num)
  let w : Fin 4 → ℕ → ℝ := ![fun _ => 1, e, fun k => e k ^ 4, fun k => e k ^ 7]
  obtain ⟨C, c, hC, hc0, hc⟩ := crit hb F K hK hU hn w (fun k => rfl)
    (by
      intro j k
      fin_cases j
      · exact zero_lt_one
      · exact he0 k
      · exact pow_pos (he0 k) 4
      · exact pow_pos (he0 k) 7)
    (fun k => ⟨he2 k, pow_le_of_le_one (he0 k).le (he2 k) (by norm_num),
      pow_le_pow_of_le_one (he0 k).le (he2 k) (by norm_num)⟩) he1
  obtain ⟨T, hT⟩ := om_lim (4 * C * K ^ 3)
  have hK0 : 0 < K := by linarith
  have ho := om_pos T
  have ho1 : om T ≤ 1 := (om_le T).trans (by norm_num)
  have fin : ∀ (j : Fin 4) (v : ℕ →₀ 𝕜) (p : ℕ), v ≠ 0 →
      (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) → (∀ k ∈ v.support, c k = j) →
      (∀ k ∈ v.support, om T ^ p ≤ w 1 k ^ 2 * w j k) → S v ≤ K * ‖LC (F j) v‖ →
      (∀ i, i ≠ j → ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • F i k‖ ≤
        K ^ 2 * om T ^ (p + 1) * S v) → False := by
    intro j v p hv hvT hvc hm hlow hup
    have hs := kt_pos hS hv
    have a1 := hc j v hvc (om T ^ p) (by positivity) hm
    have a2 : ∑ i ∈ Finset.univ.erase j, ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • F i k‖ ≤
        4 * (K ^ 2 * om T ^ (p + 1) * S v) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => hup i (Finset.ne_of_mem_erase hi)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hs.le)
      have : (Finset.univ.erase j).card ≤ 4 := (Finset.card_erase_le).trans (by simp)
      exact_mod_cast this
    have a3 : om T ^ p * S v ≤ K * (C * (4 * (K ^ 2 * om T ^ (p + 1) * S v))) := by
      calc om T ^ p * S v ≤ om T ^ p * (K * ‖LC (F j) v‖) :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = K * (om T ^ p * ‖LC (F j) v‖) := by ring
        _ ≤ K * (C * (4 * (K ^ 2 * om T ^ (p + 1) * S v))) := by
          refine mul_le_mul_of_nonneg_left (a1.trans ?_) hK0.le
          exact mul_le_mul_of_nonneg_left a2 hC.le
    have a4 : K * (C * (4 * (K ^ 2 * om T ^ (p + 1) * S v))) =
        (4 * C * K ^ 3 * om T) * (om T ^ p * S v) := by ring
    rw [a4] at a3
    have a5 : 0 < om T ^ p * S v := mul_pos (by positivity) hs
    nlinarith
  have term : ∀ (i : Fin 4) (v : ℕ →₀ 𝕜) (W a : ℝ), 0 ≤ W →
      (∀ k ∈ v.support, 0 ≤ w i k ∧ w i k ≤ W) → ‖LC (F i) v‖ ≤ a → 
      ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • F i k‖ ≤ K * (W * a) := by
    intro i v W a hW hw ha
    refine (kt_term (F i) K (hU i) v (w i) W hw hW).trans ?_
    gcongr
  have ew : ∀ (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) → ∀ k ∈ v.support, e k = om T :=
    fun v hv k hk => by simp only [e, hv k hk]
  have w0 : ∀ v : ℕ →₀ 𝕜, ∀ k ∈ v.support, 0 ≤ w 0 k ∧ w 0 k ≤ 1 := fun v k _ => by
    constructor
    · exact zero_le_one
    · exact le_rfl
  have w1 : ∀ v : ℕ →₀ 𝕜, (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) →
      ∀ k ∈ v.support, 0 ≤ w 1 k ∧ w 1 k ≤ om T := fun v hv k hk =>
    ⟨(he0 k).le, (ew v hv k hk).le⟩
  have w2 : ∀ v : ℕ →₀ 𝕜, (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) →
      ∀ k ∈ v.support, 0 ≤ w 2 k ∧ w 2 k ≤ om T ^ 4 := fun v hv k hk =>
    ⟨(pow_pos (he0 k) 4).le, by change e k ^ 4 ≤ _; rw [ew v hv k hk]⟩
  have w3 : ∀ v : ℕ →₀ 𝕜, (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) →
      ∀ k ∈ v.support, 0 ≤ w 3 k ∧ w 3 k ≤ om T ^ 7 := fun v hv k hk =>
    ⟨(pow_pos (he0 k) 7).le, by change e k ^ 7 ≤ _; rw [ew v hv k hk]⟩
  have small : ∀ (i : Fin 4) (n : ℕ) (v : ℕ →₀ 𝕜), T ≤ n → ‖LC (F i) v‖ ≤ om n ^ 10 * S v →
      ‖LC (F i) v‖ ≤ om T ^ 10 * S v := by
    intro i n v hTn h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (kt_nonneg hS v))
    exact pow_le_pow_left₀ (om_pos n).le (om_anti hTn) 10
  have cmp : ∀ (v : ℕ →₀ 𝕜) (W a b : ℝ) (p : ℕ), W * a ≤ b → b ≤ K * om T ^ p → 
      K * (W * (a * S v)) ≤ K ^ 2 * om T ^ p * S v := by
    intro v W a b p h1 h2
    have hs := kt_nonneg hS v
    calc K * (W * (a * S v)) = K * ((W * a) * S v) := by ring
      _ ≤ K * ((K * om T ^ p) * S v) := 
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1.trans h2) hs) hK0.le
      _ = _ := by ring
  have pw : ∀ p q : ℕ, p ≤ q → om T ^ q ≤ K * om T ^ p := by
    intro p q h
    have h5 := pow_le_pow_of_le_one ho.le ho1 h
    have h6 : 0 < om T ^ p := by positivity
    nlinarith
  rcases hpig c hc0 T with ⟨m, v, hv, hT1, hvm, hvc, hs0⟩ | ⟨r, v, hv, hT1, hvm, hvc, hs0, hs1⟩ |
    ⟨v, hv, hvT, hvc, hs0, hs1, hs2⟩
  · have hTm : T ≤ m := by rw [← hT1]; exact (hd3 _).trans (hd2 _)
    have hvT : ∀ k ∈ v.support, d3 (d2 (c1 k)) = T := fun k hk => by rw [hvm k hk, hT1]
    have k0 := small 0 m v hTm hs0
    have k2 := (h2 (d2 m) v fun k hk => by rw [hvm k hk]).2
    have k3 := (h3 T v hvT).2
    refine fin 1 v 3 hv hvT hvc (fun k hk => ?_) (h1 m v hvm).1 ?_
    · change _ ≤ e k ^ 2 * e k
      rw [ew v hvT k hk]; exact (by ring : om T ^ 3 = om T ^ 2 * om T).le
    · intro i hi
      fin_cases i
      · exact (term 0 v 1 _ zero_le_one (w0 v) k0).trans (cmp v _ _ _ 4 (one_mul _).le (pw 4 10 (by norm_num)))
      · exact absurd rfl hi
      · exact (term 2 v _ _ (by positivity) (w2 v hvT) k2).trans (cmp v _ _ _ 4 le_rfl (by rw [mul_comm]))
      · refine (term 3 v _ _ (by positivity) (w3 v hvT) k3).trans (cmp v _ _ _ 4 le_rfl ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ho.le ho1 (by norm_num)) hK0.le
  · have hTm : T ≤ r := by rw [← hT1]; exact hd3 _
    have hvT : ∀ k ∈ v.support, d3 (d2 (c1 k)) = T := fun k hk => by rw [hvm k hk, hT1]
    have k0 := small 0 r v hTm hs0
    have k1 := small 1 r v hTm hs1
    have k3 := (h3 T v hvT).2
    refine fin 2 v 6 hv hvT hvc (fun k hk => ?_) (h2 r v hvm).1 ?_
    · change _ ≤ e k ^ 2 * e k ^ 4
      rw [ew v hvT k hk]; exact (by ring : om T ^ 6 = om T ^ 2 * om T ^ 4).le
    · intro i hi
      fin_cases i
      · exact (term 0 v 1 _ zero_le_one (w0 v) k0).trans (cmp v _ _ _ 7 (one_mul _).le (pw 7 10 (by norm_num)))
      · refine (term 1 v _ _ ho.le (w1 v hvT) k1).trans (cmp v _ _ _ 7 ?_ (pw 7 10 (by norm_num)))
        exact mul_le_of_le_one_left (by positivity) ho1
      · exact absurd rfl hi
      · exact (term 3 v _ _ (by positivity) (w3 v hvT) k3).trans (cmp v _ _ _ 7 le_rfl (by rw [mul_comm]))
  · refine fin 3 v 9 hv hvT hvc (fun k hk => ?_) (h3 T v hvT).1 ?_
    · change _ ≤ e k ^ 2 * e k ^ 7
      rw [ew v hvT k hk]; exact (by ring : om T ^ 9 = om T ^ 2 * om T ^ 7).le
    · intro i hi
      fin_cases i
      · exact (term 0 v 1 _ zero_le_one (w0 v) hs0).trans (cmp v _ _ _ 10 (one_mul _).le (pw 10 10 le_rfl))
      · refine (term 1 v _ _ ho.le (w1 v hvT) hs1).trans (cmp v _ _ _ 10 ?_ (pw 10 10 le_rfl))
        exact mul_le_of_le_one_left (by positivity) ho1
      · refine (term 2 v _ _ (by positivity) (w2 v hvT) hs2).trans (cmp v _ _ _ 10 ?_ (pw 10 10 le_rfl))
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ho.le ho1)
      · exact absurd rfl hi
theorem kt_fin_up [CompleteSpace X] (hb : UB 𝕜 (Fin 4 → X)) (S : (ℕ →₀ 𝕜) → ℝ) (hS : SNorm S)
    (F : Fin 4 → ℕ → X) (K : ℝ) (hK : 1 ≤ K) (hU : ∀ j, UC 𝕜 (norm : X → ℝ) (F j) K)
    (hn : ∀ j k, 1 ≤ K * ‖F j k‖ ∧ ‖F j k‖ ≤ K) (c1 d2 d3 : ℕ → ℕ) (hd2 : ∀ n, d2 n ≤ n)
    (hd3 : ∀ n, d3 n ≤ n)
    (h1 : ∀ m (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, c1 k = m) → ‖LC (F 1) v‖ ≤ K * S v)
    (h2 : ∀ m (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, d2 (c1 k) = m) → ‖LC (F 2) v‖ ≤ K * S v)
    (h3 : ∀ m (v : ℕ →₀ 𝕜), (∀ k ∈ v.support, d3 (d2 (c1 k)) = m) → ‖LC (F 3) v‖ ≤ K * S v)
    (hpig : ∀ c : ℕ → Fin 4, (∀ k, c k ≠ 0) → ∀ T,
      (∃ (m : ℕ) (v : ℕ →₀ 𝕜), v ≠ 0 ∧ d3 (d2 m) = T ∧ (∀ k ∈ v.support, c1 k = m) ∧
        (∀ k ∈ v.support, c k = 3) ∧ ((m : ℝ) + 1) * S v ≤ om m ^ 3 * ‖LC (F 0) v‖) ∨
      (∃ (r : ℕ) (v : ℕ →₀ 𝕜), v ≠ 0 ∧ d3 r = T ∧ (∀ k ∈ v.support, d2 (c1 k) = r) ∧
        Set.InjOn c1 v.support ∧
        (∀ k ∈ v.support, c k = 2) ∧ ((r : ℝ) + 1) * S v ≤ om r ^ 3 * ‖LC (F 1) v‖) ∨
      (∃ (v : ℕ →₀ 𝕜), v ≠ 0 ∧ (∀ k ∈ v.support, d3 (d2 (c1 k)) = T) ∧
        Set.InjOn (fun k => d2 (c1 k)) v.support ∧
        (∀ k ∈ v.support, c k = 1) ∧ ((T : ℝ) + 1) * S v ≤ om T ^ 3 * ‖LC (F 2) v‖)) : False := by
  let w : Fin 4 → ℕ → ℝ := ![fun _ => 1, fun k => om (d3 (d2 (c1 k))), fun k => om (d2 (c1 k)),
    fun k => om (c1 k)]
  let G : Fin 4 → ℕ → X := ![F 3, F 2, F 1, F 0]
  have hw0 : ∀ j k, 0 < w j k := by
    intro j k
    fin_cases j
    · exact zero_lt_one
    · exact om_pos _
    · exact om_pos _
    · exact om_pos _
  have om1 : ∀ n, om n ≤ 1 := fun n => (om_le n).trans (by norm_num)
  have hw1 : ∀ j k, w j k ≤ 1 := by
    intro j k
    fin_cases j
    · exact le_rfl
    · exact om1 _
    · exact om1 _
    · exact om1 _
  obtain ⟨C, c, hC, hc0, hc⟩ := crit hb G K hK (by intro j; fin_cases j <;> exact hU _)
    (by intro j k; fin_cases j <;> exact hn _ k) w (fun k => rfl) hw0
    (fun k => ⟨om1 _, om_anti (hd3 _), om_anti (hd2 _)⟩) (fun k => om_le _)
  have hK0 : 0 < K := by linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (4 * C * K ^ 2)
  have fin : ∀ (j : Fin 4) (v : ℕ →₀ 𝕜) (n : ℕ), v ≠ 0 → T ≤ n → (∀ k ∈ v.support, c k = j) →
      (∀ k ∈ v.support, om n ≤ w 1 k ∧ om n ≤ w j k) →
      ((n : ℝ) + 1) * S v ≤ om n ^ 3 * ‖LC (G j) v‖ →
      (∀ i, i ≠ j → ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ ≤ K ^ 2 * S v) → False := by
    intro j v n hv hTn hvc hm hlow hup
    have hs := kt_pos hS hv
    have ho := om_pos n
    have a1 := hc j v hvc (om n ^ 3) (by positivity) (fun k hk => by
      calc om n ^ 3 = om n ^ 2 * om n := by ring
        _ ≤ w 1 k ^ 2 * w j k := mul_le_mul (pow_le_pow_left₀ ho.le (hm k hk).1 2) (hm k hk).2 ho.le
            (by positivity))
    have a2 : ∑ i ∈ Finset.univ.erase j, ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ ≤
        4 * (K ^ 2 * S v) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => hup i (Finset.ne_of_mem_erase hi)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hs.le)
      have : (Finset.univ.erase j).card ≤ 4 := (Finset.card_erase_le).trans (by simp)
      exact_mod_cast this
    have a3 := hlow.trans (a1.trans (mul_le_mul_of_nonneg_left a2 hC.le))
    have a4 : C * (4 * (K ^ 2 * S v)) = (4 * C * K ^ 2) * S v := by ring
    rw [a4] at a3
    have a5 := le_of_mul_le_mul_right a3 hs
    have a6 : (T : ℝ) ≤ n := by exact_mod_cast hTn
    linarith
  have hGU : ∀ j, UC 𝕜 (norm : X → ℝ) (G j) K := by intro j; fin_cases j <;> exact hU _
  have hGn : ∀ j k, ‖G j k‖ ≤ K := by intro j k; fin_cases j <;> exact (hn _ k).2
  have tA : ∀ (i : Fin 4) (v : ℕ →₀ 𝕜), ‖LC (G i) v‖ ≤ K * S v → 
      ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ ≤ K ^ 2 * S v := by
    intro i v h
    refine (kt_term (G i) K (hGU i) v (w i) 1 (fun k _ => ⟨(hw0 i k).le, hw1 i k⟩)
      zero_le_one).trans ?_
    calc K * (1 * ‖LC (G i) v‖) ≤ K * (1 * (K * S v)) := by gcongr
      _ = _ := by ring
  have tB : ∀ (i : Fin 4) (v : ℕ →₀ 𝕜), ∑ k ∈ v.support, w i k ≤ 1 → 
      ‖∑ k ∈ v.support, ((w i k : 𝕜) * v k) • G i k‖ ≤ K ^ 2 * S v := by
    intro i v h
    refine (kt_sum hS (G i) K (hGn i) hK0.le v (w i) (fun k => (hw0 i k).le) h).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (kt_nonneg hS v)
    nlinarith
  rcases hpig c hc0 T with ⟨m, v, hv, hT1, hvm, hvc, hs0⟩ | ⟨r, v, hv, hT1, hvm, hvi, hvc, hs0⟩ |
    ⟨v, hv, hvT, hvi, hvc, hs0⟩
  · have hTm : T ≤ m := by rw [← hT1]; exact (hd3 _).trans (hd2 _)
    refine fin 3 v m hv hTm hvc (fun k hk => ⟨?_, ?_⟩) hs0 ?_
    · change _ ≤ om (d3 (d2 (c1 k)))
      rw [hvm k hk]; exact om_anti ((hd3 _).trans (hd2 _))
    · change _ ≤ om (c1 k)
      rw [hvm k hk]
    · intro i hi
      fin_cases i
      · exact tA 0 v (h3 T v fun k hk => by rw [hvm k hk, hT1])
      · exact tA 1 v (h2 (d2 m) v fun k hk => by rw [hvm k hk])
      · exact tA 2 v (h1 m v hvm)
      · exact absurd rfl hi
  · have hTm : T ≤ r := by rw [← hT1]; exact hd3 _
    refine fin 2 v r hv hTm hvc (fun k hk => ⟨?_, ?_⟩) hs0 ?_
    · change _ ≤ om (d3 (d2 (c1 k)))
      rw [hvm k hk]; exact om_anti (hd3 _)
    · change _ ≤ om (d2 (c1 k))
      rw [hvm k hk]
    · intro i hi
      fin_cases i
      · exact tA 0 v (h3 T v fun k hk => by rw [hvm k hk, hT1])
      · exact tA 1 v (h2 r v hvm)
      · exact absurd rfl hi
      · exact tB 3 v (om_sum _ c1 hvi)
  · refine fin 1 v T hv le_rfl hvc (fun k hk => ⟨?_, ?_⟩) hs0 ?_
    · change _ ≤ om (d3 (d2 (c1 k)))
      rw [hvT k hk]
    · change _ ≤ om (d3 (d2 (c1 k)))
      rw [hvT k hk]
    · intro i hi
      fin_cases i
      · exact tA 0 v (h3 T v hvT)
      · exact absurd rfl hi
      · exact tB 2 v (om_sum _ (fun k => d2 (c1 k)) hvi)
      · refine tB 3 v (om_sum _ c1 fun a ha b hb h => hvi ha hb ?_)
        simp only [h]
end kt



section kt3
variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- supported on a transversal of the partition `q` -/
def Tr (q : ℕ → ℕ) (v : ℕ →₀ 𝕜) : Prop :=
  ∃ s : ℕ → ℕ, (∀ m, q m ≤ s m ∧ s m < q (m + 1)) ∧ ∀ k ∈ v.support, ∃ m, k = s m

theorem Tr.mono {q ρ : ℕ → ℕ} (hq : StrictMono q) (hq0 : q 0 = 0) (hρ : StrictMono ρ)
    {v : ℕ →₀ 𝕜} (h : Tr (fun r => q (ρ r)) v) : Tr q v := by
  classical
  obtain ⟨s, hs1, hs2⟩ := h
  obtain ⟨c, hc⟩ := kt_idx q hq hq0
  have key : ∀ r m, q m ≤ s r → s r < q (m + 1) → ρ r ≤ m ∧ m < ρ (r + 1) := by
    intro r m h1 h2
    have h3 := hq.lt_iff_lt.mp ((hs1 r).1.trans_lt h2)
    have h4 := hq.lt_iff_lt.mp (h1.trans_lt (hs1 r).2)
    exact ⟨by omega, h4⟩
  refine ⟨fun m => if h : ∃ r, q m ≤ s r ∧ s r < q (m + 1) then s h.choose else q m,
    fun m => ?_, fun k hk => ?_⟩
  · by_cases h : ∃ r, q m ≤ s r ∧ s r < q (m + 1)
    · simp only [dif_pos h]; exact h.choose_spec
    · simp only [dif_neg h]; exact ⟨le_rfl, hq (Nat.lt_succ_self m)⟩
  · obtain ⟨r, rfl⟩ := hs2 k hk
    refine ⟨c (s r), ?_⟩
    have h : ∃ r', q (c (s r)) ≤ s r' ∧ s r' < q (c (s r) + 1) := ⟨r, hc _⟩
    simp only [dif_pos h]
    have h1 := key _ _ h.choose_spec.1 h.choose_spec.2
    have h2 := key _ _ (hc (s r)).1 (hc (s r)).2
    exact congrArg s (kt_uniq hρ h2 h1)

theorem Tr.exists_map {q : ℕ → ℕ} {v : ℕ →₀ 𝕜} (hq : StrictMono q) (h : Tr q v) :
    ∃ (s : ℕ → ℕ) (t : ℕ →₀ 𝕜), StrictMono s ∧ (∀ i, q (0 + i) ≤ s i ∧ s i < q (0 + i + 1)) ∧
      t.mapDomain s = v := by
  obtain ⟨s, hs1, hs2⟩ := h
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun n => (hs1 n).2.trans_le (hs1 (n + 1)).1
  refine ⟨s, v.comapDomain s hs.injective.injOn, hs, fun i => by rw [zero_add]; exact hs1 i, ?_⟩
  refine Finsupp.mapDomain_comapDomain (f := s) hs.injective v ?_
  intro k hk
  obtain ⟨m, rfl⟩ := hs2 k hk
  exact ⟨m, rfl⟩

theorem trans_mono {q : ℕ → ℕ} {p : ℕ} {σ : ℕ → ℕ}
    (hσ : ∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun n => (hσ n).2.trans_le (hσ (n + 1)).1

theorem Tr.of_map {q : ℕ → ℕ} (hq : StrictMono q) {p : ℕ} {σ : ℕ → ℕ}
    (hσ : ∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) (t : ℕ →₀ 𝕜) : Tr q (t.mapDomain σ) := by
  classical
  refine ⟨fun m => if p ≤ m then σ (m - p) else q m, fun m => ?_, fun k hk => ?_⟩
  · by_cases h : p ≤ m
    · simp only [if_pos h]
      have := hσ (m - p)
      rwa [Nat.add_sub_cancel' h] at this
    · simp only [if_neg h]; exact ⟨le_rfl, hq (Nat.lt_succ_self m)⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
    exact ⟨p + i, by simp⟩

theorem lc_map (F : ℕ → X) (σ : ℕ → ℕ) (t : ℕ →₀ 𝕜) : LC F (t.mapDomain σ) = LC (F ∘ σ) t :=
  Finsupp.linearCombination_mapDomain _ _ _

/-- the rows of one provider -/
structure Row (S : (ℕ →₀ 𝕜) → ℝ) (K : ℝ) (q : ℕ → ℕ) (F : ℕ → X) : Prop where
  uc : UC 𝕜 (norm : X → ℝ) F K
  cell : ∀ (m : ℕ) (t : ℕ →₀ 𝕜), (∀ i ∈ t.support, q m ≤ i ∧ i < q (m + 1)) →
        S t ≤ K * ‖LC F t‖ ∧ ‖LC F t‖ ≤ K * S t

theorem Row.nrm {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) {K : ℝ} {q : ℕ → ℕ} {F : ℕ → X}
    (hq : StrictMono q) (hq0 : q 0 = 0) (h : Row S K q F) (k : ℕ) :
    1 ≤ K * ‖F k‖ ∧ ‖F k‖ ≤ K := by
  classical
  obtain ⟨c, hc⟩ := kt_idx q hq hq0
  have h1 := h.cell (c k) (Finsupp.single k 1) (fun i hi => by
    have : i = k := by
      by_contra hne
      rw [Finsupp.mem_support_iff] at hi
      exact hi (Finsupp.single_eq_of_ne hne)
    rw [this]; exact hc k)
  rw [hS.one, LC, Finsupp.linearCombination_single, one_smul, mul_one] at h1
  exact h1

theorem down_pick {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S)
    (hno : ∀ (z : ℕ → Fin 4 → X) (K : ℝ), ¬ Eqv 𝕜 (norm : (Fin 4 → X) → ℝ) z S K)
    (q : ℕ → ℕ) (hq : StrictMono q) (R : Fin 4 → ℕ → X) (B : ℝ) (hB : 0 ≤ B)
    (hub : ∀ v : ℕ →₀ 𝕜, Tr q v → ∀ i, ‖LC (R i) v‖ ≤ B * S v) (e : ℝ) (he : 0 < e)
    (p : ℕ) (σ : ℕ → ℕ) (hσ : ∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) :
    ∃ t : ℕ →₀ 𝕜, t.mapDomain σ ≠ 0 ∧ ∀ i, ‖LC (R i) (t.mapDomain σ)‖ ≤ e * S (t.mapDomain σ) := by
  by_contra! hcon
  have hsm := trans_mono hσ
  refine hno (fun k i => R i (σ k)) (e⁻¹ + B) fun t => ?_
  have e1 : ∀ i, LC (fun k i => R i (σ k)) t i = LC (R i) (t.mapDomain σ) := by
    intro i
    rw [lc_map]
    simp [LC, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  have hSt : S (t.mapDomain σ) = S t := hS.spread σ hsm t
  have h0 := kt_nonneg hS t
  have hi : (0 : ℝ) < e⁻¹ := by positivity
  constructor
  · by_cases ht : t.mapDomain σ = 0
    · rw [← hSt, ht, kt_zero hS]; positivity
    · obtain ⟨i, hi'⟩ := hcon t ht
      have h1 := norm_le_pi_norm (LC (fun k i => R i (σ k)) t) i
      rw [e1] at h1
      rw [hSt] at hi'
      have h2 : S t ≤ e⁻¹ * ‖LC (fun k i => R i (σ k)) t‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ he]; linarith
      refine h2.trans ?_
      gcongr
      linarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [e1]
    refine (hub _ (Tr.of_map hq hσ t) i).trans ?_
    rw [hSt]
    gcongr
    linarith

theorem KT [CompleteSpace X] (hb : UB 𝕜 (Fin 4 → X)) (S : (ℕ →₀ 𝕜) → ℝ) (hS : SNorm S)
    (hP : Prov (norm : X → ℝ) S) :
    ∃ (z : ℕ → Fin 4 → X) (K : ℝ), Eqv 𝕜 (norm : (Fin 4 → X) → ℝ) z S K := by
  by_contra! hno
  obtain ⟨K, g, hK, hP⟩ := hP
  have hK0 : 0 < K := by linarith
  have hidm : StrictMono (fun n : ℕ => n) := fun _ _ h => h
  by_cases hdom : ∃ l : ℕ → ℕ, StrictMono l ∧ ∃ C : ℝ, ∀ t : ℕ →₀ 𝕜, ‖LC (g ∘ l) t‖ ≤ C * S t
  · -- downward case
    obtain ⟨l, hl, C0, hC0⟩ := hdom
    obtain ⟨C, hC, hCt⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ →₀ 𝕜, ‖LC (g ∘ l) t‖ ≤ C * S t :=
      ⟨|C0|, abs_nonneg _, fun t => (hC0 t).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (kt_nonneg hS t))⟩
    have hrow : ∀ q : ℕ → ℕ, StrictMono q → q 0 = 0 → ∃ F : ℕ → X, Row S K q F ∧
        ∀ v : ℕ →₀ 𝕜, Tr q v → ‖LC F v‖ ≤ K * C * S v := by
      intro q hq hq0
      obtain ⟨F, h1, h2, h3⟩ := hP l hl q hq hq0
      refine ⟨F, ⟨h1, h2⟩, fun v hv => ?_⟩
      obtain ⟨s, t, hs, hs1, rfl⟩ := hv.exists_map hq
      obtain ⟨τ, hτ, h4⟩ := h3 0 s hs1
      have h5 := (h4 t).1
      have h6 : LC (g ∘ l ∘ τ) t = LC (g ∘ l) (t.mapDomain τ) := by rw [lc_map]; rfl
      rw [h6] at h5
      have h7 := hCt (t.mapDomain τ)
      rw [hS.spread τ hτ] at h7
      rw [lc_map, hS.spread s hs, mul_assoc]
      exact h5.trans (mul_le_mul_of_nonneg_left h7 hK0.le)
    have hB : 0 ≤ K * C := by positivity
    have hz : ∀ v : ℕ →₀ 𝕜, ‖LC (0 : ℕ → X) v‖ ≤ K * C * S v := by
      intro v
      have : LC (0 : ℕ → X) v = 0 := by simp [LC, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [this, norm_zero]
      exact mul_nonneg hB (kt_nonneg hS v)
    obtain ⟨F0, r0, u0⟩ := hrow (fun n => n) hidm rfl
    obtain ⟨q1, hq1, hq10, m1⟩ := kt_merge (𝕜 := 𝕜) (fun n => n)
      (fun r v => v ≠ 0 ∧ ∀ i, ‖LC ((![F0, 0, 0, 0] : Fin 4 → ℕ → X) i) v‖ ≤ om r ^ 10 * S v)
      (fun r p σ hσ => down_pick hS hno (fun n => n) hidm _ (K * C) hB (fun v hv i => by
        fin_cases i
        · exact u0 v hv
        · exact hz v
        · exact hz v
        · exact hz v) _ (pow_pos (om_pos r) 10) p σ hσ)
    have s1 : ∀ v : ℕ →₀ 𝕜, Tr q1 v → Tr (fun n => n) v := fun v hv =>
      Tr.mono (q := fun n => n) hidm rfl hq1 hv
    obtain ⟨F1, r1, u1⟩ := hrow q1 hq1 hq10
    obtain ⟨ρ2, hρ2, hρ20, m2⟩ := kt_merge (𝕜 := 𝕜) q1
      (fun r v => v ≠ 0 ∧ ∀ i, ‖LC ((![F0, F1, 0, 0] : Fin 4 → ℕ → X) i) v‖ ≤ om r ^ 10 * S v)
      (fun r p σ hσ => down_pick hS hno q1 hq1 _ (K * C) hB (fun v hv i => by
        fin_cases i
        · exact u0 v (s1 v hv)
        · exact u1 v hv
        · exact hz v
        · exact hz v) _ (pow_pos (om_pos r) 10) p σ hσ)
    have hq2 : StrictMono fun r => q1 (ρ2 r) := hq1.comp hρ2
    have hq20 : q1 (ρ2 0) = 0 := by rw [hρ20, hq10]
    have s2 : ∀ v : ℕ →₀ 𝕜, Tr (fun r => q1 (ρ2 r)) v → Tr q1 v := fun v hv =>
      Tr.mono hq1 hq10 hρ2 hv
    obtain ⟨F2, r2, u2⟩ := hrow (fun r => q1 (ρ2 r)) hq2 hq20
    obtain ⟨ρ3, hρ3, hρ30, m3⟩ := kt_merge (𝕜 := 𝕜) (fun r => q1 (ρ2 r))
      (fun r v => v ≠ 0 ∧ ∀ i, ‖LC ((![F0, F1, F2, 0] : Fin 4 → ℕ → X) i) v‖ ≤ om r ^ 10 * S v)
      (fun r p σ hσ => down_pick hS hno (fun r => q1 (ρ2 r)) hq2 _ (K * C) hB (fun v hv i => by
        fin_cases i
        · exact u0 v (s1 v (s2 v hv))
        · exact u1 v (s2 v hv)
        · exact u2 v hv
        · exact hz v) _ (pow_pos (om_pos r) 10) p σ hσ)
    have hq3 : StrictMono fun r => q1 (ρ2 (ρ3 r)) := hq2.comp hρ3
    have hq30 : q1 (ρ2 (ρ3 0)) = 0 := by rw [hρ30, hρ20, hq10]
    obtain ⟨F3, r3, u3⟩ := hrow (fun r => q1 (ρ2 (ρ3 r))) hq3 hq30
    obtain ⟨c1, hc1⟩ := kt_idx q1 hq1 hq10
    obtain ⟨d2, hd2⟩ := kt_idx ρ2 hρ2 hρ20
    obtain ⟨d3, hd3⟩ := kt_idx ρ3 hρ3 hρ30
    have x2 : ∀ k, q1 (ρ2 (d2 (c1 k))) ≤ k ∧ k < q1 (ρ2 (d2 (c1 k) + 1)) := fun k =>
      ⟨(hq1.monotone (hd2 _).1).trans (hc1 k).1, (hc1 k).2.trans_le (hq1.monotone (hd2 _).2)⟩
    have x3 : ∀ k, q1 (ρ2 (ρ3 (d3 (d2 (c1 k))))) ≤ k ∧ k < q1 (ρ2 (ρ3 (d3 (d2 (c1 k)) + 1))) :=
      fun k => ⟨(hq2.monotone (hd3 _).1).trans (x2 k).1, (x2 k).2.trans_le (hq2.monotone (hd3 _).2)⟩
    refine kt_fin_down hb S hS ![F0, F1, F2, F3] K hK ?_ ?_ c1 d2 d3
      (fun n => (hρ2.id_le _).trans (hd2 n).1) (fun n => (hρ3.id_le _).trans (hd3 n).1)
      (fun m v hv => r1.cell m v fun k hk => by rw [← hv k hk]; exact hc1 k)
      (fun m v hv => r2.cell m v fun k hk => by rw [← hv k hk]; exact x2 k)
      (fun m v hv => r3.cell m v fun k hk => by rw [← hv k hk]; exact x3 k) ?_
    · intro j; fin_cases j
      · exact r0.uc
      · exact r1.uc
      · exact r2.uc
      · exact r3.uc
    · intro j k; fin_cases j
      · exact r0.nrm hS hidm rfl k
      · exact r1.nrm hS hq1 hq10 k
      · exact r2.nrm hS hq2 hq20 k
      · exact r3.nrm hS hq3 hq30 k
    · intro c hc T
      have hc' : ∀ k, c k = 1 ∨ c k = 2 ∨ c k = 3 := by
        intro k; have := hc k; generalize c k = x at *; revert this; revert x; decide
      rcases kt_pigeon q1 ρ2 ρ3 hq1 _ _ _
        (fun m => by
          obtain ⟨v, h1, h2⟩ := m1 m (fun n => n) fun n => ⟨le_rfl, Nat.lt_succ_self n⟩
          refine ⟨v, h1, fun k hk => ?_⟩
          obtain ⟨n, a, b, rfl⟩ := h2 k hk
          exact ⟨a, b⟩) m2 m3 hρ2 c 1 2 3 hc' T with
        ⟨m, r, v, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨r, v, a1, a2, a3, ⟨s, a4, a5⟩, a6⟩ |
        ⟨v, a3, ⟨s, a4, a5⟩, a6⟩
      · have e1 : d3 r = T := kt_uniq hρ3 (hd3 r) ⟨a1, a2⟩
        have e2 : d2 m = r := kt_uniq hρ2 (hd2 m) ⟨a3, a4⟩
        exact Or.inl ⟨m, v, a5.1, by rw [e2, e1], fun k hk => kt_uniq hq1 (hc1 k) (a6 k hk), a7,
          a5.2 0⟩
      · have e1 : d3 r = T := kt_uniq hρ3 (hd3 r) ⟨a1, a2⟩
        refine Or.inr (Or.inl ⟨r, v, a3.1, e1, fun k hk => ?_, a6, a3.2 0, a3.2 1⟩)
        obtain ⟨m, b1, b2, rfl⟩ := a5 k hk
        rw [kt_uniq hq1 (hc1 _) (a4 m)]
        exact kt_uniq hρ2 (hd2 m) ⟨b1, b2⟩
      · refine Or.inr (Or.inr ⟨v, a3.1, fun k hk => ?_, a6, a3.2 0, a3.2 1, a3.2 2⟩)
        obtain ⟨r, b1, b2, rfl⟩ := a5 k hk
        have e2 : d2 (c1 (s r)) = r := kt_uniq hq2 (x2 _) (a4 r)
        rw [e2]
        exact kt_uniq hρ3 (hd3 r) ⟨b1, b2⟩
  · -- upward case
    push Not at hdom
    have hrow : ∀ q : ℕ → ℕ, StrictMono q → q 0 = 0 → ∃ F : ℕ → X, Row S K q F ∧
        ∀ (r p : ℕ) (σ : ℕ → ℕ), (∀ i, q (p + i) ≤ σ i ∧ σ i < q (p + i + 1)) →
          ∃ t : ℕ →₀ 𝕜, t.mapDomain σ ≠ 0 ∧
            ((r : ℝ) + 1) * S (t.mapDomain σ) ≤ om r ^ 3 * ‖LC F (t.mapDomain σ)‖ := by
      intro q hq hq0
      obtain ⟨F, h1, h2, h3⟩ := hP (fun n => n) hidm q hq hq0
      refine ⟨F, ⟨h1, h2⟩, fun r p σ hσ => ?_⟩
      by_contra! hcon
      obtain ⟨τ, hτ, h4⟩ := h3 p σ hσ
      have hsm := trans_mono hσ
      have ho := pow_pos (om_pos r) 3
      obtain ⟨t, ht⟩ := hdom τ hτ (K * ((om r ^ 3)⁻¹ * ((r : ℝ) + 1)))
      have h5 : ‖LC (g ∘ τ) t‖ ≤ K * ‖LC (F ∘ σ) t‖ := (h4 t).2
      have h6 : ‖LC (F ∘ σ) t‖ ≤ (om r ^ 3)⁻¹ * ((r : ℝ) + 1) * S t := by
        rw [← lc_map]
        by_cases h0 : t.mapDomain σ = 0
        · rw [h0, map_zero, norm_zero]
          exact mul_nonneg (by positivity) (kt_nonneg hS t)
        · have := hcon t h0
          rw [hS.spread σ hsm] at this
          rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ ho]
          linarith
      refine absurd ht (not_lt.mpr (h5.trans ?_))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 hK0.le
    obtain ⟨F0, r0, u0⟩ := hrow (fun n => n) hidm rfl
    obtain ⟨q1, hq1, hq10, m1⟩ := kt_merge (𝕜 := 𝕜) (fun n => n)
      (fun r v => v ≠ 0 ∧ ((r : ℝ) + 1) * S v ≤ om r ^ 3 * ‖LC F0 v‖) u0
    obtain ⟨F1, r1, u1⟩ := hrow q1 hq1 hq10
    obtain ⟨ρ2, hρ2, hρ20, m2⟩ := kt_merge (𝕜 := 𝕜) q1
      (fun r v => v ≠ 0 ∧ ((r : ℝ) + 1) * S v ≤ om r ^ 3 * ‖LC F1 v‖) u1
    have hq2 : StrictMono fun r => q1 (ρ2 r) := hq1.comp hρ2
    have hq20 : q1 (ρ2 0) = 0 := by rw [hρ20, hq10]
    obtain ⟨F2, r2, u2⟩ := hrow (fun r => q1 (ρ2 r)) hq2 hq20
    obtain ⟨ρ3, hρ3, hρ30, m3⟩ := kt_merge (𝕜 := 𝕜) (fun r => q1 (ρ2 r))
      (fun r v => v ≠ 0 ∧ ((r : ℝ) + 1) * S v ≤ om r ^ 3 * ‖LC F2 v‖) u2
    have hq3 : StrictMono fun r => q1 (ρ2 (ρ3 r)) := hq2.comp hρ3
    have hq30 : q1 (ρ2 (ρ3 0)) = 0 := by rw [hρ30, hρ20, hq10]
    obtain ⟨F3, r3, u3⟩ := hrow (fun r => q1 (ρ2 (ρ3 r))) hq3 hq30
    obtain ⟨c1, hc1⟩ := kt_idx q1 hq1 hq10
    obtain ⟨d2, hd2⟩ := kt_idx ρ2 hρ2 hρ20
    obtain ⟨d3, hd3⟩ := kt_idx ρ3 hρ3 hρ30
    have x2 : ∀ k, q1 (ρ2 (d2 (c1 k))) ≤ k ∧ k < q1 (ρ2 (d2 (c1 k) + 1)) := fun k =>
      ⟨(hq1.monotone (hd2 _).1).trans (hc1 k).1, (hc1 k).2.trans_le (hq1.monotone (hd2 _).2)⟩
    have x3 : ∀ k, q1 (ρ2 (ρ3 (d3 (d2 (c1 k))))) ≤ k ∧ k < q1 (ρ2 (ρ3 (d3 (d2 (c1 k)) + 1))) :=
      fun k => ⟨(hq2.monotone (hd3 _).1).trans (x2 k).1, (x2 k).2.trans_le (hq2.monotone (hd3 _).2)⟩
    refine kt_fin_up hb S hS ![F0, F1, F2, F3] K hK ?_ ?_ c1 d2 d3
      (fun n => (hρ2.id_le _).trans (hd2 n).1) (fun n => (hρ3.id_le _).trans (hd3 n).1)
      (fun m v hv => (r1.cell m v fun k hk => by rw [← hv k hk]; exact hc1 k).2)
      (fun m v hv => (r2.cell m v fun k hk => by rw [← hv k hk]; exact x2 k).2)
      (fun m v hv => (r3.cell m v fun k hk => by rw [← hv k hk]; exact x3 k).2) ?_
    · intro j; fin_cases j
      · exact r0.uc
      · exact r1.uc
      · exact r2.uc
      · exact r3.uc
    · intro j k; fin_cases j
      · exact r0.nrm hS hidm rfl k
      · exact r1.nrm hS hq1 hq10 k
      · exact r2.nrm hS hq2 hq20 k
      · exact r3.nrm hS hq3 hq30 k
    · intro c hc T
      have hc' : ∀ k, c k = 3 ∨ c k = 2 ∨ c k = 1 := by
        intro k; have := hc k; generalize c k = x at *; revert this; revert x; decide
      rcases kt_pigeon q1 ρ2 ρ3 hq1 _ _ _
        (fun m => by
          obtain ⟨v, h1, h2⟩ := m1 m (fun n => n) fun n => ⟨le_rfl, Nat.lt_succ_self n⟩
          refine ⟨v, h1, fun k hk => ?_⟩
          obtain ⟨n, a, b, rfl⟩ := h2 k hk
          exact ⟨a, b⟩) m2 m3 hρ2 c 3 2 1 hc' T with
        ⟨m, r, v, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨r, v, a1, a2, a3, ⟨s, a4, a5⟩, a6⟩ |
        ⟨v, a3, ⟨s, a4, a5⟩, a6⟩
      · have e1 : d3 r = T := kt_uniq hρ3 (hd3 r) ⟨a1, a2⟩
        have e2 : d2 m = r := kt_uniq hρ2 (hd2 m) ⟨a3, a4⟩
        exact Or.inl ⟨m, v, a5.1, by rw [e2, e1], fun k hk => kt_uniq hq1 (hc1 k) (a6 k hk), a7,
          a5.2⟩
      · have e1 : d3 r = T := kt_uniq hρ3 (hd3 r) ⟨a1, a2⟩
        have e2 : ∀ m, c1 (s m) = m := fun m => kt_uniq hq1 (hc1 _) (a4 m)
        refine Or.inr (Or.inl ⟨r, v, a3.1, e1, fun k hk => ?_, fun k hk k' hk' h => ?_, a6, a3.2⟩)
        · obtain ⟨m, b1, b2, rfl⟩ := a5 k hk
          rw [e2]
          exact kt_uniq hρ2 (hd2 m) ⟨b1, b2⟩
        · obtain ⟨m, _, _, rfl⟩ := a5 k hk
          obtain ⟨m', _, _, rfl⟩ := a5 k' hk'
          rw [e2, e2] at h
          rw [h]
      · have e2 : ∀ r, d2 (c1 (s r)) = r := fun r => kt_uniq hq2 (x2 _) (a4 r)
        refine Or.inr (Or.inr ⟨v, a3.1, fun k hk => ?_, fun k hk k' hk' h => ?_, a6, a3.2⟩)
        · obtain ⟨r, b1, b2, rfl⟩ := a5 k hk
          rw [e2]
          exact kt_uniq hρ3 (hd3 r) ⟨b1, b2⟩
        · obtain ⟨m, _, _, rfl⟩ := a5 k hk
          obtain ⟨m', _, _, rfl⟩ := a5 k' hk'
          simp only [e2] at h
          rw [h]
end kt3


/-- A space embedded as a closed subspace is isomorphic to the homogeneous space. -/
theorem h1_img {𝕜 : Type} [RCLike 𝕜] {X E : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hh : Homog 𝕜 X) (i : E →L[𝕜] X) (ic : IsClosedEmbedding i) (hE : ¬ FiniteDimensional 𝕜 E) :
    Nonempty (E ≃L[𝕜] X) := by
  have closed : IsClosed (i.range : Set X) := ic.isClosed_range
  have : CompleteSpace i.range := closed.completeSpace_coe
  let e : E ≃L[𝕜] i.range := ContinuousLinearMap.equivRange ic.injective ic.isClosed_range
  have dim : ¬ FiniteDimensional 𝕜 i.range := by
    intro h
    exact hE (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)
  obtain ⟨f⟩ := hh i.range closed dim
  exact ⟨e.trans f⟩

theorem h1_HI {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional 𝕜 X) (hh : Homog 𝕜 X)
    (hHI : ∀ Y Z : Submodule 𝕜 X, IsClosed (Y : Set X) → IsClosed (Z : Set X) →
        ¬ FiniteDimensional 𝕜 Y → ¬ FiniteDimensional 𝕜 Z → ∀ c : ℝ, 0 < c →
        ∃ y ∈ Y, ∃ z ∈ Z, ‖y - z‖ < c * ‖y + z‖) : Hilb 𝕜 X := by
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hX inferInstance
  obtain ⟨x0, hx0⟩ := exists_ne (0 : X)
  obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 x0 (norm_ne_zero_iff.mpr hx0)
  have hfx : f x0 ≠ 0 := by
    rw [hf]; simpa using hx0
  have hfs : Function.Surjective f := by
    intro c
    exact ⟨(c / f x0) • x0, by simp [hfx]⟩
  have hK : IsClosed ((LinearMap.ker f.toLinearMap : Submodule 𝕜 X) : Set X) := f.isClosed_ker
  let N : Submodule 𝕜 X := LinearMap.ker f.toLinearMap
  have hq : FiniteDimensional 𝕜 (X ⧸ N) :=
    (f.toLinearMap.quotKerEquivOfSurjective hfs).symm.finiteDimensional
  have hN : ¬ FiniteDimensional 𝕜 N := fun h => hX (by
    have := Module.Finite.of_submodule_quotient N
    exact this)
  obtain ⟨e⟩ := hh N hK hN
  let T : X →L[𝕜] X := N.subtypeL.comp e.symm.toContinuousLinearMap
  have hTr : T.range = N := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [T]⟩
  have hb : ∀ x, (‖e.toContinuousLinearMap‖ + 1)⁻¹ * ‖x‖ ≤ ‖T x‖ := by
    intro x
    have h2 : ‖x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm x‖ := by
      simpa using e.toContinuousLinearMap.le_opNorm (e.symm x)
    have h3 : ‖T x‖ = ‖e.symm x‖ := rfl
    rw [h3, inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (e.symm x)]
  have hrne : T.range ≠ ⊤ := by
    rw [hTr]
    intro h
    have : x0 ∈ N := by rw [h]; trivial
    exact hfx this
  have hrf : FiniteDimensional 𝕜 (X ⧸ T.range) := by rw [hTr]; exact hq
  apply H1x.local_global
  apply H1x.endgame T
  intro a b
  obtain ⟨Y, hY, η, hη, hYb⟩ := index hX T _ (by positivity) hb hrne hrf a b
  generalize quad T a b = S at *
  refine H3.gp S (η / 2) (by positivity) fun Z hZ hZd hZs => False.elim ?_
  have hYc : ∀ y ∈ Y.topologicalClosure, η * ‖y‖ ≤ ‖S y‖ := by
    have hcl : IsClosed {y : X | η * ‖y‖ ≤ ‖S y‖} :=
      isClosed_le (continuous_const.mul continuous_norm) S.continuous.norm
    exact fun y hy => closure_minimal (fun y hy => hYb y hy) hcl hy
  have hs : 0 ≤ ‖S‖ := norm_nonneg S
  obtain ⟨y, hy, z, hz, hyz⟩ := hHI Y.topologicalClosure Z Y.isClosed_topologicalClosure hZ
    (fun _ => hY (Submodule.finiteDimensional_of_le Y.le_topologicalClosure)) hZd
    (η / (8 * (‖S‖ + η))) (by positivity)
  have h1 := hYc y hy
  have h2 := hZs z hz
  have h3 : ‖S y‖ ≤ ‖S‖ * ‖y - z‖ + ‖S z‖ := by
    have e1 : S y = S (y - z) + S z := by rw [← map_add, sub_add_cancel]
    rw [e1]
    exact (norm_add_le _ _).trans (by gcongr; exact S.le_opNorm _)
  have h4 : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
    have := norm_sub_le y (y - z)
    rwa [sub_sub_cancel] at this
  have h5 : ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le _ _
  have h6 : 0 ≤ ‖y‖ := norm_nonneg y
  have h7 : 0 ≤ ‖y - z‖ := norm_nonneg _
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hyz
  generalize ‖y - z‖ = d at *
  nlinarith [mul_nonneg hs h7, mul_nonneg hη.le h7]

theorem h1_hilb_equiv {𝕜 : Type} [RCLike 𝕜] {X E : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (e : E ≃L[𝕜] X) (h : Hilb 𝕜 E) : Hilb 𝕜 X := by
  obtain ⟨H, i1, i2, i3, ⟨u⟩⟩ := h
  exact ⟨H, i1, i2, i3, ⟨e.symm.trans u⟩⟩

theorem uncond_seq {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X)
    (hh : Homog 𝕜 X) : Hilb 𝕜 X ∨ ∃ (e : ℕ → X) (K : ℝ), (∀ i, e i ≠ 0) ∧ Uncond 𝕜 e K := by
  obtain h | ⟨W, hW, hWd, hHI⟩ := dichotomy hX
  · exact Or.inr h
  left
  have : CompleteSpace W := hW.completeSpace_coe
  obtain ⟨φ⟩ := hh W hW hWd
  refine h1_hilb_equiv φ (h1_HI hWd ?_ ?_)
  · intro Z hZ hZd
    have : CompleteSpace Z := hZ.completeSpace_coe
    obtain ⟨ψ⟩ := h1_img hh (W.subtypeL.comp Z.subtypeL)
      ((W.isClosedEmbedding_subtype hW).comp (Z.isClosedEmbedding_subtype hZ)) hZd
    exact ⟨ψ.trans φ.symm⟩
  · intro Y Z hY hZ hYd hZd c hc
    have hd : ∀ V : Submodule 𝕜 W, ¬ FiniteDimensional 𝕜 V →
        ¬ FiniteDimensional 𝕜 (V.map W.subtype) := fun V hV h =>
      hV ((Submodule.equivMapOfInjective W.subtype W.injective_subtype V).symm.finiteDimensional)
    have hc' : ∀ V : Submodule 𝕜 W, IsClosed (V : Set W) →
        IsClosed ((V.map W.subtype : Submodule 𝕜 X) : Set X) := fun V hV =>
      (W.isClosedEmbedding_subtype hW).isClosedMap _ hV
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, h⟩ := hHI (Y.map W.subtype) (Z.map W.subtype)
      (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _) (hc' Y hY) (hc' Z hZ)
      (hd Y hYd) (hd Z hZd) c hc
    exact ⟨y, hy, z, hz, h⟩

theorem h1_li {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (K : ℝ) (h0 : ∀ i, e i ≠ 0) (he : Uncond 𝕜 e K) : LinearIndependent 𝕜 e := by
  obtain ⟨f, fd, -, -⟩ := coord e K h0 he
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h1 := congrArg (f i) hc
  simpa only [map_sum, map_smul, fd, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hi, if_true] using h1

theorem h1_inf {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (he : LinearIndependent 𝕜 e) :
    ¬ FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range e)).topologicalClosure := by
  intro hfd
  have h1 : LinearIndependent 𝕜 (fun k => (⟨e k, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨k, rfl⟩)⟩ : (Submodule.span 𝕜 (Set.range e)).topologicalClosure)) :=
    LinearIndependent.of_comp (Submodule.subtype _) he
  have := h1.finite_of_isNoetherian
  exact not_finite ℕ

theorem h1_emb {𝕜 : Type} [RCLike 𝕜] {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (J : Y →L[𝕜] X) (c : ℝ)
    (hc : 0 < c) (hJ : ∀ y, c * ‖y‖ ≤ ‖J y‖) : IsClosedEmbedding J := by
  refine (J.antilipschitz_of_bound (K := ⟨c⁻¹, by positivity⟩) fun y => ?_).isClosedEmbedding
    J.uniformContinuous
  change ‖y‖ ≤ c⁻¹ * ‖J y‖
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact hJ y

theorem h1_ub {𝕜 : Type} [RCLike 𝕜] {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hh : Homog 𝕜 X) (e : ℕ → X) (K : ℝ) (h0 : ∀ i, e i ≠ 0) (he : Uncond 𝕜 e K)
    (J : Y →L[𝕜] X) (hJ : IsClosedEmbedding J) : UB 𝕜 Y := by
  intro Z hZ hZd
  have : CompleteSpace Z := hZ.completeSpace_coe
  obtain ⟨ψ⟩ := h1_img hh (J.comp Z.subtypeL) (hJ.comp (Z.isClosedEmbedding_subtype hZ)) hZd
  obtain ⟨χ⟩ := hh _ (Submodule.isClosed_topologicalClosure _) (h1_inf e (h1_li e K h0 he))
  let V := (Submodule.span 𝕜 (Set.range e)).topologicalClosure
  let φ : V ≃L[𝕜] Z := χ.trans ψ.symm
  have hK : 0 ≤ K := by
    have h1 := he {0} (fun _ => 1) (fun _ => 1) (by simp)
    simp only [Finset.sum_singleton, one_mul, one_smul] at h1
    have h2 : 0 < ‖e 0‖ := norm_pos_iff.2 (h0 0)
    by_contra hc
    nlinarith
  let b : ℕ → V := fun k => ⟨e k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  have hsum : ∀ (s : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ s, a i • ((φ (b i) : Z) : Y)‖ =
      ‖φ (∑ i ∈ s, a i • b i)‖ := by
    intro s a
    have hn : ∀ w : Z, ‖w‖ = ‖(w : Y)‖ := fun _ => rfl
    rw [map_sum, hn, Submodule.coe_sum]
    simp only [map_smul, Submodule.coe_smul]
  have hsum2 : ∀ (s : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ s, a i • b i‖ = ‖∑ i ∈ s, a i • e i‖ := by
    intro s a
    have hn : ∀ w : V, ‖w‖ = ‖(w : X)‖ := fun _ => rfl
    rw [hn, Submodule.coe_sum]
    simp only [Submodule.coe_smul, b]
  refine ⟨fun k => (φ (b k) : Z), ‖φ.toContinuousLinearMap‖ * K * ‖φ.symm.toContinuousLinearMap‖,
    fun k hk => h0 k ?_, fun s a ε hε => ?_, le_antisymm ?_ ?_⟩
  · have h1 : φ (b k) = 0 := Subtype.ext hk
    have h2 : b k = 0 := by simpa using h1
    exact congrArg Subtype.val h2
  · rw [hsum, hsum]
    have h1 : ‖φ (∑ i ∈ s, (ε i * a i) • b i)‖ ≤ ‖φ.toContinuousLinearMap‖ *
        ‖∑ i ∈ s, (ε i * a i) • b i‖ := φ.toContinuousLinearMap.le_opNorm _
    have h2 : ‖∑ i ∈ s, a i • b i‖ ≤ ‖φ.symm.toContinuousLinearMap‖ * ‖φ (∑ i ∈ s, a i • b i)‖ := by
      simpa using φ.symm.toContinuousLinearMap.le_opNorm (φ (∑ i ∈ s, a i • b i))
    have h3 := he s a ε hε
    rw [← hsum2, ← hsum2] at h3
    calc _ ≤ _ := h1
      _ ≤ ‖φ.toContinuousLinearMap‖ * (K * (‖φ.symm.toContinuousLinearMap‖ *
          ‖φ (∑ i ∈ s, a i • b i)‖)) := by
        gcongr
        exact h3.trans (by gcongr)
      _ = _ := by ring
  · refine Submodule.topologicalClosure_minimal _ ?_ hZ
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (φ (b k)).2
  · intro z hz
    have hcl : IsClosed {v : V | ((φ v : Z) : Y) ∈
        (Submodule.span 𝕜 (Set.range fun k => ((φ (b k) : Z) : Y))).topologicalClosure} :=
      (Submodule.isClosed_topologicalClosure _).preimage
        (continuous_subtype_val.comp φ.continuous)
    have hd : DenseRange (Set.inclusion (subset_closure :
        (Submodule.span 𝕜 (Set.range e) : Set X) ⊆ closure (Submodule.span 𝕜 (Set.range e)))) :=
      (denseRange_inclusion_iff _).2 subset_rfl
    have hall : ∀ v : V, ((φ v : Z) : Y) ∈
        (Submodule.span 𝕜 (Set.range fun k => ((φ (b k) : Z) : Y))).topologicalClosure := by
      intro v
      refine hd.induction_on (p := fun v : V => ((φ v : Z) : Y) ∈
        (Submodule.span 𝕜 (Set.range fun k => ((φ (b k) : Z) : Y))).topologicalClosure) v hcl ?_
      rintro ⟨x, hx⟩
      have hle : Submodule.span 𝕜 (Set.range b) ≤ (Submodule.span 𝕜 (Set.range fun k =>
          ((φ (b k) : Z) : Y))).comap (Z.subtype ∘ₗ φ.toLinearEquiv.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
      have hx2 : (⟨x, Submodule.le_topologicalClosure _ hx⟩ : V) ∈ Submodule.span 𝕜 (Set.range b) := by
        have h1 : (Submodule.span 𝕜 (Set.range b)).map V.subtype =
            Submodule.span 𝕜 (Set.range e) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        rw [← h1] at hx
        obtain ⟨y, hy, hy'⟩ := hx
        have : y = ⟨x, Submodule.le_topologicalClosure _ (h1 ▸ hx)⟩ := Subtype.ext hy'
        rw [← this]
        exact hy
      exact Submodule.le_topologicalClosure _ (hle hx2)
    have := hall (φ.symm ⟨z, hz⟩)
    simpa using this

theorem ub4 {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hh : Homog 𝕜 X) (e : ℕ → X) (K : ℝ) (h0 : ∀ i, e i ≠ 0)
    (he : Uncond 𝕜 e K) :
    UB 𝕜 (Fin 4 → X) ∧ ∃ (J : (Fin 4 → X) →L[𝕜] X) (c : ℝ), 0 < c ∧ ∀ y, c * ‖y‖ ≤ ‖J y‖ := by
  classical
  obtain ⟨f, fd, fb, fa⟩ := coord e K h0 he
  have hli := h1_li e K h0 he
  have hK : 0 ≤ K := by
    have h1 := he {0} (fun _ => 1) (fun _ => 1) (by simp)
    simp only [Finset.sum_singleton, one_mul, one_smul] at h1
    have h2 : 0 < ‖e 0‖ := norm_pos_iff.2 (h0 0)
    by_contra hc
    nlinarith
  let E : Fin 4 → Submodule 𝕜 X := fun j =>
    (Submodule.span 𝕜 (Set.range fun i : ℕ => e (4 * i + j))).topologicalClosure
  have hEe : ∀ j, E j ≤ (Submodule.span 𝕜 (Set.range e)).topologicalClosure := fun j =>
    Submodule.topologicalClosure_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
  have hf0 : ∀ (j : Fin 4) (k : ℕ), k % 4 ≠ j → ∀ v ∈ E j, f k v = 0 := by
    intro j k hk v hv
    have hle : E j ≤ LinearMap.ker (f k).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (f k).isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change f k (e (4 * i + j)) = 0
      rw [fd, if_neg]
      rintro rfl
      apply hk
      have := j.2
      omega
    exact hle hv
  have hbd : ∀ v : Fin 4 → X, (∀ j, v j ∈ E j) → ∀ j, ‖v j‖ ≤ K * ‖∑ i, v i‖ := by
    intro v hv j
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨I, hI⟩ := fa (v j) (hEe j (hv j)) ε hε
    have h1 := fb (∑ i, v i) (Submodule.sum_mem _ fun i _ => hEe i (hv i)) I
      (fun k => if k % 4 = j then 1 else 0) (by intro k; split_ifs <;> simp)
    have h2 : ∀ k, ((if k % 4 = (j : ℕ) then (1 : 𝕜) else 0) * f k (∑ i, v i)) = f k (v j) := by
      intro k
      by_cases hk : k % 4 = (j : ℕ)
      · rw [if_pos hk, one_mul, map_sum]
        refine Finset.sum_eq_single j (fun i _ hi => hf0 i k (fun h => hi ?_) _ (hv i)) (by simp)
        exact Fin.ext (by rw [← h, hk])
      · rw [if_neg hk, zero_mul, hf0 j k hk _ (hv j)]
    simp only [h2] at h1
    have h3 := norm_sub_le (∑ i ∈ I, f i (v j) • e i) (∑ i ∈ I, f i (v j) • e i - v j)
    rw [sub_sub_cancel, norm_sub_rev _ (v j)] at h3
    linarith
  have hEd : ∀ j, ¬ FiniteDimensional 𝕜 (E j) := fun j => h1_inf (fun i : ℕ => e (4 * i + j))
    (hli.comp (fun i : ℕ => 4 * i + (j : ℕ)) fun a b h => by
      have h' : 4 * a + (j : ℕ) = 4 * b + j := h
      omega)
  let χ : ∀ j, E j ≃L[𝕜] X := fun j =>
    (hh (E j) (Submodule.isClosed_topologicalClosure _) (hEd j)).some
  let J : (Fin 4 → X) →L[𝕜] X := ∑ j, ((E j).subtypeL.comp (χ j).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.proj j)
  have hJa : ∀ y, J y = ∑ j, (((χ j).symm (y j) : E j) : X) := by
    intro y
    simp [J]
  let C : ℝ := ∑ j, ‖(χ j).toContinuousLinearMap‖ + 1
  have hC : 0 < C := by positivity
  have hJ : ∀ y, (C * (K + 1))⁻¹ * ‖y‖ ≤ ‖J y‖ := by
    intro y
    rw [inv_mul_le_iff₀ (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have h1 := hbd (fun j => (((χ j).symm (y j) : E j) : X)) (fun j => ((χ j).symm (y j)).2) j
    rw [← hJa] at h1
    have h2 : ‖y j‖ ≤ ‖(χ j).toContinuousLinearMap‖ * ‖(χ j).symm (y j)‖ := by
      simpa using (χ j).toContinuousLinearMap.le_opNorm ((χ j).symm (y j))
    have h3 : ‖(χ j).toContinuousLinearMap‖ ≤ C := by
      have := Finset.single_le_sum (f := fun j => ‖(χ j).toContinuousLinearMap‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ j)
      simp only [C]
      linarith
    calc ‖y j‖ ≤ _ := h2
      _ ≤ C * (K * ‖J y‖) := by gcongr; exact h1
      _ ≤ C * (K + 1) * ‖J y‖ := by nlinarith [norm_nonneg (J y)]
  exact ⟨h1_ub hh e K h0 he J (h1_emb J _ (by positivity) hJ), J, _, by positivity, hJ⟩

theorem hilb_of_ell2 {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hh : Homog 𝕜 X) (z : ℕ → X) (K : ℝ)
    (hz : Eqv 𝕜 (norm : X → ℝ) z ell2 K) : Hilb 𝕜 X := by
  classical
  let H := lp (fun _ : ℕ => 𝕜) 2
  have hsq : ∀ x : H, HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    intro x
    have h := lp.hasSum_norm (p := 2) (by norm_num) x
    simpa using h
  have hfin : ∀ (x : ℕ → 𝕜) (s : Finset ℕ), √(∑ i ∈ s, ‖x i‖ ^ 2) ≤ K * ‖∑ i ∈ s, x i • z i‖ ∧
      ‖∑ i ∈ s, x i • z i‖ ≤ K * √(∑ i ∈ s, ‖x i‖ ^ 2) := by
    intro x s
    let t : ℕ →₀ 𝕜 := ∑ i ∈ s, Finsupp.single i (x i)
    have h1 : LC z t = ∑ i ∈ s, x i • z i := by
      simp [t, LC, map_sum, Finsupp.linearCombination_single]
    have h2 : ∀ i, t i = if i ∈ s then x i else 0 := by
      intro i
      simp [t, Finsupp.finset_sum_apply, Finsupp.single_apply]
    have h3 : ell2 t = √(∑ i ∈ s, ‖x i‖ ^ 2) := by
      unfold ell2
      congr 1
      rw [Finset.sum_subset (s₁ := t.support) (s₂ := s)]
      · exact Finset.sum_congr rfl fun i hi => by rw [h2, if_pos hi]
      · intro i hi
        by_contra hc
        rw [Finsupp.mem_support_iff, h2, if_neg hc] at hi
        exact hi rfl
      · intro i _ hi
        rw [Finsupp.notMem_support_iff.1 hi]
        simp
    have := hz t
    rwa [h1, h3] at this
  have hK : 0 ≤ K := by
    have h1 := hfin (fun _ => 1) {0}
    simp only [Finset.sum_singleton, norm_one, one_pow, Real.sqrt_one, one_smul] at h1
    by_contra hc
    nlinarith [norm_nonneg (z 0)]
  have hsum : ∀ x : H, Summable fun i => x i • z i := by
    intro x
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.1 (hsq x).summable) ((ε / (K + 1)) ^ 2)
      (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (by positivity)] at h1
    have h2 : √(∑ i ∈ t, ‖x i‖ ^ 2) < ε / (K + 1) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact h1
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 := (hfin x t).2
    nlinarith [Real.sqrt_nonneg (∑ i ∈ t, ‖x i‖ ^ 2)]
  let T0 : H →ₗ[𝕜] X :=
    { toFun := fun x => ∑' i, x i • z i
      map_add' := by
        intro x y
        rw [← (hsum x).tsum_add (hsum y)]
        exact tsum_congr fun i => by rw [lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, ← (hsum x).tsum_const_smul]
        exact tsum_congr fun i => by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hlim : ∀ x : H, Tendsto (fun s : Finset ℕ => √(∑ i ∈ s, ‖x i‖ ^ 2)) atTop (𝓝 ‖x‖) := by
    intro x
    have h1 : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ‖x i‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := hsq x
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    rw [Real.sqrt_sq (norm_nonneg x)] at h2
    exact h2
  have hlim2 : ∀ x : H, Tendsto (fun s : Finset ℕ => ‖∑ i ∈ s, x i • z i‖) atTop (𝓝 ‖T0 x‖) :=
    fun x => Tendsto.norm (hsum x).hasSum
  have hup : ∀ x : H, ‖T0 x‖ ≤ K * ‖x‖ := fun x =>
    le_of_tendsto_of_tendsto' (hlim2 x) ((hlim x).const_mul K) fun s => (hfin x s).2
  have hlo : ∀ x : H, ‖x‖ ≤ K * ‖T0 x‖ := fun x =>
    le_of_tendsto_of_tendsto' (hlim x) ((hlim2 x).const_mul K) fun s => (hfin x s).1
  let T : H →L[𝕜] X := T0.mkContinuous K hup
  have hT : IsClosedEmbedding T := h1_emb T (K + 1)⁻¹ (by positivity) fun x => by
    rw [inv_mul_le_iff₀ (by positivity)]
    change ‖x‖ ≤ (K + 1) * ‖T0 x‖
    nlinarith [hlo x, norm_nonneg (T0 x)]
  have hH : ¬ FiniteDimensional 𝕜 H := by
    intro hfd
    let b : HilbertBasis ℕ 𝕜 H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 H)
    have := b.orthonormal.linearIndependent.finite_of_isNoetherian
    exact not_finite ℕ
  obtain ⟨φ⟩ := h1_img hh T hT hH
  exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨φ.symm⟩⟩


/-- Lattice norm on finite sequences. -/
structure h2_LN {𝕜 : Type} [RCLike 𝕜] (N : (ℕ →₀ 𝕜) → ℝ) : Prop where
  add : ∀ s t, N (s + t) ≤ N s + N t
  smul : ∀ (c : 𝕜) t, N (c • t) = ‖c‖ * N t
  mono : ∀ s t : ℕ →₀ 𝕜, (∀ i, ‖s i‖ ≤ ‖t i‖) → N s ≤ N t
  one : ∀ i, N (Finsupp.single i 1) = 1

theorem h2_LN.zero {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (h : h2_LN N) : N 0 = 0 := by
  have := h.smul 0 0
  simpa using this

theorem h2_LN.nonneg {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (h : h2_LN N) (t) : 0 ≤ N t := by
  have := h.mono 0 t (by simp)
  rwa [h.zero] at this

theorem h2_LN.single {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (h : h2_LN N) (i : ℕ) (c : 𝕜) :
    N (Finsupp.single i c) = ‖c‖ := by
  have := h.smul c (Finsupp.single i 1)
  rw [h.one, mul_one] at this
  simpa using this

/-- Limit along the hyperfilter. -/
noncomputable def h2_L (f : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) f

theorem h2_L_tendsto {f : ℕ → ℝ} {a b : ℝ} (h : ∀ i, f i ∈ Set.Icc a b) :
    Tendsto f (hyperfilter ℕ) (𝓝 (h2_L f)) := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map f) (by
      rw [Filter.le_principal_iff]
      exact Filter.mem_map.mpr (Filter.Eventually.of_forall h))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem h2_L_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (hyperfilter ℕ) (𝓝 x)) : h2_L f = x :=
  h.limUnder_eq

theorem h2_far (s : Finset ℕ) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), i ∉ s :=
  compl_mem_hyperfilter_of_finite s.finite_toSet

/-- Iterated limits. -/
noncomputable def h2_Phi {𝕜 : Type} [RCLike 𝕜] (N : (ℕ →₀ 𝕜) → ℝ) : List 𝕜 → (ℕ →₀ 𝕜) → ℝ
  | [], v => N v
  | c :: cs, v => h2_L fun i => h2_Phi N cs (v + Finsupp.single i c)

section
variable {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (hN : h2_LN N)
include hN

theorem h2_bd (c : List 𝕜) : ∀ v, h2_Phi N c v ∈ Set.Icc 0 (N v + (c.map norm).sum) := by
  induction c with
  | nil => intro v; simpa [h2_Phi] using hN.nonneg v
  | cons a c ih =>
    intro v
    have h1 : ∀ i, h2_Phi N c (v + Finsupp.single i a) ∈
        Set.Icc 0 (N v + ((a :: c).map norm).sum) := by
      intro i
      refine ⟨(ih _).1, (ih _).2.trans ?_⟩
      have := hN.add v (Finsupp.single i a)
      rw [hN.single] at this
      simp only [List.map_cons, List.sum_cons]
      linarith
    exact isClosed_Icc.mem_of_tendsto (h2_L_tendsto h1) (Filter.Eventually.of_forall h1)

theorem h2_tend (a : 𝕜) (c : List 𝕜) (v : ℕ →₀ 𝕜) :
    Tendsto (fun i => h2_Phi N c (v + Finsupp.single i a)) (hyperfilter ℕ)
      (𝓝 (h2_Phi N (a :: c) v)) := by
  refine h2_L_tendsto (a := 0) (b := N v + ‖a‖ + (c.map norm).sum) fun i => ?_
  refine ⟨(h2_bd hN c _).1, (h2_bd hN c _).2.trans ?_⟩
  have := hN.add v (Finsupp.single i a)
  rw [hN.single] at this
  linarith

theorem h2_lip {δ : ℝ} {c d : List 𝕜} (h : List.Forall₂ (fun a b => ‖a - b‖ ≤ δ) c d) :
    ∀ v w, h2_Phi N c v ≤ h2_Phi N d w + N (v - w) + δ * c.length := by
  induction h with
  | nil =>
    intro v w
    have := hN.add w (v - w)
    simpa [h2_Phi] using this
  | @cons a b c d hab _ ih =>
    intro v w
    refine le_of_tendsto_of_tendsto' (h2_tend hN a c v)
      (((h2_tend hN b d w).add_const _).add_const _) fun i => ?_
    refine (ih _ (w + Finsupp.single i b)).trans ?_
    have e : v + Finsupp.single i a - (w + Finsupp.single i b) =
        (v - w) + Finsupp.single i (a - b) := by
      rw [Finsupp.single_sub]; abel
    have := hN.add (v - w) (Finsupp.single i (a - b))
    rw [hN.single, ← e] at this
    simp only [List.length_cons]
    push_cast
    linarith

theorem h2_mono {c d : List 𝕜} (h : List.Forall₂ (fun a b => ‖a‖ ≤ ‖b‖) c d) :
    ∀ v w : ℕ →₀ 𝕜, (∀ i, ‖v i‖ ≤ ‖w i‖) → h2_Phi N c v ≤ h2_Phi N d w := by
  induction h with
  | nil => exact hN.mono
  | @cons a b c d hab _ ih =>
    intro v w hvw
    refine le_of_tendsto_of_tendsto (h2_tend hN a c v) (h2_tend hN b d w) ?_
    filter_upwards [h2_far (v.support ∪ w.support)] with i hi
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hi
    refine ih _ _ fun j => ?_
    by_cases hj : i = j
    · subst hj
      simp [hi.1, hi.2, hab]
    · simp [hj, hvw j]

theorem h2_add (l : List (𝕜 × 𝕜)) : ∀ v w, h2_Phi N (l.map fun p => p.1 + p.2) (v + w) ≤
    h2_Phi N (l.map Prod.fst) v + h2_Phi N (l.map Prod.snd) w := by
  induction l with
  | nil => exact hN.add
  | cons p l ih =>
    intro v w
    refine le_of_tendsto_of_tendsto' (h2_tend hN _ _ _)
      ((h2_tend hN _ _ _).add (h2_tend hN _ _ _)) fun i => ?_
    refine le_trans (le_of_eq ?_) (ih _ _)
    rw [Finsupp.single_add]
    congr 1
    abel

theorem h2_smul (a : 𝕜) (c : List 𝕜) : ∀ v,
    h2_Phi N (c.map fun x => a * x) (a • v) = ‖a‖ * h2_Phi N c v := by
  induction c with
  | nil => exact hN.smul a
  | cons x c ih =>
    intro v
    refine tendsto_nhds_unique (h2_tend hN _ _ _) (((h2_tend hN x c v).const_mul ‖a‖).congr
      fun i => ?_)
    rw [← ih, smul_add, Finsupp.smul_single, smul_eq_mul]

theorem h2_zero (c : List 𝕜) (v) : h2_Phi N (0 :: c) v = h2_Phi N c v := by
  refine tendsto_nhds_unique (h2_tend hN _ _ _) (tendsto_const_nhds.congr fun i => ?_)
  simp

open Classical in
theorem h2_filter (c : List 𝕜) : ∀ v, h2_Phi N (c.filter fun x => x ≠ 0) v = h2_Phi N c v := by
  induction c with
  | nil => intro v; rfl
  | cons a c ih =>
    intro v
    by_cases ha : a = 0
    · subst ha
      rw [h2_zero hN]
      simpa using ih v
    · have : (a :: c).filter (fun x => x ≠ 0) = a :: c.filter (fun x => x ≠ 0) := by
        simp [ha]
      rw [this]
      exact tendsto_nhds_unique (h2_tend hN _ _ _) ((h2_tend hN a c v).congr fun i => (ih _).symm)
end

/-- The spreading model norm. -/
noncomputable def h2_S {𝕜 : Type} [RCLike 𝕜] (N : (ℕ →₀ 𝕜) → ℝ) (t : ℕ →₀ 𝕜) : ℝ :=
  h2_Phi N ((List.range (t.support.sup id + 1)).map t) 0

open Classical in
theorem h2_S_eq {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (hN : h2_LN N) (t : ℕ →₀ 𝕜)
    (l : List ℕ) (hl : l.Pairwise (· < ·)) (h : ∀ i, t i ≠ 0 → i ∈ l) :
    h2_S N t = h2_Phi N (l.map t) 0 := by
  unfold h2_S
  rw [← h2_filter hN, ← h2_filter hN (l.map t), List.filter_map, List.filter_map]
  congr 2
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    (hl.filter _) fun i => ?_
  simp only [List.mem_filter, List.mem_range, Function.comp_apply, decide_eq_true_eq]
  constructor
  · exact fun hi => ⟨h i hi.2, hi.2⟩
  · refine fun hi => ⟨Nat.lt_succ_of_le ?_, hi.2⟩
    exact Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hi.2)

theorem h2_snorm {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (hN : h2_LN N) : SNorm (h2_S N) := by
  have hr : ∀ (t : ℕ →₀ 𝕜) (p : ℕ), t.support.sup id < p →
      h2_S N t = h2_Phi N ((List.range p).map t) 0 := fun t p hp =>
    h2_S_eq hN t _ List.pairwise_lt_range fun i hi => List.mem_range.mpr
      ((Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hi)).trans_lt hp)
  refine ⟨fun s t => ?_, fun c t => ?_, fun s t h => ?_, fun i => ?_, fun φ hφ t => ?_⟩
  · let p := max ((s + t).support.sup id) (max (s.support.sup id) (t.support.sup id)) + 1
    rw [hr (s + t) p (by omega), hr s p (by omega), hr t p (by omega)]
    have := h2_add hN ((List.range p).map fun i => (s i, t i)) 0 0
    simp only [List.map_map, Function.comp_def, add_zero] at this
    exact this
  · let p := max ((c • t).support.sup id) (t.support.sup id) + 1
    rw [hr (c • t) p (by omega), hr t p (by omega)]
    have := h2_smul hN c ((List.range p).map t) 0
    simp only [List.map_map, Function.comp_def, smul_zero] at this
    exact this
  · let p := max (s.support.sup id) (t.support.sup id) + 1
    rw [hr s p (by omega), hr t p (by omega)]
    refine h2_mono hN ?_ 0 0 (by simp)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i _ => h i
  · rw [h2_S_eq hN _ [i] (by simp) (by
      intro j hj
      by_contra h
      simp only [List.mem_singleton] at h
      exact hj (Finsupp.single_eq_of_ne h))]
    refine tendsto_nhds_unique (h2_tend hN _ _ _) (tendsto_const_nhds.congr fun j => ?_)
    simp [h2_Phi, hN.single]
  · rw [hr t (t.support.sup id + 1) (by omega), h2_S_eq hN (t.mapDomain φ)
      ((List.range (t.support.sup id + 1)).map φ) ?_ ?_]
    · rw [List.map_map]
      congr 2
      funext i
      exact Finsupp.mapDomain_apply hφ.injective t i
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => hφ h
    · intro i hi
      by_contra hc
      have h1 := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hi)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      exact hc (List.mem_map.mpr ⟨j, List.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)), rfl⟩)

/-- Iterated `eventually` along the hyperfilter. -/
def h2_It : ℕ → (List ℕ → Prop) → Prop
  | 0, Q => Q []
  | r + 1, Q => ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), h2_It r fun s => Q (i :: s)

theorem h2_It_mono (r : ℕ) : ∀ {Q Q' : List ℕ → Prop}, (∀ s, Q s → Q' s) → h2_It r Q → h2_It r Q' := by
  induction r with
  | zero => exact fun h => h []
  | succ r ih => exact fun h hQ => Filter.Eventually.mono hQ fun i hi => ih (fun s => h (i :: s)) hi

theorem h2_It_all {ι : Type} {D : Set ι} (hD : D.Finite) (r : ℕ) :
    ∀ {Q : ι → List ℕ → Prop}, (∀ d ∈ D, h2_It r (Q d)) → h2_It r fun s => ∀ d ∈ D, Q d s := by
  induction r with
  | zero => exact fun h => h
  | succ r ih =>
    intro Q h
    exact Filter.Eventually.mono ((Filter.eventually_all_finite hD).mpr h) fun i hi => ih hi

/-- Finite sequence with coefficients `c` at the places `s`. -/
noncomputable def h2_mk {𝕜 : Type} [RCLike 𝕜] : List 𝕜 → List ℕ → (ℕ →₀ 𝕜)
  | c :: cs, i :: s => Finsupp.single i c + h2_mk cs s
  | _, _ => 0

theorem h2_It_Phi {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (hN : h2_LN N) (c : List 𝕜) :
    ∀ (v : ℕ →₀ 𝕜) (ε : ℝ), 0 < ε →
      h2_It c.length fun s => |N (v + h2_mk c s) - h2_Phi N c v| < ε := by
  induction c with
  | nil =>
    intro v ε hε
    simpa [h2_It, h2_mk, h2_Phi] using hε
  | cons a c ih =>
    intro v ε hε
    have h1 := (Metric.tendsto_nhds.mp (h2_tend hN a c v)) (ε / 2) (by linarith)
    refine Filter.Eventually.mono h1 fun i hi => ?_
    refine h2_It_mono _ (fun s hs => ?_) (ih (v + Finsupp.single i a) (ε / 2) (by linarith))
    rw [Real.dist_eq] at hi
    have e : v + h2_mk (a :: c) (i :: s) = v + Finsupp.single i a + h2_mk c s := by
      simp only [h2_mk]; abel
    rw [e]
    have := abs_sub_le (N (v + Finsupp.single i a + h2_mk c s))
      (h2_Phi N c (v + Finsupp.single i a)) (h2_Phi N (a :: c) v)
    linarith

theorem h2_rec (R : ℕ → (ℕ → ℕ) → ℕ → Prop) (h : ∀ p f, ∃ x, R p f x)
    (hR : ∀ p f f' x, (∀ i < p, f i = f' i) → R p f x → R p f' x) :
    ∃ τ : ℕ → ℕ, ∀ p, R p τ (τ p) := by
  choose x hx using h
  let s : ℕ → ℕ → ℕ := fun p => Nat.rec (fun _ => 0) (fun p f => Function.update f p (x p f)) p
  have hs : ∀ p, s (p + 1) = Function.update (s p) p (x p (s p)) := fun p => rfl
  have h1 : ∀ p i, i < p → s p i = s (i + 1) i := by
    intro p i hi
    induction p, hi using Nat.le_induction with
    | base => rfl
    | succ p hp ih =>
      have hip : i ≠ p := by
        have : i + 1 ≤ p := hp
        omega
      rw [hs p, Function.update_of_ne hip, ih]
  refine ⟨fun p => s (p + 1) p, fun p => hR p (s p) _ _ (fun i hi => h1 p i hi) ?_⟩
  change R p (s p) (s (p + 1) p)
  rw [hs p, Function.update_self]
  exact hx p (s p)

theorem h2_tree (P : ℕ → List ℕ → Prop) (h : ∀ n, h2_It n (P n)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ (n p : ℕ) (l : List ℕ), l.Sublist (List.range p) →
      (∀ i ∈ l, n ≤ i) → l.length = n → P n (l.map τ) := by
  obtain ⟨τ, hτ⟩ := h2_rec (fun p f x => (∀ i < p, f i < x) ∧ ∀ n ∈ Set.Iic p, ∀ l ∈ {l | l ∈ (List.range p).sublists},
      l.length < n → h2_It (n - l.length) (fun s => P n (l.map f ++ s)) →
        h2_It (n - l.length - 1) (fun s => P n (l.map f ++ x :: s))) (by
    intro p f
    have h1 : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ Set.Iio p, f i < x :=
      (Filter.eventually_all_finite (Set.finite_Iio p)).mpr fun i _ =>
        Nat.hyperfilter_le_atTop (eventually_gt_atTop (f i))
    have h2 : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), ∀ n ∈ Set.Iic p,
        ∀ l ∈ {l | l ∈ (List.range p).sublists},
        l.length < n → h2_It (n - l.length) (fun s => P n (l.map f ++ s)) →
        h2_It (n - l.length - 1) (fun s => P n (l.map f ++ x :: s)) := by
      refine (Filter.eventually_all_finite (Set.finite_Iic p)).mpr fun n _ =>
        (Filter.eventually_all_finite (List.finite_toSet _)).mpr fun l _ => ?_
      by_cases hc : l.length < n ∧ h2_It (n - l.length) (fun s => P n (l.map f ++ s))
      · obtain ⟨hc1, hc2⟩ := hc
        obtain ⟨r, hr⟩ : ∃ r, n - l.length = r + 1 := ⟨n - l.length - 1, by omega⟩
        rw [hr] at hc2 ⊢
        exact Filter.Eventually.mono hc2 fun i hi _ _ => hi
      · exact Filter.Eventually.of_forall fun x a b => absurd ⟨a, b⟩ hc
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact ⟨x, hx1, hx2⟩) (by
    intro p f f' x hf ⟨h1, h2⟩
    refine ⟨fun i hi => hf i hi ▸ h1 i hi, fun n hn l hl => ?_⟩
    have e : l.map f = l.map f' := List.map_congr_left fun i hi =>
      hf i (List.mem_range.mp ((List.mem_sublists.mp hl).subset hi))
    rw [← e]
    exact h2 n hn l hl)
  have inv : ∀ (p n : ℕ) (l : List ℕ), l.Sublist (List.range p) → (∀ i ∈ l, n ≤ i) →
      l.length ≤ n → h2_It (n - l.length) (fun s => P n (l.map τ ++ s)) := by
    intro p
    induction p with
    | zero =>
      intro n l hl _ _
      have : l = [] := by simpa using hl
      subst this
      exact h n
    | succ p ih =>
      intro n l hl hn hln
      rw [List.range_succ, List.sublist_append_iff] at hl
      obtain ⟨l1, l2, rfl, h1, h2⟩ := hl
      rw [List.sublist_singleton] at h2
      rcases h2 with rfl | rfl
      · rw [List.append_nil] at hn hln ⊢
        exact ih n l1 h1 hn hln
      · have hnp : n ≤ p := hn p (by simp)
        rw [List.length_append, List.length_singleton] at hln ⊢
        have := (hτ p).2 n hnp l1 (List.mem_sublists.mpr h1) (by omega)
          (ih n l1 h1 (fun i hi => hn i (by simp [hi])) (by omega))
        rw [← Nat.sub_sub]
        simpa [List.append_assoc] using this
  refine ⟨τ, fun i j hij => (hτ j).1 i hij, fun n p l hl hn hln => ?_⟩
  have := inv p n l hl hn hln.le
  rw [hln, Nat.sub_self] at this
  simpa [h2_It] using this

theorem h2_net {𝕜 : Type} [RCLike 𝕜] {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ D : Set (List 𝕜), D.Finite ∧ ∀ c : List 𝕜, c.length = n → (∀ a ∈ c, ‖a‖ ≤ 1) →
      ∃ d ∈ D, d.length = n ∧ List.Forall₂ (fun a b => ‖a - b‖ ≤ δ) c d := by
  obtain ⟨E, _, hE, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : 𝕜) 1) hδ
  induction n with
  | zero =>
    refine ⟨{[]}, Set.finite_singleton _, fun c hc _ => ⟨[], rfl, rfl, ?_⟩⟩
    rw [List.length_eq_zero_iff.mp hc]
    exact List.Forall₂.nil
  | succ n ih =>
    obtain ⟨D, hD, h⟩ := ih
    refine ⟨Set.image2 (fun a d => a :: d) E D, hE.image2 _ hD, fun c hc h1 => ?_⟩
    match c, hc, h1 with
    | a :: c, hc, h1 =>
      obtain ⟨d, hd, hdl, hdc⟩ := h c (by simpa using hc) fun x hx => h1 x (by simp [hx])
      have ha : a ∈ Metric.closedBall (0 : 𝕜) 1 := by simpa using h1 a (by simp)
      obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp (hcov ha)
      rw [Metric.mem_ball, dist_eq_norm] at hab
      exact ⟨b :: d, ⟨b, hb, d, hd, rfl⟩, by simp [hdl], List.Forall₂.cons hab.le hdc⟩

theorem h2_mk_lip {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (hN : h2_LN N) {δ : ℝ} (hδ : 0 ≤ δ)
    {c d : List 𝕜} (h : List.Forall₂ (fun a b => ‖a - b‖ ≤ δ) c d) :
    ∀ s, N (h2_mk c s - h2_mk d s) ≤ δ * c.length := by
  induction h with
  | nil => intro s; simp [h2_mk, hN.zero]
  | @cons a b c d hab _ ih =>
    intro s
    cases s with
    | nil =>
      simp only [h2_mk, sub_self, hN.zero]
      positivity
    | cons i s =>
      have e : h2_mk (a :: c) (i :: s) - h2_mk (b :: d) (i :: s) =
          Finsupp.single i (a - b) + (h2_mk c s - h2_mk d s) := by
        simp only [h2_mk, Finsupp.single_sub]; abel
      rw [e]
      refine (hN.add _ _).trans ?_
      rw [hN.single]
      have := ih s
      simp only [List.length_cons]
      push_cast
      linarith

theorem h2_mk_map {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) (τ : ℕ → ℕ) (l : List ℕ) :
    h2_mk (l.map t) (l.map τ) = (l.map fun i => Finsupp.single (τ i) (t i)).sum := by
  induction l with
  | nil => simp [h2_mk]
  | cons i l ih => simp only [List.map_cons, h2_mk, ih, List.sum_cons]

theorem h2_LN.sub_comm {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (h : h2_LN N) (a b) :
    N (a - b) = N (b - a) := by
  have := h.smul (-1) (a - b)
  rw [norm_neg, norm_one, one_mul, neg_one_smul, neg_sub] at this
  exact this.symm

open Classical in
theorem h2_real {𝕜 : Type} [RCLike 𝕜] {N : (ℕ →₀ 𝕜) → ℝ} (hN : h2_LN N) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ t : ℕ →₀ 𝕜, (∀ i ∈ t.support, t.support.card ≤ i) →
      h2_S N t ≤ 2 * N (t.mapDomain τ) ∧ N (t.mapDomain τ) ≤ 2 * h2_S N t := by
  have hS := h2_snorm hN
  let δ : ℕ → ℝ := fun n => 1 / (8 * ((n : ℝ) + 1))
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδn : ∀ n : ℕ, δ n * n ≤ 1 / 8 := fun n => by
    simp only [δ]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  choose D hD hnet using fun n => h2_net (𝕜 := 𝕜) (hδ n) n
  obtain ⟨τ, hτ, hP⟩ := h2_tree (fun n s => ∀ d ∈ D n, d.length = n →
      |N (0 + h2_mk d s) - h2_Phi N d 0| < 1 / 8) fun n => h2_It_all (hD n) n fun d _ => by
    by_cases h : d.length = n
    · have := h2_It_Phi hN d 0 (1 / 8) (by norm_num)
      rw [h] at this
      exact h2_It_mono n (fun s hs _ => hs) this
    · exact h2_It_mono n (fun s _ h' => absurd h' h)
        (h2_It_all (ι := ℕ) Set.finite_empty n (Q := fun _ _ => True) fun d hd => absurd hd id)
  refine ⟨τ, hτ, ?_⟩
  have key : ∀ t : ℕ →₀ 𝕜, (∀ i ∈ t.support, t.support.card ≤ i) → (∀ i, ‖t i‖ ≤ 1) →
      (∃ i, ‖t i‖ = 1) → h2_S N t ≤ 2 * N (t.mapDomain τ) ∧ N (t.mapDomain τ) ≤ 2 * h2_S N t := by
    intro t ht h1 ⟨i0, hi0⟩
    let l : List ℕ := (List.range (t.support.sup id + 1)).filter fun i => t i ≠ 0
    have hmem : ∀ i, i ∈ l ↔ i ∈ t.support := by
      intro i
      simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq, Finsupp.mem_support_iff]
      exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)), h⟩⟩
    have hsub : l.Sublist (List.range (t.support.sup id + 1)) := List.filter_sublist
    have hpw : l.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub
    have hnd : l.Nodup := List.nodup_range.sublist hsub
    have hfin : l.toFinset = t.support := by
      ext i; rw [List.mem_toFinset, hmem]
    have hlen : l.length = t.support.card := by
      rw [← hfin, List.toFinset_card_of_nodup hnd]
    have hSe : h2_S N t = h2_Phi N (l.map t) 0 := h2_S_eq hN t l hpw fun i hi =>
      (hmem i).mpr (Finsupp.mem_support_iff.mpr hi)
    have hNe : t.mapDomain τ = h2_mk (l.map t) (l.map τ) := by
      rw [h2_mk_map, ← List.sum_toFinset _ hnd, hfin]
      rfl
    obtain ⟨d, hd, hdl, hdc⟩ := hnet l.length (l.map t) (by simp) fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact h1 i
    have hdc' : List.Forall₂ (fun a b => ‖a - b‖ ≤ δ l.length) d (l.map t) := by
      have := hdc.flip
      exact this.imp fun a b h => by rwa [norm_sub_rev]
    have a1 := hP l.length _ l hsub (fun i hi => hlen ▸ ht i ((hmem i).mp hi)) rfl d hd hdl
    rw [zero_add] at a1
    have a2 := h2_lip hN hdc 0 0
    have a3 := h2_lip hN hdc' 0 0
    rw [sub_zero, hN.zero, add_zero, List.length_map] at a2
    rw [sub_zero, hN.zero, add_zero, hdl] at a3
    have a4 := h2_mk_lip hN (hδ _).le hdc (l.map τ)
    rw [List.length_map] at a4
    have a5 := hN.add (h2_mk d (l.map τ)) (h2_mk (l.map t) (l.map τ) - h2_mk d (l.map τ))
    have a6 := hN.add (h2_mk (l.map t) (l.map τ)) (h2_mk d (l.map τ) - h2_mk (l.map t) (l.map τ))
    rw [add_sub_cancel] at a5 a6
    rw [hN.sub_comm] at a6
    have a7 := hδn l.length
    have b1 : 1 ≤ h2_S N t := by
      rw [← hS.one i0]
      refine hS.mono _ _ fun i => ?_
      by_cases h : i0 = i
      · subst h; simp [hi0]
      · simp [h]
    have b2 : 1 ≤ N (t.mapDomain τ) := by
      rw [← hN.one (τ i0)]
      refine hN.mono _ _ fun i => ?_
      by_cases h : τ i0 = i
      · subst h
        rw [Finsupp.mapDomain_apply hτ.injective]
        simp [hi0]
      · simp [h]
    rw [hNe] at b2 ⊢
    rw [hSe] at b1 ⊢
    have := abs_lt.mp a1
    constructor <;> linarith
  intro t ht
  by_cases h0 : t = 0
  · subst h0
    have e1 : h2_S N 0 = 0 := by
      have := hS.smul 0 0
      simpa using this
    simp [e1, hN.zero]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image t.support (fun i => ‖t i‖)
    (Finsupp.support_nonempty_iff.mpr h0)
  have hpos : 0 < ‖t i0‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hi0)
  have hc : (t i0)⁻¹ ≠ 0 := inv_ne_zero (Finsupp.mem_support_iff.mp hi0)
  have hsupp : ((t i0)⁻¹ • t).support = t.support := Finsupp.support_smul_eq hc
  have := key ((t i0)⁻¹ • t) (by rw [hsupp]; exact ht) (fun i => by
    rw [Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    by_cases hi : i ∈ t.support
    · exact hmax i hi
    · rw [Finsupp.notMem_support_iff.mp hi, norm_zero]; exact hpos.le) ⟨i0, by
    rw [Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_cancel₀ hpos.ne']⟩
  rw [Finsupp.mapDomain_smul, hS.smul, hN.smul, norm_inv] at this
  have hp : 0 < ‖t i0‖⁻¹ := by positivity
  constructor
  · refine le_of_mul_le_mul_left ?_ hp
    linarith [this.1]
  · refine le_of_mul_le_mul_left ?_ hp
    linarith [this.2]

/-- Largest norm of a dominated combination. -/
noncomputable def h2_N {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (g : ℕ → X) (t : ℕ →₀ 𝕜) : ℝ :=
  sSup ((fun s : ℕ →₀ 𝕜 => ‖LC g s‖) '' {s | ∀ i, ‖s i‖ ≤ ‖t i‖})

theorem h2_dom {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (K : ℝ) (he : Uncond 𝕜 e K) (c : ℕ → 𝕜) (s t : ℕ →₀ 𝕜)
    (h : ∀ i, ‖s i‖ ≤ ‖t i‖) :
    ‖LC (fun i => c i • e i) s‖ ≤ K * ‖LC (fun i => c i • e i) t‖ := by
  have hz : ∀ i, t i = 0 → s i = 0 := fun i hi => by
    have := h i
    rw [hi, norm_zero] at this
    exact norm_le_zero_iff.mp this
  have h1 := he t.support (fun i => t i * c i) (fun i => s i / t i) fun i => by
    rw [norm_div]
    exact div_le_one_of_le₀ (h i) (norm_nonneg _)
  have e1 : LC (fun i => c i • e i) s = ∑ i ∈ t.support, (s i / t i * (t i * c i)) • e i := by
    rw [LC, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset s (s := t.support)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finsupp.mem_support_iff.mp hi
      rw [smul_smul]
      congr 1
      field_simp
    · intro i hi
      exact Finsupp.mem_support_iff.mpr fun h' => Finsupp.mem_support_iff.mp hi (hz i h')
    · simp
  have e2 : LC (fun i => c i • e i) t = ∑ i ∈ t.support, (t i * c i) • e i := by
    rw [LC, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  rw [e1, e2]
  exact h1

theorem h2_N_props {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (g : ℕ → X) (K : ℝ) (hg : ∀ i, ‖g i‖ = 1)
    (hK : ∀ s t : ℕ →₀ 𝕜, (∀ i, ‖s i‖ ≤ ‖t i‖) → ‖LC g s‖ ≤ K * ‖LC g t‖) :
    h2_LN (h2_N g : (ℕ →₀ 𝕜) → ℝ) ∧ ∀ t : ℕ →₀ 𝕜, ‖LC g t‖ ≤ h2_N g t ∧
      h2_N g t ≤ K * ‖LC g t‖ := by
  have hne : ∀ t : ℕ →₀ 𝕜,
      ((fun s : ℕ →₀ 𝕜 => ‖LC g s‖) '' {s | ∀ i, ‖s i‖ ≤ ‖t i‖}).Nonempty :=
    fun t => ⟨_, t, fun _ => le_rfl, rfl⟩
  have hbd : ∀ t : ℕ →₀ 𝕜,
      BddAbove ((fun s : ℕ →₀ 𝕜 => ‖LC g s‖) '' {s | ∀ i, ‖s i‖ ≤ ‖t i‖}) := by
    rintro t
    refine ⟨K * ‖LC g t‖, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hK s t hs
  have hle : ∀ s t : ℕ →₀ 𝕜, (∀ i, ‖s i‖ ≤ ‖t i‖) → ‖LC g s‖ ≤ h2_N g t :=
    fun s t h => le_csSup (hbd t) ⟨s, h, rfl⟩
  have hup : ∀ (t : ℕ →₀ 𝕜) (B : ℝ), (∀ s : ℕ →₀ 𝕜, (∀ i, ‖s i‖ ≤ ‖t i‖) → ‖LC g s‖ ≤ B) →
      h2_N g t ≤ B := by
    intro t B h
    refine csSup_le (hne t) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have hsm : ∀ (c : 𝕜) (t : ℕ →₀ 𝕜), h2_N g (c • t) ≤ ‖c‖ * h2_N g t := by
    intro c t
    refine hup _ _ fun s hs => ?_
    by_cases hc : c = 0
    · subst hc
      have : s = 0 := by
        ext i
        have := hs i
        rw [zero_smul, Finsupp.zero_apply, norm_zero] at this
        exact norm_le_zero_iff.mp this
      subst this
      simp
    · have e : s = c • (c⁻¹ • s) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [e, map_smul, norm_smul]
      refine mul_le_mul_of_nonneg_left (hle _ _ fun i => ?_) (norm_nonneg _)
      have := hs i
      rw [Finsupp.smul_apply, smul_eq_mul, norm_mul] at this ⊢
      rw [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc)]
      exact this
  refine ⟨⟨fun s t => ?_, fun c t => ?_, fun s t h => ?_, fun i => ?_⟩, fun t =>
    ⟨hle t t fun _ => le_rfl, hup t _ fun s hs => hK s t hs⟩⟩
  · refine hup _ _ fun r hr => ?_
    let a : ℕ → 𝕜 := fun i => ((‖s i‖ / (‖s i‖ + ‖t i‖) : ℝ) : 𝕜)
    let b : ℕ → 𝕜 := fun i => ((‖t i‖ / (‖s i‖ + ‖t i‖) : ℝ) : 𝕜)
    have hr' : ∀ i, ‖r i‖ ≤ ‖s i‖ + ‖t i‖ := fun i => (hr i).trans (norm_add_le _ _)
    let r1 : ℕ →₀ 𝕜 := Finsupp.onFinset r.support (fun i => a i * r i) fun i hi =>
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
    let r2 : ℕ →₀ 𝕜 := Finsupp.onFinset r.support (fun i => b i * r i) fun i hi =>
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
    have e : r = r1 + r2 := by
      ext i
      change r i = a i * r i + b i * r i
      by_cases h : ‖s i‖ + ‖t i‖ = 0
      · have := hr' i
        rw [h] at this
        rw [norm_le_zero_iff.mp this]; simp
      · have : a i + b i = 1 := by
          simp only [a, b]
          rw [← RCLike.ofReal_add, ← add_div, div_self h, RCLike.ofReal_one]
        rw [← add_mul, this, one_mul]
    have hq : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → z ≤ x + y → x / (x + y) * z ≤ x := by
      intro x y z hx hy hz h
      rcases (add_nonneg hx hy).eq_or_lt with h0 | h0
      · rw [← h0, div_zero, zero_mul]; exact hx
      · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
        exact mul_le_mul_of_nonneg_left h hx
    rw [e, map_add]
    refine (norm_add_le _ _).trans (add_le_add (hle _ _ fun i => ?_) (hle _ _ fun i => ?_))
    · change ‖a i * r i‖ ≤ _
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      exact hq _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hr' i)
    · change ‖b i * r i‖ ≤ _
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), add_comm ‖s i‖]
      exact hq _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by
        rw [add_comm]; exact hr' i)
  · refine le_antisymm (hsm c t) ?_
    by_cases hc : c = 0
    · subst hc
      rw [norm_zero, zero_mul]
      exact (norm_nonneg _).trans (hle 0 _ (by simp))
    · have := hsm c⁻¹ (c • t)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at this
      rwa [← inv_mul_le_iff₀ (by positivity), inv_inv] at this
  · exact hup _ _ fun r hr => hle _ _ fun i => (hr i).trans (h i)
  · refine le_antisymm (hup _ _ fun s hs => ?_) ?_
    · have e : s = Finsupp.single i (s i) := by
        ext j
        by_cases h : i = j
        · subst h; simp
        · have := hs j
          rw [Finsupp.single_eq_of_ne (Ne.symm h), norm_zero] at this
          rw [norm_le_zero_iff.mp this, Finsupp.single_eq_of_ne (Ne.symm h)]
      have := hs i
      rw [Finsupp.single_eq_same, norm_one] at this
      rw [e, LC, Finsupp.linearCombination_single, norm_smul, hg, mul_one]
      exact this
    · have := hle (Finsupp.single i 1 : ℕ →₀ 𝕜) _ fun _ => le_rfl
      rwa [LC, Finsupp.linearCombination_single, one_smul, hg] at this

theorem spread_model {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (K : ℝ) (h0 : ∀ i, e i ≠ 0) (he : Uncond 𝕜 e K) :
    ∃ S : (ℕ →₀ 𝕜) → ℝ, SNorm S ∧ Prov (norm : X → ℝ) S := by
  classical
  let g : ℕ → X := fun i => ((‖e i‖⁻¹ : ℝ) : 𝕜) • e i
  have hg : ∀ i, ‖g i‖ = 1 := fun i => by
    have := norm_pos_iff.mpr (h0 i)
    simp only [g, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    exact inv_mul_cancel₀ this.ne'
  have hK := h2_dom e K he fun i => ((‖e i‖⁻¹ : ℝ) : 𝕜)
  obtain ⟨hN, hNg⟩ := h2_N_props g K hg hK
  obtain ⟨τ, hτ, hr⟩ := h2_real hN
  have hS := h2_snorm hN
  refine ⟨h2_S (h2_N g), hS, 2 + 2 * |K|, g ∘ τ, by linarith [abs_nonneg K], fun l hl q hq hq0 => ?_⟩
  let ρ : ℕ → ℕ := fun i => i + q (i + 1)
  have hρ : StrictMono ρ := fun i j hij => by
    have := hq (Nat.succ_lt_succ hij)
    simp only [ρ]
    exact Nat.add_lt_add hij this
  have hlρ : StrictMono (l ∘ ρ) := hl.comp hρ
  have hLC : ∀ t : ℕ →₀ 𝕜, LC (g ∘ τ ∘ l ∘ ρ) t = LC g ((t.mapDomain (l ∘ ρ)).mapDomain τ) := by
    intro t
    rw [LC, LC, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
    rfl
  have hKa := abs_nonneg K
  have hK2 : K ≤ 2 + 2 * |K| := by
    have := le_abs_self K
    linarith
  refine ⟨g ∘ τ ∘ l ∘ ρ, fun s t hst => ?_, fun m t ht => ?_, fun p σ hσ => ?_⟩
  · have h := hK (s.mapDomain (τ ∘ l ∘ ρ)) (t.mapDomain (τ ∘ l ∘ ρ)) (by
      intro i
      by_cases hi : i ∈ Set.range (τ ∘ l ∘ ρ)
      · obtain ⟨j, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply (hτ.comp hlρ).injective,
          Finsupp.mapDomain_apply (hτ.comp hlρ).injective]
        exact hst j
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hi, norm_zero]
        exact norm_nonneg _)
    change ‖LC g _‖ ≤ K * ‖LC g _‖ at h
    rw [LC, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain] at h
    exact h.trans (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))
  · have hcard : t.support.card ≤ q (m + 1) := by
      have : t.support ⊆ Finset.range (q (m + 1)) := fun i hi => Finset.mem_range.mpr (ht i hi).2
      simpa using Finset.card_le_card this
    have h1 := hr (t.mapDomain (l ∘ ρ)) (by
      rw [Finsupp.mapDomain_support_of_injective hlρ.injective,
        Finset.card_image_of_injective _ hlρ.injective]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have h2 : m ≤ j := hq.le_apply.trans (ht j hj).1
      have h3 : q (m + 1) ≤ q (j + 1) := hq.monotone (by omega)
      have h4 : ρ j ≤ l (ρ j) := hl.le_apply
      have h5 : q (j + 1) ≤ ρ j := Nat.le_add_left _ _
      exact hcard.trans (h3.trans (h5.trans h4)))
    rw [hS.spread _ hlρ] at h1
    have h2 := hNg ((t.mapDomain (l ∘ ρ)).mapDomain τ)
    rw [← hLC] at h2
    have hS0 : 0 ≤ h2_S (h2_N g) t := by
      have := hN.nonneg ((t.mapDomain (l ∘ ρ)).mapDomain τ)
      linarith
    constructor
    · refine h1.1.trans ?_
      have h3 : K * ‖LC (g ∘ τ ∘ l ∘ ρ) t‖ ≤ |K| * ‖LC (g ∘ τ ∘ l ∘ ρ) t‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
      calc _ ≤ (2 * |K|) * ‖LC (g ∘ τ ∘ l ∘ ρ) t‖ := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · refine (h2.1.trans h1.2).trans (mul_le_mul_of_nonneg_right (by linarith) hS0)
  · have hσm : StrictMono σ := strictMono_nat_of_lt_succ fun i =>
      (hσ i).2.trans_le (hσ (i + 1)).1
    refine ⟨ρ ∘ σ, hρ.comp hσm, fun t => ?_⟩
    have h1 : (1 : ℝ) ≤ 2 + 2 * |K| := by linarith
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) h1, le_mul_of_one_le_left (norm_nonneg _) h1⟩


/-- Block function: value `a m` on the interval `[o m, o m + N m)`, `m < M`. -/
noncomputable def h3_blk {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (M : ℕ) (a : ℕ → ℝ) : ℕ →₀ 𝕜 :=
  ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Ico (o m) (o m + N m), Finsupp.single j ((a m : ℝ) : 𝕜)

theorem h3_zero {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) : S 0 = 0 := by
  simpa using hS.smul 0 0

theorem h3_nonneg {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜) :
    0 ≤ S t := by
  have := hS.mono 0 t (by simp)
  rwa [h3_zero hS] at this

theorem h3_sum {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) {ι : Type} (A : Finset ι)
    (f : ι → ℕ →₀ 𝕜) : S (∑ i ∈ A, f i) ≤ ∑ i ∈ A, S (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [h3_zero hS]
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hS.add _ _).trans (add_le_add le_rfl ih)

theorem h3_ext (c : ℕ) (f : ℕ → ℕ) (hf : ∀ i j, i < j → j < c → f i < f j) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i < c, χ i = f i := by
  refine ⟨fun i => if i < c then f i else (∑ j ∈ Finset.range c, f j) + i + 1,
    strictMono_nat_of_lt_succ ?_, fun i hi => if_pos hi⟩
  intro i
  by_cases h1 : i + 1 < c
  · simp only [if_pos h1, if_pos (show i < c by omega)]
    exact hf _ _ (Nat.lt_succ_self _) h1
  · simp only [if_neg h1]
    by_cases h2 : i < c
    · simp only [if_pos h2]
      have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h2)
      omega
    · simp only [if_neg h2]
      omega

theorem h3_spread_on {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜)
    (ψ : ℕ → ℕ) (hψ : ∀ i ∈ t.support, ∀ j ∈ t.support, i < j → ψ i < ψ j) :
    S (t.mapDomain ψ) = S t := by
  let c := t.support.card
  let e := t.support.orderEmbOfFin (rfl : t.support.card = c)
  obtain ⟨χ, hχ, he⟩ := h3_ext c (fun i => if h : i < c then e ⟨i, h⟩ else 0) (by
    intro i j hij hj
    have hi := hij.trans hj
    simp only [dif_pos hi, dif_pos hj]
    exact e.strictMono (Fin.mk_lt_mk.2 hij))
  have he' : ∀ i (h : i < c), χ i = e ⟨i, h⟩ := fun i h => by rw [he i h, dif_pos h]
  have hr : ∀ j ∈ t.support, ∃ i < c, χ i = j := by
    intro j hj
    have : j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨k, hk⟩ := this
    exact ⟨k, k.2, by rw [he' _ k.2]; exact hk⟩
  have h1 : (t.comapDomain χ hχ.injective.injOn).mapDomain χ = t := by
    apply Finsupp.mapDomain_comapDomain χ hχ.injective
    intro j hj
    obtain ⟨i, _, hi⟩ := hr j hj
    exact ⟨i, hi⟩
  set t0 := t.comapDomain χ hχ.injective.injOn with ht0
  have h2 : ∀ i ∈ t0.support, i < c := by
    intro i hi
    have hi' : χ i ∈ t.support := by
      rw [ht0, Finsupp.comapDomain_support] at hi
      simpa using hi
    obtain ⟨k, hk, hk2⟩ := hr _ hi'
    rw [← hχ.injective hk2]
    exact hk
  have h3 : ∀ i < c, χ i ∈ t.support := by
    intro i hi
    rw [he' i hi]
    exact Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨χ2, hχ2, he2⟩ := h3_ext c (ψ ∘ χ) (fun i j hij hj =>
    hψ _ (h3 i (hij.trans hj)) _ (h3 j hj) (hχ hij))
  have h4 : t.mapDomain ψ = t0.mapDomain χ2 := by
    rw [← h1, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun i hi => (he2 i (h2 i hi)).symm
  rw [h4, hS.spread χ2 hχ2, ← hS.spread χ hχ t0, h1]

theorem h3_le {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (s t : ℕ →₀ 𝕜)
    (ψ : ℕ → ℕ) (hψ : ∀ i ∈ s.support, ∀ j ∈ s.support, i < j → ψ i < ψ j)
    (h : ∀ i ∈ s.support, ‖s i‖ ≤ ‖t (ψ i)‖) : S s ≤ S t := by
  classical
  rw [← h3_spread_on hS s ψ hψ]
  apply hS.mono
  intro i
  by_cases hi : i ∈ s.support.image ψ
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have hinj : Set.InjOn ψ (s.support : Set ℕ) := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact absurd hab (hψ a ha b hb h1).ne
      · exact h1
      · exact absurd hab (hψ b hb a ha h1).ne'
    rw [Finsupp.mapDomain_apply' (s.support : Set ℕ) s (Set.Subset.refl _) hinj hj]
    exact h j hj
  · have : (s.mapDomain ψ) i = 0 := by
      by_contra h0
      exact hi (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h0))
    rw [this, norm_zero]
    exact norm_nonneg _

theorem h3_gap {o N : ℕ → ℕ} (ho : ∀ m, o m + N m ≤ o (m + 1)) {m m' : ℕ} (h : m < m') :
    o m + N m ≤ o m' := by
  induction m', h using Nat.le_induction with
  | base => exact ho m
  | succ k _ ih =>
    have := ho k
    omega

theorem h3_idx {o N : ℕ → ℕ} (ho : ∀ m, o m + N m ≤ o (m + 1)) {m m' j j' : ℕ}
    (h : j ∈ Finset.Ico (o m) (o m + N m)) (h' : j' ∈ Finset.Ico (o m') (o m' + N m'))
    (hj : j ≤ j') : m ≤ m' := by
  by_contra hc
  have := h3_gap ho (not_le.1 hc)
  rw [Finset.mem_Ico] at h h'
  omega

theorem h3_lt {o N : ℕ → ℕ} (ho : ∀ m, o m + N m ≤ o (m + 1)) {m m' j j' : ℕ}
    (h : j ∈ Finset.Ico (o m) (o m + N m)) (h' : j' ∈ Finset.Ico (o m') (o m' + N m'))
    (hm : m ≤ m') (he : m = m' → j < j') : j < j' := by
  rcases hm.lt_or_eq with h1 | h1
  · have := h3_gap ho h1
    rw [Finset.mem_Ico] at h h'
    omega
  · exact he h1

/-- Cell index of a point. -/
noncomputable def h3_c (o N : ℕ → ℕ) (M : ℕ) (j : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m, m < M ∧ j ∈ Finset.Ico (o m) (o m + N m) then h.choose else 0

theorem h3_c_eq {o N : ℕ → ℕ} (ho : ∀ m, o m + N m ≤ o (m + 1)) {M m j : ℕ} (hm : m < M)
    (hj : j ∈ Finset.Ico (o m) (o m + N m)) : h3_c o N M j = m := by
  have h : ∃ m, m < M ∧ j ∈ Finset.Ico (o m) (o m + N m) := ⟨m, hm, hj⟩
  unfold h3_c
  rw [dif_pos h]
  exact le_antisymm (h3_idx ho h.choose_spec.2 hj le_rfl) (h3_idx ho hj h.choose_spec.2 le_rfl)

theorem h3_blk_eq {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (M : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (h3_blk o N M a : ℕ →₀ 𝕜) j = ∑ m ∈ Finset.range M,
      if j ∈ Finset.Ico (o m) (o m + N m) then ((a m : ℝ) : 𝕜) else 0 := by
  unfold h3_blk
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

theorem h3_blk_apply {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (ho : ∀ m, o m + N m ≤ o (m + 1))
    (M : ℕ) (a : ℕ → ℝ) (m : ℕ) (hm : m < M) (j : ℕ) (hj : j ∈ Finset.Ico (o m) (o m + N m)) :
    (h3_blk o N M a : ℕ →₀ 𝕜) j = ((a m : ℝ) : 𝕜) := by
  rw [h3_blk_eq, Finset.sum_eq_single m, if_pos hj]
  · intro m' _ hne
    rw [if_neg]
    intro hj'
    exact hne (le_antisymm (h3_idx ho hj' hj le_rfl) (h3_idx ho hj hj' le_rfl))
  · intro h
    exact absurd (Finset.mem_range.2 hm) h

theorem h3_blk_zero {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (M : ℕ) (a : ℕ → ℝ) (j : ℕ)
    (hj : ∀ m < M, j ∉ Finset.Ico (o m) (o m + N m)) : (h3_blk o N M a : ℕ →₀ 𝕜) j = 0 := by
  rw [h3_blk_eq]
  exact Finset.sum_eq_zero fun m hm => if_neg (hj m (Finset.mem_range.1 hm))

theorem h3_dil {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (hn : 0 < n) (x : ℕ →₀ 𝕜) (i : ℕ) :
    dil n x i = x (i / n) := by
  unfold dil
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (i % n)]
  · have h1 : Function.Injective fun j => n * j + i % n := by
      intro a b h
      have h2 : n * a = n * b := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left hn h2
    have h2 := Finsupp.mapDomain_apply h1 x (i / n)
    rwa [Nat.div_add_mod] at h2
  · intro r hr hne
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    apply hne
    rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hn)) h

theorem h3_dil_pow {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (n : ℕ) (hn : 2 ≤ n)
    (hd : ∀ x, 2 * S x ≤ S (dil n x)) (k : ℕ) (x : ℕ →₀ 𝕜) :
    2 ^ k * S x ≤ S (dil (n ^ k) x) := by
  have hn0 : 0 < n := by omega
  induction k with
  | zero =>
    have : dil (n ^ 0) x = x := by
      ext i
      rw [h3_dil _ (by simp)]
      simp
    rw [this]
    simp
  | succ k ih =>
    have : dil (n ^ (k + 1)) x = dil n (dil (n ^ k) x) := by
      ext i
      rw [h3_dil _ (by positivity), h3_dil _ hn0, h3_dil _ (by positivity), Nat.div_div_eq_div_mul,
        pow_succ']
    rw [this]
    have := hd (dil (n ^ k) x)
    rw [pow_succ]
    linarith

/-- Finite sequence with values `f` on `A`. -/
noncomputable def h3_mk {𝕜 : Type} [RCLike 𝕜] (A : Finset ℕ) (f : ℕ → 𝕜) : ℕ →₀ 𝕜 :=
  Finsupp.onFinset A (fun j => if j ∈ A then f j else 0) (fun j hj => by
    by_contra h
    exact hj (if_neg h))

theorem h3_mk_apply {𝕜 : Type} [RCLike 𝕜] (A : Finset ℕ) (f : ℕ → 𝕜) (j : ℕ) :
    h3_mk A f j = if j ∈ A then f j else 0 := rfl

theorem h3_mk_supp {𝕜 : Type} [RCLike 𝕜] {A : Finset ℕ} {f : ℕ → 𝕜} {j : ℕ}
    (h : j ∈ (h3_mk A f).support) : j ∈ A ∧ f j ≠ 0 := by
  rw [Finsupp.mem_support_iff, h3_mk_apply] at h
  by_cases hj : j ∈ A
  · rw [if_pos hj] at h
    exact ⟨hj, h⟩
  · exact absurd (if_neg hj) h

theorem h3_cyc (N Q u : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N * Q), f ((u + i) % N) = Q * ∑ r ∈ Finset.range N, f r := by
  have G : ∀ u, ∑ r ∈ Finset.range N, f ((u + r) % N) = ∑ r ∈ Finset.range N, f r := by
    intro u
    induction u with
    | zero =>
      apply Finset.sum_congr rfl
      intro r hr
      rw [zero_add, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
    | succ u ih =>
      have h1 := Finset.sum_range_succ (fun r => f ((u + r) % N)) N
      have h2 := Finset.sum_range_succ' (fun r => f ((u + r) % N)) N
      rw [h1, ih] at h2
      simp only [Nat.add_mod_right, add_zero] at h2
      have h3 : ∑ r ∈ Finset.range N, f ((u + 1 + r) % N) =
          ∑ r ∈ Finset.range N, f ((u + (r + 1)) % N) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [show u + 1 + r = u + (r + 1) by ring]
      rw [h3]
      linarith
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h3 : ∑ r ∈ Finset.range N, f ((u + (N * Q + r)) % N) = ∑ r ∈ Finset.range N, f r := by
      rw [← G u]
      apply Finset.sum_congr rfl
      intro r _
      rw [show u + (N * Q + r) = u + r + N * Q by ring, Nat.add_mul_mod_self_left]
    rw [h3]
    push_cast
    ring

theorem h3_avg {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (o N : ℕ → ℕ)
    (ho : ∀ m, o m + N m ≤ o (m + 1)) (hN : ∀ m, 0 < N m) (M : ℕ) (a : ℕ → ℝ)
    (ha0 : ∀ m, 0 ≤ a m) (h : ℕ →₀ 𝕜)
    (ha : ∀ m < M, a m * N m ≤ ∑ j ∈ Finset.Ico (o m) (o m + N m), ‖h j‖) :
    S (h3_blk o N M a) ≤ 2 * S h := by
  classical
  let c := h3_c o N M
  let A := (Finset.range M).biUnion fun m => Finset.Ico (o m) (o m + N m)
  have hA : ∀ j ∈ A, ∃ m < M, j ∈ Finset.Ico (o m) (o m + N m) := by
    intro j hj
    obtain ⟨m, hm, hj⟩ := Finset.mem_biUnion.1 hj
    exact ⟨m, Finset.mem_range.1 hm, hj⟩
  have hA' : ∀ m < M, ∀ j ∈ Finset.Ico (o m) (o m + N m), j ∈ A := fun m hm j hj =>
    Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hm, hj⟩
  let P := ∏ m ∈ Finset.range M, N m
  have hP : 0 < P := Finset.prod_pos fun m _ => hN m
  let W : ℕ → ℕ →₀ 𝕜 := fun i => h3_mk A fun j =>
    if (j - o (c j)) + i % N (c j) < N (c j) then ((‖h (j + i % N (c j))‖ : ℝ) : 𝕜) else 0
  let V : ℕ → ℕ →₀ 𝕜 := fun i => h3_mk A fun j =>
    if (j - o (c j)) + i % N (c j) < N (c j) then 0 else
      ((‖h (j + i % N (c j) - N (c j))‖ : ℝ) : 𝕜)
  have hW : ∀ i, S (W i) ≤ S h := by
    intro i
    have key : ∀ j ∈ (W i).support, ∃ m < M, c j = m ∧ j ∈ Finset.Ico (o m) (o m + N m) ∧
        j + i % N m < o m + N m := by
      intro j hj
      obtain ⟨h1, h2⟩ := h3_mk_supp hj
      obtain ⟨m, hm, hjm⟩ := hA j h1
      have hc : c j = m := h3_c_eq ho hm hjm
      refine ⟨m, hm, hc, hjm, ?_⟩
      by_contra h3
      apply h2
      rw [hc, if_neg]
      rw [Finset.mem_Ico] at hjm
      omega
    apply h3_le hS _ h fun j => j + i % N (c j)
    · intro j hj j' hj' hlt
      obtain ⟨m, hm, hc, hjm, h3⟩ := key j hj
      obtain ⟨m', hm', hc', hjm', h3'⟩ := key j' hj'
      rw [hc, hc']
      have hmm := h3_idx ho hjm hjm' hlt.le
      rw [Finset.mem_Ico] at hjm hjm'
      refine h3_lt ho (Finset.mem_Ico.2 ⟨by omega, h3⟩) (Finset.mem_Ico.2 ⟨by omega, h3'⟩) hmm ?_
      rintro rfl
      omega
    · intro j hj
      have h1 := h3_mk_supp hj
      change ‖h3_mk A _ j‖ ≤ _
      rw [h3_mk_apply, if_pos h1.1]
      split_ifs
      · rw [RCLike.norm_ofReal, abs_norm]
      · rw [norm_zero]
        exact norm_nonneg _
  have hV : ∀ i, S (V i) ≤ S h := by
    intro i
    have key : ∀ j ∈ (V i).support, ∃ m < M, c j = m ∧ j ∈ Finset.Ico (o m) (o m + N m) ∧
        o m + N m ≤ j + i % N m := by
      intro j hj
      obtain ⟨h1, h2⟩ := h3_mk_supp hj
      obtain ⟨m, hm, hjm⟩ := hA j h1
      have hc : c j = m := h3_c_eq ho hm hjm
      refine ⟨m, hm, hc, hjm, ?_⟩
      by_contra h3
      apply h2
      rw [hc, if_pos]
      rw [Finset.mem_Ico] at hjm
      omega
    apply h3_le hS _ h fun j => j + i % N (c j) - N (c j)
    · intro j hj j' hj' hlt
      obtain ⟨m, hm, hc, hjm, h3⟩ := key j hj
      obtain ⟨m', hm', hc', hjm', h3'⟩ := key j' hj'
      rw [hc, hc']
      have hmm := h3_idx ho hjm hjm' hlt.le
      have r1 := Nat.mod_lt i (hN m)
      have r2 := Nat.mod_lt i (hN m')
      rw [Finset.mem_Ico] at hjm hjm'
      refine h3_lt ho (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩) hmm ?_
      rintro rfl
      omega
    · intro j hj
      have h1 := h3_mk_supp hj
      change ‖h3_mk A _ j‖ ≤ _
      rw [h3_mk_apply, if_pos h1.1]
      split_ifs
      · rw [norm_zero]
        exact norm_nonneg _
      · rw [RCLike.norm_ofReal, abs_norm]
  have hpt : ∀ j, ‖((P : ℝ) : 𝕜) • (h3_blk o N M a : ℕ →₀ 𝕜) j‖ ≤
      ‖(∑ i ∈ Finset.range P, (W i + V i)) j‖ := by
    intro j
    by_cases hj : ∃ m < M, j ∈ Finset.Ico (o m) (o m + N m)
    · obtain ⟨m, hm, hjm⟩ := hj
      have hc : c j = m := h3_c_eq ho hm hjm
      have hjA := hA' m hm j hjm
      rw [h3_blk_apply o N ho M a m hm j hjm, Finsupp.finsetSum_apply]
      let f : ℕ → ℝ := fun r => ‖h (o m + r)‖
      have e1 : ∀ i ∈ Finset.range P, (W i + V i) j = ((f ((j - o m + i) % N m) : ℝ) : 𝕜) := by
        intro i _
        rw [Finsupp.add_apply]
        change h3_mk A _ j + h3_mk A _ j = _
        rw [h3_mk_apply, h3_mk_apply, if_pos hjA, if_pos hjA, hc]
        rw [Finset.mem_Ico] at hjm
        have r1 := Nat.mod_lt i (hN m)
        have e2 : (j - o m + i) % N m = (j - o m + i % N m) % N m := by
          rw [Nat.add_mod_mod]
        by_cases h1 : j - o m + i % N m < N m
        · rw [if_pos h1, if_pos h1, add_zero, e2, Nat.mod_eq_of_lt h1]
          simp only [f]
          rw [show o m + (j - o m + i % N m) = j + i % N m by omega]
        · have e6 : (j - o m + i % N m) % N m = j - o m + i % N m - N m := by
            rw [Nat.mod_eq_sub_mod (by omega : N m ≤ j - o m + i % N m), Nat.mod_eq_of_lt (by omega)]
          rw [if_neg h1, if_neg h1, zero_add, e2, e6]
          simp only [f]
          rw [show o m + (j - o m + i % N m - N m) = j + i % N m - N m by omega]
      obtain ⟨Q, hQ⟩ : N m ∣ P := Finset.dvd_prod_of_mem N (Finset.mem_range.2 hm)
      have e3 : ∑ i ∈ Finset.range P, f ((j - o m + i) % N m) = Q * ∑ r ∈ Finset.range (N m), f r := by
        rw [hQ]
        exact h3_cyc _ _ _ (hN m) f
      have e4 : ∑ j ∈ Finset.Ico (o m) (o m + N m), ‖h j‖ = ∑ r ∈ Finset.range (N m), f r := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have e5 := ha m hm
      rw [e4] at e5
      rw [Finset.sum_congr rfl e1, ← RCLike.ofReal_sum, e3, smul_eq_mul, ← RCLike.ofReal_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal]
      apply abs_le_abs_of_nonneg
      · exact mul_nonneg (Nat.cast_nonneg _) (ha0 m)
      · rw [hQ]
        push_cast
        calc (N m : ℝ) * Q * a m = Q * (a m * N m) := by ring
          _ ≤ _ := by gcongr
    · rw [h3_blk_zero o N M a j fun m hm hjm => hj ⟨m, hm, hjm⟩, smul_zero, norm_zero]
      exact norm_nonneg _
  have h1 := hS.mono (((P : ℝ) : 𝕜) • h3_blk o N M a) _ hpt
  have h2 := h3_sum hS (Finset.range P) fun i => W i + V i
  have h3 : ∑ i ∈ Finset.range P, S (W i + V i) ≤ ∑ i ∈ Finset.range P, 2 * S h :=
    Finset.sum_le_sum fun i _ => by
      have := hS.add (W i) (V i)
      linarith [hW i, hV i]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  rw [hS.smul, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg _)] at h1
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  exact le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hP'

theorem h3_lev (g b s0 s1 : ℝ) (hb : 0 ≤ b) (h1 : 0 ≤ s1) (L : ℕ)
    (hL : g ≤ (s0 + L * s1) * b) :
    g ≤ s0 * b + ∑ k ∈ Finset.range L, s1 * (if (s0 + k * s1) * b < g then b else 0) := by
  have key : ∀ L : ℕ, g ≤ s0 * b + ∑ k ∈ Finset.range L, s1 * (if (s0 + k * s1) * b < g then b else 0) ∨
      ((s0 + L * s1) * b < g ∧ s0 * b + ∑ k ∈ Finset.range L,
        s1 * (if (s0 + k * s1) * b < g then b else 0) = (s0 + L * s1) * b) := by
    intro L
    induction L with
    | zero =>
      rcases le_or_gt g (s0 * b) with h | h
      · left; simpa using h
      · right; constructor <;> simp [h]
    | succ L ih =>
      rw [Finset.sum_range_succ]
      rcases ih with h | ⟨h, h'⟩
      · left
        have : 0 ≤ s1 * (if (s0 + L * s1) * b < g then b else 0) := by
          split_ifs <;> positivity
        linarith
      · rw [if_pos h]
        rcases le_or_gt g ((s0 + (L + 1 : ℕ) * s1) * b) with h2 | h2
        · left
          push_cast at h2
          linarith
        · right
          refine ⟨h2, ?_⟩
          push_cast
          linarith
  rcases key L with h | ⟨h, _⟩
  · exact h
  · exact absurd hL (not_le.2 h)

theorem h3_up {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (n : ℕ) (hn : 2 ≤ n)
    (hd : ∀ x, 2 * S x ≤ S (dil n x)) (o N : ℕ → ℕ)
    (ho : ∀ m, o m + N m ≤ o (m + 1)) (hN : ∀ m, 0 < N m) (M : ℕ) (a : ℕ → ℝ)
    (ha0 : ∀ m, 0 ≤ a m) (s0 s1 : ℝ) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h : ℕ →₀ 𝕜)
    (hsupp : ∀ j, h j ≠ 0 → ∃ m < M, j ∈ Finset.Ico (o m) (o m + N m))
    (hc : ∀ m < M, ∀ k : ℕ, ((Finset.Ico (o m) (o m + N m)).filter
      (fun j => (s0 + k * s1) * a m < ‖h j‖)).card * n ^ k ≤ N m) :
    S h ≤ (s0 + 2 * s1) * S (h3_blk o N M a) := by
  classical
  let c := h3_c o N M
  let A := (Finset.range M).biUnion fun m => Finset.Ico (o m) (o m + N m)
  have hA : ∀ j ∈ A, ∃ m < M, j ∈ Finset.Ico (o m) (o m + N m) := by
    intro j hj
    obtain ⟨m, hm, hj⟩ := Finset.mem_biUnion.1 hj
    exact ⟨m, Finset.mem_range.1 hm, hj⟩
  have hA' : ∀ m < M, ∀ j ∈ Finset.Ico (o m) (o m + N m), j ∈ A := fun m hm j hj =>
    Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hm, hj⟩
  let G : ℕ → ℕ → Finset ℕ := fun m k => (Finset.Ico (o m) (o m + N m)).filter
    (fun j => (s0 + k * s1) * a m < ‖h j‖)
  let x : ℕ → ℕ →₀ 𝕜 := fun k => h3_mk A fun j =>
    if (s0 + k * s1) * a (c j) < ‖h j‖ then ((a (c j) : ℝ) : 𝕜) else 0
  set B : ℕ →₀ 𝕜 := h3_blk o N M a with hB
  have hn0 : ∀ k, 0 < n ^ k := fun k => Nat.pow_pos (by omega)
  -- each level is small
  have hx : ∀ k, 2 ^ k * S (x k) ≤ S B := by
    intro k
    refine (h3_dil_pow n hn hd k (x k)).trans ?_
    have key : ∀ i ∈ (dil (n ^ k) (x k)).support, ∃ m < M, c (i / n ^ k) = m ∧
        i / n ^ k ∈ G m k := by
      intro i hi
      rw [Finsupp.mem_support_iff, h3_dil _ (hn0 k), ← Finsupp.mem_support_iff] at hi
      obtain ⟨h2, h3⟩ := h3_mk_supp hi
      obtain ⟨m, hm, hjm⟩ := hA _ h2
      have hcm : c (i / n ^ k) = m := h3_c_eq ho hm hjm
      refine ⟨m, hm, hcm, Finset.mem_filter.2 ⟨hjm, ?_⟩⟩
      by_contra h4
      apply h3
      rw [hcm, if_neg h4]
    let rk : ℕ → ℕ → ℕ := fun m j => ((G m k).filter (· < j)).card
    have hrk : ∀ m, ∀ j ∈ G m k, ∀ j', j < j' → rk m j + 1 ≤ rk m j' := by
      intro m j hj j' hjj
      have : insert j ((G m k).filter (· < j)) ⊆ (G m k).filter (· < j') := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_filter.2 ⟨hj, hjj⟩
        · rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, hy.2.trans hjj⟩
      have h2 := Finset.card_le_card this
      rwa [Finset.card_insert_of_notMem (by simp)] at h2
    have hrk2 : ∀ m, ∀ j ∈ G m k, rk m j + 1 ≤ (G m k).card := by
      intro m j hj
      have : insert j ((G m k).filter (· < j)) ⊆ G m k := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hj
        · exact (Finset.mem_filter.1 hy).1
      have h2 := Finset.card_le_card this
      rwa [Finset.card_insert_of_notMem (by simp)] at h2
    let ψ : ℕ → ℕ := fun i => o (c (i / n ^ k)) + (n ^ k * rk (c (i / n ^ k)) (i / n ^ k) + i % n ^ k)
    have hψ : ∀ m < M, ∀ i, c (i / n ^ k) = m → i / n ^ k ∈ G m k →
        ψ i ∈ Finset.Ico (o m) (o m + N m) := by
      intro m hm i hci hi
      have h2 := hc m hm k
      have h3 := Nat.mul_le_mul_left (n ^ k) (hrk2 m _ hi)
      have h4 := Nat.mod_lt i (hn0 k)
      have h5 : n ^ k * (G m k).card ≤ N m := by rw [mul_comm]; exact h2
      rw [Nat.mul_add, Nat.mul_one] at h3
      simp only [ψ, hci, Finset.mem_Ico]
      generalize i % n ^ k = r at *
      omega
    apply h3_le hS _ B ψ
    · intro i hi j hj hij
      obtain ⟨m, hm, hci, hgi⟩ := key i hi
      obtain ⟨m', hm', hcj, hgj⟩ := key j hj
      have hq : i / n ^ k ≤ j / n ^ k := Nat.div_le_div_right hij.le
      refine h3_lt ho (hψ m hm i hci hgi) (hψ m' hm' j hcj hgj)
        (h3_idx ho (Finset.mem_filter.1 hgi).1 (Finset.mem_filter.1 hgj).1 hq) ?_
      rintro rfl
      simp only [ψ, hci, hcj]
      rcases hq.lt_or_eq with h2 | h2
      · have h3 := Nat.mul_le_mul_left (n ^ k) (hrk m _ hgi _ h2)
        have h4 := Nat.mod_lt i (hn0 k)
        rw [Nat.mul_add, Nat.mul_one] at h3
        generalize i % n ^ k = r at *
        generalize j % n ^ k = r' at *
        omega
      · have h3 := Nat.div_add_mod i (n ^ k)
        have h4 := Nat.div_add_mod j (n ^ k)
        rw [h2] at h3 ⊢
        generalize i % n ^ k = r at *
        generalize j % n ^ k = r' at *
        omega
    · intro i hi
      obtain ⟨m, hm, hci, hgi⟩ := key i hi
      rw [h3_dil _ (hn0 k), hB, h3_blk_apply o N ho M a m hm _ (hψ m hm i hci hgi)]
      change ‖h3_mk A _ _‖ ≤ _
      obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hgi
      rw [h3_mk_apply, if_pos (hA' m hm _ g1), hci, if_pos g2]
  -- empty levels
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ m < M, ∀ j ∈ Finset.Ico (o m) (o m + N m),
      ‖h j‖ ≤ (s0 + L * s1) * a m := by
    refine ⟨∑ m ∈ Finset.range M, N m, fun m hm j hj => ?_⟩
    by_contra h2
    have h3 := hc m hm (∑ m ∈ Finset.range M, N m)
    have h4 : 0 < ((Finset.Ico (o m) (o m + N m)).filter
      (fun j => (s0 + (∑ m ∈ Finset.range M, N m : ℕ) * s1) * a m < ‖h j‖)).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, not_le.1 h2⟩⟩
    have h5 : N m ≤ ∑ m ∈ Finset.range M, N m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hm)
    have h6 : ∑ m ∈ Finset.range M, N m < n ^ ∑ m ∈ Finset.range M, N m :=
      Nat.lt_pow_self (by omega)
    have h7 := Nat.mul_le_mul_right (n ^ ∑ m ∈ Finset.range M, N m) h4
    omega
  have hpt : ∀ j, ‖h j‖ ≤ ‖(((s0 : ℝ) : 𝕜) • B + ∑ k ∈ Finset.range L, ((s1 : ℝ) : 𝕜) • x k) j‖ := by
    intro j
    by_cases hj : h j = 0
    · rw [hj, norm_zero]
      exact norm_nonneg _
    · obtain ⟨m, hm, hjm⟩ := hsupp j hj
      have hcm : c j = m := h3_c_eq ho hm hjm
      have e1 : (((s0 : ℝ) : 𝕜) • B + ∑ k ∈ Finset.range L, ((s1 : ℝ) : 𝕜) • x k) j =
          ((s0 * a m + ∑ k ∈ Finset.range L,
            s1 * (if (s0 + k * s1) * a m < ‖h j‖ then a m else 0) : ℝ) : 𝕜) := by
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, hB,
          h3_blk_apply o N ho M a m hm j hjm, RCLike.ofReal_add, RCLike.ofReal_mul, smul_eq_mul,
          RCLike.ofReal_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [Finsupp.smul_apply, smul_eq_mul, RCLike.ofReal_mul]
        change _ * h3_mk A _ j = _
        rw [h3_mk_apply, if_pos (hA' m hm j hjm), hcm]
        split_ifs <;> simp
      rw [e1, RCLike.norm_ofReal]
      exact (h3_lev _ _ _ _ (ha0 m) h1 L (hL m hm j hjm)).trans (le_abs_self _)
  have hB0 := h3_nonneg hS B
  have h2 := hS.mono h _ hpt
  have h3 := hS.add (((s0 : ℝ) : 𝕜) • B) (∑ k ∈ Finset.range L, ((s1 : ℝ) : 𝕜) • x k)
  have h4 := h3_sum hS (Finset.range L) fun k => ((s1 : ℝ) : 𝕜) • x k
  have h5 : ∑ k ∈ Finset.range L, S (((s1 : ℝ) : 𝕜) • x k) ≤
      ∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k * (s1 * S B) := by
    apply Finset.sum_le_sum
    intro k _
    rw [hS.smul, RCLike.norm_ofReal, abs_of_nonneg h1]
    have h6 : S (x k) ≤ (1 / 2 : ℝ) ^ k * S B := by
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact hx k
    calc s1 * S (x k) ≤ s1 * ((1 / 2 : ℝ) ^ k * S B) := by gcongr
      _ = _ := by ring
  rw [← Finset.sum_mul] at h5
  have h6 := mul_le_mul_of_nonneg_right (sum_geometric_two_le L) (mul_nonneg h1 hB0)
  rw [hS.smul, RCLike.norm_ofReal, abs_of_nonneg h0] at h3
  linarith



theorem h4_enum : ∃ en : ℕ → ℕ → Finset ℕ, ∀ (p : ℕ) (f : Finset ℕ → ℝ),
    ∑ j ∈ Finset.range (2 ^ p), f (en p j) = ∑ t ∈ (Finset.range p).powerset, f t := by
  classical
  have hc : ∀ p : ℕ, (Finset.range p).powerset.card = 2 ^ p := fun p => by
    rw [Finset.card_powerset, Finset.card_range]
  let E : ∀ p : ℕ, (Finset.range p).powerset ≃ Fin (2 ^ p) := fun p => Finset.equivFinOfCardEq (hc p)
  refine ⟨fun p j => if h : j < 2 ^ p then ((E p).symm ⟨j, h⟩).1 else ∅, fun p f => ?_⟩
  rw [Finset.sum_range, ← Finset.sum_coe_sort (Finset.range p).powerset,
    ← Equiv.sum_comp (E p).symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem h4_expreal (b : ℕ → ℝ) (s : Finset ℕ) (hb : ∑ k ∈ s, b k ^ 2 ≤ 1) :
    ∑ t ∈ s.powerset, Real.exp (∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * b k) ≤
      2 ^ s.card * 2 := by
  classical
  have h1 : ∀ t ∈ s.powerset, Real.exp (∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * b k) =
      (∏ i ∈ t, Real.exp (b i)) * ∏ i ∈ s \ t, Real.exp (-b i) := by
    intro t ht
    have hts := Finset.mem_powerset.mp ht
    rw [← Finset.sum_sdiff hts, Real.exp_add, mul_comm, Real.exp_sum, Real.exp_sum]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi, one_mul]
    · exact Finset.prod_congr rfl fun i hi => by
        rw [if_neg (Finset.mem_sdiff.mp hi).2, neg_one_mul]
  rw [Finset.sum_congr rfl h1, ← Finset.prod_add]
  have h2 : ∀ i ∈ s, Real.exp (b i) + Real.exp (-b i) ≤ 2 * Real.exp (b i ^ 2 / 2) := by
    intro i _
    have := Real.cosh_le_exp_half_sq (b i)
    rw [Real.cosh_eq] at this
    linarith
  refine (Finset.prod_le_prod (fun i _ => by positivity) h2).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.sum_div]
  have h3 : Real.exp ((∑ k ∈ s, b k ^ 2) / 2) ≤ 2 := by
    have h4 : Real.exp ((∑ k ∈ s, b k ^ 2) / 2) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h6 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  gcongr

theorem h4_expabs (b : ℕ → ℝ) (s : Finset ℕ) (hb : ∑ k ∈ s, b k ^ 2 ≤ 1) :
    ∑ t ∈ s.powerset, Real.exp |∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * b k| ≤
      2 ^ s.card * 4 := by
  have h1 := h4_expreal b s hb
  have h2 := h4_expreal (fun k => - b k) s (by simpa using hb)
  have h3 : ∀ t ∈ s.powerset, Real.exp |∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * b k| ≤
      Real.exp (∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * b k) +
      Real.exp (∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * (-b k)) := by
    intro t _
    have : ∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * (-b k) =
        - ∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * b k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact Real.exp_abs_le _
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

theorem h4_exp {𝕜 : Type} [RCLike 𝕜] (c : ℕ → 𝕜) (s : Finset ℕ) (hc : ∑ k ∈ s, ‖c k‖ ^ 2 ≤ 1) :
    ∑ t ∈ s.powerset, Real.exp (‖Sg c s t‖ / 2) ≤ 2 ^ s.card * 4 := by
  have k1 := h4_expabs (fun k => RCLike.re (c k)) s (le_trans (Finset.sum_le_sum fun k _ => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm _) 2) hc)
  have k2 := h4_expabs (fun k => RCLike.im (c k)) s (le_trans (Finset.sum_le_sum fun k _ => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_im_le_norm _) 2) hc)
  have h3 : ∀ t ∈ s.powerset, Real.exp (‖Sg c s t‖ / 2) ≤
      (Real.exp |∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * RCLike.re (c k)| +
      Real.exp |∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * RCLike.im (c k)|) / 2 := by
    intro t _
    have e1 : ∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * RCLike.re (c k) =
        RCLike.re (Sg c s t) := by
      unfold Sg
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    have e2 : ∑ k ∈ s, (if k ∈ t then (1 : ℝ) else -1) * RCLike.im (c k) =
        RCLike.im (Sg c s t) := by
      unfold Sg
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [e1, e2]
    generalize Sg c s t = z
    have h4 : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
      conv_lhs => rw [← RCLike.re_add_im z]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      refine add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) ?_)
      rcases RCLike.I_mul_I_ax (K := 𝕜) with h | h
      · simp [h]
      · have h1 := congrArg norm h
        rw [norm_mul, norm_neg, norm_one] at h1
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    have h5 : Real.exp (‖z‖ / 2) ≤ Real.exp (|RCLike.re z| / 2) * Real.exp (|RCLike.im z| / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h6 : Real.exp (|RCLike.re z| / 2) ^ 2 = Real.exp |RCLike.re z| := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h7 : Real.exp (|RCLike.im z| / 2) ^ 2 = Real.exp |RCLike.im z| := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← h6, ← h7]
    nlinarith [sq_nonneg (Real.exp (|RCLike.re z| / 2) - Real.exp (|RCLike.im z| / 2))]
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- Rademacher sums have exponentially small tails, with the constants needed by `h3_up`. -/
theorem h4_tail {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (hn : 2 ≤ n) (c : ℕ → 𝕜) (s : Finset ℕ) (k : ℕ) :
    ((s.powerset.filter (fun t => (2 * Real.log 4 + k * (2 * Real.log n)) *
      √(∑ i ∈ s, ‖c i‖ ^ 2) < ‖Sg c s t‖)).card : ℝ) * (n : ℝ) ^ k ≤ 2 ^ s.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set α := √(∑ i ∈ s, ‖c i‖ ^ 2) with hα
  have hαs : α ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  rcases hα0.eq_or_lt with h0 | h0
  · have hz : ∀ i ∈ s, c i = 0 := by
      have h1 : ∑ i ∈ s, ‖c i‖ ^ 2 = 0 := by rw [← hαs, ← h0]; norm_num
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h1 i hi
      exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    have h2 : (s.powerset.filter (fun t => (2 * Real.log 4 + k * (2 * Real.log n)) *
        α < ‖Sg c s t‖)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun t _ => ?_
      have : Sg c s t = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, mul_zero]
      rw [this, ← h0]
      simp
    rw [h2]
    simp
  · have hα' : (α : 𝕜) ≠ 0 := by exact_mod_cast h0.ne'
    have h1 := h4_exp (fun i => (α : 𝕜)⁻¹ * c i) s (by
      have : ∀ i ∈ s, ‖(α : 𝕜)⁻¹ * c i‖ ^ 2 = (α ^ 2)⁻¹ * ‖c i‖ ^ 2 := by
        intro i _
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos h0, mul_pow, inv_pow]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← hαs]
      exact (inv_mul_cancel₀ (by positivity)).le)
    have h2 : ∀ t, ‖Sg (fun i => (α : 𝕜)⁻¹ * c i) s t‖ = α⁻¹ * ‖Sg c s t‖ := by
      intro t
      have : Sg (fun i => (α : 𝕜)⁻¹ * c i) s t = (α : 𝕜)⁻¹ * Sg c s t := by
        unfold Sg
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos h0]
    have h3 : ∀ t ∈ s.powerset.filter (fun t => (2 * Real.log 4 + k * (2 * Real.log n)) *
        α < ‖Sg c s t‖), 4 * (n : ℝ) ^ k ≤
          Real.exp (‖Sg (fun i => (α : 𝕜)⁻¹ * c i) s t‖ / 2) := by
      intro t ht
      have h4 := (Finset.mem_filter.mp ht).2
      rw [h2]
      have h5 : 2 * Real.log 4 + k * (2 * Real.log n) ≤ α⁻¹ * ‖Sg c s t‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ h0]; exact h4.le
      calc 4 * (n : ℝ) ^ k = Real.exp (Real.log 4 + k * Real.log n) := by
            rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log hn0]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h6 := Finset.sum_le_sum h3
    rw [Finset.sum_const, nsmul_eq_mul] at h6
    have h7 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun t =>
      (2 * Real.log 4 + k * (2 * Real.log n)) * α < ‖Sg c s t‖) s.powerset)
      (f := fun t => Real.exp (‖Sg (fun i => (α : 𝕜)⁻¹ * c i) s t‖ / 2))
      (fun t _ _ => (Real.exp_pos _).le)
    have h8 := (h6.trans h7).trans h1
    linarith

/-- Function with value `φ m j` at the point `j` of the `m`-th interval. -/
noncomputable def h4_BL {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (M : ℕ) (φ : ℕ → ℕ → 𝕜) : ℕ →₀ 𝕜 :=
  ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Ico (o m) (o m + N m), Finsupp.single j (φ m j)

theorem h4_BL_apply {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (ho : ∀ m, o m + N m ≤ o (m + 1))
    (M : ℕ) (φ : ℕ → ℕ → 𝕜) (m : ℕ) (hm : m < M) (j : ℕ)
    (hj : j ∈ Finset.Ico (o m) (o m + N m)) : h4_BL o N M φ j = φ m j := by
  classical
  have hlt : ∀ a b, a < b → o a + N a ≤ o b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact ho a
    | succ b _ ih => exact ih.trans ((Nat.le_add_right _ _).trans (ho b))
  unfold h4_BL
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single m]
  · rw [Finsupp.finset_sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      exact Finsupp.single_eq_of_ne' hb
    · intro h; exact absurd hj h
  · intro b _ hb
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    refine Finsupp.single_eq_of_ne' ?_
    rintro rfl
    rw [Finset.mem_Ico] at hi hj
    rcases lt_or_gt_of_ne hb with h | h
    · have := hlt _ _ h; omega
    · have := hlt _ _ h; omega
  · intro h; exact absurd (Finset.mem_range.mpr hm) h

theorem h4_BL_zero {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (M : ℕ) (φ : ℕ → ℕ → 𝕜) (j : ℕ)
    (hj : ∀ m < M, j ∉ Finset.Ico (o m) (o m + N m)) : h4_BL o N M φ j = 0 := by
  classical
  unfold h4_BL
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne' ?_
  rintro rfl
  exact hj m (Finset.mem_range.mp hm) hi

theorem h4_BL_le {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (ho : ∀ m, o m + N m ≤ o (m + 1))
    (M : ℕ) (φ ψ : ℕ → ℕ → 𝕜)
    (h : ∀ m < M, ∀ j ∈ Finset.Ico (o m) (o m + N m), ‖φ m j‖ ≤ ‖ψ m j‖) (j : ℕ) :
    ‖h4_BL o N M φ j‖ ≤ ‖h4_BL o N M ψ j‖ := by
  by_cases hj : ∃ m < M, j ∈ Finset.Ico (o m) (o m + N m)
  · obtain ⟨m, hm, hj⟩ := hj
    rw [h4_BL_apply o N ho M φ m hm j hj, h4_BL_apply o N ho M ψ m hm j hj]
    exact h m hm j hj
  · push Not at hj
    rw [h4_BL_zero o N M φ j hj, h4_BL_zero o N M ψ j hj]

theorem h4_blk {𝕜 : Type} [RCLike 𝕜] (o N : ℕ → ℕ) (M : ℕ) (a : ℕ → ℝ) :
    (h3_blk o N M a : ℕ →₀ 𝕜) = h4_BL o N M (fun m _ => ((a m : ℝ) : 𝕜)) := rfl

theorem h4_S0 {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜) : 0 ≤ S t := by
  have h1 := hS.mono 0 t (by simp)
  have h2 := hS.smul 0 0
  simp only [smul_zero, norm_zero, zero_mul] at h2
  linarith

/-- The Rademacher block function is equivalent to the block function of the Euclidean norms. -/
theorem h4_equiv {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (n : ℕ) (hn : 2 ≤ n)
    (hd : ∀ x, 2 * S x ≤ S (dil n x)) (en : ℕ → ℕ → Finset ℕ)
    (hen : ∀ (p : ℕ) (f : Finset ℕ → ℝ),
      ∑ j ∈ Finset.range (2 ^ p), f (en p j) = ∑ t ∈ (Finset.range p).powerset, f t)
    (p : ℕ → ℕ) (hp : StrictMono p) (ρ : ℕ → ℝ) (hρ : ∀ m, 0 < ρ m) (c : ℕ → ℕ → 𝕜) (M : ℕ) :
    S (h3_blk (fun m => 2 ^ p m) (fun m => 2 ^ p m) M
        (fun m => √(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹)) ≤
      8 * S (h4_BL (fun m => 2 ^ p m) (fun m => 2 ^ p m) M
        (fun m j => (ρ m : 𝕜)⁻¹ * Sg (c m) (Finset.range (p m)) (en (p m) (j - 2 ^ p m)))) ∧
    S (h4_BL (fun m => 2 ^ p m) (fun m => 2 ^ p m) M
        (fun m j => (ρ m : 𝕜)⁻¹ * Sg (c m) (Finset.range (p m)) (en (p m) (j - 2 ^ p m)))) ≤
      (2 * Real.log 4 + 2 * (2 * Real.log n)) *
        S (h3_blk (fun m => 2 ^ p m) (fun m => 2 ^ p m) M
          (fun m => √(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹)) := by
  classical
  have ho : ∀ m, (fun m => 2 ^ p m) m + (fun m => 2 ^ p m) m ≤ (fun m => 2 ^ p m) (m + 1) := by
    intro m
    have h1 : p m + 1 ≤ p (m + 1) := hp (Nat.lt_succ_self m)
    calc 2 ^ p m + 2 ^ p m = 2 ^ (p m + 1) := by ring
      _ ≤ 2 ^ p (m + 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hN : ∀ m, 0 < (fun m => 2 ^ p m) m := fun m => by positivity
  set o : ℕ → ℕ := fun m => 2 ^ p m with hodef
  set h := h4_BL o o M
    (fun m j => (ρ m : 𝕜)⁻¹ * Sg (c m) (Finset.range (p m)) (en (p m) (j - 2 ^ p m))) with hh
  have hval : ∀ m < M, ∀ i, i < 2 ^ p m → ‖h (2 ^ p m + i)‖ =
      (ρ m)⁻¹ * ‖Sg (c m) (Finset.range (p m)) (en (p m) i)‖ := by
    intro m hm i hi
    have := h4_BL_apply o o ho M
      (fun m j => (ρ m : 𝕜)⁻¹ * Sg (c m) (Finset.range (p m)) (en (p m) (j - 2 ^ p m))) m hm
      (2 ^ p m + i) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
        change 2 ^ p m + i < 2 ^ p m + 2 ^ p m; omega⟩)
    rw [hh, this, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hρ m), Nat.add_sub_cancel_left]
  have hsum : ∀ m < M, ∀ f : ℝ → ℝ, ∑ j ∈ Finset.Ico (o m) (o m + o m), f ‖h j‖ =
      ∑ t ∈ (Finset.range (p m)).powerset, f ((ρ m)⁻¹ * ‖Sg (c m) (Finset.range (p m)) t‖) := by
    intro m hm f
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← hen (p m) fun t => f ((ρ m)⁻¹ * ‖Sg (c m) (Finset.range (p m)) t‖)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hval m hm i (Finset.mem_range.mp hi)]
  constructor
  · have h1 := h3_avg hS o o ho hN M
      (fun m => √(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹ / 4)
      (fun m => by have := hρ m; positivity) h (by
        intro m hm
        have h2 := hsum m hm (fun x => x)
        rw [h2, ← Finset.mul_sum]
        have h3 := kh (c m) (Finset.range (p m))
        rw [Finset.card_range] at h3
        have h4 : (0 : ℝ) < (ρ m)⁻¹ := inv_pos.mpr (hρ m)
        have h5 : ((o m : ℕ) : ℝ) = 2 ^ p m := by simp [hodef]
        rw [h5]
        have h6 := mul_le_mul_of_nonneg_left h3 h4.le
        linarith)
    have h2 : (h3_blk o o M (fun m => √(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹) :
        ℕ →₀ 𝕜) = (4 : 𝕜) • h3_blk o o M
          (fun m => √(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹ / 4) := by
      unfold h3_blk
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h2, hS.smul, RCLike.norm_ofNat]
    linarith
  · have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    refine h3_up hS n hn hd o o ho hN M _ (fun m => by have := hρ m; positivity) (2 * Real.log 4)
      (2 * Real.log n) (by positivity) (by positivity) h ?_ ?_
    · intro j hj
      by_contra hno
      push Not at hno
      exact hj (h4_BL_zero o o M _ j hno)
    · intro m hm k
      have h1 := h4_tail n hn (c m) (Finset.range (p m)) k
      rw [Finset.card_range] at h1
      have h2 := hsum m hm (fun x => if (2 * Real.log 4 + k * (2 * Real.log n)) *
        (√(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹) < x then 1 else 0)
      simp only [Finset.sum_boole] at h2
      have h3 : (Finset.range (p m)).powerset.filter (fun t =>
          (2 * Real.log 4 + k * (2 * Real.log n)) *
          (√(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) * (ρ m)⁻¹) <
            (ρ m)⁻¹ * ‖Sg (c m) (Finset.range (p m)) t‖) =
          (Finset.range (p m)).powerset.filter (fun t =>
          (2 * Real.log 4 + k * (2 * Real.log n)) *
          √(∑ i ∈ Finset.range (p m), ‖c m i‖ ^ 2) < ‖Sg (c m) (Finset.range (p m)) t‖) := by
        refine Finset.filter_congr fun t _ => ?_
        rw [← mul_assoc, mul_comm]
        exact mul_lt_mul_iff_right₀ (inv_pos.mpr (hρ m))
      rw [h3] at h2
      rw [← h2] at h1
      have h5 : ((o m : ℕ) : ℝ) = 2 ^ p m := by simp [hodef]
      rw [← h5] at h1
      exact_mod_cast h1

theorem h4_cell (q : ℕ → ℕ) (hq : StrictMono q) (hq0 : q 0 = 0) :
    ∃ cl : ℕ → ℕ, (∀ k, q (cl k) ≤ k ∧ k < q (cl k + 1)) ∧
      ∀ k m, q m ≤ k → k < q (m + 1) → cl k = m := by
  have h : ∀ k, ∃ m, q m ≤ k ∧ k < q (m + 1) := by
    intro k
    induction k with
    | zero => exact ⟨0, hq0.le, by have : q 0 < q (0 + 1) := hq Nat.zero_lt_one; omega⟩
    | succ k ih =>
      obtain ⟨m, h1, h2⟩ := ih
      by_cases h3 : k + 1 < q (m + 1)
      · exact ⟨m, by omega, h3⟩
      · exact ⟨m + 1, by omega, by
          have : q (m + 1) < q (m + 1 + 1) := hq (Nat.lt_succ_self (m + 1))
          omega⟩
  choose cl hcl using h
  refine ⟨cl, hcl, fun k m h1 h2 => ?_⟩
  have h3 := hq.lt_iff_lt.mp ((hcl k).1.trans_lt h2)
  have h4 := hq.lt_iff_lt.mp (h1.trans_lt (hcl k).2)
  omega

theorem h4_split {A : Type} [AddCommMonoid A] (q : ℕ → ℕ) (hq : StrictMono q) (hq0 : q 0 = 0)
    (f : ℕ → A) (M : ℕ) : ∑ k ∈ Finset.range (q M), f k =
      ∑ m ∈ Finset.range M, ∑ i ∈ Finset.range (q (m + 1) - q m), f (q m + i) := by
  induction M with
  | zero => simp [hq0]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_range_add]
    congr 2
    have : q M < q (M + 1) := hq (Nat.lt_succ_self M)
    omega

/-- Coefficients of `T` on the `m`-th cell. -/
def h4_cc {𝕜 : Type} [RCLike 𝕜] (q : ℕ → ℕ) (T : ℕ →₀ 𝕜) (m i : ℕ) : 𝕜 :=
  if i < q (m + 1) - q m then T (q m + i) else 0

/-- Indicator of `[2^P, 2^(P+1))`. -/
noncomputable def h4_ind (𝕜 : Type) [RCLike 𝕜] (P : ℕ) : ℕ →₀ 𝕜 :=
  ∑ j ∈ Finset.Ico (2 ^ P) (2 ^ P + 2 ^ P), Finsupp.single j 1

/-- One normalized Rademacher vector. -/
noncomputable def h4_F {𝕜 : Type} [RCLike 𝕜] (S : (ℕ →₀ 𝕜) → ℝ) (en : ℕ → ℕ → Finset ℕ)
    (q p cl : ℕ → ℕ) (k : ℕ) : ℕ →₀ 𝕜 :=
  ((S (h4_ind 𝕜 (p (cl k))) : ℝ) : 𝕜)⁻¹ • ∑ j ∈ Finset.Ico (2 ^ p (cl k)) (2 ^ p (cl k) + 2 ^ p (cl k)),
    Finsupp.single j (if k - q (cl k) ∈ en (p (cl k)) (j - 2 ^ p (cl k)) then (1 : 𝕜) else -1)

theorem h4_LC {𝕜 : Type} [RCLike 𝕜] (S : (ℕ →₀ 𝕜) → ℝ) (en : ℕ → ℕ → Finset ℕ)
    (q p cl : ℕ → ℕ) (hq : StrictMono q) (hq0 : q 0 = 0)
    (hcl : ∀ k m, q m ≤ k → k < q (m + 1) → cl k = m) (hp : ∀ m, q (m + 1) - q m ≤ p m)
    (T : ℕ →₀ 𝕜) (M : ℕ) (hT : ∀ k, T k ≠ 0 → k < q M) :
    LC (h4_F S en q p cl) T = h4_BL (fun m => 2 ^ p m) (fun m => 2 ^ p m) M
      (fun m j => ((S (h4_ind 𝕜 (p m)) : ℝ) : 𝕜)⁻¹ *
        Sg (h4_cc q T m) (Finset.range (p m)) (en (p m) (j - 2 ^ p m))) := by
  classical
  have h1 : LC (h4_F S en q p cl) T = ∑ k ∈ Finset.range (q M), T k • h4_F S en q p cl k := by
    rw [LC, Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hT k (Finsupp.mem_support_iff.mp hk)))
  rw [h1, h4_split q hq hq0]
  unfold h4_BL
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : ∀ i ∈ Finset.range (q (m + 1) - q m), T (q m + i) • h4_F S en q p cl (q m + i) =
      ∑ j ∈ Finset.Ico (2 ^ p m) (2 ^ p m + 2 ^ p m), Finsupp.single j
        (((S (h4_ind 𝕜 (p m)) : ℝ) : 𝕜)⁻¹ *
          ((if i ∈ en (p m) (j - 2 ^ p m) then (1 : 𝕜) else -1) * h4_cc q T m i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold h4_F h4_cc
    rw [hcl (q m + i) m (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left, if_pos hi',
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finsupp.single_finset_sum, ← Finset.mul_sum]
  congr 2
  unfold Sg
  refine Finset.sum_subset (Finset.range_subset_range.mpr (hp m)) fun i _ hi => ?_
  rw [h4_cc, if_neg (fun h => hi (Finset.mem_range.mpr h)), mul_zero]

theorem h4_ind_pos {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (P : ℕ) :
    0 < S (h4_ind 𝕜 P) := by
  classical
  have h1 := hS.mono (Finsupp.single (2 ^ P) 1) (h4_ind 𝕜 P) (fun i => by
    by_cases h : i = 2 ^ P
    · subst h
      unfold h4_ind
      rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (2 ^ P)]
      · intro b _ hb
        exact Finsupp.single_eq_of_ne' hb
      · intro h
        exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by have : 0 < 2 ^ P := by positivity
                                                     omega⟩) h
    · rw [Finsupp.single_eq_of_ne' (Ne.symm h), norm_zero]
      exact norm_nonneg _)
  rw [hS.one] at h1
  linarith

/-- Block function of the Euclidean norms of the cells. -/
noncomputable def h4_B {𝕜 : Type} [RCLike 𝕜] (S : (ℕ →₀ 𝕜) → ℝ) (q p : ℕ → ℕ) (T : ℕ →₀ 𝕜)
    (M : ℕ) : ℕ →₀ 𝕜 :=
  h3_blk (fun m => 2 ^ p m) (fun m => 2 ^ p m) M
    (fun m => √(∑ i ∈ Finset.range (p m), ‖h4_cc q T m i‖ ^ 2) * (S (h4_ind 𝕜 (p m)))⁻¹)

theorem prov_rad {𝕜 : Type} [RCLike 𝕜] (S : (ℕ →₀ 𝕜) → ℝ) (hS : SNorm S) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ x, 2 * S x ≤ S (dil n x)) : Prov S (ell2 : (ℕ →₀ 𝕜) → ℝ) := by
  classical
  obtain ⟨en, hen⟩ := h4_enum
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨K, hK8, hKn⟩ : ∃ K : ℝ, 8 ≤ K ∧ 2 * Real.log 4 + 2 * (2 * Real.log n) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hSn := h4_S0 hS
  have hKK : K ≤ K * K := by nlinarith
  refine ⟨K * K, fun P => ((S (h4_ind 𝕜 P) : ℝ) : 𝕜)⁻¹ • h4_ind 𝕜 P, by nlinarith, ?_⟩
  intro l hl q hq hq0
  obtain ⟨cl, hcl1, hcl2⟩ := h4_cell q hq hq0
  let p : ℕ → ℕ := fun m => l (q (m + 1))
  have hpm : StrictMono p := fun a b hab => hl (hq (Nat.succ_lt_succ hab))
  have hpq : ∀ m, q (m + 1) - q m ≤ p m := fun m => by
    have := hl.id_le (q (m + 1))
    simp only [id] at this
    change q (m + 1) - q m ≤ l (q (m + 1))
    omega
  have ho : ∀ m, (fun m => 2 ^ p m) m + (fun m => 2 ^ p m) m ≤ (fun m => 2 ^ p m) (m + 1) := by
    intro m
    have h1 : p m + 1 ≤ p (m + 1) := hpm (Nat.lt_succ_self m)
    calc 2 ^ p m + 2 ^ p m = 2 ^ (p m + 1) := by ring
      _ ≤ 2 ^ p (m + 1) := Nat.pow_le_pow_right (by norm_num) h1
  let F := h4_F S en q p cl
  have key : ∀ (T : ℕ →₀ 𝕜) (M : ℕ), (∀ k, T k ≠ 0 → k < q M) →
      S (h4_B S q p T M) ≤ K * S (LC F T) ∧ S (LC F T) ≤ K * S (h4_B S q p T M) := by
    intro T M hT
    have h1 := h4_equiv hS n hn h en hen p hpm (fun m => S (h4_ind 𝕜 (p m)))
      (fun m => h4_ind_pos hS _) (h4_cc q T) M
    rw [← h4_LC S en q p cl hq hq0 hcl2 hpq T M hT] at h1
    exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hK8 (hSn _)),
      h1.2.trans (mul_le_mul_of_nonneg_right hKn (hSn _))⟩
  have hbd : ∀ T : ℕ →₀ 𝕜, ∃ M0, ∀ M, M0 ≤ M → ∀ k, T k ≠ 0 → k < q M := by
    intro T
    refine ⟨T.support.sup id + 1, fun M hM k hk => ?_⟩
    have h1 : k ≤ T.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hk)
    have h2 := hq.id_le M
    simp only [id] at h2
    omega
  refine ⟨F, ?_, ?_, ?_⟩
  · intro s t hst
    obtain ⟨M1, h1⟩ := hbd s
    obtain ⟨M2, h2⟩ := hbd t
    have h3 := key s (max M1 M2) (h1 _ (le_max_left _ _))
    have h4 := key t (max M1 M2) (h2 _ (le_max_right _ _))
    have h5 : S (h4_B S q p s (max M1 M2)) ≤ S (h4_B S q p t (max M1 M2)) := by
      refine hS.mono _ _ fun i => ?_
      unfold h4_B
      rw [h4_blk, h4_blk]
      refine h4_BL_le _ _ ho _ _ _ (fun m _ j _ => ?_) i
      have hpos := h4_ind_pos hS (𝕜 := 𝕜) (p m)
      rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      gcongr
      unfold h4_cc
      split_ifs
      · exact hst _
      · exact le_rfl
    calc S (LC F s) ≤ K * S (h4_B S q p s (max M1 M2)) := h3.2
      _ ≤ K * (K * S (LC F t)) := by gcongr; exact h5.trans h4.1
      _ = _ := by ring
  · intro m t ht
    have h1 := key t (m + 1) (fun k hk => (ht k (Finsupp.mem_support_iff.mpr hk)).2)
    have h2 : S (h4_B S q p t (m + 1)) = ell2 t := by
      have h3 : h4_B S q p t (m + 1) = ((ell2 t * (S (h4_ind 𝕜 (p m)))⁻¹ : ℝ) : 𝕜) •
          h4_ind 𝕜 (p m) := by
        unfold h4_B h3_blk
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · unfold h4_ind
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          have h4 : ∑ i ∈ Finset.range (p m), ‖h4_cc q t m i‖ ^ 2 =
              ∑ i ∈ Finset.range (q (m + 1) - q m), ‖h4_cc q t m i‖ ^ 2 := by
            refine (Finset.sum_subset (Finset.range_subset_range.mpr (hpq m)) fun i _ hi => ?_).symm
            rw [h4_cc, if_neg (fun h => hi (Finset.mem_range.mpr h)), norm_zero]
            norm_num
          have h5 : ∑ i ∈ Finset.range (q (m + 1) - q m), ‖h4_cc q t m i‖ ^ 2 =
              ∑ i ∈ Finset.range (q (m + 1) - q m), ‖t (q m + i)‖ ^ 2 :=
            Finset.sum_congr rfl fun i hi => by rw [h4_cc, if_pos (Finset.mem_range.mp hi)]
          have h6 : ∑ i ∈ Finset.Ico (q m) (q (m + 1)), ‖t i‖ ^ 2 = ∑ i ∈ t.support, ‖t i‖ ^ 2 := by
            refine (Finset.sum_subset (fun i hi => Finset.mem_Ico.mpr (ht i hi))
              fun i _ hi => ?_).symm
            rw [Finsupp.notMem_support_iff.mp hi, norm_zero]
            norm_num
          beta_reduce
          rw [h4, h5, ← Finset.sum_Ico_eq_sum_range (fun i => ‖t i‖ ^ 2), h6]
          rfl
        · intro m' hm'
          refine Finset.sum_eq_zero fun j _ => ?_
          have h4 : ∑ i ∈ Finset.range (p m'), ‖h4_cc q t m' i‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have h5 : h4_cc q t m' i = 0 := by
              unfold h4_cc
              split_ifs with h6
              · by_contra h7
                have h8 := (ht _ (Finsupp.mem_support_iff.mpr h7)).1
                have h9 := hq.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hm'))
                simp only [Nat.succ_eq_add_one] at h9
                omega
              · rfl
            rw [h5, norm_zero]
            norm_num
          beta_reduce
          rw [h4]
          simp
      have hpos := h4_ind_pos hS (𝕜 := 𝕜) (p m)
      have h0 : 0 ≤ ell2 t := Real.sqrt_nonneg _
      rw [h3, hS.smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one]
    rw [h2] at h1
    have h0 : 0 ≤ ell2 t := Real.sqrt_nonneg _
    exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hKK (hSn _)),
      h1.2.trans (mul_le_mul_of_nonneg_right hKK h0)⟩
  · intro p0 σ hσ
    refine ⟨fun i => q (p0 + i + 1), fun a b hab => hq (by omega), fun t => ?_⟩
    have hinj : Function.Injective σ := by
      intro a b hab
      have h1 := hcl2 _ _ (hσ a).1 (hσ a).2
      have h2 := hcl2 _ _ (hσ b).1 (hσ b).2
      rw [hab] at h1
      omega
    obtain ⟨L, hL⟩ : ∃ L, ∀ i, t i ≠ 0 → i < L :=
      ⟨t.support.sup id + 1, fun i hi => Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hi))⟩
    have hT : ∀ k, t.mapDomain σ k ≠ 0 → ∃ i, σ i = k ∧ i < L := by
      intro k hk
      by_contra hno
      push Not at hno
      by_cases h1 : k ∈ Set.range σ
      · obtain ⟨i, rfl⟩ := h1
        rw [Finsupp.mapDomain_apply hinj] at hk
        exact absurd (hL i hk) (not_lt.mpr (hno i rfl))
      · exact hk (Finsupp.mapDomain_notin_range _ _ h1)
    have h1 := key (t.mapDomain σ) (p0 + L) (fun k hk => by
      obtain ⟨i, rfl, hi⟩ := hT k hk
      exact (hσ i).2.trans_le (hq.monotone (by omega)))
    have hmap : LC F (t.mapDomain σ) = LC (F ∘ σ) t := Finsupp.linearCombination_mapDomain ..
    rw [hmap] at h1
    have hcc0 : ∀ m < p0, ∑ i ∈ Finset.range (p m), ‖h4_cc q (t.mapDomain σ) m i‖ ^ 2 = 0 := by
      intro m hm
      refine Finset.sum_eq_zero fun i _ => ?_
      have h5 : h4_cc q (t.mapDomain σ) m i = 0 := by
        unfold h4_cc
        split_ifs with h6
        · by_contra h7
          obtain ⟨i', h8, _⟩ := hT _ h7
          have h9 := (hσ i').1
          have h10 := hq.monotone (show m + 1 ≤ p0 + i' by omega)
          omega
        · rfl
      rw [h5, norm_zero]
      norm_num
    have hcc1 : ∀ i, ∑ x ∈ Finset.range (p (p0 + i)), ‖h4_cc q (t.mapDomain σ) (p0 + i) x‖ ^ 2 =
        ‖t i‖ ^ 2 := by
      intro i
      have h2 := hσ i
      have h3 := hpq (p0 + i)
      rw [Finset.sum_eq_single (σ i - q (p0 + i))]
      · unfold h4_cc
        rw [if_pos (by omega), Nat.add_sub_cancel' h2.1, Finsupp.mapDomain_apply hinj]
      · intro x _ hx
        have h5 : h4_cc q (t.mapDomain σ) (p0 + i) x = 0 := by
          unfold h4_cc
          split_ifs with h6
          · by_contra h7
            obtain ⟨i', h8, _⟩ := hT _ h7
            have h9 := hcl2 _ _ (hσ i').1 (hσ i').2
            have h10 := hcl2 (σ i') (p0 + i) (by omega) (by omega)
            have h11 : i' = i := by omega
            subst h11
            omega
          · rfl
        rw [h5, norm_zero]
        norm_num
      · intro hx
        exact absurd (Finset.mem_range.mpr (by omega)) hx
    have ho' : ∀ i, (fun i => 2 ^ p (p0 + i)) i + (fun i => 2 ^ p (p0 + i)) i ≤
        (fun i => 2 ^ p (p0 + i)) (i + 1) := fun i => ho (p0 + i)
    have hB : h4_B S q p (t.mapDomain σ) (p0 + L) =
        h4_BL (fun i => 2 ^ p (p0 + i)) (fun i => 2 ^ p (p0 + i)) L
          (fun i _ => ((‖t i‖ * (S (h4_ind 𝕜 (p (p0 + i))))⁻¹ : ℝ) : 𝕜)) := by
      unfold h4_B h3_blk h4_BL
      rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        beta_reduce
        rw [hcc1, Real.sqrt_sq (norm_nonneg _)]
      · intro m hm
        refine Finset.sum_eq_zero fun j _ => ?_
        beta_reduce
        rw [hcc0 m (Finset.mem_range.mp hm)]
        simp
    have hgen : ∀ (x : 𝕜) (P : ℕ), x • h4_ind 𝕜 P =
        ∑ j ∈ Finset.Ico (2 ^ P) (2 ^ P + 2 ^ P), Finsupp.single j x := by
      intro x P
      unfold h4_ind
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hG : LC ((fun P => ((S (h4_ind 𝕜 P) : ℝ) : 𝕜)⁻¹ • h4_ind 𝕜 P) ∘ l ∘
        fun i => q (p0 + i + 1)) t =
        h4_BL (fun i => 2 ^ p (p0 + i)) (fun i => 2 ^ p (p0 + i)) L
          (fun i _ => t i * ((S (h4_ind 𝕜 (p (p0 + i))) : ℝ) : 𝕜)⁻¹) := by
      rw [LC, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := Finset.range L) _
        (fun k hk => Finset.mem_coe.mpr (Finset.mem_range.mpr
          (hL k (Finsupp.mem_support_iff.mp hk)))) _ (by simp)]
      unfold h4_BL
      refine Finset.sum_congr rfl fun i _ => ?_
      change t i • ((S (h4_ind 𝕜 (p (p0 + i))) : ℝ) : 𝕜)⁻¹ • h4_ind 𝕜 (p (p0 + i)) = _
      rw [smul_smul]
      exact hgen _ _
    have hnn : ∀ i, ‖((‖t i‖ * (S (h4_ind 𝕜 (p (p0 + i))))⁻¹ : ℝ) : 𝕜)‖ =
        ‖t i * ((S (h4_ind 𝕜 (p (p0 + i))) : ℝ) : 𝕜)⁻¹‖ := by
      intro i
      have hpos := h4_ind_pos hS (𝕜 := 𝕜) (p (p0 + i))
      rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hpos]
    have hE : S (h4_B S q p (t.mapDomain σ) (p0 + L)) =
        S (LC ((fun P => ((S (h4_ind 𝕜 P) : ℝ) : 𝕜)⁻¹ • h4_ind 𝕜 P) ∘ l ∘
          fun i => q (p0 + i + 1)) t) := by
      rw [hB, hG]
      exact le_antisymm
        (hS.mono _ _ fun j => h4_BL_le _ _ ho' _ _ _ (fun i _ _ _ => (hnn i).le) j)
        (hS.mono _ _ fun j => h4_BL_le _ _ ho' _ _ _ (fun i _ _ _ => (hnn i).ge) j)
    rw [hE] at h1
    exact ⟨h1.2.trans (mul_le_mul_of_nonneg_right hKK (hSn _)),
      h1.1.trans (mul_le_mul_of_nonneg_right hKK (hSn _))⟩



theorem h5_LC_apply {𝕜 : Type} [RCLike 𝕜] (F : ℕ → ℕ →₀ 𝕜) (t : ℕ →₀ 𝕜) (j : ℕ) :
    (LC F t) j = ∑ k ∈ t.support, t k * F k j := by
  simp [LC, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]

theorem h5_nonneg {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜) :
    0 ≤ S t := by
  have h1 := hS.mono 0 t (by simp)
  have h2 := hS.smul 0 0
  simp only [smul_zero, norm_zero, zero_mul] at h2
  linarith

theorem h5_bdd {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) : BddAbove (Set.range fun i => ‖t i‖) := by
  refine ⟨∑ i ∈ t.support, ‖t i‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases h : i ∈ t.support
  · exact Finset.single_le_sum (f := fun i => ‖t i‖) (fun i _ => norm_nonneg _) h
  · rw [Finsupp.notMem_support_iff] at h
    simp only [h, norm_zero]
    positivity

theorem h5_le_supn {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) (i : ℕ) : ‖t i‖ ≤ supn t :=
  le_ciSup (h5_bdd t) i

theorem h5_supn_le {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) (c : ℝ) (h : ∀ i, ‖t i‖ ≤ c) : supn t ≤ c :=
  ciSup_le h

theorem h5_map_le {𝕜 : Type} [RCLike 𝕜] (φ : ℕ → ℕ) (hφ : Function.Injective φ) (t : ℕ →₀ 𝕜)
    (j : ℕ) : (t.mapDomain φ) j = 0 ∨ ∃ i, j = φ i ∧ (t.mapDomain φ) j = t i := by
  by_cases h : ∃ i, φ i = j
  · obtain ⟨i, rfl⟩ := h
    exact Or.inr ⟨i, rfl, Finsupp.mapDomain_apply hφ t i⟩
  · exact Or.inl (Finsupp.mapDomain_of_notMem_range t j (by simpa using h))

theorem snorm_supn {𝕜 : Type} [RCLike 𝕜] : SNorm (supn : (ℕ →₀ 𝕜) → ℝ) where
  add s t := h5_supn_le _ _ fun i => (norm_add_le _ _).trans (add_le_add (h5_le_supn s i) (h5_le_supn t i))
  smul c t := by
    simp only [supn, Finsupp.smul_apply, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  mono s t h := h5_supn_le _ _ fun i => (h i).trans (h5_le_supn t i)
  one i := by
    refine le_antisymm (h5_supn_le _ _ fun j => ?_) ?_
    · by_cases h : i = j
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne' h]
    · have := h5_le_supn (Finsupp.single i (1 : 𝕜)) i
      simpa using this
  spread φ hφ t := by
    refine le_antisymm (h5_supn_le _ _ fun j => ?_) (h5_supn_le _ _ fun i => ?_)
    · rcases h5_map_le φ hφ.injective t j with h | ⟨i, _, h⟩
      · rw [h, norm_zero]
        exact (norm_nonneg _).trans (h5_le_supn t 0)
      · rw [h]; exact h5_le_supn t i
    · rw [← Finsupp.mapDomain_apply hφ.injective t i]
      exact h5_le_supn _ _

theorem h5_ell2_sum {𝕜 : Type} [RCLike 𝕜] (t : ℕ →₀ 𝕜) (s : Finset ℕ) (h : t.support ⊆ s) :
    ell2 t = √(∑ i ∈ s, ‖t i‖ ^ 2) := by
  unfold ell2
  congr 1
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi]
  simp

theorem snorm_ell2 {𝕜 : Type} [RCLike 𝕜] : SNorm (ell2 : (ℕ →₀ 𝕜) → ℝ) where
  add s t := by
    classical
    rw [h5_ell2_sum (s + t) (s.support ∪ t.support) Finsupp.support_add,
      h5_ell2_sum s (s.support ∪ t.support) Finset.subset_union_left,
      h5_ell2_sum t (s.support ∪ t.support) Finset.subset_union_right]
    have h1 := Real.Lp_add_le (s.support ∪ t.support) (fun i => ‖s i‖) (fun i => ‖t i‖)
      (p := 2) (by norm_num)
    simp only [abs_norm, ← Real.sqrt_eq_rpow, Real.rpow_two] at h1
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) h1
    have h2 := norm_add_le (s i) (t i)
    rw [Finsupp.add_apply, sq_abs]
    gcongr
  smul c t := by
    rw [h5_ell2_sum (c • t) t.support Finsupp.support_smul]
    simp only [Finsupp.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rfl
  mono s t h := by
    have : s.support ⊆ t.support := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      have := h i
      rw [h0, norm_zero] at this
      exact hi (norm_le_zero_iff.mp this)
    rw [h5_ell2_sum s t.support this]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have := h i
    gcongr
  one i := by
    rw [h5_ell2_sum (Finsupp.single i (1 : 𝕜)) {i} Finsupp.support_single_subset]
    simp
  spread φ hφ t := by
    classical
    rw [h5_ell2_sum (t.mapDomain φ) (t.support.image φ) Finsupp.mapDomain_support,
      Finset.sum_image fun a _ b _ h => hφ.injective h]
    simp only [Finsupp.mapDomain_apply hφ.injective]
    rfl

theorem h5_LC_comp {𝕜 : Type} [RCLike 𝕜] {V W : Type} [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] (J : V →ₗ[𝕜] W) (F : ℕ → V) (t : ℕ →₀ 𝕜) :
    LC (fun k => J (F k)) t = J (LC F t) := by
  simp [LC, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]

theorem prov_trans {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S0 S : (ℕ →₀ 𝕜) → ℝ) (hS0 : SNorm S0) (hS : SNorm S) (z : ℕ → X) (K : ℝ)
    (hz : Eqv 𝕜 (norm : X → ℝ) z S0 K) (hP : Prov S0 S) : Prov (norm : X → ℝ) S := by
  obtain ⟨A, g, hA, hg⟩ := hP
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ Eqv 𝕜 (norm : X → ℝ) z S0 L := by
    refine ⟨max K 1, le_max_right _ _, fun t => ⟨(hz t).1.trans ?_, (hz t).2.trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (h5_nonneg hS0 _)
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ A := by linarith
  have tr : ∀ u v : ℕ →₀ 𝕜, S0 u ≤ A * S0 v → ‖LC z u‖ ≤ L * A * L * ‖LC z v‖ := by
    intro u v h
    calc ‖LC z u‖ ≤ L * S0 u := (hL u).2
      _ ≤ L * (A * (L * ‖LC z v‖)) := by gcongr; exact h.trans (by gcongr; exact (hL v).1)
      _ = _ := by ring
  have hAL : A * L ≤ L * A * L := by nlinarith [mul_nonneg hA0 hL0]
  refine ⟨L * A * L, fun k => LC z (g k),
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hA) hL1, fun l hl q hq hq0 => ?_⟩
  obtain ⟨F, h1, h2, h3⟩ := hg l hl q hq hq0
  refine ⟨fun k => LC z (F k), ?_, ?_, ?_⟩
  · intro s t hst
    rw [h5_LC_comp, h5_LC_comp]
    exact tr _ _ (h1 s t hst)
  · intro m t ht
    rw [h5_LC_comp]
    obtain ⟨a, b⟩ := h2 m t ht
    constructor
    · calc S t ≤ A * S0 (LC F t) := a
        _ ≤ A * (L * ‖LC z (LC F t)‖) := by gcongr; exact (hL _).1
        _ = A * L * ‖LC z (LC F t)‖ := by ring
        _ ≤ _ := by gcongr
    · have := h5_nonneg hS t
      calc ‖LC z (LC F t)‖ ≤ L * S0 (LC F t) := (hL _).2
        _ ≤ L * (A * S t) := by gcongr
        _ = A * L * S t := by ring
        _ ≤ _ := by gcongr
  · intro p σ hσ
    obtain ⟨τ, hτ, h4⟩ := h3 p σ hσ
    refine ⟨τ, hτ, fun t => ?_⟩
    have e1 := h5_LC_comp (LC (𝕜 := 𝕜) z) (F ∘ σ) t
    have e2 := h5_LC_comp (LC (𝕜 := 𝕜) z) (g ∘ l ∘ τ) t
    have h5 := tr _ _ (h4 t).1
    have h6 := tr _ _ (h4 t).2
    rw [← e1, ← e2] at h5 h6
    exact ⟨h5, h6⟩

/-- Every index lies in a cell. -/
theorem h5_cell (q : ℕ → ℕ) (hq : StrictMono q) (h0 : q 0 = 0) (k : ℕ) :
    ∃ m, q m ≤ k ∧ k < q (m + 1) := by
  have hex : ∃ m, k < q (m + 1) := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hq.id_le (k+1))⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_contra h
  have h1 := not_le.mp h
  cases hm : Nat.find hex with
  | zero => rw [hm, h0] at h1; exact Nat.not_lt_zero _ h1
  | succ n =>
    rw [hm] at h1
    exact Nat.find_min hex (m := n) (by omega) h1

theorem h5_cell_unique (q : ℕ → ℕ) (hq : Monotone q) (k m m' : ℕ) (h1 : q m ≤ k)
    (h2 : k < q (m + 1)) (h3 : q m' ≤ k) (h4 : k < q (m' + 1)) : m = m' := by
  rcases Nat.lt_trichotomy m m' with h | h | h
  · have := hq (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
  · exact h
  · have := hq (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
/-- Finite norming nets for Euclidean spaces. -/
theorem h5_net (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ∃ (M : ℕ) (A : ℕ → ℕ → 𝕜), 0 < M ∧ ∀ t : ℕ → 𝕜,
    (∀ ν, ‖∑ l ∈ Finset.range n, t l * A l ν‖ ≤ √(∑ l ∈ Finset.range n, ‖t l‖ ^ 2)) ∧
    ∃ ν < M, √(∑ l ∈ Finset.range n, ‖t l‖ ^ 2) ≤ 2 * ‖∑ l ∈ Finset.range n, t l * A l ν‖ := by
  classical
  let E := EuclideanSpace 𝕜 (Fin n)
  obtain ⟨T, hTs, hTf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) 1)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let T' := hTf.toFinset
  let e := T'.equivFin
  let v : ℕ → E := fun ν => if h : ν < T'.card then (e.symm ⟨ν, h⟩ : T').1 else 0
  have hv : ∀ ν, ‖v ν‖ ≤ 1 := by
    intro ν
    by_cases h : ν < T'.card
    · have h1 := hTs (hTf.mem_toFinset.mp (e.symm ⟨ν, h⟩).2)
      simp only [v, dif_pos h]
      simpa using h1
    · simp [v, dif_neg h]
  have key : ∀ (t : ℕ → 𝕜) (ν : ℕ), ∑ l ∈ Finset.range n, t l *
      (if h : l < n then (starRingEnd 𝕜) (v ν ⟨l, h⟩) else 0) =
      inner 𝕜 (v ν) (WithLp.toLp 2 (fun i : Fin n => t i) : E) := by
    intro t ν
    rw [Finset.sum_range, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply]
  have hn : ∀ t : ℕ → 𝕜, √(∑ l ∈ Finset.range n, ‖t l‖ ^ 2) =
      ‖(WithLp.toLp 2 (fun i : Fin n => t i) : E)‖ := by
    intro t
    rw [EuclideanSpace.norm_eq, Finset.sum_range]
  have hc : ∀ u : E, ‖u‖ ≤ 1 → ∃ ν < T'.card, ‖u - v ν‖ < 1 / 2 := by
    intro u hu
    obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.mp (hcov (by simpa using hu : u ∈ Metric.closedBall 0 1))
    let i := e ⟨w, hTf.mem_toFinset.mpr hw⟩
    refine ⟨i.1, i.2, ?_⟩
    have : v i.1 = w := by
      simp only [v, dif_pos i.2]
      have : (⟨i.1, i.2⟩ : Fin T'.card) = i := rfl
      rw [this]
      simp [i]
    rw [this, ← dist_eq_norm]
    exact huw
  refine ⟨T'.card, fun l ν => if h : l < n then (starRingEnd 𝕜) (v ν ⟨l, h⟩) else 0, ?_,
    fun t => ⟨fun ν => ?_, ?_⟩⟩
  · obtain ⟨ν, h, _⟩ := hc 0 (by simp)
    omega
  · rw [key, hn]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (hv ν)
  · simp only [key, hn]
    generalize (WithLp.toLp 2 (fun i : Fin n => t i) : E) = x
    by_cases hx : x = 0
    · obtain ⟨ν, h, _⟩ := hc 0 (by simp)
      exact ⟨ν, h, by simp [hx]⟩
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨ν, h, h1⟩ := hc (((‖x‖⁻¹ : ℝ) : 𝕜) • x) (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), inv_mul_cancel₀ hx'.ne'])
    refine ⟨ν, h, ?_⟩
    have h2 : x - ((‖x‖ : ℝ) : 𝕜) • v ν = ((‖x‖ : ℝ) : 𝕜) • (((‖x‖⁻¹ : ℝ) : 𝕜) • x - v ν) := by
      rw [smul_sub, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hx'.ne']
      simp
    have h3 : ‖x - ((‖x‖ : ℝ) : 𝕜) • v ν‖ ≤ ‖x‖ * (1 / 2) := by
      rw [h2, norm_smul, RCLike.norm_ofReal, abs_norm]
      gcongr
    have h4 : ‖x‖ ^ 2 ≤ ‖x‖ * (1 / 2) * ‖x‖ + ‖x‖ * ‖inner 𝕜 (v ν) x‖ := by
      have e1 : inner 𝕜 x x = inner 𝕜 (x - ((‖x‖ : ℝ) : 𝕜) • v ν) x +
          ((‖x‖ : ℝ) : 𝕜) * inner 𝕜 (v ν) x := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_ofReal]
        ring
      have e2 : ‖inner 𝕜 x x‖ = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [← e2, e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm _ _).trans (by gcongr)
      · rw [norm_mul, RCLike.norm_ofReal, abs_norm]
    nlinarith

theorem prov_sup_ell2 {𝕜 : Type} [RCLike 𝕜] :
    Prov (supn : (ℕ →₀ 𝕜) → ℝ) (ell2 : (ℕ →₀ 𝕜) → ℝ) := by
  classical
  choose M A hM hA using h5_net 𝕜
  refine ⟨2, fun p => Finsupp.single p 1, by norm_num, fun l hl q hq hq0 => ?_⟩
  choose c hc1 hc2 using h5_cell q hq hq0
  let n : ℕ → ℕ := fun m => q (m + 1) - q m
  let o : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, M (n i)
  have ho1 : ∀ m, o (m + 1) = o m + M (n m) := fun m => Finset.sum_range_succ _ _
  have ho : StrictMono o := strictMono_nat_of_lt_succ fun m => by
    rw [ho1]; have := hM (n m); omega
  let F : ℕ → ℕ →₀ 𝕜 := fun k => ∑ ν ∈ Finset.range (M (n (c k))),
    Finsupp.single (o (c k) + ν) (A (n (c k)) (k - q (c k)) ν)
  have hF1 : ∀ k m ν, ν < M (n m) → F k (o m + ν) =
      if c k = m then A (n m) (k - q m) ν else 0 := by
    intro k m ν hν
    simp only [F, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases h : c k = m
    · subst h
      simp only [if_true, add_right_inj]
      rw [Finset.sum_eq_single ν]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr hν) h
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun x hx => if_neg fun he => h ?_
      rw [Finset.mem_range] at hx
      refine h5_cell_unique o ho.monotone (o m + ν) (c k) m ?_ ?_ ?_ ?_
      · omega
      · rw [ho1]; omega
      · omega
      · rw [ho1]; omega
  have hC : ∀ (s : ℕ →₀ 𝕜) m ν, ν < M (n m) → (LC F s) (o m + ν) =
      ∑ i ∈ Finset.range (n m), s (q m + i) * A (n m) i ν := by
    intro s m ν hν
    rw [h5_LC_apply]
    simp only [hF1 _ _ _ hν]
    have e1 : ∑ i ∈ Finset.range (n m), s (q m + i) * A (n m) i ν =
        ∑ k ∈ Finset.Ico (q m) (q (m + 1)), s k * A (n m) (k - q m) ν := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_cancel_left]
    rw [e1]
    have e2 : ∀ k, (c k = m ↔ k ∈ Finset.Ico (q m) (q (m + 1))) := by
      intro k
      rw [Finset.mem_Ico]
      constructor
      · rintro rfl; exact ⟨hc1 k, hc2 k⟩
      · rintro ⟨a, b⟩; exact h5_cell_unique q hq.monotone k _ _ (hc1 k) (hc2 k) a b
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro k hk
      exact (e2 k).mp (Finset.mem_filter.mp hk).2
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk
      have : s k = 0 := by
        by_contra h0
        exact hk.2 ⟨Finsupp.mem_support_iff.mpr h0, (e2 k).mpr hk.1⟩
      rw [this, zero_mul]
  let C : (ℕ →₀ 𝕜) → ℕ → ℝ := fun s m => √(∑ i ∈ Finset.range (n m), ‖s (q m + i)‖ ^ 2)
  have hC1 : ∀ s j, ∃ m, ‖(LC F s) j‖ ≤ C s m := by
    intro s j
    obtain ⟨m, h1, h2⟩ := h5_cell o ho (by simp [o]) j
    obtain ⟨ν, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine ⟨m, ?_⟩
    rw [hC s m ν (by rw [ho1] at h2; omega)]
    exact (hA (n m) fun i => s (q m + i)).1 ν
  have hC2 : ∀ s m, C s m ≤ 2 * supn (LC F s) := by
    intro s m
    obtain ⟨ν, hν, h⟩ := (hA (n m) fun i => s (q m + i)).2
    rw [← hC s m ν hν] at h
    exact h.trans (by gcongr; exact h5_le_supn _ _)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro s t hst
    refine h5_supn_le _ _ fun j => ?_
    obtain ⟨m, hm⟩ := hC1 s j
    refine hm.trans (le_trans ?_ (hC2 t m))
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have := hst (q m + i)
    gcongr
  · intro m t ht
    have hs : ∀ m', C t m' = √(∑ k ∈ Finset.Ico (q m') (q (m' + 1)), ‖t k‖ ^ 2) := by
      intro m'
      rw [Finset.sum_Ico_eq_sum_range]
    have h0 : ell2 t = C t m := by
      rw [hs, ← h5_ell2_sum]
      intro i hi
      exact Finset.mem_Ico.mpr (ht i hi)
    constructor
    · rw [h0]; exact hC2 t m
    · have h2 : supn (LC F t) ≤ ell2 t := by
        refine h5_supn_le _ _ fun j => ?_
        obtain ⟨m', hm'⟩ := hC1 t j
        refine hm'.trans ?_
        rw [hs, h5_ell2_sum t (Finset.Ico (q m') (q (m' + 1)) ∪ t.support) Finset.subset_union_right]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ => by positivity)
      have := h5_nonneg (𝕜 := 𝕜) snorm_ell2 t
      linarith
  · intro p σ hσ
    have hσm : StrictMono σ := strictMono_nat_of_lt_succ fun i => by
      have h1 := (hσ i).2
      have h2 := (hσ (i + 1)).1
      have : p + (i + 1) = p + i + 1 := by omega
      rw [this] at h2
      omega
    refine ⟨id, strictMono_id, fun t => ?_⟩
    have e1 : LC (F ∘ σ) t = LC F (t.mapDomain σ) := by
      simp only [LC, Finsupp.linearCombination_mapDomain]
    have e2 : LC ((fun p => Finsupp.single p (1 : 𝕜)) ∘ l ∘ id) t = t.mapDomain l := by
      simp [LC, Finsupp.linearCombination_apply, Finsupp.mapDomain]
    rw [e1, e2, snorm_supn.spread l hl]
    have hle : ∀ i, ‖t i‖ ≤ C (t.mapDomain σ) (p + i) := by
      intro i
      obtain ⟨h1, h2⟩ := hσ i
      have h3 : σ i - q (p + i) ∈ Finset.range (n (p + i)) := by
        rw [Finset.mem_range]; simp only [n]; omega
      have h4 := Finset.single_le_sum (f := fun k => ‖(t.mapDomain σ) (q (p + i) + k)‖ ^ 2)
        (fun k _ => by positivity) h3
      simp only [Nat.add_sub_cancel' h1, Finsupp.mapDomain_apply hσm.injective] at h4
      calc ‖t i‖ = √(‖t i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt h4
    have hge : ∀ m, C (t.mapDomain σ) m ≤ supn t := by
      intro m
      have h0 : 0 ≤ supn t := h5_nonneg snorm_supn t
      refine Real.sqrt_le_iff.mpr ⟨h0, ?_⟩
      by_cases h : ∃ i ∈ Finset.range (n m), (t.mapDomain σ) (q m + i) ≠ 0
      · obtain ⟨i, hi, hne⟩ := h
        rw [Finset.sum_eq_single i]
        · rcases h5_map_le σ hσm.injective t (q m + i) with h | ⟨a, _, h⟩
          · exact absurd h hne
          · rw [h]; have := h5_le_supn t a; gcongr
        · intro b hb hbi
          rcases h5_map_le σ hσm.injective t (q m + b) with h | ⟨a, ha, h⟩
          · simp [h]
          · exfalso
            rcases h5_map_le σ hσm.injective t (q m + i) with h' | ⟨a', ha', h'⟩
            · exact hne h'
            · have hq1 : q (m + 1) = q m + n m := by
                have := hq (Nat.lt_succ_self m)
                simp only [n, Nat.succ_eq_add_one] at this ⊢; omega
              rw [Finset.mem_range] at hb hi
              have r1 := h5_cell_unique q hq.monotone (σ a) m (p + a) (by omega) (by omega)
                (hσ a).1 (hσ a).2
              have r2 := h5_cell_unique q hq.monotone (σ a') m (p + a') (by omega) (by omega)
                (hσ a').1 (hσ a').2
              have : a = a' := by omega
              subst this
              omega
        · intro h; exact absurd hi h
      · push Not at h
        rw [Finset.sum_eq_zero fun i hi => by rw [h i hi]; simp]
        positivity
    have hn := h5_nonneg (𝕜 := 𝕜) snorm_supn t
    constructor
    · refine (h5_supn_le _ _ fun j => ?_).trans (by linarith : supn t ≤ 2 * supn t)
      obtain ⟨m, hm⟩ := hC1 (t.mapDomain σ) j
      exact hm.trans (hge m)
    · exact h5_supn_le _ _ fun i => (hle i).trans (hC2 _ _)

/-- Extension of a finite increasing map. -/
theorem h5_ext (n : ℕ) (f : Fin n → ℕ) (hf : StrictMono f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i : Fin n, φ i = f i) := by
  refine ⟨fun i => if h : i < n then f ⟨i, h⟩ else (∑ j, f j) + 1 + i, ?_, fun i => by simp⟩
  intro a b hab
  have hle : ∀ j, f j ≤ ∑ j, f j := fun j => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  by_cases hb : b < n
  · have ha : a < n := hab.trans hb
    simp only [dif_pos ha, dif_pos hb]
    exact hf hab
  · by_cases ha : a < n
    · simp only [dif_pos ha, dif_neg hb]
      have := hle ⟨a, ha⟩
      omega
    · simp only [dif_neg ha, dif_neg hb]
      omega

theorem h5_spread {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (t : ℕ →₀ 𝕜)
    (φ : ℕ → ℕ) (h : StrictMonoOn φ t.support) : S (t.mapDomain φ) = S t := by
  classical
  let e : Fin t.support.card ↪o ℕ := t.support.orderEmbOfFin rfl
  have he : ∀ i, e i ∈ t.support := fun i => t.support.orderEmbOfFin_mem rfl i
  let t0 : ℕ →₀ 𝕜 := ∑ i : Fin t.support.card, Finsupp.single i.1 (t (e i))
  have key : ∀ f : Fin t.support.card → ℕ, StrictMono f →
      S (∑ i, Finsupp.single (f i) (t (e i))) = S t0 := by
    intro f hf
    obtain ⟨ψ, h1, h2⟩ := h5_ext _ f hf
    rw [← hS.spread ψ h1 t0]
    congr 1
    simp only [t0, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, h2]
  have h3 : t = ∑ i, Finsupp.single (e i) (t (e i)) := by
    have h4 : ∑ i, Finsupp.single (e i) (t (e i)) =
        ∑ a ∈ t.support, Finsupp.single a (t a) := by
      have h6 := Finset.sum_map Finset.univ e.toEmbedding (fun a => Finsupp.single a (t a))
      have h7 : Finset.univ.map e.toEmbedding = t.support := Finset.map_orderEmbOfFin_univ _ rfl
      rw [h7] at h6
      exact h6.symm
    rw [h4]
    exact (Finsupp.sum_single t).symm
  have h5 : t.mapDomain φ = ∑ i, Finsupp.single (φ (e i)) (t (e i)) := by
    conv_lhs => rw [h3]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  rw [h5, key (fun i => φ (e i)) fun i j hij => h (he i) (he j) (e.strictMono hij)]
  conv_rhs => rw [h3]
  exact (key e e.strictMono).symm

theorem h5_disj_val {𝕜 : Type} [RCLike 𝕜] (F : ℕ → ℕ →₀ 𝕜)
    (hd : ∀ j k k', F k j ≠ 0 → F k' j ≠ 0 → k = k') (t : ℕ →₀ 𝕜) (j k : ℕ) (hk : F k j ≠ 0) :
    (LC F t) j = t k * F k j := by
  rw [h5_LC_apply, Finset.sum_eq_single k]
  · intro b _ hb
    by_cases h : F b j = 0
    · rw [h, mul_zero]
    · exact absurd (hd j b k h hk) hb
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

theorem h5_disj_uc {𝕜 : Type} [RCLike 𝕜] {S : (ℕ →₀ 𝕜) → ℝ} (hS : SNorm S) (F : ℕ → ℕ →₀ 𝕜)
    (hd : ∀ j k k', F k j ≠ 0 → F k' j ≠ 0 → k = k') (s t : ℕ →₀ 𝕜) (h : ∀ i, ‖s i‖ ≤ ‖t i‖) :
    S (LC F s) ≤ S (LC F t) := by
  refine hS.mono _ _ fun j => ?_
  by_cases hk : ∃ k, F k j ≠ 0
  · obtain ⟨k, hk⟩ := hk
    rw [h5_disj_val F hd s j k hk, h5_disj_val F hd t j k hk, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)
  · push Not at hk
    rw [h5_LC_apply, Finset.sum_eq_zero fun k _ => by rw [hk k, mul_zero]]
    simp

theorem prov_sup {𝕜 : Type} [RCLike 𝕜] (S : (ℕ →₀ 𝕜) → ℝ) (hS : SNorm S)
    (h : ∀ n : ℕ, 2 ≤ n → ∃ x, S (dil n x) < 2 * S x) : Prov S (supn : (ℕ →₀ 𝕜) → ℝ) := by
  classical
  have h1 : ∀ p : ℕ, ∃ y, S y = 1 ∧ S (dil (p + 2) y) ≤ 2 := by
    intro p
    obtain ⟨x, hx⟩ := h (p + 2) (by omega)
    have h0 : 0 < S x := by
      have := h5_nonneg hS (dil (p + 2) x)
      linarith
    have hn : ‖(((S x)⁻¹ : ℝ) : 𝕜)‖ = (S x)⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
    refine ⟨(((S x)⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
    · rw [hS.smul, hn, inv_mul_cancel₀ h0.ne']
    · have : dil (p + 2) ((((S x)⁻¹ : ℝ) : 𝕜) • x) = (((S x)⁻¹ : ℝ) : 𝕜) • dil (p + 2) x := by
        simp only [dil, Finset.smul_sum, Finsupp.mapDomain_smul]
      rw [this, hS.smul, hn, inv_mul_le_iff₀ h0]
      linarith
  choose y hy1 hy2 using h1
  let W : ℕ → ℕ := fun p => (y p).support.sup id + 1
  have hW : ∀ p a, y p a ≠ 0 → a < W p := fun p a ha =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr ha))
  let o : ℕ → ℕ := fun p => ∑ i ∈ Finset.range p, (i + 2) * W i
  have ho1 : ∀ p, o (p + 1) = o p + (p + 2) * W p := fun p => Finset.sum_range_succ _ _
  have ho : StrictMono o := strictMono_nat_of_lt_succ fun p => by
    rw [ho1]
    have : 0 < (p + 2) * W p := Nat.mul_pos (by omega) (Nat.succ_pos _)
    omega
  let φ : ℕ → ℕ → ℕ → ℕ := fun p r i => o p + ((p + 2) * i + r)
  have hφ : ∀ p r, StrictMono (φ p r) := fun p r => strictMono_nat_of_lt_succ fun i => by
    simp only [φ, Nat.mul_add]; omega
  have hφo : ∀ p r a, a < W p → r < p + 2 → o p ≤ φ p r a ∧ φ p r a < o (p + 1) := by
    intro p r a ha hr
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have : (p + 2) * (a + 1) ≤ (p + 2) * W p := Nat.mul_le_mul_left _ ha
    rw [Nat.mul_add] at this
    rw [ho1]; simp only [φ]; omega
  let G : ℕ → ℕ → ℕ →₀ 𝕜 := fun p r => (y p).mapDomain (φ p r)
  have hG1 : ∀ p r, S (G p r) = 1 := fun p r => by
    simp only [G]; rw [hS.spread _ (hφ p r), hy1]
  have hG : ∀ p r j, G p r j ≠ 0 → ∃ a, a < W p ∧ j = φ p r a := by
    intro p r j hj
    rcases h5_map_le (φ p r) (hφ p r).injective (y p) j with h | ⟨a, ha, h⟩
    · exact absurd h hj
    · refine ⟨a, hW p a ?_, ha⟩
      rw [← h]; exact hj
  have hGd : ∀ p r p' r' j, r < p + 2 → r' < p' + 2 → G p r j ≠ 0 → G p' r' j ≠ 0 →
      p = p' ∧ r = r' := by
    intro p r p' r' j hr hr' h1 h2
    obtain ⟨a, ha, h3⟩ := hG _ _ _ h1
    obtain ⟨a', ha', h4⟩ := hG _ _ _ h2
    have h5 := hφo p r a ha hr
    have h6 := hφo p' r' a' ha' hr'
    rw [← h3] at h5
    rw [← h4] at h6
    have h7 := h5_cell_unique o ho.monotone j p p' h5.1 h5.2 h6.1 h6.2
    subst h7
    refine ⟨rfl, ?_⟩
    have h8 : (p + 2) * a + r = (p + 2) * a' + r' := by
      have := h3.symm.trans h4
      simp only [φ] at this
      omega
    have h9 := congrArg (· % (p + 2)) h8
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h9
    exact h9
  refine ⟨2, fun p => G p 0, by norm_num, fun l hl q hq hq0 => ?_⟩
  choose c hc1 hc2 using h5_cell q hq hq0
  let F : ℕ → ℕ →₀ 𝕜 := fun k => G (l (q (c k + 1))) (k - q (c k))
  have hr : ∀ k, k - q (c k) < l (q (c k + 1)) + 2 := by
    intro k
    have h1 := hl.id_le (q (c k + 1))
    have h2 := hc2 k
    simp only [id] at h1
    omega
  have hd : ∀ j k k', F k j ≠ 0 → F k' j ≠ 0 → k = k' := by
    intro j k k' h1 h2
    obtain ⟨h3, h4⟩ := hGd _ _ _ _ j (hr k) (hr k') h1 h2
    have h5 := hq.injective (hl.injective h3)
    have h6 : c k = c k' := by omega
    have h7 := hc1 k
    have h8 := hc1 k'
    rw [h6] at h4 h7
    omega
  refine ⟨F, ?_, ?_, ?_⟩
  · intro s t hst
    have h1 := h5_disj_uc hS F hd s t hst
    have h2 := h5_nonneg hS (LC F t)
    linarith
  · intro m t ht
    have hcm : ∀ k, t k ≠ 0 → c k = m := by
      intro k hk
      obtain ⟨a, b⟩ := ht k (Finsupp.mem_support_iff.mpr hk)
      exact h5_cell_unique q hq.monotone k _ _ (hc1 k) (hc2 k) a b
    have ht0 : 0 ≤ supn t := h5_nonneg snorm_supn t
    constructor
    · have h1 : supn t ≤ S (LC F t) := by
        refine h5_supn_le _ _ fun i => ?_
        have h2 := h5_disj_uc hS F hd (Finsupp.single i (t i)) t (by
          intro j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij])
        have h3 : LC F (Finsupp.single i (t i)) = t i • F i := by
          simp [LC, Finsupp.linearCombination_single]
        rw [h3, hS.smul] at h2
        have h4 : S (F i) = 1 := hG1 _ _
        rwa [h4, mul_one] at h2
      have := h5_nonneg hS (LC F t)
      linarith
    · let P := l (q (m + 1))
      let D : ℕ →₀ 𝕜 := ∑ r ∈ Finset.range (P + 2), G P r
      have hD : S D ≤ 2 := by
        have h1 : D = (dil (P + 2) (y P)).mapDomain (fun i => o P + i) := by
          simp only [D, dil, Finsupp.mapDomain_finsetSum, ← Finsupp.mapDomain_comp]
          rfl
        rw [h1, hS.spread _ (fun a b hab => by simpa using hab)]
        exact hy2 P
      have h2 : S (LC F t) ≤ S (((supn t : ℝ) : 𝕜) • D) := by
        refine hS.mono _ _ fun j => ?_
        by_cases hk : ∃ k, t k * F k j ≠ 0
        · obtain ⟨k, hk⟩ := hk
          have hk1 := left_ne_zero_of_mul hk
          have hk2 := right_ne_zero_of_mul hk
          have hk3 := hcm k hk1
          rw [h5_disj_val F hd t j k hk2]
          have h3 : D j = F k j := by
            simp only [D, Finsupp.finsetSum_apply]
            have h4 : F k = G P (k - q m) := by simp only [F, P, hk3]
            have h5 := hr k
            rw [hk3] at h5
            rw [h4] at hk2 ⊢
            refine Finset.sum_eq_single _ (fun b hb hne => ?_) fun h => ?_
            · by_contra h6
              exact hne (hGd P b P (k - q m) j (Finset.mem_range.mp hb) h5 h6 hk2).2
            · exact absurd (Finset.mem_range.mpr h5) h
          rw [Finsupp.smul_apply, h3, smul_eq_mul, norm_mul, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg ht0]
          exact mul_le_mul_of_nonneg_right (h5_le_supn t k) (norm_nonneg _)
        · push Not at hk
          rw [h5_LC_apply, Finset.sum_eq_zero fun k _ => hk k]
          simp
      rw [hS.smul, RCLike.norm_ofReal, abs_of_nonneg ht0] at h2
      nlinarith
  · intro p σ hσ
    let P : ℕ → ℕ := fun i => l (q (p + i + 1))
    have hP : Function.Injective P := by
      intro a b hab
      have := hq.injective (hl.injective hab)
      omega
    have hcσ : ∀ i, c (σ i) = p + i := fun i =>
      h5_cell_unique q hq.monotone (σ i) _ _ (hc1 _) (hc2 _) (hσ i).1 (hσ i).2
    obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ → ℕ, (∀ i, R (P i) = σ i - q (p + i)) ∧ ∀ Q, R Q < Q + 2 := by
      refine ⟨fun Q => if h : ∃ i, P i = Q then σ h.choose - q (p + h.choose) else 0, ?_, ?_⟩
      · intro i
        have h : ∃ i', P i' = P i := ⟨i, rfl⟩
        simp only [dif_pos h]
        rw [hP h.choose_spec]
      · intro Q
        by_cases h : ∃ i, P i = Q
        · simp only [dif_pos h]
          have h1 := hr (σ h.choose)
          rw [hcσ] at h1
          have h2 : l (q (p + h.choose + 1)) = Q := h.choose_spec
          rwa [h2] at h1
        · simp only [dif_neg h]; omega
    choose d hd1 hd2 using h5_cell o ho (by simp [o])
    let ψ : ℕ → ℕ := fun j => j + R (d j)
    have hdQ : ∀ Q a, a < W Q → d (φ Q 0 a) = Q := by
      intro Q a ha
      have h1 := hφo Q 0 a ha (by omega)
      exact h5_cell_unique o ho.monotone _ _ _ (hd1 _) (hd2 _) h1.1 h1.2
    have hψ : ∀ Q a, a < W Q → ψ (φ Q 0 a) = φ Q (R Q) a := by
      intro Q a ha
      simp only [ψ, hdQ Q a ha]
      simp only [φ]
      omega
    refine ⟨fun i => q (p + i + 1), fun a b hab => hq (by omega), fun t => ?_⟩
    have hmap : LC (F ∘ σ) t = (LC ((fun p => G p 0) ∘ l ∘ fun i => q (p + i + 1)) t).mapDomain ψ := by
      have h1 := h5_LC_comp (Finsupp.lmapDomain 𝕜 𝕜 ψ)
        ((fun p => G p 0) ∘ l ∘ fun i => q (p + i + 1)) t
      rw [Finsupp.lmapDomain_apply] at h1
      rw [← h1]
      congr 2
      funext i
      change G (l (q (c (σ i) + 1))) (σ i - q (c (σ i))) = (G (P i) 0).mapDomain ψ
      rw [hcσ, ← hR1]
      change (y (P i)).mapDomain (φ (P i) (R (P i))) = ((y (P i)).mapDomain (φ (P i) 0)).mapDomain ψ
      rw [← Finsupp.mapDomain_comp]
      refine Finsupp.mapDomain_congr fun a ha => ?_
      exact (hψ (P i) a (hW _ _ (Finsupp.mem_support_iff.mp ha))).symm
    have hsup : ∀ j ∈ (LC ((fun p => G p 0) ∘ l ∘ fun i => q (p + i + 1)) t).support,
        ∃ Q a, a < W Q ∧ j = φ Q 0 a := by
      intro j hj
      rw [Finsupp.mem_support_iff, h5_LC_apply] at hj
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      obtain ⟨a, ha, h2⟩ := hG _ _ _ (right_ne_zero_of_mul hi)
      exact ⟨_, a, ha, h2⟩
    have hmono : StrictMonoOn ψ (LC ((fun p => G p 0) ∘ l ∘ fun i => q (p + i + 1)) t).support := by
      intro j hj j' hj' hjj
      obtain ⟨Q, a, ha, h1⟩ := hsup j hj
      obtain ⟨Q', a', ha', h2⟩ := hsup j' hj'
      have e1 : d j = Q := by rw [h1]; exact hdQ Q a ha
      have e2 : d j' = Q' := by rw [h2]; exact hdQ Q' a' ha'
      have e3 : ψ j = φ Q (R Q) a := by rw [h1]; exact hψ Q a ha
      have e4 := hφo Q (R Q) a ha (hR2 Q)
      have e5 := hφo Q 0 a ha (by omega)
      have e6 := hφo Q' 0 a' ha' (by omega)
      rw [← h1] at e5
      rw [← h2] at e6
      rcases Nat.lt_trichotomy Q Q' with h | h | h
      · have h3 := ho.monotone (Nat.succ_le_of_lt h)
        simp only [Nat.succ_eq_add_one] at h3
        have h4 : j' ≤ ψ j' := Nat.le_add_right _ _
        omega
      · simp only [ψ, e1, e2, h]
        omega
      · have h3 := ho.monotone (Nat.succ_le_of_lt h)
        simp only [Nat.succ_eq_add_one] at h3
        omega
    rw [hmap, h5_spread hS _ ψ hmono]
    have := h5_nonneg hS (LC ((fun p => G p 0) ∘ l ∘ fun i => q (p + i + 1)) t)
    exact ⟨by linarith, by linarith⟩


theorem homog_hilb {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X)
    (hh : Homog 𝕜 X) : Hilb 𝕜 X := by
  obtain h | ⟨e, K, h0, he⟩ := uncond_seq hX hh
  · exact h
  obtain ⟨hb, J, c, hc, hJ⟩ := ub4 hh e K h0 he
  have key : ∀ S : (ℕ →₀ 𝕜) → ℝ, SNorm S → Prov (norm : X → ℝ) S →
      ∃ (z : ℕ → X) (K : ℝ), Eqv 𝕜 (norm : X → ℝ) z S K := by
    intro S hS hP
    obtain ⟨z, K, hz⟩ := KT hb S hS hP
    refine ⟨fun k => J (z k), |K| * (c⁻¹ + ‖J‖), fun t => ?_⟩
    have e1 : LC (fun k => J (z k)) t = J (LC z t) := by
      simp [LC, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    have h1 := hz t
    have h2 := hJ (LC z t)
    have h3 := J.le_opNorm (LC z t)
    have h4 : 0 ≤ S t := by
      have := hS.mono 0 t (by simp)
      have h5 := hS.smul 0 0
      simp only [smul_zero, norm_zero, zero_mul] at h5
      linarith
    have hKa := le_abs_self K
    rw [e1]
    constructor
    · refine h1.1.trans ?_
      have h5 : ‖LC z t‖ ≤ c⁻¹ * ‖J (LC z t)‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
      calc K * ‖LC z t‖ ≤ |K| * (c⁻¹ * ‖J (LC z t)‖) := by gcongr
        _ ≤ |K| * (c⁻¹ + ‖J‖) * ‖J (LC z t)‖ := by
          rw [mul_assoc]
          have : c⁻¹ ≤ c⁻¹ + ‖J‖ := by linarith [norm_nonneg J]
          gcongr
    · refine h3.trans ?_
      have : (0 : ℝ) < c⁻¹ := by positivity
      calc ‖J‖ * ‖LC z t‖ ≤ (c⁻¹ + ‖J‖) * (|K| * S t) := by
            gcongr
            · linarith
            · exact h1.2.trans (by gcongr)
        _ = |K| * (c⁻¹ + ‖J‖) * S t := by ring
  obtain ⟨S, hS, hP⟩ := spread_model e K h0 he
  obtain ⟨z, K1, hz⟩ := key S hS hP
  by_cases hd : ∃ n : ℕ, 2 ≤ n ∧ ∀ x, 2 * S x ≤ S (dil n x)
  · obtain ⟨n, hn, h⟩ := hd
    obtain ⟨y, K2, hy⟩ := key ell2 snorm_ell2
      (prov_trans S ell2 hS snorm_ell2 z K1 hz (prov_rad S hS n hn h))
    exact hilb_of_ell2 hh y K2 hy
  · push Not at hd
    obtain ⟨y, K2, hy⟩ := key supn snorm_supn
      (prov_trans S supn hS snorm_supn z K1 hz (prov_sup S hS hd))
    obtain ⟨y', K3, hy'⟩ := key ell2 snorm_ell2
      (prov_trans supn ell2 snorm_supn snorm_ell2 y K2 hy prov_sup_ell2)
    exact hilb_of_ell2 hh y' K3 hy'

open H3 H1x
theorem hered_of_H1 {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (h1 : H3.H1)
    (hp : IsHereditarilyPrime 𝕜 X) (hX : ¬ FiniteDimensional 𝕜 X) : Hilb 𝕜 X := by
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hX inferInstance
  obtain ⟨x0, hx0⟩ := exists_ne (0 : X)
  obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 x0 (norm_ne_zero_iff.mpr hx0)
  have hfx : f x0 ≠ 0 := by
    rw [hf]; simpa using hx0
  have hfs : Function.Surjective f := by
    intro c
    exact ⟨(c / f x0) • x0, by simp [hfx]⟩
  have hK : IsClosed ((LinearMap.ker f.toLinearMap : Submodule 𝕜 X) : Set X) := f.isClosed_ker
  let N : Submodule 𝕜 X := LinearMap.ker f.toLinearMap
  have hq : FiniteDimensional 𝕜 (X ⧸ N) :=
    (f.toLinearMap.quotKerEquivOfSurjective hfs).symm.finiteDimensional
  have hN : ¬ FiniteDimensional 𝕜 N := fun h => hX (by
    have := Module.Finite.of_submodule_quotient N
    exact this)
  have : CompleteSpace N := hK.completeSpace_coe
  have hc : N.ClosedComplemented := by
    apply Submodule.ClosedComplemented.of_finiteDimensional_quotient
    exact hK
  have prime : IsPrimeSpace 𝕜 X := H3.prime_embedded hp (ContinuousLinearMap.id 𝕜 X)
    IsClosedEmbedding.id hX
  obtain ⟨e⟩ := prime N hc hN
  let T : X →L[𝕜] X := N.subtypeL.comp e.symm.toContinuousLinearMap
  have hTr : T.range = N := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [T]⟩
  have hb : ∀ x, (‖e.toContinuousLinearMap‖ + 1)⁻¹ * ‖x‖ ≤ ‖T x‖ := by
    intro x
    have h2 : ‖x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm x‖ := by
      simpa using e.toContinuousLinearMap.le_opNorm (e.symm x)
    have h3 : ‖T x‖ = ‖e.symm x‖ := rfl
    rw [h3, inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (e.symm x)]
  have hrne : T.range ≠ ⊤ := by
    rw [hTr]
    intro h
    have : x0 ∈ N := by rw [h]; trivial
    exact hfx this
  have hrf : FiniteDimensional 𝕜 (X ⧸ T.range) := by rw [hTr]; exact hq
  apply local_global
  apply endgame T
  intro a b
  obtain ⟨Y, hY, η, hη, hYb⟩ := index hX T _ (by positivity) hb hrne hrf a b
  exact gp _ (η / 2) (by positivity) (split_hilb h1 hp _ Y hY η hη hYb)

theorem main_of_H1 (h1 : H3.H1) : type_of% @OMA.S_mo_403325.main := by
  intro 𝕜 _ X _ _ _ hp
  apply H3.separated (𝕜 := 𝕜)
  intro Y closed sep
  have : CompleteSpace Y := closed.completeSpace_coe
  by_cases hd : FiniteDimensional 𝕜 Y
  · let H := EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 Y))
    have e : Module.finrank 𝕜 Y = Module.finrank 𝕜 H := by simp [H]
    exact ⟨H, _, _, inferInstance, ⟨ContinuousLinearEquiv.ofFinrankEq e⟩⟩
  · exact hered_of_H1 h1 (H3.inherited hp Y closed) hd


end HP

open OMA.S_mo_403325 in
theorem OMA.solution : type_of% @OMA.S_mo_403325.main :=
  HP.main_of_H1 fun 𝕜 _ Y _ _ _ _ hd hh => HP.homog_hilb hd hh

import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Toeplitz index proof: the clutching data give a graded Toeplitz matrix N of total index 0.
-- It commutes modulo compacts with a Clifford symbol C of odd index; the graded count is a parity contradiction.

section
namespace Osc
open LinearMap Module

section Alg
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure Fr (f : V →ₗ[ℂ] W) : Prop where
  k : FiniteDimensional ℂ (LinearMap.ker f)
  c : FiniteDimensional ℂ (W ⧸ LinearMap.range f)

theorem idx_fin (R : V →ₗ[ℂ] V) (hR : FiniteDimensional ℂ (LinearMap.range R)) :
    Fr (LinearMap.id + R) ∧ (LinearMap.id + R).index = 0 := by
  set f := LinearMap.id + R with hf
  have fa : ∀ v, f v = v + R v := fun v => rfl
  have hm : ∀ v ∈ LinearMap.range R, f v ∈ LinearMap.range R := by
    rintro v ⟨u, rfl⟩
    exact ⟨u + R u, by rw [fa, map_add]⟩
  let g : LinearMap.range R →ₗ[ℂ] LinearMap.range R := f.restrict hm
  have kerle : LinearMap.ker f ≤ LinearMap.range R := by
    intro v hv
    have : v + R v = 0 := hv
    exact ⟨-v, by rw [map_neg, eq_comm]; exact eq_neg_of_add_eq_zero_left this⟩
  have ek : LinearMap.ker g ≃ₗ[ℂ] LinearMap.ker f :=
    { toFun := fun x => ⟨x.1.1, by
        have := congrArg Subtype.val x.2
        exact this⟩
      invFun := fun x => ⟨⟨x.1, kerle x.2⟩, Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : LinearMap.range R →ₗ[ℂ] V ⧸ LinearMap.range f :=
    (LinearMap.range f).mkQ ∘ₗ (LinearMap.range R).subtype
  have qs : Function.Surjective q := by
    intro y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨-⟨R v, v, rfl⟩, ?_⟩
    change Submodule.Quotient.mk (-(R v)) = _
    rw [Submodule.Quotient.eq]
    exact ⟨-v, by rw [fa, map_neg]; abel⟩
  have qk : LinearMap.ker q = LinearMap.range g := by
    ext w
    constructor
    · intro hw
      have : (w : V) ∈ LinearMap.range f := (Submodule.Quotient.mk_eq_zero _).1 hw
      obtain ⟨v, hv⟩ := this
      obtain ⟨u, hu⟩ := w.2
      rw [fa] at hv
      have : v ∈ LinearMap.range R := ⟨u - v, by rw [map_sub, hu, ← hv]; abel⟩
      exact ⟨⟨v, this⟩, Subtype.ext hv⟩
    · rintro ⟨v, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩
  have ec : (LinearMap.range R ⧸ LinearMap.range g) ≃ₗ[ℂ] V ⧸ LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ qk.symm).trans (q.quotKerEquivOfSurjective qs)
  refine ⟨⟨ek.finiteDimensional, ec.finiteDimensional⟩, ?_⟩
  have h1 : g.index = 0 := by rw [index_eq_of_finiteDimensional, sub_self]
  rw [index_eq_finrank_sub] at h1 ⊢
  rw [← ek.finrank_eq, ← ec.finrank_eq, h1]

theorem Fr.comp {U : Type*} [AddCommGroup U] [Module ℂ U] {g : W →ₗ[ℂ] U} {f : V →ₗ[ℂ] W}
    (hg : Fr g) (hf : Fr f) : Fr (g ∘ₗ f) := by
  have := hg.k; have := hg.c; have := hf.k; have := hf.c
  constructor
  · rw [LinearMap.ker_comp]; infer_instance
  · rw [LinearMap.range_comp]; infer_instance

theorem Fr.idx {U : Type*} [AddCommGroup U] [Module ℂ U] {g : W →ₗ[ℂ] U} {f : V →ₗ[ℂ] W}
    (hg : Fr g) (hf : Fr f) : (g ∘ₗ f).index = g.index + f.index := by
  have := hg.k; have := hg.c; have := hf.k; have := hf.c
  exact index_comp g

theorem Fr.equiv (e : V ≃ₗ[ℂ] W) : Fr (e : V →ₗ[ℂ] W) := by
  constructor
  · rw [LinearEquiv.ker]; infer_instance
  · rw [LinearEquiv.range]; infer_instance

theorem Fr.of_comp {f : V →ₗ[ℂ] W} {g g' : W →ₗ[ℂ] V} (h1 : Fr (g ∘ₗ f)) (h2 : Fr (f ∘ₗ g')) :
    Fr f := by
  have := h1.k; have := h2.c
  constructor
  · exact Submodule.finiteDimensional_of_le (LinearMap.ker_le_ker_comp f g)
  · exact Module.Finite.of_surjective _
      (Submodule.factor_surjective (LinearMap.range_comp_le_range g' f))

end Alg

section Nor
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- norm limits of finite rank operators -/
def Ap (T : E →L[ℂ] F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : E →L[ℂ] F, FiniteDimensional ℂ (LinearMap.range (R : E →ₗ[ℂ] F)) ∧
    ‖T - R‖ < ε

theorem Ap.zero : Ap (0 : E →L[ℂ] F) := fun ε h => ⟨0, by
  constructor
  · have : LinearMap.range ((0 : E →L[ℂ] F) : E →ₗ[ℂ] F) = ⊥ := LinearMap.range_zero
    rw [this]; infer_instance
  · simpa using h⟩

theorem Ap.add {S T : E →L[ℂ] F} (hS : Ap S) (hT : Ap T) : Ap (S + T) := by
  intro ε h
  obtain ⟨A, a1, a2⟩ := hS (ε / 2) (by linarith)
  obtain ⟨B, b1, b2⟩ := hT (ε / 2) (by linarith)
  refine ⟨A + B, ?_, ?_⟩
  · refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (A : E →ₗ[ℂ] F) ⊔
      LinearMap.range (B : E →ₗ[ℂ] F)) ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  · calc ‖S + T - (A + B)‖ = ‖(S - A) + (T - B)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith

theorem Ap.clm_comp {T : E →L[ℂ] F} (hT : Ap T) (L : F →L[ℂ] G) : Ap (L ∘L T) := by
  intro ε h
  obtain ⟨A, a1, a2⟩ := hT (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨L ∘L A, ?_, ?_⟩
  · have : LinearMap.range ((L ∘L A : E →L[ℂ] G) : E →ₗ[ℂ] G) =
      (LinearMap.range (A : E →ₗ[ℂ] F)).map (L : F →ₗ[ℂ] G) := LinearMap.range_comp _ _
    rw [this]; infer_instance
  · rw [← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at a2
    nlinarith [norm_nonneg L, norm_nonneg (T - A)]

theorem Ap.comp_clm {T : F →L[ℂ] G} (hT : Ap T) (L : E →L[ℂ] F) : Ap (T ∘L L) := by
  intro ε h
  obtain ⟨A, a1, a2⟩ := hT (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨A ∘L L, ?_, ?_⟩
  · refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (A : F →ₗ[ℂ] G)) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨L x, rfl⟩
  · rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at a2
    nlinarith [norm_nonneg L, norm_nonneg (T - A)]

theorem Ap.smul {T : E →L[ℂ] F} (hT : Ap T) (c : ℂ) : Ap (c • T) := by
  have := hT.clm_comp (c • ContinuousLinearMap.id ℂ F)
  simpa using this

theorem Ap.neg {T : E →L[ℂ] F} (hT : Ap T) : Ap (-T) := by
  have := hT.smul (-1)
  simpa using this

theorem Ap.sub {S T : E →L[ℂ] F} (hS : Ap S) (hT : Ap T) : Ap (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem Ap.sum {ι : Type*} (s : Finset ι) (f : ι → (E →L[ℂ] F)) (h : ∀ i ∈ s, Ap (f i)) :
    Ap (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ap.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Ap.closed {T : E →L[ℂ] F} (h : ∀ ε : ℝ, 0 < ε → ∃ S, Ap S ∧ ‖T - S‖ < ε) : Ap T := by
  intro ε he
  obtain ⟨S, s1, s2⟩ := h (ε / 2) (by linarith)
  obtain ⟨R, r1, r2⟩ := s1 (ε / 2) (by linarith)
  refine ⟨R, r1, ?_⟩
  calc ‖T - R‖ = ‖(T - S) + (S - R)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith

theorem idx_small [CompleteSpace E] {X Y : E →L[ℂ] E} (hX : Ap X) (hY : ‖Y‖ < 1) :
    Fr ((1 + Y + X : E →L[ℂ] E) : E →ₗ[ℂ] E) ∧
      ((1 + Y + X : E →L[ℂ] E) : E →ₗ[ℂ] E).index = 0 := by
  obtain ⟨R, r1, r2⟩ := hX (1 - ‖Y‖) (by linarith)
  have hU : IsUnit (1 - (-(Y + (X - R)))) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨u, hu⟩ := hU
  have e : (1 + Y + X : E →L[ℂ] E) = u.val * (1 + u.inv * R) := by
    rw [mul_add, mul_one, ← mul_assoc, u.val_inv, one_mul, hu]; abel
  have r3 : FiniteDimensional ℂ (LinearMap.range ((u.inv * R : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
    have : LinearMap.range ((u.inv * R : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      (LinearMap.range (R : E →ₗ[ℂ] E)).map (u.inv : E →ₗ[ℂ] E) := LinearMap.range_comp _ _
    rw [this]; infer_instance
  obtain ⟨a1, a2⟩ := idx_fin _ r3
  let ue : E ≃ₗ[ℂ] E :=
    { toFun := u.val, invFun := u.inv, map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun x => congrArg (fun f : E →L[ℂ] E => f x) u.inv_val
      right_inv := fun x => congrArg (fun f : E →L[ℂ] E => f x) u.val_inv }
  have e2 : ((1 + Y + X : E →L[ℂ] E) : E →ₗ[ℂ] E) = (ue : E →ₗ[ℂ] E) ∘ₗ
      (LinearMap.id + ((u.inv * R : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
    rw [e]; rfl
  rw [e2]
  exact ⟨(Fr.equiv ue).comp a1, by rw [(Fr.equiv ue).idx a1, a2, LinearEquiv.index_eq_zero]; rfl⟩

def Par (T : E →L[ℂ] F) (S : F →L[ℂ] E) : Prop :=
  Ap (S ∘L T - ContinuousLinearMap.id ℂ E) ∧ Ap (T ∘L S - ContinuousLinearMap.id ℂ F)

noncomputable abbrev idx (T : E →L[ℂ] F) : ℤ := (T : E →ₗ[ℂ] F).index

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem idx_near {T T' : E →L[ℂ] F} {S S' : F →L[ℂ] E} (h : Par T S) (h' : Par T' S')
    (hn : ‖S ∘L (T' - T)‖ < 1) :
    Fr (T : E →ₗ[ℂ] F) ∧ Fr (S : F →ₗ[ℂ] E) ∧ Fr (T' : E →ₗ[ℂ] F) ∧ idx T' = - idx S := by
  have z : ‖(0 : E →L[ℂ] E)‖ < 1 := by simp
  have z' : ‖(0 : F →L[ℂ] F)‖ < 1 := by simp
  have fr : ∀ {T : E →L[ℂ] F} {S : F →L[ℂ] E}, Par T S →
      Fr ((S : F →ₗ[ℂ] E) ∘ₗ (T : E →ₗ[ℂ] F)) ∧ Fr ((T : E →ₗ[ℂ] F) ∘ₗ (S : F →ₗ[ℂ] E)) := by
    intro T S h
    have a := (idx_small h.1 z).1
    have b := (idx_small h.2 z').1
    have ea : (1 + 0 + (S ∘L T - ContinuousLinearMap.id ℂ E) : E →L[ℂ] E) = S ∘L T := by
      rw [add_zero]; exact add_sub_cancel _ _
    have eb : (1 + 0 + (T ∘L S - ContinuousLinearMap.id ℂ F) : F →L[ℂ] F) = T ∘L S := by
      rw [add_zero]; exact add_sub_cancel _ _
    rw [ea] at a; rw [eb] at b
    exact ⟨a, b⟩
  obtain ⟨a, b⟩ := fr h
  obtain ⟨a', b'⟩ := fr h'
  have fT := Fr.of_comp a b
  have fS := Fr.of_comp b a
  have fT' := Fr.of_comp a' b'
  refine ⟨fT, fS, fT', ?_⟩
  have c := (idx_small h.1 hn).2
  have ec : (1 + S ∘L (T' - T) + (S ∘L T - ContinuousLinearMap.id ℂ E) : E →L[ℂ] E)
      = S ∘L T' := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def]; abel
  rw [ec] at c
  have d := fS.idx fT'
  have : (S : F →ₗ[ℂ] E) ∘ₗ (T' : E →ₗ[ℂ] F) = ((S ∘L T' : E →L[ℂ] E) : E →ₗ[ℂ] E) := rfl
  rw [this, c] at d
  unfold idx
  linarith

theorem Par.fr {T : E →L[ℂ] F} {S : F →L[ℂ] E} (h : Par T S) : Fr (T : E →ₗ[ℂ] F) :=
  (idx_near h h (by simp)).1

theorem Par.symm {T : E →L[ℂ] F} {S : F →L[ℂ] E} (h : Par T S) : Par S T := ⟨h.2, h.1⟩

theorem Par.idx_eq {T : E →L[ℂ] F} {S : F →L[ℂ] E} (h : Par T S) : idx T = - idx S :=
  (idx_near h h (by simp)).2.2.2

theorem Par.congr {T T' : E →L[ℂ] F} {S : F →L[ℂ] E} (h : Par T S) (ht : Ap (T' - T)) :
    Par T' S := by
  constructor
  · have := h.1.add (ht.clm_comp S)
    have e : S ∘L T - ContinuousLinearMap.id ℂ E + S ∘L (T' - T) =
        S ∘L T' - ContinuousLinearMap.id ℂ E := by
      rw [ContinuousLinearMap.comp_sub]; abel
    rwa [e] at this
  · have := h.2.add (ht.comp_clm S)
    have e : T ∘L S - ContinuousLinearMap.id ℂ F + (T' - T) ∘L S =
        T' ∘L S - ContinuousLinearMap.id ℂ F := by
      rw [ContinuousLinearMap.sub_comp]; abel
    rwa [e] at this

theorem Par.idx_congr {T T' : E →L[ℂ] F} {S : F →L[ℂ] E} (h : Par T S) (ht : Ap (T' - T)) :
    idx T' = idx T := by
  rw [h.idx_eq, (h.congr ht).idx_eq]

theorem idx_path (T : ℝ → (E →L[ℂ] F)) (hT : ContinuousOn T (Set.Icc 0 1))
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ S, Par (T t) S) : idx (T 0) = idx (T 1) := by
  let f : Set.Icc (0 : ℝ) 1 → ℤ := fun t => idx (T t)
  have hc : Continuous fun t : Set.Icc (0 : ℝ) 1 => T t := continuousOn_iff_continuous_domRestrict.1 hT
  have : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨S, hS⟩ := hp t t.2
    have h1 : Continuous fun s : Set.Icc (0 : ℝ) 1 => ‖S ∘L (T s - T t)‖ :=
      ((ContinuousLinearMap.compL ℂ E F E S).continuous.comp (hc.sub continuous_const)).norm
    have h2 : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in nhds t, ‖S ∘L (T s - T t)‖ < 1 :=
      h1.tendsto' t 0 (by simp) |>.eventually_lt_const one_pos
    filter_upwards [h2] with s hs
    obtain ⟨S', hS'⟩ := hp s s.2
    change idx (T s) = idx (T t)
    rw [(idx_near hS hS' hs).2.2.2, hS.idx_eq]
  have key := this.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩
  exact key

end Nor
end Osc
end

section
namespace Osc

theorem spec {Q ι : Type} [Fintype ι] [NormedRing Q] [NormedAlgebra ℂ Q] [CompleteSpace Q]
    (h1 : ‖(1 : Q)‖ ≤ 1) (a : ι → Q) (hc : ∀ i j, a i * a j = a j * a i)
    (hr : ∀ i, ∃ C : ℝ, ∀ l : ℝ, ‖a i + algebraMap ℂ Q (Complex.I * l)‖ ^ 2 ≤ C + l ^ 2)
    (hs : ∑ i, a i * a i = 1) :
    ∃ ev : MvPolynomial ι ℂ →ₐ[ℂ] Q, (∀ i, ev (MvPolynomial.X i) = a i) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (MvPolynomial ι ℂ)),
        (∀ x : ι → ℝ, ∑ i, x i * x i = 1 →
          MvPolynomial.eval (fun i => (x i : ℂ)) M.det ≠ 0) →
        ∃ W : Matrix κ κ Q, M.map ev * W = 1 ∧ W * M.map ev = 1 := by
  classical
  let S : Subalgebra ℂ Q := Algebra.adjoin ℂ (Set.range a)
  have hS : ∀ x y : S, x * y = y * x := by
    letI := Algebra.adjoinCommRingOfComm ℂ (s := Set.range a) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hc i j)
    exact fun x y => mul_comm x y
  let T : Subalgebra ℂ Q := S.topologicalClosure
  letI cr : CommRing T := Subalgebra.commRingTopologicalClosure S hS
  letI nr : NormedCommRing T :=
    { (inferInstance : NormedRing T) with mul_comm := cr.mul_comm }
  haveI : CompleteSpace T := S.isClosed_topologicalClosure.completeSpace_coe
  have haT : ∀ i, a i ∈ T := fun i =>
    S.le_topologicalClosure (Algebra.subset_adjoin ⟨i, rfl⟩)
  let b : ι → T := fun i => ⟨a i, haT i⟩
  let e0 : MvPolynomial ι ℂ →ₐ[ℂ] T := MvPolynomial.aeval b
  have e0X : ∀ i, e0 (MvPolynomial.X i) = b i := fun i => MvPolynomial.aeval_X b i
  refine ⟨T.val.comp e0, fun i => ?_, fun κ _ _ M hM => ?_⟩
  · change ((e0 (MvPolynomial.X i) : T) : Q) = a i
    rw [e0X]
  have hu : IsUnit (e0 M.det) := by
    by_contra hn
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hn
    let c : T →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom χ
    have hc0 : c (e0 M.det) = 0 := hχ
    have cb : ∀ x : T, ‖c x‖ ≤ ‖(x : Q)‖ := by
      intro x
      refine (AlgHom.norm_apply_le_self_mul_norm_one c x).trans ?_
      have : ‖(1 : T)‖ ≤ 1 := h1
      calc ‖x‖ * ‖(1 : T)‖ ≤ ‖x‖ * 1 := by gcongr
        _ = _ := mul_one _
    have re : ∀ i, ((c (b i)).re : ℂ) = c (b i) := by
      intro i
      obtain ⟨C, hC⟩ := hr i
      have key : ∀ l : ℝ, (c (b i)).re ^ 2 + ((c (b i)).im + l) ^ 2 ≤ C + l ^ 2 := by
        intro l
        have h2 := cb (b i + algebraMap ℂ T (Complex.I * l))
        have h3 : ‖((b i + algebraMap ℂ T (Complex.I * l) : T) : Q)‖ ^ 2 ≤ C + l ^ 2 := hC l
        have h4 : c (b i + algebraMap ℂ T (Complex.I * l)) = c (b i) + Complex.I * l := by
          rw [map_add, AlgHom.commutes]; rfl
        rw [h4] at h2
        have h5 : ‖c (b i) + Complex.I * l‖ ^ 2 = (c (b i)).re ^ 2 + ((c (b i)).im + l) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; ring
        rw [← h5]
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3
      have him : (c (b i)).im = 0 := by
        by_contra hne
        have h6 := key ((C + 1) / (2 * (c (b i)).im))
        have h7 : 2 * (c (b i)).im * ((C + 1) / (2 * (c (b i)).im)) = C + 1 := by field_simp
        nlinarith [sq_nonneg (c (b i)).re, sq_nonneg (c (b i)).im]
      apply Complex.ext <;> simp [him]
    apply hM (fun i => (c (b i)).re)
    · have h2 : ∑ i, b i * b i = 1 := by
        apply Subtype.ext
        change T.val (∑ i, b i * b i) = 1
        rw [map_sum]; exact hs
      have h3 := congrArg c h2
      rw [map_sum, map_one] at h3
      have h4 : ((∑ i, (c (b i)).re * (c (b i)).re : ℝ) : ℂ) = 1 := by
        rw [← h3]; push_cast
        exact Finset.sum_congr rfl fun i _ => by rw [re, map_mul]
      exact_mod_cast h4
    · have h2 : (c.comp e0) = MvPolynomial.aeval (fun i => ((c (b i)).re : ℂ)) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [MvPolynomial.aeval_X, re]
        exact congrArg c (e0X i)
      have h3 := congrArg (fun f => f M.det) h2
      change c (e0 M.det) = _ at h3
      rw [hc0] at h3
      rw [← MvPolynomial.coe_aeval_eq_eval]
      exact h3.symm
  have hd : IsUnit (M.map e0).det := by
    have : (M.map e0).det = e0 M.det := by
      rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    rw [this]; exact hu
  have hm : IsUnit (M.map e0) := (Matrix.isUnit_iff_isUnit_det _).2 hd
  obtain ⟨u, hu⟩ := hm
  refine ⟨(u.inv).map T.val, ?_, ?_⟩
  · have := congrArg (fun N => N.map T.val) u.val_inv
    simp only [hu, Matrix.map_mul] at this
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  · have := congrArg (fun N => N.map T.val) u.inv_val
    simp only [hu, Matrix.map_mul] at this
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this

end Osc
end

section
open scoped ENNReal InnerProductSpace
namespace Osc

noncomputable abbrev Hs (J : Type) := lp (fun _ : J => ℂ) 2

section
variable {J : Type}

structure Gd (s : J → J) (w : J → ℝ) (C : ℝ) : Prop where
  c0 : 0 ≤ C
  bd : ∀ a, |w a| ≤ C
  inj : ∀ a b, w a ≠ 0 → w b ≠ 0 → s a = s b → a = b

theorem Gd.key {s : J → J} {w : J → ℝ} {C : ℝ} (g : Gd s w C) (f : Hs J) (A : Finset J) :
    ∑ a ∈ A, ‖(w a : ℂ) * f (s a)‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  have t : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have h0 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f
    ((A.filter fun a => w a ≠ 0).image s)
  simp only [t, Real.rpow_natCast] at h0 ⊢
  rw [Finset.sum_image (by
    intro a ha b hb hab
    exact g.inj a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab)] at h0
  rw [mul_pow]
  calc ∑ a ∈ A, ‖(w a : ℂ) * f (s a)‖ ^ 2
      = ∑ a ∈ A.filter (fun a => w a ≠ 0), ‖(w a : ℂ) * f (s a)‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · rfl
        · simp [not_not.1 h]
    _ ≤ ∑ a ∈ A.filter (fun a => w a ≠ 0), C ^ 2 * ‖f (s a)‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact g.bd a
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr

noncomputable def W (s : J → J) (w : J → ℝ) (C : ℝ) (g : Gd s w C) : Hs J →L[ℂ] Hs J :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun a => (w a : ℂ) * f (s a), memℓp_gen' (g.key f)⟩
      map_add' := fun f h => by
        ext a
        change (w a : ℂ) * (f (s a) + h (s a)) = w a * f (s a) + w a * h (s a)
        ring
      map_smul' := fun c f => by
        ext a
        change (w a : ℂ) * (c * f (s a)) = c * (w a * f (s a))
        ring } C
    (fun f => lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg g.c0 (norm_nonneg _)) (g.key f))

variable {s : J → J} {w : J → ℝ} {C : ℝ}

@[simp] theorem W_apply (g : Gd s w C) (f : Hs J) (a : J) : W s w C g f a = w a * f (s a) := rfl

theorem W_norm (g : Gd s w C) : ‖W s w C g‖ ≤ C := LinearMap.mkContinuous_norm_le _ g.c0 _

theorem W_ap (g : Gd s w C) (h : ∀ ε : ℝ, 0 < ε → {a | ε ≤ |w a|}.Finite) : Ap (W s w C g) := by
  classical
  intro ε he
  let F := (h (ε / 2) (by linarith)).toFinset
  have mF : ∀ a, a ∈ F ↔ ε / 2 ≤ |w a| := fun a => by simp [F]
  have g1 : Gd s (fun a => if a ∈ F then w a else 0) C :=
    ⟨g.c0, fun a => by
      split_ifs
      · exact g.bd a
      · simpa using g.c0, fun a b ha hb => by
      split_ifs at ha hb <;> first | exact absurd rfl ha | exact absurd rfl hb | exact g.inj a b ha hb⟩
  have g2 : Gd s (fun a => if a ∈ F then 0 else w a) (ε / 2) :=
    ⟨by linarith, fun a => by
      split_ifs with k
      · simp; linarith
      · rw [mF] at k; linarith, fun a b ha hb => by
      split_ifs at ha hb <;> first | exact absurd rfl ha | exact absurd rfl hb | exact g.inj a b ha hb⟩
  refine ⟨W _ _ _ g1, ?_, ?_⟩
  · let r : LinearMap.range (W _ _ _ g1 : Hs J →ₗ[ℂ] Hs J) →ₗ[ℂ] (F → ℂ) :=
      { toFun := fun f a => (f : Hs J) a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective r ?_
    rintro ⟨_, f, rfl⟩ ⟨_, f', rfl⟩ hff
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ F
    · exact congrFun hff ⟨a, ha⟩
    · change ((if a ∈ F then w a else 0 : ℝ) : ℂ) * _ = ((if a ∈ F then w a else 0 : ℝ) : ℂ) * _
      simp [ha]
  · have : W s w C g - W _ _ _ g1 = W _ _ _ g2 := by
      ext f a
      change (w a : ℂ) * f (s a) - ((if a ∈ F then w a else 0 : ℝ) : ℂ) * f (s a) =
        ((if a ∈ F then 0 else w a : ℝ) : ℂ) * f (s a)
      split_ifs <;> simp
    rw [this]
    exact (W_norm g2).trans_lt (by linarith)

theorem W_adj {s' : J → J} {w' : J → ℝ} (g : Gd s w C) (g' : Gd s' w' C)
    (h1 : ∀ a, w a ≠ 0 → s' (s a) = a ∧ w' (s a) = w a)
    (h2 : ∀ a, w' a ≠ 0 → s (s' a) = a ∧ w (s' a) = w' a) (f h : Hs J) :
    ⟪W s w C g f, h⟫_ℂ = ⟪f, W s' w' C g' h⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have nz : ∀ {x : ℝ} {y : ℂ}, (x : ℂ) * y ≠ 0 → x ≠ 0 := by
    rintro x y h rfl; simp at h
  have v1 : ∀ a, ⟪W s w C g f a, h a⟫_ℂ = (w a : ℂ) * (h a * star (f (s a))) := by
    intro a; rw [W_apply, RCLike.inner_apply]; simp; ring
  have v2 : ∀ a, ⟪f a, W s' w' C g' h a⟫_ℂ = (w' a : ℂ) * (h (s' a) * star (f a)) := by
    intro a; rw [W_apply, RCLike.inner_apply]; simp; ring
  simp only [v1, v2]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => s' x.1) ?_ ?_ ?_
  · intro x y hxy
    have hx := h2 _ (nz x.2)
    have hy := h2 _ (nz y.2)
    apply Subtype.ext
    rw [← hx.1, ← hy.1]; exact congrArg s hxy
  · intro a ha
    have hx := h1 _ (nz ha)
    refine ⟨⟨s a, ?_⟩, hx.1⟩
    change (w' (s a) : ℂ) * (h (s' (s a)) * star (f (s a))) ≠ 0
    rw [hx.1, hx.2]; exact ha
  · intro x
    have hx := h2 _ (nz x.2)
    change (w (s' x) : ℂ) * (h (s' x) * star (f (s (s' x)))) = _
    rw [hx.1, hx.2]
end
end Osc
end

section
namespace Osc
section Gen
variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] (I : Ideal R) [I.IsTwoSided]

/-- quotient by a two-sided ideal -/
def Qt : Type := R ⧸ I

noncomputable instance : Ring (Qt I) := Ideal.Quotient.ring I
noncomputable def qm : R →+* Qt I := Ideal.Quotient.mk I
theorem qm_surj : Function.Surjective (qm I) := Ideal.Quotient.mk_surjective
noncomputable instance : Algebra ℂ (Qt I) :=
  ((qm I).comp (algebraMap ℂ R)).toAlgebra' (fun c x => by
    obtain ⟨r, rfl⟩ := qm_surj I x
    rw [RingHom.comp_apply, ← map_mul, ← map_mul, Algebra.commutes])

noncomputable def qk : R →ₐ[ℂ] Qt I := { qm I with commutes' := fun _ => rfl }

theorem qk_surj : Function.Surjective (qk I) := Ideal.Quotient.mk_surjective
theorem qk_zero (r : R) : qk I r = 0 ↔ r ∈ I := Ideal.Quotient.eq_zero_iff_mem

/-- distance to the ideal -/
noncomputable def qn (x : Qt I) : ℝ := sInf ((fun r => ‖r‖) '' {r | qk I r = x})

theorem qn_bdd (x : Qt I) : BddBelow ((fun r => ‖r‖) '' {r | qk I r = x}) :=
  ⟨0, by rintro _ ⟨r, _, rfl⟩; exact norm_nonneg r⟩

theorem qn_nn (x : Qt I) : 0 ≤ qn I x :=
  Real.sInf_nonneg (by rintro _ ⟨r, _, rfl⟩; exact norm_nonneg r)

theorem qn_le (r : R) : qn I (qk I r) ≤ ‖r‖ := csInf_le (qn_bdd I _) ⟨r, rfl, rfl⟩

theorem qn_lt (x : Qt I) {ε : ℝ} (h : 0 < ε) : ∃ r, qk I r = x ∧ ‖r‖ < qn I x + ε := by
  obtain ⟨r, hr⟩ := qk_surj I x
  obtain ⟨_, ⟨s, hs, rfl⟩, hl⟩ := exists_lt_of_csInf_lt (s := (fun r => ‖r‖) '' {r | qk I r = x})
    ⟨_, r, hr, rfl⟩ (lt_add_of_pos_right _ h)
  exact ⟨s, hs, hl⟩

noncomputable def qRN (hI : IsClosed (I : Set R)) : RingNorm (Qt I) where
  toFun := qn I
  map_zero' := le_antisymm (by have := qn_le I 0; rwa [map_zero, norm_zero] at this) (qn_nn I _)
  add_le' x y := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, ha, ha'⟩ := qn_lt I x (half_pos hε)
    obtain ⟨b, hb, hb'⟩ := qn_lt I y (half_pos hε)
    have := (qn_le I (a + b)).trans (norm_add_le a b)
    rw [map_add, ha, hb] at this; linarith
  neg' x := by
    have h : ∀ x, qn I (-x) ≤ qn I x := fun x => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, ha, ha'⟩ := qn_lt I x hε
      have := qn_le I (-a)
      rw [map_neg, ha, norm_neg] at this; linarith
    refine le_antisymm (h x) ?_
    have := h (-x); rwa [neg_neg] at this
  mul_le' x y := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : Filter.Tendsto (fun d : ℝ => (qn I x + d) * (qn I y + d)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (qn I x * qn I y)) := by
      have : Continuous fun d : ℝ => (qn I x + d) * (qn I y + d) := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0⟩ := ((h1.eventually_lt_const (show qn I x * qn I y < qn I x * qn I y + ε by linarith)).and
      self_mem_nhdsWithin).exists
    obtain ⟨a, ha, ha'⟩ := qn_lt I x hd0
    obtain ⟨b, hb, hb'⟩ := qn_lt I y hd0
    have h2 := (qn_le I (a * b)).trans (norm_mul_le a b)
    rw [map_mul, ha, hb] at h2
    have h3 : ‖a‖ * ‖b‖ ≤ (qn I x + d) * (qn I y + d) :=
      mul_le_mul ha'.le hb'.le (norm_nonneg _) (by have := qn_nn I x; have : 0 < d := hd0; linarith)
    linarith
  eq_zero_of_map_eq_zero' x hx := by
    obtain ⟨r, rfl⟩ := qk_surj I x
    rw [qk_zero]
    have : r ∈ closure (I : Set R) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, ha, ha'⟩ := qn_lt I (qk I r) hε
      have hx' : qn I (qk I r) = 0 := hx
      refine ⟨r - a, (qk_zero I _).1 (by rw [map_sub, ha, sub_self]), ?_⟩
      rw [dist_eq_norm, sub_sub_cancel]; linarith
    rwa [hI.closure_eq] at this

noncomputable abbrev gNR (hI : IsClosed (I : Set R)) : NormedRing (Qt I) := (qRN I hI).toNormedRing

noncomputable abbrev gNA (hI : IsClosed (I : Set R)) :
    @NormedAlgebra ℂ (Qt I) _ (gNR I hI).toSeminormedRing :=
  letI := gNR I hI
  { (inferInstance : Algebra ℂ (Qt I)) with
    norm_smul_le := fun c x => by
      change qn I (c • x) ≤ ‖c‖ * qn I x
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, ha, ha'⟩ := qn_lt I x (show 0 < ε / (‖c‖ + 1) by positivity)
      have h3 : ‖c‖ * (ε / (‖c‖ + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg c]
      have h4 := (qn_le I (c • a)).trans (norm_smul_le c a)
      rw [map_smul, ha] at h4
      have h6 : ‖c‖ * ‖a‖ ≤ ‖c‖ * (qn I x + ε / (‖c‖ + 1)) :=
        mul_le_mul_of_nonneg_left ha'.le (norm_nonneg c)
      rw [mul_add] at h6
      linarith }

theorem gC [CompleteSpace R] (hI : IsClosed (I : Set R)) :
    letI := gNR I hI
    CompleteSpace (Qt I) := by
  letI := gNR I hI
  have hc : Continuous (qk I) := by
    refine (AddMonoidHomClass.lipschitz_of_bound (qk I) 1 fun x => ?_).continuous
    rw [one_mul]; exact qn_le I x
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  choose m m1 m2 using fun n : ℕ => qn_lt I (u n) (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have hs : Summable m := by
    refine Summable.of_norm_bounded (g := fun n => qn I (u n) + (1 / 2 : ℝ) ^ n) ?_ fun n => (m2 n).le
    exact Summable.add hu (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine ⟨qk I (∑' n, m n), ?_⟩
  have := (hc.tendsto _).comp hs.hasSum.tendsto_sum_nat
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, map_sum, m1]
  rfl
end Gen

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Io (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Ideal (H →L[ℂ] H) where
  carrier := {T | Ap T}
  add_mem' := fun a b => Ap.add a b
  zero_mem' := Ap.zero
  smul_mem' := fun c _ h => Ap.clm_comp h c

theorem mem_Io (T : H →L[ℂ] H) : T ∈ Io H ↔ Ap T := Iff.rfl

instance : (Io H).IsTwoSided := ⟨fun b h => Ap.comp_clm h b⟩

theorem Io_closed : IsClosed (Io H : Set (H →L[ℂ] H)) := by
  rw [← closure_subset_iff_isClosed]
  intro T hT
  refine Ap.closed fun ε he => ?_
  obtain ⟨S, hS, hd⟩ := Metric.mem_closure_iff.1 hT ε he
  exact ⟨S, hS, by rwa [← dist_eq_norm]⟩

noncomputable def mon {ι : Type} [Fintype ι] (A : ι → (H →L[ℂ] H)) (m : ι →₀ ℕ) : H →L[ℂ] H :=
  ((Finset.univ : Finset ι).toList.map fun i => A i ^ m i).prod

noncomputable def Op {ι : Type} [Fintype ι] (A : ι → (H →L[ℂ] H)) (p : MvPolynomial ι ℂ) :
    H →L[ℂ] H := ∑ m ∈ p.support, p.coeff m • mon A m

theorem symb {ι : Type} [Fintype ι] (A : ι → (H →L[ℂ] H))
    (sa : ∀ i, ContinuousLinearMap.adjoint (A i) = A i)
    (hc : ∀ i j, Ap (A i * A j - A j * A i)) (hs : Ap (∑ i, A i * A i - 1))
    (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (MvPolynomial ι ℂ))
    (hM : ∀ x : ι → ℝ, ∑ i, x i * x i = 1 →
          MvPolynomial.eval (fun i => (x i : ℂ)) M.det ≠ 0) :
    ∃ W : Matrix κ κ (H →L[ℂ] H), (∀ i j, Ap ((M.map (Op A) * W - 1) i j)) ∧
      ∀ i j, Ap ((W * M.map (Op A) - 1) i j) := by
  letI := gNR (Io H) Io_closed
  letI := gNA (Io H) Io_closed
  haveI : CompleteSpace (Qt (Io H)) := gC (Io H) Io_closed
  let π : (H →L[ℂ] H) →ₐ[ℂ] Qt (Io H) := qk (Io H)
  have πz : ∀ T, π T = 0 ↔ Ap T := fun T => qk_zero (Io H) T
  have πn : ∀ T, ‖π T‖ ≤ ‖T‖ := fun T => qn_le (Io H) T
  have πs : Function.Surjective π := qk_surj (Io H)
  obtain ⟨ev, hX, hinv⟩ := spec (Q := Qt (Io H))
    ((πn 1).trans ContinuousLinearMap.norm_id_le) (fun i => π (A i))
    (fun i j => by
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, πz]; exact hc i j)
    (fun i => ⟨‖A i‖ ^ 2, fun l => by
      have e : π (A i) + algebraMap ℂ _ (Complex.I * l) =
          π (A i + algebraMap ℂ _ (Complex.I * l)) := by rw [map_add, AlgHom.commutes]
      rw [e]
      refine (pow_le_pow_left₀ (norm_nonneg _) (πn _) 2).trans ?_
      have h1 : star (A i) = A i := sa i
      have h2 : star (A i + algebraMap ℂ (H →L[ℂ] H) (Complex.I * l)) *
          (A i + algebraMap ℂ (H →L[ℂ] H) (Complex.I * l)) =
          star (A i) * A i + algebraMap ℂ (H →L[ℂ] H) ((l : ℂ) ^ 2) := by
        rw [star_add, h1, ← algebraMap_star_comm, add_mul, mul_add, mul_add, ← map_mul,
          ← Algebra.commutes (Complex.I * (l : ℂ)) (A i)]
        have h3 : star (Complex.I * (l : ℂ)) = -(Complex.I * l) := by simp
        have h4 : -(Complex.I * (l : ℂ)) * (Complex.I * l) = (l : ℂ) ^ 2 := by
          linear_combination (-(l : ℂ) ^ 2) * Complex.I_mul_I
        rw [h3, h4, map_neg, neg_mul]
        abel
      rw [sq, ← CStarRing.norm_star_mul_self, h2]
      refine (norm_add_le _ _).trans ?_
      rw [CStarRing.norm_star_mul_self, ← sq]
      gcongr
      rw [Algebra.algebraMap_eq_smul_one]
      refine (norm_smul_le _ _).trans ?_
      have h5 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h6 : ‖(l : ℂ) ^ 2‖ = l ^ 2 := by simp
      rw [h6]
      nlinarith [sq_nonneg l]⟩)
    (by
      have := (πz _).2 hs
      rw [map_sub, map_one, sub_eq_zero, map_sum] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm)
  have hev : ∀ p, π (Op A p) = ev p := by
    intro p
    conv_rhs => rw [p.as_sum]
    unfold Op
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : MvPolynomial.monomial m (p.coeff m) = p.coeff m •
        ((Finset.univ : Finset ι).toList.map fun i => (MvPolynomial.X i : MvPolynomial ι ℂ) ^ m i).prod := by
      rw [Finset.prod_map_toList, MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul,
        Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rw [h1, map_smul, map_smul, map_list_prod, mon, map_list_prod, List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, map_pow, hX]
  obtain ⟨V, v1, v2⟩ := hinv κ M hM
  let W : Matrix κ κ (H →L[ℂ] H) := fun i j => (πs (V i j)).choose
  have hW : W.map π = V := by
    ext i j; exact (πs (V i j)).choose_spec
  have hMm : (M.map (Op A)).map π = M.map ev := by
    ext i j; exact hev _
  refine ⟨W, fun i j => ?_, fun i j => ?_⟩
  · rw [← πz]
    have h1 : ((M.map (Op A) * W - 1).map π) = 0 := by
      rw [Matrix.map_sub _ (map_sub π), Matrix.map_mul, hW, hMm,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact sub_eq_zero.2 v1
    exact congrFun (congrFun h1 i) j
  · rw [← πz]
    have h1 : ((W * M.map (Op A) - 1).map π) = 0 := by
      rw [Matrix.map_sub _ (map_sub π), Matrix.map_mul, hW, hMm,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact sub_eq_zero.2 v2
    exact congrFun (congrFun h1 i) j
end
end Osc
end

section
namespace Osc
open Module
section Alg2
variable {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

theorem idx_conj {f : V →ₗ[ℂ] W} {g : V' →ₗ[ℂ] W'} (e : V ≃ₗ[ℂ] V') (e' : W ≃ₗ[ℂ] W')
    (h : ∀ v, e' (f v) = g (e v)) (hf : Fr f) : Fr g ∧ g.index = f.index := by
  have h1 : g = ((e' : W →ₗ[ℂ] W') ∘ₗ f) ∘ₗ (e.symm : V' →ₗ[ℂ] V) := by
    ext v; simp [h]
  have a := (Fr.equiv e').comp hf
  refine ⟨?_, ?_⟩
  · rw [h1]; exact a.comp (Fr.equiv e.symm)
  · rw [h1, a.idx (Fr.equiv e.symm), (Fr.equiv e').idx hf, LinearEquiv.index_eq_zero,
      LinearEquiv.index_eq_zero]; ring

theorem idx_prod {f : V →ₗ[ℂ] W} {g : V' →ₗ[ℂ] W'} (hf : Fr f) (hg : Fr g) :
    Fr (f.prodMap g) ∧ (f.prodMap g).index = f.index + g.index := by
  have := hf.k; have := hf.c; have := hg.k; have := hg.c
  let ek : (LinearMap.ker (f.prodMap g)) ≃ₗ[ℂ] LinearMap.ker f × LinearMap.ker g :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Q := (LinearMap.range f).mkQ.prodMap (LinearMap.range g).mkQ
  have hQ : Function.Surjective Q :=
    (LinearMap.range f).mkQ_surjective.prodMap (LinearMap.range g).mkQ_surjective
  have hk : LinearMap.range (f.prodMap g) = LinearMap.ker Q := by
    simp only [Q, LinearMap.ker_prodMap, Submodule.ker_mkQ, LinearMap.range_prodMap]
  let ec := (Submodule.quotEquivOfEq _ _ hk).trans (Q.quotKerEquivOfSurjective hQ)
  refine ⟨⟨ek.symm.finiteDimensional, ec.symm.finiteDimensional⟩, ?_⟩
  simp only [LinearMap.index_eq_finrank_sub]
  rw [ek.finrank_eq, ec.finrank_eq, finrank_prod, finrank_prod]
  push_cast; ring

theorem idx_pi {L : Type} [Fintype L] [DecidableEq L] {X Y : L → Type*} [∀ l, AddCommGroup (X l)]
    [∀ l, Module ℂ (X l)] [∀ l, AddCommGroup (Y l)] [∀ l, Module ℂ (Y l)]
    (f : ∀ l, X l →ₗ[ℂ] Y l) (hf : ∀ l, Fr (f l)) :
    Fr (LinearMap.piMap f) ∧ (LinearMap.piMap f).index = ∑ l, (f l).index := by
  have := fun l => (hf l).k; have := fun l => (hf l).c
  let ek : (LinearMap.ker (LinearMap.piMap f)) ≃ₗ[ℂ] ∀ l, LinearMap.ker (f l) :=
    { toFun := fun x l => ⟨x.1 l, congrFun x.2 l⟩
      invFun := fun x => ⟨fun l => (x l).1, funext fun l => (x l).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : LinearMap.range (LinearMap.piMap f) =
      Submodule.pi Set.univ fun l => LinearMap.range (f l) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ l _; exact ⟨x l, rfl⟩
    · intro h
      choose x hx using fun l => h l trivial
      exact ⟨x, funext hx⟩
  let ec := (Submodule.quotEquivOfEq _ _ hk).trans
    (Submodule.quotientPi fun l => LinearMap.range (f l))
  refine ⟨⟨ek.symm.finiteDimensional, ec.symm.finiteDimensional⟩, ?_⟩
  simp only [LinearMap.index_eq_finrank_sub]
  rw [ek.finrank_eq, ec.finrank_eq, finrank_pi_fintype, finrank_pi_fintype]
  push_cast; rw [Finset.sum_sub_distrib]
end Alg2

section Mat
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {κ κ' κ'' : Type} [Fintype κ] [Fintype κ'] [Fintype κ'']

noncomputable def oM (M : Matrix κ' κ (H →L[ℂ] H)) : (κ → H) →L[ℂ] (κ' → H) :=
  ContinuousLinearMap.pi fun i => ∑ j, (M i j) ∘L (ContinuousLinearMap.proj j)

theorem oM_apply (M : Matrix κ' κ (H →L[ℂ] H)) (v : κ → H) (i : κ') :
    oM M v i = ∑ j, M i j (v j) := by
  simp [oM]

theorem oM_mul (M : Matrix κ'' κ' (H →L[ℂ] H)) (N : Matrix κ' κ (H →L[ℂ] H)) :
    oM (M * N) = oM M ∘L oM N := by
  ext v i
  simp only [oM_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    ContinuousLinearMap.sum_apply, map_sum, ContinuousLinearMap.mul_apply]
  rw [Finset.sum_comm]

theorem oM_one [DecidableEq κ] : oM (1 : Matrix κ κ (H →L[ℂ] H)) = ContinuousLinearMap.id ℂ _ := by
  ext v i
  rw [oM_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [Matrix.one_apply_ne hb.symm]; rfl
  · simp

theorem oM_sub (M N : Matrix κ' κ (H →L[ℂ] H)) : oM (M - N) = oM M - oM N := by
  ext v i; simp [oM_apply]

theorem oM_ap (M : Matrix κ' κ (H →L[ℂ] H)) (h : ∀ i j, Ap (M i j)) : Ap (oM M) := by
  classical
  have : oM M = ∑ i, (ContinuousLinearMap.single ℂ (fun _ : κ' => H) i) ∘L
      ∑ j, (M i j) ∘L (ContinuousLinearMap.proj j) := by
    ext v i
    simp [oM_apply, Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Ap.sum _ _ fun i _ => (Ap.sum _ _ fun j _ => (h i j).comp_clm _).clm_comp _

/-- graded part -/
noncomputable def sg (P : H →L[ℂ] H) (η : κ → ℂ) : (κ → H) →L[ℂ] (κ → H) :=
  ContinuousLinearMap.pi fun i => η i • (P ∘L ContinuousLinearMap.proj i)

theorem sg_apply (P : H →L[ℂ] H) (η : κ → ℂ) (v : κ → H) (i : κ) : sg P η v i = η i • P (v i) := rfl

noncomputable def Gr (P : H →L[ℂ] H) (η : κ → ℂ) : Submodule ℂ (κ → H) :=
  LinearMap.ker ((sg P η - ContinuousLinearMap.id ℂ _ : (κ → H) →L[ℂ] (κ → H)) : (κ → H) →ₗ[ℂ] (κ → H))

theorem Gr_sg {P : H →L[ℂ] H} {η : κ → ℂ} (v : Gr P η) : sg P η (v : κ → H) = v := by
  have h : sg P η (v : κ → H) - (v : κ → H) = 0 := v.2
  exact sub_eq_zero.1 h

theorem Gr_mk {P : H →L[ℂ] H} {η : κ → ℂ} {v : κ → H} (h : sg P η v = v) : v ∈ Gr P η := by
  change sg P η v - v = 0
  rw [h, sub_self]

theorem mem_Gr {P : H →L[ℂ] H} {η : κ → ℂ} {v : κ → H} : v ∈ Gr P η ↔ ∀ i, η i • P (v i) = v i := by
  constructor
  · intro h i
    exact congrFun (Gr_sg ⟨v, h⟩) i
  · intro h
    exact Gr_mk (funext h)

instance (P : H →L[ℂ] H) (η : κ → ℂ) : CompleteSpace (Gr P η) :=
  (ContinuousLinearMap.isClosed_ker (sg P η - ContinuousLinearMap.id ℂ _)).completeSpace_coe

variable {P : H →L[ℂ] H} (hP : P * P = 1)

theorem sg_sg (hP : P * P = 1) {η : κ → ℂ} (hη : ∀ i, η i * η i = 1) (v : κ → H) : sg P η (sg P η v) = v := by
  ext i
  have : P (P (v i)) = v i := congrArg (fun f : H →L[ℂ] H => f (v i)) hP
  rw [sg_apply, sg_apply, map_smul, this, smul_smul, hη, one_smul]

noncomputable def pr {η : κ → ℂ} (hη : ∀ i, η i * η i = 1) : (κ → H) →L[ℂ] Gr P η :=
  ((2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ _ + sg P η)).codRestrict (Gr P η) (fun v => by
    apply Gr_mk
    change sg P η ((2⁻¹ : ℂ) • (v + sg P η v)) = (2⁻¹ : ℂ) • (v + sg P η v)
    rw [map_smul, map_add, sg_sg hP hη, add_comm])

theorem pr_coe {η : κ → ℂ} (hη : ∀ i, η i * η i = 1) (v : κ → H) :
    ((pr hP hη v : Gr P η) : κ → H) = (2⁻¹ : ℂ) • (v + sg P η v) := rfl

theorem pr_mem {η : κ → ℂ} (hη : ∀ i, η i * η i = 1) (v : Gr P η) : pr hP hη v = v := by
  apply Subtype.ext
  rw [pr_coe]
  have : sg P η v = v := Gr_sg v
  rw [this, ← two_smul ℂ, smul_smul]; norm_num

noncomputable def res {η : κ → ℂ} {η' : κ' → ℂ} (hη' : ∀ i, η' i * η' i = 1)
    (M : Matrix κ' κ (H →L[ℂ] H)) : Gr P η →L[ℂ] Gr P η' :=
  pr hP hη' ∘L oM M ∘L (Gr P η).subtypeL

/-- homogeneous matrices -/
def Hg (P : H →L[ℂ] H) (η : κ → ℂ) (η' : κ' → ℂ) (M : Matrix κ' κ (H →L[ℂ] H)) : Prop :=
  ∀ i j, η' i • (P * M i j) = η j • (M i j * P)

theorem Hg.sg {η : κ → ℂ} {η' : κ' → ℂ} {M : Matrix κ' κ (H →L[ℂ] H)} (h : Hg P η η' M) (v : κ → H) :
    sg P η' (oM M v) = oM M (Osc.sg P η v) := by
  ext i
  rw [sg_apply, oM_apply, oM_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrArg (fun f : H →L[ℂ] H => f (v j)) (h i j)
  rw [sg_apply, map_smul]
  exact this

theorem Hg.pr {η : κ → ℂ} {η' : κ' → ℂ} (hη : ∀ i, η i * η i = 1) (hη' : ∀ i, η' i * η' i = 1)
    {M : Matrix κ' κ (H →L[ℂ] H)} (h : Hg P η η' M) (v : κ → H) :
    ((Osc.pr hP hη' (oM M v) : Gr P η') : κ' → H) = oM M (Osc.pr hP hη v : Gr P η) := by
  rw [pr_coe, pr_coe, h.sg, map_smul, map_add]

theorem res_coe {η : κ → ℂ} {η' : κ' → ℂ} (hη : ∀ i, η i * η i = 1) (hη' : ∀ i, η' i * η' i = 1)
    {M : Matrix κ' κ (H →L[ℂ] H)} (h : Hg P η η' M) (v : Gr P η) :
    ((res hP hη' M v : Gr P η') : κ' → H) = oM M v := by
  change ((Osc.pr hP hη' (oM M v) : Gr P η') : κ' → H) = _
  rw [h.pr hP hη hη', pr_mem]

theorem res_ap {η : κ → ℂ} {η' : κ' → ℂ} (hη' : ∀ i, η' i * η' i = 1)
    {M : Matrix κ' κ (H →L[ℂ] H)} (h : ∀ i j, Ap (M i j)) : Ap (res (η := η) hP hη' M) :=
  ((oM_ap M h).comp_clm _).clm_comp _

theorem res_sub {η : κ → ℂ} {η' : κ' → ℂ} (hη' : ∀ i, η' i * η' i = 1)
    (M N : Matrix κ' κ (H →L[ℂ] H)) : res (η := η) hP hη' (M - N) = res hP hη' M - res hP hη' N := by
  unfold res; rw [oM_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

theorem res_mul {η : κ → ℂ} {η' : κ' → ℂ} {η'' : κ'' → ℂ} (hη : ∀ i, η i * η i = 1)
    (hη' : ∀ i, η' i * η' i = 1) (hη'' : ∀ i, η'' i * η'' i = 1)
    (M : Matrix κ'' κ' (H →L[ℂ] H)) {N : Matrix κ' κ (H →L[ℂ] H)} (h : Hg P η η' N) :
    res (η := η) hP hη'' (M * N) = res hP hη'' M ∘L res (η := η) hP hη' N := by
  ext1 v
  change pr hP hη'' (oM (M * N) v) = pr hP hη'' (oM M ((res hP hη' N v : Gr P η') : κ' → H))
  rw [res_coe hP hη hη' h, oM_mul]; rfl

theorem res_mul' {η : κ → ℂ} {η' : κ' → ℂ} {η'' : κ'' → ℂ}
    (hη' : ∀ i, η' i * η' i = 1) (hη'' : ∀ i, η'' i * η'' i = 1)
    {M : Matrix κ'' κ' (H →L[ℂ] H)} (N : Matrix κ' κ (H →L[ℂ] H)) (h : Hg P η' η'' M) :
    res (η := η) hP hη'' (M * N) = res hP hη'' M ∘L res (η := η) hP hη' N := by
  ext1 v
  apply Subtype.ext
  rw [ContinuousLinearMap.comp_apply, res_coe hP hη' hη'' h]
  change ((pr hP hη'' (oM (M * N) v) : Gr P η'') : κ'' → H) = oM M ((pr hP hη' (oM N v) : Gr P η') : κ' → H)
  rw [oM_mul, ContinuousLinearMap.comp_apply, h.pr hP hη' hη'']

theorem res_one [DecidableEq κ] {η : κ → ℂ} (hη : ∀ i, η i * η i = 1) :
    res (η := η) hP hη (1 : Matrix κ κ (H →L[ℂ] H)) = ContinuousLinearMap.id ℂ _ := by
  ext1 v
  change pr hP hη (oM 1 (v : κ → H)) = v
  rw [oM_one]; exact pr_mem hP hη v

/-- invertible modulo Ap -/
def Pm [DecidableEq κ] [DecidableEq κ'] (M : Matrix κ' κ (H →L[ℂ] H)) (W : Matrix κ κ' (H →L[ℂ] H)) :
    Prop := (∀ i j, Ap ((W * M - 1 : Matrix κ κ (H →L[ℂ] H)) i j)) ∧
    ∀ i j, Ap ((M * W - 1 : Matrix κ' κ' (H →L[ℂ] H)) i j)

variable [DecidableEq κ] [DecidableEq κ'] [DecidableEq κ'']

theorem Pm.oM {M : Matrix κ' κ (H →L[ℂ] H)} {W : Matrix κ κ' (H →L[ℂ] H)} (h : Pm M W) :
    Par (oM M) (oM W) := by
  constructor
  · rw [← oM_mul, ← oM_one, ← oM_sub]; exact oM_ap _ h.1
  · rw [← oM_mul, ← oM_one, ← oM_sub]; exact oM_ap _ h.2

theorem Pm.res {M : Matrix κ' κ (H →L[ℂ] H)} {W : Matrix κ κ' (H →L[ℂ] H)} (h : Pm M W)
    {η : κ → ℂ} {η' : κ' → ℂ} (hη : ∀ i, η i * η i = 1) (hη' : ∀ i, η' i * η' i = 1)
    (hg : Hg P η η' M) : Par (res (η := η) hP hη' M) (res (η := η') hP hη W) := by
  constructor
  · rw [← res_mul hP hη hη' hη W hg, ← res_one hP hη, ← res_sub]; exact res_ap hP hη h.1
  · rw [← res_mul' hP hη hη' W hg, ← res_one hP hη', ← res_sub]; exact res_ap hP hη' h.2

noncomputable def ix {η : κ → ℂ} {η' : κ' → ℂ} (hη' : ∀ i, η' i * η' i = 1)
    (M : Matrix κ' κ (H →L[ℂ] H)) : ℤ := idx (res (η := η) hP hη' M)

theorem ix_mul {η : κ → ℂ} {η' : κ' → ℂ} {η'' : κ'' → ℂ} (hη : ∀ i, η i * η i = 1)
    (hη' : ∀ i, η' i * η' i = 1) (hη'' : ∀ i, η'' i * η'' i = 1)
    {M : Matrix κ'' κ' (H →L[ℂ] H)} {N : Matrix κ' κ (H →L[ℂ] H)} {M' N'} (hM : Pm M M') (hN : Pm N N')
    (h' : Hg P η' η'' M) (h : Hg P η η' N) :
    ix (η := η) hP hη'' (M * N) = ix (η := η') hP hη'' M + ix (η := η) hP hη' N := by
  unfold ix
  rw [res_mul hP hη hη' hη'' M h]
  exact (hM.res hP hη' hη'' h').fr.idx (hN.res hP hη hη' h).fr

theorem ix_congr {η : κ → ℂ} {η' : κ' → ℂ} (hη : ∀ i, η i * η i = 1) (hη' : ∀ i, η' i * η' i = 1)
    {M N : Matrix κ' κ (H →L[ℂ] H)} {M'} (hM : Pm M M') (h : Hg P η η' M)
    (hd : ∀ i j, Ap ((N - M) i j)) : ix (η := η) hP hη' N = ix (η := η) hP hη' M := by
  unfold ix
  refine (hM.res hP hη hη' h).idx_congr ?_
  rw [← res_sub]; exact res_ap hP hη' hd

theorem ix_total {η : κ → ℂ} {η' : κ' → ℂ} (hη : ∀ i, η i * η i = 1) (hη' : ∀ i, η' i * η' i = 1)
    (hn : ∀ i, (-η i) * (-η i) = 1) (hn' : ∀ i, (-η' i) * (-η' i) = 1)
    {M : Matrix κ' κ (H →L[ℂ] H)} {W} (hM : Pm M W) (h : Hg P η η' M) :
    idx (oM M) = ix (η := η) hP hη' M + ix (η := fun i => -η i) (η' := fun i => -η' i) hP hn' M := by
  have h2 : Hg P (fun i => -η i) (fun i => -η' i) M := by
    intro i j; rw [neg_smul, neg_smul, h i j]
  have dec : ∀ {κ : Type} [Fintype κ] {η : κ → ℂ} (hη : ∀ i, η i * η i = 1)
      (hn : ∀ i, (-η i) * (-η i) = 1), ∃ e : (Gr P η × Gr P (fun i => -η i)) ≃ₗ[ℂ] (κ → H),
        ∀ x, e x = x.1.1 + x.2.1 := by
    intro κ _ η hη hn
    have s1 : ∀ v : κ → H, sg P (fun i => -η i) v = - sg P η v := by
      intro v; ext i; rw [sg_apply, Pi.neg_apply, sg_apply, neg_smul]
    refine ⟨{ toFun := fun x => x.1.1 + x.2.1
              invFun := fun v => (pr hP hη v, pr hP hn v)
              left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
    · intro x y; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
    · intro c x; simp [smul_add]
    · rintro ⟨x, y⟩
      have hx : sg P η x = x := Gr_sg x
      have hy : sg P (fun i => -η i) y = y := Gr_sg y
      have hy' : sg P η y = -y.1 := by rw [← hy, s1 y.1, neg_neg]; rw [s1] at hy; rw [hy]
      have hx' : sg P (fun i => -η i) x = -x.1 := by rw [s1, hx]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change ((pr hP hη (x.1 + y.1) : Gr P η) : κ → H) = x.1
        rw [pr_coe, map_add, hx, hy']; module
      · change ((pr hP hn (x.1 + y.1) : Gr P _) : κ → H) = y.1
        rw [pr_coe, map_add, hy, hx']; module
    · intro v
      change ((pr hP hη v : Gr P η) : κ → H) + ((pr hP hn v : Gr P _) : κ → H) = v
      rw [pr_coe, pr_coe, s1]; module
  obtain ⟨e, he⟩ := dec hη hn
  obtain ⟨e', he'⟩ := dec hη' hn'
  have a := hM.res hP hη hη' h
  have b := hM.res hP hn hn' h2
  obtain ⟨p1, p2⟩ := idx_prod a.fr b.fr
  have := (idx_conj (g := (oM M : (κ → H) →ₗ[ℂ] (κ' → H))) e e' (by
    intro v
    rw [he', he]
    change ((res hP hη' M v.1 : Gr P η') : κ' → H) + ((res hP hn' M v.2 : Gr P _) : κ' → H) =
      oM M (v.1.1 + v.2.1)
    rw [res_coe hP hη hη' h, res_coe hP hn hn' h2, map_add]) p1).2
  rw [idx, this, p2]; rfl

theorem ix_kron {L X X' : Type} [Fintype L] [DecidableEq L] [Fintype X] [Fintype X'] [DecidableEq X]
    [DecidableEq X'] (f : X ≃ L × κ) (f' : X' ≃ L × κ') {η : X → ℂ} {η' : X' → ℂ}
    (hη : ∀ i, η i * η i = 1) (hη' : ∀ i, η' i * η' i = 1)
    {M : Matrix κ' κ (H →L[ℂ] H)} {W} (hM : Pm M W)
    {K : Matrix X' X (H →L[ℂ] H)}
    (hK : ∀ x' x, K x' x = if (f' x').1 = (f x).1 then M (f' x').2 (f x).2 else 0)
    (h : ∀ l, Hg P (fun j => η (f.symm (l, j))) (fun j => η' (f'.symm (l, j))) M) (hh : Hg P η η' K) :
    ix (η := η) hP hη' K = ∑ l, ix (η := fun j => η (f.symm (l, j)))
      (η' := fun j => η' (f'.symm (l, j))) hP (fun _ => hη' _) M := by
  have dec : ∀ {κ X : Type} [Fintype κ] [Fintype X] (f : X ≃ L × κ) (η : X → ℂ),
      ∃ e : (∀ l, Gr P (fun j => η (f.symm (l, j)))) ≃ₗ[ℂ] Gr P η,
        ∀ x y, (e x).1 y = (x (f y).1).1 (f y).2 := by
    intro κ X _ _ f η
    refine ⟨{ toFun := fun x => ⟨fun y => (x (f y).1).1 (f y).2, mem_Gr.2 fun y => ?_⟩
              invFun := fun v l => ⟨fun j => v.1 (f.symm (l, j)), mem_Gr.2 fun j => mem_Gr.1 v.2 _⟩
              left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ }, fun _ _ => rfl⟩
    · have := mem_Gr.1 (x (f y).1).2 (f y).2
      simpa using this
    · intro x y; rfl
    · intro c x; rfl
    · intro x; funext l; apply Subtype.ext; funext j
      change (x (f (f.symm (l, j))).1).1 (f (f.symm (l, j))).2 = (x l).1 j
      rw [Equiv.apply_symm_apply]
    · intro v; apply Subtype.ext; funext y
      change v.1 (f.symm ((f y).1, (f y).2)) = v.1 y
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
  obtain ⟨e, he⟩ := dec f η
  obtain ⟨e', he'⟩ := dec f' η'
  have a := fun l => (hM.res hP (η := fun j => η (f.symm (l, j)))
    (η' := fun j => η' (f'.symm (l, j))) (fun _ => hη _) (fun _ => hη' _) (h l)).fr
  obtain ⟨p1, p2⟩ := idx_pi _ a
  have := (idx_conj (g := (res (η := η) hP hη' K : Gr P η →ₗ[ℂ] Gr P η')) e e' (by
    intro v
    apply Subtype.ext
    funext y
    rw [he']
    change ((res hP (fun _ => hη' _) M (v (f' y).1) : Gr P _) : κ' → H) (f' y).2 =
      ((res hP hη' K (e v) : Gr P η') : X' → H) y
    rw [res_coe hP (fun _ => hη _) (fun _ => hη' _) (h _), res_coe hP hη hη' hh, oM_apply, oM_apply,
      ← f.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (f' y).1]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hK, he, Equiv.apply_symm_apply, if_pos rfl]
    · intro l _ hl
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hK, Equiv.apply_symm_apply, if_neg (Ne.symm hl)]; rfl
    · simp) p1).2
  unfold ix idx
  rw [this, p2]
end Mat
end Osc
end

section
open scoped ENNReal InnerProductSpace
namespace Osc
section
variable {q : ℕ}

def up (i : Fin q) (a : Fin q → ℕ) : Fin q → ℕ := fun j => if j = i then a j + 1 else a j
def dn (i : Fin q) (a : Fin q → ℕ) : Fin q → ℕ := fun j => if j = i then a j - 1 else a j
def dg (a : Fin q → ℕ) : ℕ := ∑ j, a j

theorem le_dg (a : Fin q → ℕ) (i : Fin q) : a i ≤ dg a :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem two_le_dg (a : Fin q → ℕ) {i j : Fin q} (h : i ≠ j) : a i + a j ≤ dg a := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem dg_up (i : Fin q) (a : Fin q → ℕ) : dg (up i a) = dg a + 1 := by
  have : ∀ j, up i a j = a j + if j = i then 1 else 0 := by
    intro j; unfold up; split_ifs <;> rfl
  simp [dg, this, Finset.sum_add_distrib]

theorem up_dn (i : Fin q) (a : Fin q → ℕ) (h : a i ≠ 0) : up i (dn i a) = a := by
  funext j; unfold up dn
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [hj]

theorem dn_up (i : Fin q) (a : Fin q → ℕ) : dn i (up i a) = a := by
  funext j; unfold up dn
  by_cases hj : j = i <;> simp [hj]

theorem dg_dn (i : Fin q) (a : Fin q → ℕ) (h : a i ≠ 0) : dg (dn i a) + 1 = dg a := by
  rw [← dg_up i, up_dn i a h]

theorem up_same (i : Fin q) (a : Fin q → ℕ) : up i a i = a i + 1 := by simp [up]
theorem up_ne {i j : Fin q} (h : j ≠ i) (a : Fin q → ℕ) : up i a j = a j := by simp [up, h]
theorem dn_same (i : Fin q) (a : Fin q → ℕ) : dn i a i = a i - 1 := by simp [dn]
theorem dn_ne {i j : Fin q} (h : j ≠ i) (a : Fin q → ℕ) : dn i a j = a j := by simp [dn, h]

theorem up_up (i j : Fin q) (a : Fin q → ℕ) : up i (up j a) = up j (up i a) := by
  funext l; unfold up; split_ifs <;> rfl

theorem up_dn_comm {i j : Fin q} (h : i ≠ j) (a : Fin q → ℕ) : up i (dn j a) = dn j (up i a) := by
  funext l; unfold up dn
  by_cases h1 : l = i
  · subst h1; simp [h]
  · simp [h1]

noncomputable def wu (i : Fin q) (a : Fin q → ℕ) : ℝ := √(((a i : ℝ) + 1) / ((dg a : ℝ) + 1))
noncomputable def wd (i : Fin q) (a : Fin q → ℕ) : ℝ := √((a i : ℝ) / (dg a : ℝ))

theorem wd_up (i : Fin q) (a : Fin q → ℕ) : wd i (up i a) = wu i a := by
  unfold wd wu; rw [dg_up, up_same]; push_cast; rfl

theorem wd_ne {i : Fin q} {a : Fin q → ℕ} (h : wd i a ≠ 0) : a i ≠ 0 := by
  intro h0; apply h; simp [wd, h0]

theorem wu_dn {i : Fin q} {a : Fin q → ℕ} (h : a i ≠ 0) : wu i (dn i a) = wd i a := by
  rw [← wd_up, up_dn i a h]

theorem gu (i : Fin q) : Gd (up i) (wu i) 1 where
  c0 := zero_le_one
  bd a := by
    unfold wu
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one (by positivity)]
    have := le_dg a i
    have : (a i : ℝ) ≤ dg a := by exact_mod_cast this
    linarith
  inj a b _ _ h := by rw [← dn_up i a, h, dn_up]

theorem gd (i : Fin q) : Gd (dn i) (wd i) 1 where
  c0 := zero_le_one
  bd a := by
    unfold wd
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [one_pow]
    have := le_dg a i
    have : (a i : ℝ) ≤ dg a := by exact_mod_cast this
    exact div_le_one_of_le₀ this (by positivity)
  inj a b ha hb h := by rw [← up_dn i a (wd_ne ha), h, up_dn i b (wd_ne hb)]

noncomputable def Su (i : Fin q) : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ) := W _ _ _ (gu i)
noncomputable def Td (i : Fin q) : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ) := W _ _ _ (gd i)

theorem Su_apply (i : Fin q) (f : Hs (Fin q → ℕ)) (a) : Su i f a = wu i a * f (up i a) := rfl
theorem Td_apply (i : Fin q) (f : Hs (Fin q → ℕ)) (a) : Td i f a = wd i a * f (dn i a) := rfl

theorem adjSu (i : Fin q) : ContinuousLinearMap.adjoint (Su i) = Td i := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  exact W_adj (gd i) (gu i) (fun a ha => ⟨up_dn i a (wd_ne ha), wu_dn (wd_ne ha)⟩)
    (fun a _ => ⟨dn_up i a, wd_up i a⟩) f h

theorem adjTd (i : Fin q) : ContinuousLinearMap.adjoint (Td i) = Su i := by
  rw [← adjSu, ContinuousLinearMap.adjoint_adjoint]

theorem fin_dg (w : (Fin q → ℕ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ a, |w a| ≤ C / ((dg a : ℝ) + 1)) (ε : ℝ)
    (he : 0 < ε) : {a | ε ≤ |w a|}.Finite := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
  refine (Set.finite_Iic (fun _ : Fin q => K)).subset fun a ha i => ?_
  have h1 : ε ≤ C / ((dg a : ℝ) + 1) := le_trans ha (h a)
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ he] at hK
  have h2 : (dg a : ℝ) < K := by nlinarith
  have := le_dg a i
  have h3 : dg a < K := by exact_mod_cast h2
  change a i ≤ K
  omega

def Cm (A B : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) : Prop := Ap (A * B - B * A)

theorem Cm.symm {A B : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)} (h : Cm A B) : Cm B A := by
  have := Ap.neg h; rwa [neg_sub] at this

theorem Cm.add {A B C : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)} (h : Cm A C) (h' : Cm B C) :
    Cm (A + B) C := by
  have := Ap.add h h'
  have e : A * C - C * A + (B * C - C * B) = (A + B) * C - C * (A + B) := by
    rw [add_mul, mul_add]; abel
  rwa [e] at this

theorem Cm.smul {A C : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)} (h : Cm A C) (c : ℂ) :
    Cm (c • A) C := by
  have := Ap.smul h c
  rwa [smul_sub, ← smul_mul_assoc, ← mul_smul_comm] at this

theorem Cm.of_eq {A B : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)} (h : A * B = B * A) : Cm A B := by
  unfold Cm; rw [h, sub_self]; exact Ap.zero

theorem SuSu (i j : Fin q) : Su i * Su j = Su j * Su i := by
  ext f a
  change (wu i a : ℂ) * (wu j (up i a) * f (up j (up i a))) =
    wu j a * (wu i (up j a) * f (up i (up j a)))
  rw [up_up]
  by_cases h : i = j
  · subst h; rfl
  · have : wu i a * wu j (up i a) = wu j a * wu i (up j a) := by
      unfold wu
      rw [up_ne (Ne.symm h), up_ne h, dg_up, dg_up, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, this]

theorem TdTd (i j : Fin q) : Td i * Td j = Td j * Td i := by
  have := congrArg ContinuousLinearMap.adjoint (SuSu j i)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, adjSu] at this
  exact this

theorem comw (i j : Fin q) (a : Fin q → ℕ) :
    |wu i a * wd j (up i a) - wd j a * wu i (dn j a)| ≤ 1 / ((dg a : ℝ) + 1) := by
  by_cases h : i = j
  · subst h
    rw [wd_up]
    by_cases h0 : a i = 0
    · have : wd i a = 0 := by simp [wd, h0]
      rw [this, zero_mul, sub_zero]
      unfold wu
      rw [Real.mul_self_sqrt (by positivity), h0, abs_of_nonneg (by positivity)]
      simp
    · rw [wu_dn h0]
      unfold wu wd
      rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
      have h1 : (a i : ℝ) ≤ dg a := by exact_mod_cast le_dg a i
      have h2 : (0 : ℝ) < a i := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h3 : (0 : ℝ) < dg a := by linarith
      have e : ((a i : ℝ) + 1) / ((dg a : ℝ) + 1) - a i / dg a =
          ((dg a - a i) / dg a) * (1 / ((dg a : ℝ) + 1)) := by field_simp; ring
      rw [e, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) h3.le) (by positivity))]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one h3]; linarith
  · by_cases h0 : a j = 0
    · have h1 : wd j a = 0 := by simp [wd, h0]
      have h2 : wd j (up i a) = 0 := by simp [wd, up_ne (Ne.symm h), h0]
      rw [h1, h2]; simp; positivity
    · have h1 : a i + a j ≤ dg a := two_le_dg a h
      have h2 : (dg (dn j a) : ℝ) + 1 = dg a := by exact_mod_cast dg_dn j a h0
      have h3 : (0 : ℝ) < dg a := by
        have : 0 < dg a := by omega
        exact_mod_cast this
      have h4 : (a i : ℝ) + 1 ≤ dg a := by
        have : a i + 1 ≤ dg a := by omega
        exact_mod_cast this
      have h5 : (a j : ℝ) ≤ dg a := by exact_mod_cast le_dg a j
      unfold wu wd
      rw [dg_up, up_ne (Ne.symm h), dn_ne h, h2, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      push_cast
      have e1 : ((a i : ℝ) + 1) / ((dg a : ℝ) + 1) * (a j / ((dg a : ℝ) + 1)) =
          (((a i : ℝ) + 1) * a j) / ((dg a : ℝ) + 1) ^ 2 := by field_simp
      have e2 : (a j : ℝ) / dg a * (((a i : ℝ) + 1) / dg a) =
          (((a i : ℝ) + 1) * a j) / (dg a : ℝ) ^ 2 := by field_simp
      rw [e1, e2, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq h3.le]
      have h6 : √(((a i : ℝ) + 1) * a j) ≤ dg a := by
        rw [Real.sqrt_le_left h3.le, sq]
        gcongr
      have h7 := Real.sqrt_nonneg (((a i : ℝ) + 1) * a j)
      set x := √(((a i : ℝ) + 1) * a j)
      have e : x / ((dg a : ℝ) + 1) - x / dg a = -((x / dg a) * (1 / ((dg a : ℝ) + 1))) := by
        field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one h3]; exact h6

theorem SuTd (i j : Fin q) : Cm (Su i) (Td j) := by
  have g : Gd (fun a => dn j (up i a)) (fun a => wu i a * wd j (up i a) - wd j a * wu i (dn j a)) 1 := by
    refine ⟨zero_le_one, fun a => (comw i j a).trans ?_, fun a b ha hb h => ?_⟩
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ dg a := by positivity
      linarith
    · by_cases hij : i = j
      · subst hij; simpa only [dn_up] using h
      · have key : ∀ a : Fin q → ℕ, wu i a * wd j (up i a) - wd j a * wu i (dn j a) ≠ 0 → up i a j ≠ 0 := by
          intro a ha h0
          apply ha
          rw [up_ne (Ne.symm hij)] at h0
          have h1 : wd j a = 0 := by simp [wd, h0]
          have h2 : wd j (up i a) = 0 := by simp [wd, up_ne (Ne.symm hij), h0]
          rw [h1, h2]; ring
        have h1 : up i a = up i b := by
          rw [← up_dn j _ (key a ha), ← up_dn j _ (key b hb)]; exact congrArg (up j) h
        rw [← dn_up i a, h1, dn_up]
  have e : Su i * Td j - Td j * Su i = W _ _ _ g := by
    ext f a
    change (wu i a : ℂ) * (wd j (up i a) * f (dn j (up i a))) - wd j a * (wu i (dn j a) * f (up i (dn j a))) =
      ((wu i a * wd j (up i a) - wd j a * wu i (dn j a) : ℝ) : ℂ) * f (dn j (up i a))
    push_cast
    by_cases h0 : a j = 0
    · have h1 : wd j a = 0 := by simp [wd, h0]
      rw [h1]; push_cast; ring
    · have : up i (dn j a) = dn j (up i a) := by
        by_cases hij : i = j
        · subst hij; rw [up_dn i a h0, dn_up]
        · exact up_dn_comm hij a
      rw [this]; ring
  unfold Cm
  rw [e]
  exact W_ap g (fin_dg _ 1 zero_le_one (comw i j))

theorem sumST (hq : 1 ≤ q) : Ap (∑ i : Fin q, Su i * Td i - 1) := by
  have b : ∀ a : Fin q → ℕ, |((q : ℝ) - 1) / ((dg a : ℝ) + 1)| ≤ (q : ℝ) / ((dg a : ℝ) + 1) := by
    intro a
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    gcongr; linarith
  have g : Gd (fun a : Fin q → ℕ => a) (fun a => ((q : ℝ) - 1) / ((dg a : ℝ) + 1)) q := by
    refine ⟨by positivity, fun a => (b a).trans ?_, fun a b _ _ h => h⟩
    refine div_le_self (by positivity) ?_
    have : (0 : ℝ) ≤ dg a := by positivity
    linarith
  have e : (∑ i : Fin q, Su i * Td i - 1) = W _ _ _ g := by
    ext f a
    have h1 : ∀ i, (Su i * Td i) f a = (((a i : ℝ) + 1) / ((dg a : ℝ) + 1) : ℝ) * f a := by
      intro i
      change (wu i a : ℂ) * (wd i (up i a) * f (dn i (up i a))) = _
      rw [dn_up, wd_up, ← mul_assoc, ← Complex.ofReal_mul]
      unfold wu
      rw [Real.mul_self_sqrt (by positivity)]
    have h2 : (∑ i : Fin q, Su i * Td i) f a = ∑ i, (Su i * Td i) f a := by
      rw [ContinuousLinearMap.sum_apply]
      exact Finset.sum_apply a Finset.univ (fun i => ((Su i * Td i) f : (Fin q → ℕ) → ℂ)) ▸ by
        rw [← lp.coeFn_sum]
    change (∑ i : Fin q, Su i * Td i) f a - f a = (((q : ℝ) - 1) / ((dg a : ℝ) + 1) : ℝ) * f a
    rw [h2]
    simp only [h1]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    have h3 : (∑ i, (a i : ℝ)) = dg a := by unfold dg; push_cast; rfl
    rw [h3]
    have h4 : ((dg a : ℝ) + ∑ _i : Fin q, (1 : ℝ)) / ((dg a : ℝ) + 1) =
        1 + ((q : ℝ) - 1) / ((dg a : ℝ) + 1) := by
      simp; field_simp; ring
    rw [h4]; push_cast; ring
  rw [e]
  exact W_ap g (fin_dg _ q (by positivity) b)

theorem gp : Gd (fun a : Fin q → ℕ => a) (fun a => (-1 : ℝ) ^ dg a) 1 :=
  ⟨zero_le_one, fun a => by simp, fun _ _ _ _ h => h⟩

noncomputable def Pa : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ) := W _ _ _ gp

theorem Pa_apply (f : Hs (Fin q → ℕ)) (a) : Pa f a = (((-1 : ℝ) ^ dg a : ℝ) : ℂ) * f a := rfl

theorem Pa_sq : (Pa : Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) * Pa = 1 := by
  ext f a
  change (((-1 : ℝ) ^ dg a : ℝ) : ℂ) * ((((-1 : ℝ) ^ dg a : ℝ) : ℂ) * f a) = f a
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow]; simp

theorem Pa_Su (i : Fin q) : Pa * Su i = -(Su i * Pa) := by
  ext f a
  change (((-1 : ℝ) ^ dg a : ℝ) : ℂ) * (wu i a * f (up i a)) =
    -((wu i a : ℂ) * ((((-1 : ℝ) ^ dg (up i a) : ℝ) : ℂ) * f (up i a)))
  rw [dg_up, pow_succ]; push_cast; ring

theorem Pa_Td (i : Fin q) : Pa * Td i = -(Td i * Pa) := by
  ext f a
  change (((-1 : ℝ) ^ dg a : ℝ) : ℂ) * (wd i a * f (dn i a)) =
    -((wd i a : ℂ) * ((((-1 : ℝ) ^ dg (dn i a) : ℝ) : ℂ) * f (dn i a)))
  by_cases h : a i = 0
  · have : wd i a = 0 := by simp [wd, h]
    rw [this]; simp
  · rw [← dg_dn i a h, pow_succ]; push_cast; ring
end
end Osc
end

section
namespace Osc
open MvPolynomial

variable {ι : Type} [Fintype ι]

theorem sph_compact : IsCompact {x : ι → ℝ | ∑ i, x i * x i = 1} := by
  have hclosed : IsClosed {x : ι → ℝ | ∑ i, x i * x i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset hclosed fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : u i * u i ≤ ∑ j, u j * u j :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  have hu' : ∑ j, u j * u j = 1 := hu
  rw [hu'] at hi
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

theorem realSW (f : C({x : ι → ℝ // ∑ i, x i * x i = 1}, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℝ, ∀ x, |eval x.1 p - f x| < ε := by
  haveI : CompactSpace {x : ι → ℝ // ∑ i, x i * x i = 1} := isCompact_iff_compactSpace.1 sph_compact
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] C({x : ι → ℝ // ∑ i, x i * x i = 1}, ℝ) :=
    aeval fun i => ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  have hφ : ∀ p x, φ p x = eval x.1 p := by
    intro p x
    have : (ContinuousMap.evalAlgHom ℝ ℝ x).comp φ = aeval x.1 := by
      apply algHom_ext; intro i; simp [φ]
    have h := congrArg (fun g => g p) this
    rw [← coe_aeval_eq_eval]; exact h
  have sep : φ.range.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, x.1 i ≠ y.1 i := by
      by_contra h; push_neg at h; exact hxy (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := this
    refine ⟨φ (X i), ⟨φ (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
    rw [hφ, hφ, eval_X, eval_X]; exact hi
  obtain ⟨⟨g, p, rfl⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints φ.range sep f ε hε
  refine ⟨p, fun x => ?_⟩
  have h := (ContinuousMap.norm_lt_iff _ hε).1 hg x
  rw [← hφ]; exact h

theorem cSW (f : C({x : ι → ℝ // ∑ i, x i * x i = 1}, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, ‖eval (fun i => (x.1 i : ℂ)) p - f x‖ < ε := by
  obtain ⟨p, hp⟩ := realSW ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩ (ε / 2) (by linarith)
  obtain ⟨r, hr⟩ := realSW ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩ (ε / 2) (by linarith)
  refine ⟨map Complex.ofRealHom p + C Complex.I * map Complex.ofRealHom r, fun x => ?_⟩
  have e : ∀ s : MvPolynomial ι ℝ, eval (fun i => (x.1 i : ℂ)) (map Complex.ofRealHom s) =
      ((eval x.1 s : ℝ) : ℂ) := by
    intro s
    rw [eval_map]
    have := (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x.1 s)
    exact this.symm
  rw [map_add, map_mul, eval_C, e, e]
  have h1 := hp x
  have h2 := hr x
  simp only [ContinuousMap.coe_mk] at h1 h2
  have h3 : ((eval x.1 p : ℝ) : ℂ) + Complex.I * ((eval x.1 r : ℝ) : ℂ) - f x =
      ((eval x.1 p - (f x).re : ℝ) : ℂ) + Complex.I * ((eval x.1 r - (f x).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

noncomputable def par (m : ι →₀ ℕ) : ℂ := (-1) ^ (∑ i, m i)

theorem parSW (f : C({x : ι → ℝ // ∑ i, x i * x i = 1}, ℂ)) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hf : ∀ x y, y.1 = -x.1 → f y = s * f x) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : MvPolynomial ι ℂ, (∀ x, ‖eval (fun i => (x.1 i : ℂ)) p - f x‖ < ε) ∧
      ∀ m ∈ p.support, par m = s := by
  classical
  obtain ⟨p, hp⟩ := cSW f ε hε
  refine ⟨∑ m ∈ p.support.filter (fun m => par m = s), monomial m (p.coeff m), fun x => ?_, ?_⟩
  · let y : {x : ι → ℝ // ∑ i, x i * x i = 1} := ⟨-x.1, by simpa using x.2⟩
    have hy := hp y
    have hx := hp x
    rw [hf x y rfl] at hy
    have pm : ∀ m : ι →₀ ℕ, par m = 1 ∨ par m = -1 := fun m => neg_one_pow_eq_or ℂ _
    have e1 : ∀ z : ι → ℂ, eval z p = ∑ m ∈ p.support, p.coeff m * ∏ i, z i ^ m i := fun z => by
      rw [eval_eq']
    have e2 : ∀ m : ι →₀ ℕ, ∏ i, ((y.1 i : ℝ) : ℂ) ^ m i = par m * ∏ i, (x.1 i : ℂ) ^ m i := by
      intro m
      unfold par
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow]; simp [y]
    have e3 : eval (fun i => (x.1 i : ℂ)) (∑ m ∈ p.support.filter (fun m => par m = s), monomial m (p.coeff m)) =
        (eval (fun i => (x.1 i : ℂ)) p + s * eval (fun i => (y.1 i : ℂ)) p) / 2 := by
      rw [map_sum, e1, e1, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [e2, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      split_ifs with h
      · rw [h]; rcases hs with rfl | rfl <;> ring
      · have : s * par m = -1 := by
          rcases hs with rfl | rfl <;> rcases pm m with h' | h' <;> first | exact absurd h' h | rw [h']; norm_num
        linear_combination (-(1 : ℂ) / 2) * (p.coeff m * ∏ i, (x.1 i : ℂ) ^ m i) * this
    have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ns : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
    rw [e3]
    have e4 : (eval (fun i => (x.1 i : ℂ)) p + s * eval (fun i => (y.1 i : ℂ)) p) / 2 - f x =
        ((eval (fun i => (x.1 i : ℂ)) p - f x) + s * (eval (fun i => (y.1 i : ℂ)) p - s * f x)) / 2 := by
      linear_combination (1 / 2 : ℂ) * f x * ss
    rw [e4, norm_div]
    have h5 := norm_add_le (eval (fun i => (x.1 i : ℂ)) p - f x) (s * (eval (fun i => (y.1 i : ℂ)) p - s * f x))
    rw [norm_mul, ns, one_mul] at h5
    have h6 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h6, div_lt_iff₀ two_pos]
    linarith
  · intro m hm
    have h1 := support_sum hm
    simp only [Finset.mem_biUnion, Finset.mem_filter] at h1
    obtain ⟨m', ⟨_, h2⟩, h3⟩ := h1
    have := support_monomial_subset h3
    rw [Finset.mem_singleton] at this
    rw [this]; exact h2

theorem matSW {κ : Type} [Fintype κ] [DecidableEq κ]
    (F : C({x : ι → ℝ // ∑ i, x i * x i = 1}, Matrix κ κ ℂ)) (s : κ → ℂ) (hs : ∀ b, s b = 1 ∨ s b = -1)
    (hd : ∀ x, IsUnit (F x).det) (hF : ∀ x y, y.1 = -x.1 → ∀ a b, F y a b = F x a b * s b) :
    ∃ M : Matrix κ κ (MvPolynomial ι ℂ),
      (∀ x : ι → ℝ, ∑ i, x i * x i = 1 → eval (fun i => (x i : ℂ)) M.det ≠ 0) ∧
      ∀ a b, ∀ m ∈ (M a b).support, par m = s b := by
  haveI : CompactSpace {x : ι → ℝ // ∑ i, x i * x i = 1} := isCompact_iff_compactSpace.1 sph_compact
  let U : Set (κ → κ → ℂ) := {N | (Matrix.of N).det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun
    (Continuous.matrix_det (A := fun N : κ → κ → ℂ => Matrix.of N) continuous_id) continuous_const
  let G : {x : ι → ℝ // ∑ i, x i * x i = 1} → κ → κ → ℂ := fun x => F x
  have hG : Continuous G := F.continuous
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range hG).exists_thickening_subset_open hU (by
    rintro _ ⟨x, rfl⟩; exact (hd x).ne_zero)
  have hc : ∀ a b, Continuous fun x => G x a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hG)
  choose M h1 h2 using fun a b => parSW ⟨fun x => G x a b, hc a b⟩ (s b) (hs b)
    (fun x y hxy => (hF x y hxy a b).trans (mul_comm _ _)) δ hδ
  refine ⟨Matrix.of M, fun x hx => ?_, h2⟩
  have h3 : (fun a b => eval (fun i => (x i : ℂ)) (M a b)) ∈ U := by
    apply hsub
    rw [Metric.mem_thickening_iff]
    refine ⟨G ⟨x, hx⟩, ⟨_, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]; intro a
    rw [dist_pi_lt_iff hδ]; intro b
    rw [dist_eq_norm]; exact h1 a b ⟨x, hx⟩
  rw [RingHom.map_det]
  exact h3
end Osc
end

section
namespace Osc
section
variable {q : ℕ}

noncomputable def Xo (i : Fin q) : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) := (1 / 2 : ℂ) • (Su i + Td i)
noncomputable def Yo (i : Fin q) : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) := (-(Complex.I / 2)) • (Su i - Td i)

theorem adXo (i : Fin q) : ContinuousLinearMap.adjoint (Xo i) = Xo i := by
  unfold Xo
  rw [map_smulₛₗ, map_add, adjSu, adjTd, add_comm]
  have : (starRingEnd ℂ) (1 / 2) = 1 / 2 := by simp [Complex.conj_ofNat]
  rw [this]

theorem adYo (i : Fin q) : ContinuousLinearMap.adjoint (Yo i) = Yo i := by
  unfold Yo
  rw [map_smulₛₗ, map_sub, adjSu, adjTd]
  have : (starRingEnd ℂ) (-(Complex.I / 2)) = Complex.I / 2 := by simp [Complex.conj_ofNat]; ring
  rw [this, neg_smul, ← smul_neg, neg_sub]

abbrev I0 (q : ℕ) := (Fin q ⊕ Fin q) ⊕ Unit

noncomputable def Tu (t r : ℝ) : I0 q → (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))
  | Sum.inl (Sum.inl i) => (r : ℂ) • Xo i
  | Sum.inl (Sum.inr i) => (r : ℂ) • Yo i
  | Sum.inr _ => (t : ℂ) • 1

theorem Tu_ad (t r : ℝ) (i : I0 q) : ContinuousLinearMap.adjoint (Tu t r i) = Tu t r i := by
  rcases i with (i | i) | i
  · change ContinuousLinearMap.adjoint ((r : ℂ) • Xo i) = (r : ℂ) • Xo i
    rw [map_smulₛₗ, adXo]; simp
  · change ContinuousLinearMap.adjoint ((r : ℂ) • Yo i) = (r : ℂ) • Yo i
    rw [map_smulₛₗ, adYo]; simp
  · change star ((t : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) = (t : ℂ) • 1
    rw [star_smul, star_one]; simp

theorem Tu_cm (t r : ℝ) (i j : I0 q) : Ap (Tu t r i * Tu t r j - Tu t r j * Tu t r i) := by
  have gen : ∀ (i j : Fin q) (a b c d : ℂ),
      Cm (a • Su i + b • Td i) (c • Su j + d • Td j) := by
    intro i j a b c d
    have h1 : ∀ B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)), Cm (Su i) B → Cm (Td i) B → Cm (a • Su i + b • Td i) B :=
      fun B h h' => (h.smul a).add (h'.smul b)
    apply Cm.symm
    refine Cm.add ?_ ?_
    · exact ((h1 _ (Cm.of_eq (SuSu i j)) (SuTd j i).symm).symm).smul c
    · exact ((h1 _ (SuTd i j) (Cm.of_eq (TdTd i j))).symm).smul d
  have hx : ∀ i, ∃ a b : ℂ, (r : ℂ) • Xo i = a • Su i + b • (Td i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := fun i =>
    ⟨r * (1 / 2), r * (1 / 2), by unfold Xo; module⟩
  have hy : ∀ i, ∃ a b : ℂ, (r : ℂ) • Yo i = a • Su i + b • (Td i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := fun i =>
    ⟨r * (-(Complex.I / 2)), r * (Complex.I / 2), by unfold Yo; module⟩
  have h1 : ∀ i : Fin q ⊕ Fin q, ∃ l, ∃ a b : ℂ, Tu t r (Sum.inl i) = a • Su l + b • (Td l : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
    rintro (i | i)
    · exact ⟨i, hx i⟩
    · exact ⟨i, hy i⟩
  have h2 : ∀ (B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))), Cm ((t : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) B := fun B => Cm.of_eq (by simp)
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨l, a, b, e⟩ := h1 i
    obtain ⟨l', a', b', e'⟩ := h1 j
    rw [e, e']; exact gen _ _ _ _ _ _
  · exact (h2 _).symm
  · exact h2 _
  · exact h2 _

theorem Tu_sq (hq : 1 ≤ q) (t r : ℝ) (h : t * t + r * r = 1) :
    Ap (∑ i, Tu t r i * Tu t r i - (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) := by
  have e1 : ∀ i : Fin q, Xo i * Xo i + Yo i * Yo i =
      Su i * Td i - (1 / 2 : ℂ) • (Su i * Td i - Td i * Su i) := by
    intro i
    unfold Xo Yo
    have hI : (-(Complex.I / 2)) * (-(Complex.I / 2)) = -(1 / 4 : ℂ) := by
      linear_combination (1 / 4 : ℂ) * Complex.I_mul_I
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hI]
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    module
  have e2 : (∑ i, Tu t r i * Tu t r i - (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) =
      ((r * r : ℝ) : ℂ) • ((∑ i : Fin q, Su i * Td i - 1) -
        (1 / 2 : ℂ) • ∑ i : Fin q, (Su i * Td i - Td i * Su i)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have a1 : ∀ i : Fin q, Tu t r (Sum.inl (Sum.inl i)) * Tu t r (Sum.inl (Sum.inl i)) =
        ((r * r : ℝ) : ℂ) • (Xo i * Xo i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := fun i => by
      change ((r : ℂ) • Xo i) * ((r : ℂ) • Xo i) = _
      rw [smul_mul_smul_comm]; push_cast; rfl
    have a2 : ∀ i : Fin q, Tu t r (Sum.inl (Sum.inr i)) * Tu t r (Sum.inl (Sum.inr i)) =
        ((r * r : ℝ) : ℂ) • (Yo i * Yo i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := fun i => by
      change ((r : ℂ) • Yo i) * ((r : ℂ) • Yo i) = _
      rw [smul_mul_smul_comm]; push_cast; rfl
    have a3 : Tu t r (Sum.inr ()) * Tu t r (Sum.inr ()) = ((t * t : ℝ) : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
      change ((t : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) * ((t : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) = _
      rw [smul_mul_smul_comm, one_mul]; push_cast; rfl
    simp only [a1, a2]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib]
    simp only [e1]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    have a4 : ∑ x : Unit, Tu t r (Sum.inr x) * Tu t r (Sum.inr x) = ((t * t : ℝ) : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
      rw [Fintype.sum_unique]; exact a3
    rw [a4]
    have h' : ((t * t : ℝ) : ℂ) = 1 - ((r * r : ℝ) : ℂ) := by
      have h0 : (1 : ℂ) = ((t * t + r * r : ℝ) : ℂ) := by rw [h]; simp
      rw [h0]; push_cast; ring
    rw [h']; module
  rw [e2]
  exact ((sumST hq).sub ((Ap.sum _ _ fun i _ => SuTd i i).smul _)).smul _

theorem par_mon (A : I0 q → (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (P : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (hA : ∀ i, P * A i = -(A i * P)) (m : I0 q →₀ ℕ) :
    P * mon A m = par m • (mon A m * P) := by
  have h1 : ∀ i n, P * A i ^ n = (-1 : ℂ) ^ n • (A i ^ n * P) := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hA, pow_succ, mul_neg, mul_assoc]
      module
  have h2 : ∀ l : List (I0 q), P * (l.map fun i => A i ^ m i).prod =
      (-1 : ℂ) ^ (l.map m).sum • ((l.map fun i => A i ^ m i).prod * P) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, pow_add, mul_assoc]
  unfold mon par
  rw [h2, Finset.sum_map_toList]

theorem Tu_par (r : ℝ) (i : I0 q) : Pa * Tu 0 r i = -(Tu 0 r i * Pa) := by
  rcases i with (i | i) | i
  · change Pa * ((r : ℂ) • ((1 / 2 : ℂ) • (Su i + Td i))) = -(((r : ℂ) • ((1 / 2 : ℂ) • (Su i + Td i))) * Pa)
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Pa_Su, Pa_Td]; module
  · change Pa * ((r : ℂ) • ((-(Complex.I / 2)) • (Su i - Td i))) =
      -(((r : ℂ) • ((-(Complex.I / 2)) • (Su i - Td i))) * Pa)
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, Pa_Su, Pa_Td]; module
  · change Pa * (((0 : ℝ) : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) = -((((0 : ℝ) : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) * Pa)
    simp

theorem Op_par {p : MvPolynomial (I0 q) ℂ} {s : ℂ} (h : ∀ m ∈ p.support, par m = s) (r : ℝ) :
    (Pa : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) * Op (Tu 0 r) p = s • (Op (Tu 0 r) p * Pa) := by
  unfold Op
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_smul_comm, par_mon _ _ (Tu_par r), h m hm, smul_mul_assoc, smul_comm]

theorem Op_one (p : MvPolynomial (I0 q) ℂ) :
    Op (Tu 1 0) p = MvPolynomial.eval (fun i => ((Sum.elim (fun _ => 0) (fun _ => 1) i : ℝ) : ℂ)) p • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
  have h1 : ∀ i : I0 q, (Tu 1 0 i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = ((Sum.elim (fun _ => 0) (fun _ => 1) i : ℝ) : ℂ) • 1 := by
    rintro ((i | i) | i)
    · change ((0 : ℝ) : ℂ) • (Xo i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = _; simp
    · change ((0 : ℝ) : ℂ) • (Yo i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = _; simp
    · rfl
  unfold Op
  rw [MvPolynomial.eval_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul]; congr 1
  unfold mon
  have h2 : ∀ l : List (I0 q), (l.map fun i => (Tu 1 0 i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) ^ m i).prod =
      (l.map fun i => ((Sum.elim (fun _ => 0) (fun _ => 1) i : ℝ) : ℂ) ^ m i).prod • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih, h1, smul_pow, one_pow, smul_mul_smul_comm, one_mul]
  rw [h2, Finset.prod_map_toList]

theorem Op_cont (p : MvPolynomial (I0 q) ℂ) :
    Continuous fun t : ℝ => (Op (Tu t √(1 - t ^ 2)) p : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
  have h1 : ∀ i : I0 q, Continuous fun t : ℝ => (Tu t √(1 - t ^ 2) i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
    have hr : Continuous fun t : ℝ => ((√(1 - t ^ 2) : ℝ) : ℂ) := by fun_prop
    rintro ((i | i) | i)
    · exact hr.smul continuous_const
    · exact hr.smul continuous_const
    · exact Complex.continuous_ofReal.smul continuous_const
  unfold Op mon
  refine continuous_finsetSum _ fun m _ => ?_
  have h2 : ∀ l : List (I0 q), Continuous fun t : ℝ => (l.map fun i => (Tu t √(1 - t ^ 2) i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) ^ m i).prod := by
    intro l
    induction l with
    | nil => exact continuous_const
    | cons i l ih => simp only [List.map_cons, List.prod_cons]; exact ((h1 i).pow _).mul ih
  exact (continuous_const (y := p.coeff m)).smul (h2 _)

/-- the graded Toeplitz matrix with vanishing total index -/
theorem mainF (hq : 1 ≤ q) {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (MvPolynomial (I0 q) ℂ)) (s : κ → ℂ)
    (h1 : ∀ x : I0 q → ℝ, ∑ i, x i * x i = 1 → MvPolynomial.eval (fun i => (x i : ℂ)) M.det ≠ 0)
    (h2 : ∀ a b, ∀ m ∈ (M a b).support, par m = s b) :
    ∃ N W : Matrix κ κ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)), Pm N W ∧ Hg Pa s (fun _ => 1) N ∧ idx (oM N) = 0 ∧
      ∀ i j, ∀ B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)), (∀ l, Cm (Su l) B) → (∀ l, Cm (Td l) B) → Cm (N i j) B := by
  let N : ℝ → Matrix κ κ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) := fun t => M.map (Op (Tu t √(1 - t ^ 2)))
  have hN : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ W, Pm (N t) W := by
    intro t ht
    have h3 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    obtain ⟨W, w1, w2⟩ := symb (Tu t √(1 - t ^ 2)) (Tu_ad _ _) (Tu_cm _ _)
      (Tu_sq hq _ _ (by rw [Real.mul_self_sqrt h3]; ring)) κ M h1
    exact ⟨W, w2, w1⟩
  obtain ⟨W, hW⟩ := hN 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨N 0, W, hW, ?_, ?_, ?_⟩
  · intro i j
    rw [one_smul]
    exact Op_par (h2 i j) _
  · have hc : Continuous fun t => oM (N t) := by
      have : (fun t => oM (N t)) = fun t => ∑ i, (ContinuousLinearMap.single ℂ (fun _ : κ => Hs (Fin q → ℕ)) i) ∘L
          ∑ j, (N t i j) ∘L (ContinuousLinearMap.proj j) := by
        funext t; ext v i
        simp [oM_apply, Finset.sum_apply, Pi.single_apply]
      rw [this]
      refine continuous_finsetSum _ fun i _ => ?_
      refine Continuous.clm_comp continuous_const ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact Continuous.clm_comp (Op_cont (M i j)) continuous_const
    rw [idx_path (fun t => oM (N t)) hc.continuousOn (fun t ht => by
      obtain ⟨W, hW⟩ := hN t ht
      exact ⟨oM W, hW.oM⟩)]
    let z : I0 q → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
    let B : Matrix κ κ ℂ := M.map (MvPolynomial.eval fun i => (z i : ℂ))
    have hB : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have : B.det = MvPolynomial.eval (fun i => (z i : ℂ)) M.det := (RingHom.map_det _ _).symm
      rw [this]
      exact (h1 z (by simp [z])).isUnit
    have e1 : N 1 = B.map (algebraMap ℂ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) := by
      ext1 i j
      change Op (Tu 1 √(1 - 1 ^ 2)) (M i j) = algebraMap ℂ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) _
      have : √(1 - (1 : ℝ) ^ 2) = 0 := by norm_num
      rw [this, Op_one, Algebra.algebraMap_eq_smul_one]; rfl
    obtain ⟨u, hu⟩ := hB
    let f : (κ → Hs (Fin q → ℕ)) ≃ₗ[ℂ] (κ → Hs (Fin q → ℕ)) :=
      { toFun := oM (N 1), invFun := oM (u.inv.map (algebraMap ℂ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))), map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v => by
          rw [← ContinuousLinearMap.comp_apply, ← oM_mul, e1, ← hu, ← Matrix.map_mul, u.inv_val,
            Matrix.map_one _ (map_zero _) (map_one _), oM_one]; rfl
        right_inv := fun v => by
          rw [← ContinuousLinearMap.comp_apply, ← oM_mul, e1, ← hu, ← Matrix.map_mul, u.val_inv,
            Matrix.map_one _ (map_zero _) (map_one _), oM_one]; rfl }
    exact LinearEquiv.index_eq_zero (e := f)
  · intro i j B hS hT
    have c1 : ∀ l : I0 q, Cm (Tu 0 √(1 - 0 ^ 2) l) B := by
      rintro ((l | l) | l)
      · exact (((hS l).add (hT l)).smul _).smul _
      · have : (Su l - Td l : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = Su l + (-1 : ℂ) • Td l := by module
        change Cm (((√(1 - 0 ^ 2) : ℝ) : ℂ) • ((-(Complex.I / 2)) • (Su l - Td l))) B
        rw [this]
        exact (((hS l).add ((hT l).smul _)).smul _).smul _
      · exact Cm.of_eq (by change ((0 : ℝ) : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) * B = B * ((0 : ℝ) : ℂ) • (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))); simp)
    have cmul : ∀ A A' : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)), Cm A B → Cm A' B → Cm (A * A') B := by
      intro A A' h h'
      have e : A * A' * B - B * (A * A') = A * (A' * B - B * A') + (A * B - B * A) * A' := by
        rw [mul_sub, sub_mul]; simp only [mul_assoc]; abel
      unfold Cm; rw [e]
      exact (Ap.clm_comp h' A).add (Ap.comp_clm h A')
    have c1' : Cm (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) B := Cm.of_eq (by simp)
    have cpow : ∀ l n, Cm (Tu 0 √(1 - 0 ^ 2) l ^ n) B := by
      intro l n
      induction n with
      | zero => simpa using c1'
      | succ n ih => rw [pow_succ]; exact cmul _ _ ih (c1 l)
    change Cm (Op _ (M i j)) B
    unfold Op
    have csum : ∀ (S : Finset (I0 q →₀ ℕ)) (f : (I0 q →₀ ℕ) → (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))), (∀ m, Cm (f m) B) → Cm (∑ m ∈ S, f m) B := by
      intro S f hf
      unfold Cm
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Ap.sum _ _ fun m _ => hf m
    refine csum _ _ fun m => Cm.smul ?_ _
    unfold mon
    have : ∀ l : List (I0 q), Cm (l.map fun i => (Tu 0 √(1 - 0 ^ 2) i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) ^ m i).prod B := by
      intro l
      induction l with
      | nil => simpa using c1'
      | cons i l ih => simp only [List.map_cons, List.prod_cons]; exact cmul _ _ (cpow i _) ih
    exact this _
end
end Osc
end

section
namespace Osc
section
variable {q : ℕ}

/-- sign of the wedge with the i-th vector -/
def sn (i : Fin q) (S : Finset (Fin q)) : ℂ := ∏ j ∈ S, if j < i then -1 else 1

theorem sn_sq (i : Fin q) (S : Finset (Fin q)) : sn i S * sn i S = 1 := by
  unfold sn; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num

theorem sn_ins (i j : Fin q) (S : Finset (Fin q)) (h : j ∉ S) :
    sn i (insert j S) = (if j < i then -1 else 1) * sn i S := by
  unfold sn; rw [Finset.prod_insert h]

theorem sn_real (i : Fin q) (S : Finset (Fin q)) : (starRingEnd ℂ) (sn i S) = sn i S := by
  unfold sn; rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

/-- wedge matrix: S' is S with i added -/
def wg (i : Fin q) (S' S : Finset (Fin q)) : ℂ := if i ∉ S ∧ S' = insert i S then sn i S else 0

/-- the wedge matrices anticommute -/
theorem wg_wg (i j : Fin q) (A C : Finset (Fin q)) :
    ∑ B, (wg i A B * wg j B C + wg j A B * wg i B C) = 0 := by
  have h : ∀ i j : Fin q, ∑ B, wg i A B * wg j B C =
      if j ∉ C ∧ i ∉ insert j C ∧ A = insert i (insert j C) then sn i (insert j C) * sn j C else 0 := by
    intro i j
    rw [Finset.sum_eq_single (insert j C)]
    · unfold wg
      by_cases h1 : j ∉ C <;> by_cases h2 : i ∉ insert j C <;> by_cases h3 : A = insert i (insert j C) <;>
        simp_all
    · intro B _ hB; unfold wg; rw [if_neg (c := j ∉ C ∧ B = insert j C) (fun h => hB h.2), mul_zero]
    · simp
  rw [Finset.sum_add_distrib, h, h]
  by_cases hij : i = j
  · subst hij; simp
  by_cases h1 : j ∈ C
  · simp [h1]
  by_cases h2 : i ∈ C
  · simp [h2]
  have e : insert i (insert j C) = insert j (insert i C) := Finset.insert_comm _ _ _
  by_cases h3 : A = insert i (insert j C)
  · rw [if_pos ⟨h1, by simp [hij, h2], h3⟩, if_pos ⟨h2, by simp [Ne.symm hij, h1], h3.trans e⟩,
      sn_ins _ _ _ h1, sn_ins _ _ _ h2]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
    · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
  · rw [if_neg (fun h => h3 h.2.2), if_neg (fun h => h3 (h.2.2.trans e.symm)), add_zero]

/-- canonical anticommutation with the transposed matrices -/
theorem wg_ct (i j : Fin q) (A C : Finset (Fin q)) :
    ∑ B, (wg i A B * wg j C B + wg j B A * wg i B C) = if i = j ∧ A = C then 1 else 0 := by
  have h1 : ∑ B, wg i A B * wg j C B =
      if i ∈ A ∧ j ∉ A.erase i ∧ C = insert j (A.erase i) then sn i (A.erase i) * sn j (A.erase i) else 0 := by
    rw [Finset.sum_eq_single (A.erase i)]
    · unfold wg
      by_cases h : i ∈ A
      · by_cases h2 : j ∉ A.erase i <;> by_cases h3 : C = insert j (A.erase i) <;>
          simp_all [Finset.insert_erase]
      · have : A ≠ insert i (A.erase i) := fun e => h (by rw [e]; simp)
        rw [if_neg (c := i ∉ A.erase i ∧ _) (fun e => this e.2), zero_mul, if_neg (fun e => h e.1)]
    · intro B _ hB
      unfold wg
      rw [if_neg, zero_mul]
      rintro ⟨h, e⟩; apply hB; rw [e, Finset.erase_insert h]
    · simp
  have h2 : ∑ B, wg j B A * wg i B C =
      if j ∉ A ∧ i ∉ C ∧ insert j A = insert i C then sn j A * sn i C else 0 := by
    rw [Finset.sum_eq_single (insert j A)]
    · unfold wg
      by_cases h : j ∉ A ∧ i ∉ C ∧ insert j A = insert i C
      · rw [if_pos ⟨h.1, rfl⟩, if_pos ⟨h.2.1, h.2.2⟩, if_pos h]
      · rw [if_neg h]
        by_cases h1 : j ∉ A
        · rw [if_neg (c := i ∉ C ∧ _) (fun e => h ⟨h1, e⟩), mul_zero]
        · rw [if_neg (c := j ∉ A ∧ _) (fun e => h1 e.1), zero_mul]
    · intro B _ hB; unfold wg; rw [if_neg (fun h => hB h.2), zero_mul]
    · simp
  rw [Finset.sum_add_distrib, h1, h2]
  by_cases hij : i = j
  · subst hij
    by_cases hA : i ∈ A
    · rw [if_neg (c := i ∉ A ∧ _) (fun h => h.1 hA), add_zero, sn_sq]
      simp only [hA, Finset.insert_erase hA, true_and, Finset.mem_erase, ne_eq, not_true, false_and,
        not_false_iff]
      simp [eq_comm]
    · rw [if_neg (c := i ∈ A ∧ _) (fun h => hA h.1), zero_add]
      by_cases e : A = C
      · subst e; simp [hA, sn_sq]
      · rw [if_neg, if_neg]
        · exact fun h => e h.2
        · rintro ⟨h3, h4, h5⟩
          exact e (by rw [← Finset.erase_insert h3, h5, Finset.erase_insert h4])
  · rw [if_neg (c := i = j ∧ A = C) (fun h => hij h.1)]
    by_cases hA : i ∈ A ∧ j ∉ A ∧ C = insert j (A.erase i)
    · obtain ⟨a1, a2, a3⟩ := hA
      have b1 : j ∉ A.erase i := fun h => a2 (Finset.mem_of_mem_erase h)
      have b2 : i ∉ C := by rw [a3]; simp [hij]
      have b3 : insert j A = insert i C := by
        rw [a3, Finset.insert_comm, Finset.insert_erase a1]
      rw [if_pos ⟨a1, b1, a3⟩, if_pos ⟨a2, b2, b3⟩, a3, sn_ins _ _ _ b1]
      have : sn j A = (if i < j then -1 else 1) * sn j (A.erase i) := by
        conv_lhs => rw [← Finset.insert_erase a1]
        exact sn_ins _ _ _ (by simp)
      rw [this]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
      · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
    · rw [if_neg, if_neg, add_zero]
      · rintro ⟨h3, h4, h5⟩
        have hi : i ∈ A := by
          have : i ∈ insert j A := by rw [h5]; simp
          exact (Finset.mem_insert.1 this).resolve_left hij
        refine hA ⟨hi, h3, ?_⟩
        rw [← Finset.erase_insert h4, ← h5, Finset.erase_insert_of_ne (Ne.symm hij)]
      · rintro ⟨h3, h4, h5⟩
        refine hA ⟨h3, fun h => h4 (by simp [h, Ne.symm hij]), h5⟩

/-- full Clifford symbol -/
noncomputable def Cf (A B : Finset (Fin q)) : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) := ∑ i, (wg i A B • Td i + wg i B A • Su i)

theorem wg_card {i : Fin q} {A B : Finset (Fin q)} (h : wg i A B ≠ 0) : A.card = B.card + 1 := by
  unfold wg at h
  split_ifs at h with h1
  · rw [h1.2, Finset.card_insert_of_notMem h1.1]
  · exact absurd rfl h

theorem Cf_zero {A B : Finset (Fin q)} (h : Even A.card ↔ Even B.card) : (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0 := by
  unfold Cf
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : wg i A B = 0 := by
    by_contra h2
    rw [wg_card h2, Nat.even_add_one] at h; tauto
  have h2 : wg i B A = 0 := by
    by_contra h2
    rw [wg_card h2, Nat.even_add_one] at h; tauto
  rw [h1, h2]; simp

theorem Cf_Pa (A B : Finset (Fin q)) : Pa * (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = -(Cf A B * Pa) := by
  unfold Cf
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Pa_Su, Pa_Td]; module

/-- the square of the Clifford symbol is one modulo the ideal -/
theorem Cf_sq (hq : 1 ≤ q) (A C : Finset (Fin q)) :
    Ap (∑ B, Cf A B * Cf B C - (if A = C then (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) else 0)) := by
  have e1 : ∑ B, (Cf A B * Cf B C : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = ∑ i, ∑ j, ∑ B,
      ((wg i A B * wg j B C) • (Td i * Td j) + (wg i B A * wg j C B) • (Su i * Su j) +
       ((wg i A B * wg j C B) • (Td i * Su j) + (wg i B A * wg j B C) • (Su i * Td j))) := by
    unfold Cf
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin q)))) (t := (Finset.univ : Finset (Fin q)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => ?_
    simp only [add_mul, mul_add, smul_mul_smul_comm]
    abel
  have sym : ∀ (f : Fin q → Fin q → (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))), (∀ i j, f i j + f j i = 0) → ∑ i, ∑ j, f i j = 0 := by
    intro f hf
    have h1 : ∑ i, ∑ j, f i j + ∑ i, ∑ j, f i j = 0 := by
      conv_lhs => enter [2]; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => hf i j
    rw [← two_smul ℂ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have z1 : ∑ i, ∑ j, (∑ B, wg i A B * wg j B C) • (Td i * Td j : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0 := by
    apply sym; intro i j
    rw [TdTd j i, ← add_smul, ← Finset.sum_add_distrib, wg_wg, zero_smul]
  have z2 : ∑ i, ∑ j, (∑ B, wg i B A * wg j C B) • (Su i * Su j : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0 := by
    apply sym; intro i j
    rw [SuSu j i, ← add_smul, ← Finset.sum_add_distrib]
    have := wg_wg j i C A
    have e : ∑ B, (wg i B A * wg j C B + wg j B A * wg i C B) = 0 := by
      rw [← this]; exact Finset.sum_congr rfl fun B _ => by ring
    rw [e, zero_smul]
  have z3 : ∑ i, ∑ j, ((∑ B, wg i A B * wg j C B) • (Td i * Su j : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) + (∑ B, wg j B A * wg i B C) • (Su j * Td i)) =
      ∑ i, ∑ j, ((if i = j ∧ A = C then (1 : ℂ) else 0) • (Su j * Td i) -
        (∑ B, wg i A B * wg j C B) • (Su j * Td i - Td i * Su j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← wg_ct i j A C, Finset.sum_add_distrib]; module
  have z4 : ∑ i, ∑ j, (∑ B, wg i B A * wg j B C) • (Su i * Td j : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) =
      ∑ i, ∑ j, (∑ B, wg j B A * wg i B C) • (Su j * Td i) := Finset.sum_comm
  have e2 : ∑ B, (Cf A B * Cf B C : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) - (if A = C then (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) else 0) =
      (if A = C then (1 : ℂ) else 0) • (∑ i, Su i * Td i - 1) -
      ∑ i, ∑ j, (∑ B, wg i A B * wg j C B) • (Su j * Td i - Td i * Su j) := by
    rw [e1]
    simp only [Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [z1, z2, z4, add_zero, zero_add, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    rw [z3]
    simp only [Finset.sum_sub_distrib]
    have : ∑ i, ∑ j, (if i = j ∧ A = C then (1 : ℂ) else 0) • (Su j * Td i : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) =
        (if A = C then (1 : ℂ) else 0) • ∑ i, Su i * Td i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [if_neg (fun h => hj h.1.symm), zero_smul]
      · simp
    rw [this]
    split_ifs
    · simp only [one_smul]; abel
    · simp
  rw [e2]
  refine ((sumST hq).smul _).sub (Ap.sum _ _ fun i _ => Ap.sum _ _ fun j _ => ?_)
  exact Ap.smul (SuTd j i) _
end
end Osc
end

section
open scoped ENNReal InnerProductSpace
namespace Osc
section
variable {q : ℕ}

/-- pointwise Hodge argument for the Koszul complex -/
theorem hodge (u : (Fin q → ℕ) → Finset (Fin q) → ℂ)
    (hd : ∀ a A, ∑ i, ∑ B, wg i A B * ((√(a i : ℝ) : ℝ) : ℂ) * u (dn i a) B = 0)
    (hs : ∀ a A, ∑ i, ∑ B, wg i B A * ((√((a i : ℝ) + 1) : ℝ) : ℂ) * u (up i a) B = 0)
    (a : Fin q → ℕ) (A : Finset (Fin q)) : ((dg a : ℂ) + ((Finset.univ.filter (· ∉ A)).card : ℂ)) * u a A = 0 := by
  -- first composite
  have h1 : ∑ i, ∑ B, wg i A B * ((√(a i : ℝ) : ℝ) : ℂ) *
      ∑ j, ∑ C, wg j C B * ((√((dn i a j : ℝ) + 1) : ℝ) : ℂ) * u (up j (dn i a)) C = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun B _ => by rw [hs]; ring
  have h2 : ∑ j, ∑ B, wg j B A * ((√((a j : ℝ) + 1) : ℝ) : ℂ) *
      ∑ i, ∑ C, wg i B C * ((√(up j a i : ℝ) : ℝ) : ℂ) * u (dn i (up j a)) C = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun B _ => by rw [hd]; ring
  have k1 : ∑ i, ∑ B, wg i A B * ((√(a i : ℝ) : ℝ) : ℂ) *
      ∑ j, ∑ C, wg j C B * ((√((dn i a j : ℝ) + 1) : ℝ) : ℂ) * u (up j (dn i a)) C =
      ∑ i, ∑ j, ∑ C, (∑ B, wg i A B * wg j C B) *
        (((√(a i : ℝ) * √((dn i a j : ℝ) + 1) : ℝ) : ℂ) * u (up j (dn i a)) C) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun B _ => ?_
    push_cast; ring
  have k2 : ∑ j, ∑ B, wg j B A * ((√((a j : ℝ) + 1) : ℝ) : ℂ) *
      ∑ i, ∑ C, wg i B C * ((√(up j a i : ℝ) : ℝ) : ℂ) * u (dn i (up j a)) C =
      ∑ i, ∑ j, ∑ C, (∑ B, wg j B A * wg i B C) *
        (((√((a j : ℝ) + 1) * √(up j a i : ℝ) : ℝ) : ℂ) * u (dn i (up j a)) C) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q))) (t := (Finset.univ : Finset (Fin q))) (f := fun i j => ∑ C, (∑ B, wg j B A * wg i B C) *
        (((√((a j : ℝ) + 1) * √(up j a i : ℝ) : ℝ) : ℂ) * u (dn i (up j a)) C))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun B _ => ?_
    push_cast; ring
  rw [k1] at h1
  rw [k2] at h2
  -- compare term by term
  have d1 : ∀ A C : Finset (Fin q), ∀ i, ∑ B, wg i A B * wg i C B = if A = C ∧ i ∈ A then 1 else 0 := by
    intro A C i
    by_cases h : i ∈ A
    · rw [Finset.sum_eq_single (A.erase i)]
      · unfold wg
        rw [if_pos ⟨by simp, (Finset.insert_erase h).symm⟩, Finset.insert_erase h]
        by_cases e : A = C
        · subst e; simp [h, sn_sq]
        · simp [e, Ne.symm e]
      · intro B _ hB
        unfold wg
        rw [if_neg (c := i ∉ B ∧ A = insert i B), zero_mul]
        rintro ⟨h, e⟩; apply hB; rw [e, Finset.erase_insert h]
      · simp
    · rw [if_neg (fun e => h e.2)]
      refine Finset.sum_eq_zero fun B _ => ?_
      unfold wg
      rw [if_neg (c := i ∉ B ∧ A = insert i B), zero_mul]
      rintro ⟨_, e⟩; apply h; rw [e]; simp
  have d2 : ∀ A C : Finset (Fin q), ∀ i, ∑ B, wg i B A * wg i B C = if A = C ∧ i ∉ A then 1 else 0 := by
    intro A C i
    have := wg_ct i i A C
    rw [Finset.sum_add_distrib, d1] at this
    by_cases e : A = C <;> by_cases h : i ∈ A <;> simp_all
  have key : ∀ i j, ∑ C, (∑ B, wg i A B * wg j C B) *
        (((√(a i : ℝ) * √((dn i a j : ℝ) + 1) : ℝ) : ℂ) * u (up j (dn i a)) C) +
      ∑ C, (∑ B, wg j B A * wg i B C) *
        (((√((a j : ℝ) + 1) * √(up j a i : ℝ) : ℝ) : ℂ) * u (dn i (up j a)) C) =
      if i = j then ((a i : ℂ) + if i ∉ A then 1 else 0) * u a A else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, dn_up, up_same]
      have e2 : ((√((a i : ℝ) + 1) * √((a i + 1 : ℕ) : ℝ) : ℝ) : ℂ) = (a i : ℂ) + 1 := by
        push_cast; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      rw [e2]
      simp only [d1, d2]
      rw [Finset.sum_eq_single A, Finset.sum_eq_single A]
      · by_cases h0 : a i = 0
        · simp [h0]
        · have e1 : ((√(a i : ℝ) * √((dn i a i : ℝ) + 1) : ℝ) : ℂ) = (a i : ℂ) := by
            have : ((dn i a i : ℕ) : ℝ) + 1 = a i := by
              rw [dn_same]; have : a i - 1 + 1 = a i := by omega
              exact_mod_cast this
            rw [this, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
          rw [e1, up_dn i a h0]
          by_cases h : i ∈ A <;> simp [h]
      · intro C _ hC; simp [Ne.symm hC]
      · simp
      · intro C _ hC; simp [Ne.symm hC]
      · simp
    · rw [if_neg hij, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun C _ => ?_
      have h3 := wg_ct i j A C
      rw [if_neg (fun h => hij h.1), Finset.sum_add_distrib] at h3
      rw [up_dn_comm (Ne.symm hij), dn_ne (Ne.symm hij), up_ne hij]
      rw [mul_comm (√((a j : ℝ) + 1)) (√(a i : ℝ))]
      linear_combination (((√(a i : ℝ) * √((a j : ℝ) + 1) : ℝ) : ℂ) * u (dn i (up j a)) C) * h3
  have h3 : ∑ i, ∑ j, (if i = j then ((a i : ℂ) + if i ∉ A then 1 else 0) * u a A else 0) = 0 := by
    simp only [← key, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true] at h3
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at h3
  rw [← h3]
  congr 2
  · unfold dg; push_cast; rfl
  · rw [Finset.card_filter]; push_cast; rfl

/-- raising and lowering parts -/
noncomputable def Dp (v : Finset (Fin q) → Hs (Fin q → ℕ)) (A : Finset (Fin q)) : Hs (Fin q → ℕ) :=
  ∑ i, ∑ B, wg i A B • Td i (v B)
noncomputable def Dm (v : Finset (Fin q) → Hs (Fin q → ℕ)) (A : Finset (Fin q)) : Hs (Fin q → ℕ) :=
  ∑ i, ∑ B, wg i B A • Su i (v B)

theorem Cf_split (v : Finset (Fin q) → Hs (Fin q → ℕ)) (A : Finset (Fin q)) :
    ∑ B, (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (v B) = Dp v A + Dm v A := by
  unfold Cf Dp Dm
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [ContinuousLinearMap.sum_apply]; rfl

theorem wg_real (i : Fin q) (A B : Finset (Fin q)) : (starRingEnd ℂ) (wg i A B) = wg i A B := by
  unfold wg; split_ifs
  · exact sn_real _ _
  · simp

theorem TdSu_inner (i : Fin q) (f h : Hs (Fin q → ℕ)) : ⟪Td i f, h⟫_ℂ = ⟪f, Su i h⟫_ℂ := by
  rw [← adjSu, ContinuousLinearMap.adjoint_inner_left]

theorem Dp_orth (v : Finset (Fin q) → Hs (Fin q → ℕ)) : ∑ A, ⟪Dp v A, Dm v A⟫_ℂ = 0 := by
  have e : ∑ A, ⟪Dp v A, Dm v A⟫_ℂ = ∑ i, ∑ j, ∑ B, ∑ C, (∑ A, wg i A B * wg j C A) * ⟪Td i (v B), Su j (v C)⟫_ℂ := by
    calc _ = ∑ A, ∑ i, ∑ j, ∑ B, ∑ C, wg i A B * wg j C A * ⟪Td i (v B), Su j (v C)⟫_ℂ := by
          refine Finset.sum_congr rfl fun A _ => ?_
          unfold Dp Dm
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_inner]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [inner_smul_left, inner_smul_right, wg_real]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_mul]
  rw [e]
  have h2 : ∀ i j B C, ⟪Td i (v B), Su j (v C)⟫_ℂ = ⟪v B, (Su i * Su j) (v C)⟫_ℂ := by
    intro i j B C; rw [TdSu_inner]; rfl
  simp only [h2]
  have h3 : ∑ i, ∑ j, ∑ B, ∑ C, (∑ A, wg i A B * wg j C A) * ⟪v B, (Su i * Su j : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (v C)⟫_ℂ +
      ∑ i, ∑ j, ∑ B, ∑ C, (∑ A, wg i A B * wg j C A) * ⟪v B, (Su i * Su j : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (v C)⟫_ℂ = 0 := by
    conv_lhs => enter [2]; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun B _ =>
      Finset.sum_eq_zero fun C _ => ?_
    rw [SuSu j i, ← add_mul, ← Finset.sum_add_distrib]
    have := wg_wg j i C B
    rw [Finset.sum_congr rfl (fun A _ => show wg i A B * wg j C A + wg j A B * wg i C A =
      wg j C A * wg i A B + wg i C A * wg j A B by ring), this, zero_mul]
  exact add_self_eq_zero.1 h3

/-- the kernel of the full Clifford operator is one dimensional -/
theorem Cf_ker (v : Finset (Fin q) → Hs (Fin q → ℕ)) (hv : ∀ A, ∑ B, (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (v B) = 0)
    (a : Fin q → ℕ) (A : Finset (Fin q)) (h : ¬ (a = 0 ∧ A = Finset.univ)) : v A a = 0 := by
  have h0 : ∀ A, Dm v A = - Dp v A := fun A => by
    have := hv A; rw [Cf_split] at this; exact (neg_eq_of_add_eq_zero_right this).symm
  have h1 : ∀ A, Dp v A = 0 := by
    have := Dp_orth v
    simp only [h0, inner_neg_right, Finset.sum_neg_distrib, neg_eq_zero, inner_self_eq_norm_sq_to_K] at this
    have h2 : ∑ A, ‖Dp v A‖ ^ 2 = 0 := by
      have h3 : ((∑ A, ‖Dp v A‖ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact this
      exact_mod_cast h3
    intro A
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun A _ => sq_nonneg _)).1 h2 A (Finset.mem_univ _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h2 : ∀ A, Dm v A = 0 := fun A => by rw [h0, h1, neg_zero]
  have co : ∀ (F : Fin q → Finset (Fin q) → Hs (Fin q → ℕ)) a, (∑ i, ∑ B, F i B) a = ∑ i, ∑ B, F i B a := by
    intro F a
    let ev : Hs (Fin q → ℕ) →+ ℂ := { toFun := fun f => f a, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev _ = _
    simp only [map_sum]; rfl
  have key := hodge (fun a B => v B a) (fun a A => ?_) (fun a A => ?_) a A
  · rcases mul_eq_zero.1 key with h3 | h3
    · exfalso; apply h
      have h4 : dg a + (Finset.univ.filter (· ∉ A)).card = 0 := by exact_mod_cast h3
      have h5 : dg a = 0 := by omega
      have h6 : (Finset.univ.filter (· ∉ A)).card = 0 := by omega
      refine ⟨funext fun i => by have := le_dg a i; simp; omega, ?_⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h6
      ext i; simpa using h6 (Finset.mem_univ i)
    · exact h3
  · have h3 := congrArg (fun f : Hs (Fin q → ℕ) => f a) (h1 A)
    change (Dp v A) a = 0 at h3
    unfold Dp at h3
    rw [co] at h3
    by_cases hn : dg a = 0
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun B _ => ?_
      have : a i = 0 := by have := le_dg a i; omega
      simp [this]
    · have hn' : (0 : ℝ) < dg a := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hc : ((√(dg a : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hn').ne'
      have h4 : ∑ i, ∑ B, wg i A B * ((√(a i : ℝ) : ℝ) : ℂ) * v B (dn i a) =
          ((√(dg a : ℝ) : ℝ) : ℂ) * ∑ i, ∑ B, (wg i A B • Td i (v B)) a := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun B _ => ?_
        change _ = _ * (wg i A B * ((wd i a : ℂ) * v B (dn i a)))
        unfold wd
        rw [Real.sqrt_div (by positivity)]
        push_cast
        field_simp
      rw [h4, h3, mul_zero]
  · have h3 := congrArg (fun f : Hs (Fin q → ℕ) => f a) (h2 A)
    change (Dm v A) a = 0 at h3
    unfold Dm at h3
    rw [co] at h3
    have hc : ((√((dg a : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (dg a : ℝ) + 1)).ne'
    have h4 : ∑ i, ∑ B, wg i B A * ((√((a i : ℝ) + 1) : ℝ) : ℂ) * v B (up i a) =
        ((√((dg a : ℝ) + 1) : ℝ) : ℂ) * ∑ i, ∑ B, (wg i B A • Su i (v B)) a := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun B _ => ?_
      change _ = _ * (wg i B A * ((wu i a : ℂ) * v B (up i a)))
      unfold wu
      rw [Real.sqrt_div (by positivity)]
      push_cast
      field_simp
    rw [h4, h3, mul_zero]

/-- the constant function on the top form lies in the kernel -/
theorem Cf_ker_top (v : Finset (Fin q) → Hs (Fin q → ℕ))
    (h : ∀ a A, ¬ (a = 0 ∧ A = Finset.univ) → v A a = 0) (A : Finset (Fin q)) :
    ∑ B, (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (v B) = 0 := by
  rw [Cf_split]
  have h1 : Dp v A = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun B _ => ?_
    by_cases hB : B = Finset.univ
    · have : wg i A B = 0 := by unfold wg; rw [if_neg]; simp [hB]
      rw [this, zero_smul]
    · have : v B = 0 := by ext a; exact h a B (fun e => hB e.2)
      rw [this, map_zero, smul_zero]
  have h2 : Dm v A = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun B _ => ?_
    have : Su i (v B) = 0 := by
      ext a
      change (wu i a : ℂ) * v B (up i a) = 0
      rw [h (up i a) B (fun e => by have := congrFun e.1 i; rw [up_same] at this; simp at this), mul_zero]
    rw [this, smul_zero]
  rw [h1, h2, add_zero]
end
end Osc
end

section
open scoped ENNReal InnerProductSpace
namespace Osc
section
variable {q : ℕ}

/-- block of the Clifford symbol -/
noncomputable def Kf (p r : Finset (Fin q) → Prop) : Matrix {A // r A} {A // p A} (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)) := fun A B => Cf A.1 B.1

theorem Cf_inner (A B : Finset (Fin q)) (f h : Hs (Fin q → ℕ)) :
    ⟪(Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) f, h⟫_ℂ = ⟪f, (Cf B A : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) h⟫_ℂ := by
  have hS : ∀ i, ⟪Su i f, h⟫_ℂ = ⟪f, Td i h⟫_ℂ := fun i => by
    rw [← adjTd, ContinuousLinearMap.adjoint_inner_left]
  unfold Cf
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪wg i A B • Td i f + wg i B A • Su i f, h⟫_ℂ = ⟪f, wg i B A • Td i h + wg i A B • Su i h⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, wg_real, wg_real, TdSu_inner, hS, add_comm]

variable {p r : Finset (Fin q) → Prop} [DecidablePred p] [DecidablePred r]

theorem sum_sub {M : Type*} [AddCommMonoid M] (h : ∀ A, r A ↔ ¬ p A) (f : Finset (Fin q) → M)
    (hf : ∀ B, ¬ p B → f B = 0) : ∑ B : {A // p A}, f B.1 = ∑ B, f B := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f, Finset.sum_eq_zero (s := (Finset.univ : Finset {A // ¬ p A})) (fun B _ => hf B.1 B.2),
    add_zero]

theorem Kf_sq (hq : 1 ≤ q) (h : ∀ A, r A ↔ ¬ p A) (hz : ∀ A B, (p A ↔ p B) → (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0) :
    ∀ i j, Ap ((Kf p r * Kf r p - 1 : Matrix {A // r A} {A // r A} (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) i j) := by
  intro i j
  have h1 : (Kf p r * Kf r p - 1 : Matrix {A // r A} {A // r A} (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) i j =
      ∑ B, Cf i.1 B * Cf B j.1 - (if i.1 = j.1 then (1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) else 0) := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
    have := sum_sub (p := p) (r := r) h (fun B => (Cf i.1 B * Cf B j.1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) (fun B hB => by
      rw [hz i.1 B (iff_of_false ((h _).1 i.2) hB), zero_mul])
    unfold Kf
    rw [← this]
    simp only [Subtype.ext_iff]
  rw [h1]; exact Cf_sq hq _ _

/-- extension by zero -/
noncomputable def ext0 (v : {A // p A} → Hs (Fin q → ℕ)) (A : Finset (Fin q)) : Hs (Fin q → ℕ) :=
  if h : p A then v ⟨A, h⟩ else 0

theorem ext0_sum (h : ∀ A, r A ↔ ¬ p A) (v : {A // p A} → Hs (Fin q → ℕ)) (A : Finset (Fin q)) :
    ∑ B, (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (ext0 v B) = ∑ B : {A // p A}, (Cf A B.1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (v B) := by
  rw [← sum_sub (p := p) (r := r) h (fun B => (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (ext0 v B)) (fun B hB => by
    unfold ext0; rw [dif_neg hB, map_zero])]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold ext0; rw [dif_pos B.2]

theorem ker_ext (h : ∀ A, r A ↔ ¬ p A) (hz : ∀ A B, (p A ↔ p B) → (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0)
    (v : {A // p A} → Hs (Fin q → ℕ)) (hv : oM (Kf p r) v = 0) (A : Finset (Fin q)) :
    ∑ B, (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (ext0 v B) = 0 := by
  rw [ext0_sum h]
  by_cases hA : p A
  · exact Finset.sum_eq_zero fun B _ => by rw [hz A B.1 (iff_of_true hA B.2)]; rfl
  · have := congrFun hv ⟨A, (h A).2 hA⟩
    rw [oM_apply] at this; exact this

theorem Kf_idx (hq : 1 ≤ q) (h : ∀ A, r A ↔ ¬ p A) (h' : ∀ A, p A ↔ ¬ r A)
    (hz : ∀ A B, (p A ↔ p B) → (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0) (hu : p Finset.univ) :
    idx (oM (Kf p r : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))) = 1 := by
  have hz' : ∀ A B, (r A ↔ r B) → (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0 := fun A B e => hz A B (by rw [h' A, h' B, e])
  have pm : Pm (Kf p r : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (Kf r p) := ⟨Kf_sq hq h' hz', Kf_sq hq h hz⟩
  have par := pm.oM
  -- the other block is injective
  have inj : ∀ v, oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v = 0 → v = 0 := by
    intro v hv
    funext A
    ext a
    have := Cf_ker (ext0 v) (ker_ext h' hz' v hv) a A.1 (fun e => (h _).1 A.2 (e.2 ▸ hu))
    unfold ext0 at this; rw [dif_pos A.2] at this; exact this
  have inj2 : ∀ v, oM (Kf p r) (oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v) = 0 → v = 0 := by
    intro v hv
    apply inj
    have e1 : ∑ A : {A // r A}, ⟪oM (Kf p r) (oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v) A, v A⟫_ℂ =
        ∑ B : {A // p A}, ⟪oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B, oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B⟫_ℂ := by
      have : ∀ B : {A // p A}, ⟪oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B, oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B⟫_ℂ =
          ∑ A : {A // r A}, ⟪(Cf A.1 B.1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B), v A⟫_ℂ := by
        intro B
        conv_lhs => rw [oM_apply (Kf r p) v B, inner_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Cf_inner, ← oM_apply]; rfl
      rw [Finset.sum_congr rfl fun B _ => this B, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [oM_apply, sum_inner]; rfl
    rw [hv] at e1
    simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, inner_self_eq_norm_sq_to_K] at e1
    have h3 : ∑ B : {A // p A}, ‖oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B‖ ^ 2 = 0 := by
      have : ((∑ B : {A // p A}, ‖oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) v B‖ ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast; exact e1.symm
      exact_mod_cast this
    funext B
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun A _ => sq_nonneg _)).1 h3 B (Finset.mem_univ _)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
  have f1 := par.fr
  have f2 := par.symm.fr
  have c0 : ((oM (Kf p r : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))).toLinearMap ∘ₗ (oM (Kf r p : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))).toLinearMap).index = 0 := by
    rw [f1.idx f2]
    have := par.idx_eq
    unfold idx at this; rw [this]; ring
  have fc := f1.comp f2
  have := fc.c
  rw [LinearMap.index_of_injective ((injective_iff_map_eq_zero _).2 inj2), neg_eq_zero, Nat.cast_eq_zero,
    Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at c0
  have surj : Function.Surjective (oM (Kf p r : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))).toLinearMap := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 c0 y
    exact ⟨_, hx⟩
  change LinearMap.index _ = 1
  rw [LinearMap.index_of_surjective surj]
  -- the kernel
  let ev : LinearMap.ker (oM (Kf p r : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))).toLinearMap →ₗ[ℂ] ℂ :=
    { toFun := fun v => (v.1 ⟨Finset.univ, hu⟩ : Hs (Fin q → ℕ)) 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ei : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    funext A
    ext a
    by_cases e : a = 0 ∧ A.1 = Finset.univ
    · obtain ⟨rfl, e2⟩ := e
      have : A = ⟨Finset.univ, hu⟩ := Subtype.ext e2
      rw [this]; exact hv
    · have := Cf_ker (ext0 v.1) (ker_ext h hz v.1 v.2) a A.1 e
      unfold ext0 at this; rw [dif_pos A.2] at this; exact this
  have es : Function.Surjective ev := by
    intro c
    let w : {A // p A} → Hs (Fin q → ℕ) := fun A => if A.1 = Finset.univ then lp.single 2 0 c else 0
    have hw : oM (Kf p r : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) w = 0 := by
      funext A
      rw [oM_apply]
      change ∑ B : {A // p A}, (Cf A.1 B.1 : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (w B) = 0
      rw [← ext0_sum h]
      apply Cf_ker_top
      intro a B hB
      unfold ext0
      split_ifs with k
      · change (if B = Finset.univ then lp.single 2 0 c else 0 : Hs (Fin q → ℕ)) a = 0
        split_ifs with k2
        · have : a ≠ 0 := fun e => hB ⟨e, k2⟩
          rw [lp.single_apply]; simp [Pi.single_apply, this]
        · rfl
      · rfl
    refine ⟨⟨w, hw⟩, ?_⟩
    change (if (Finset.univ : Finset (Fin q)) = Finset.univ then lp.single 2 0 c else 0 : Hs (Fin q → ℕ)) 0 = c
    rw [if_pos rfl, lp.single_apply]; simp
  have := (LinearEquiv.ofBijective ev ⟨ei, es⟩).finrank_eq
  rw [this]; simp

theorem card_half {k : ℕ} : Fintype.card {A : Finset (Fin (k + 1)) // Even A.card} = 2 ^ k ∧
    Fintype.card {A : Finset (Fin (k + 1)) // ¬ Even A.card} = 2 ^ k := by
  have h1 : Fintype.card {A : Finset (Fin (k + 1)) // Even A.card} =
      Fintype.card {A : Finset (Fin (k + 1)) // ¬ Even A.card} := by
    let t : Finset (Fin (k + 1)) → Finset (Fin (k + 1)) := fun A => if 0 ∈ A then A.erase 0 else insert 0 A
    have tt : ∀ A, t (t A) = A := by
      intro A
      by_cases h : (0 : Fin (k + 1)) ∈ A
      · simp only [t, if_pos h, Finset.mem_erase, ne_eq, not_true, false_and, if_false, Finset.insert_erase h]
      · simp only [t, if_neg h, Finset.mem_insert, true_or, if_true, Finset.erase_insert h]
    have tc : ∀ A, Even (t A).card ↔ ¬ Even A.card := by
      intro A
      by_cases h : (0 : Fin (k + 1)) ∈ A
      · simp only [t, if_pos h]
        rw [← Finset.card_erase_add_one h, Nat.even_add_one, not_not]
      · simp only [t, if_neg h]
        rw [Finset.card_insert_of_notMem h, Nat.even_add_one]
    exact Fintype.card_congr
      { toFun := fun A => ⟨t A.1, by rw [tc, not_not]; exact A.2⟩
        invFun := fun A => ⟨t A.1, by rw [tc]; exact A.2⟩
        left_inv := fun A => Subtype.ext (tt _)
        right_inv := fun A => Subtype.ext (tt _) }
  have h2 := Fintype.card_subtype_compl (fun A : Finset (Fin (k + 1)) => Even A.card)
  have h3 := Fintype.card_subtype_le (fun A : Finset (Fin (k + 1)) => Even A.card)
  have h4 : Fintype.card (Finset (Fin (k + 1))) = 2 ^ k * 2 := by simp [pow_succ]
  omega

/-- the Clifford block from even to odd forms has odd index -/
theorem Kf_odd (hq : 1 ≤ q) :
    Pm (Kf (fun A => Even A.card) (fun A => ¬ Even A.card) : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))
      (Kf (fun A => ¬ Even A.card) (fun A => Even A.card)) ∧
    Odd (idx (oM (Kf (fun A => Even A.card) (fun A => ¬ Even A.card) : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))))) := by
  have hz : ∀ A B : Finset (Fin q), (Even A.card ↔ Even B.card) → (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0 := fun A B => Cf_zero
  have hz' : ∀ A B : Finset (Fin q), (¬ Even A.card ↔ ¬ Even B.card) → (Cf A B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) = 0 :=
    fun A B h => Cf_zero (not_iff_not.1 h)
  have pm : Pm (Kf (fun A => Even A.card) (fun A => ¬ Even A.card) : Matrix _ _ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ)))
      (Kf (fun A => ¬ Even A.card) (fun A => Even A.card)) :=
    ⟨Kf_sq hq (fun A => not_not.symm) hz', Kf_sq hq (fun A => Iff.rfl) hz⟩
  refine ⟨pm, ?_⟩
  by_cases hu : Even (Finset.univ : Finset (Fin q)).card
  · rw [Kf_idx hq (fun A => Iff.rfl) (fun A => not_not.symm) hz hu]; exact odd_one
  · rw [pm.oM.idx_eq, Kf_idx hq (fun A => not_not.symm) (fun A => Iff.rfl) hz' hu]; exact ⟨-1, by norm_num⟩
end
end Osc
end

section
namespace Osc
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L κ κ' κ'' X X' X'' : Type} [Fintype L] [DecidableEq L] [Fintype κ] [Fintype κ'] [Fintype κ'']
  [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq κ] [DecidableEq κ'] [DecidableEq X] [DecidableEq X']

def kr (f' : X' ≃ L × κ') (f : X ≃ L × κ) (M : Matrix κ' κ (H →L[ℂ] H)) : Matrix X' X (H →L[ℂ] H) :=
  fun x' x => if (f' x').1 = (f x).1 then M (f' x').2 (f x).2 else 0

theorem kr_mul (f'' : X'' ≃ L × κ'') (f' : X' ≃ L × κ') (f : X ≃ L × κ) (M : Matrix κ'' κ' (H →L[ℂ] H))
    (N : Matrix κ' κ (H →L[ℂ] H)) : kr f'' f' M * kr f' f N = kr f'' f (M * N) := by
  ext1 x y
  rw [Matrix.mul_apply]
  unfold kr
  rw [f'.sum_comp (fun z : L × κ' => (if (f'' x).1 = z.1 then M (f'' x).2 z.2 else 0) *
    (if z.1 = (f y).1 then N z.2 (f y).2 else 0)), Fintype.sum_prod_type,
    Finset.sum_eq_single (f'' x).1]
  · split_ifs with h
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [if_pos rfl]
    · refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only
      rw [mul_zero]
  · intro l _ hl
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    rw [if_neg (Ne.symm hl), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem kr_ap (f : X ≃ L × κ) {M : Matrix κ κ (H →L[ℂ] H)}
    (h : ∀ i j, Ap ((M - 1 : Matrix κ κ (H →L[ℂ] H)) i j)) :
    ∀ i j, Ap ((kr f f M - 1 : Matrix X X (H →L[ℂ] H)) i j) := by
  intro x y
  have e : (kr f f M - 1 : Matrix X X (H →L[ℂ] H)) x y =
      if (f x).1 = (f y).1 then (M - 1 : Matrix κ κ (H →L[ℂ] H)) (f x).2 (f y).2 else 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply]
    unfold kr
    by_cases h1 : (f x).1 = (f y).1
    · rw [if_pos h1, if_pos h1, Matrix.sub_apply, Matrix.one_apply]
      congr 1
      by_cases h2 : (f x).2 = (f y).2
      · rw [if_pos h2, if_pos (f.injective (Prod.ext h1 h2))]
      · rw [if_neg h2, if_neg (fun h => h2 (by rw [h]))]
    · rw [if_neg h1, if_neg h1, if_neg (fun h => h1 (by rw [h])), sub_zero]
  rw [e]
  split_ifs
  · exact h _ _
  · exact Ap.zero

theorem kr_pm (f' : X' ≃ L × κ') (f : X ≃ L × κ) {M : Matrix κ' κ (H →L[ℂ] H)}
    {W : Matrix κ κ' (H →L[ℂ] H)} (h : Pm M W) : Pm (kr f' f M) (kr f f' W) := by
  constructor
  · rw [kr_mul]; exact kr_ap f h.1
  · rw [kr_mul]; exact kr_ap f' h.2

theorem kr_hg {P : H →L[ℂ] H} (f' : X' ≃ L × κ') (f : X ≃ L × κ) {M : Matrix κ' κ (H →L[ℂ] H)}
    {η : X → ℂ} {η' : X' → ℂ}
    (h : ∀ l, Hg P (fun j => η (f.symm (l, j))) (fun j => η' (f'.symm (l, j))) M) :
    Hg P η η' (kr f' f M) := by
  intro x y
  unfold kr
  split_ifs with h1
  · have := h (f y).1 (f' x).2 (f y).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
    rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply] at this
    exact this
  · simp

theorem mul_apL {A : Matrix κ'' κ' (H →L[ℂ] H)} (B : Matrix κ' κ (H →L[ℂ] H)) (h : ∀ i j, Ap (A i j)) :
    ∀ i j, Ap ((A * B) i j) := fun i j => by
  rw [Matrix.mul_apply]; exact Ap.sum _ _ fun l _ => Ap.comp_clm (h i l) (B l j)

theorem mul_apR (A : Matrix κ'' κ' (H →L[ℂ] H)) {B : Matrix κ' κ (H →L[ℂ] H)} (h : ∀ i j, Ap (B i j)) :
    ∀ i j, Ap ((A * B) i j) := fun i j => by
  rw [Matrix.mul_apply]; exact Ap.sum _ _ fun l _ => Ap.clm_comp (h l j) (A i l)

theorem Pm.mul [DecidableEq κ''] {M : Matrix κ'' κ' (H →L[ℂ] H)} {M'} {N : Matrix κ' κ (H →L[ℂ] H)} {N'}
    (hM : Pm M M') (hN : Pm N N') : Pm (M * N) (N' * M') := by
  constructor
  · intro i j
    have : N' * M' * (M * N) - 1 = N' * ((M' * M - 1) * N) + (N' * N - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
    rw [this]
    exact (mul_apR N' (mul_apL N hM.1) i j).add (hN.1 i j)
  · intro i j
    have : M * N * (N' * M') - 1 = M * ((N * N' - 1) * M') + (M * M' - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
    rw [this]
    exact (mul_apR M (mul_apL M' hN.2) i j).add (hM.2 i j)
end
end Osc
end

section
namespace Osc
section
variable {q : ℕ}

theorem Cf_cm (B : (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (hS : ∀ l, Cm (Su l) B) (hT : ∀ l, Cm (Td l) B) (X Y : Finset (Fin q)) :
    Cm (Cf X Y) B := by
  unfold Cf Cm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Ap.sum _ _ fun i _ => ((hT i).smul _).add ((hS i).smul _)

theorem count {κ E O : Type} [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (N W : Matrix κ κ (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (s : κ → ℂ) (hs : ∀ i, s i * s i = 1) (hN : Pm N W)
    (gN : Hg Pa s (fun _ => 1) N) (C : Matrix O E (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (C' : Matrix E O (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) (hC : Pm C C')
    (gC : ∀ i j, Pa * C i j = -(C i j * Pa)) (hc : ∀ i j a b, Cm (N i j) (C a b)) :
    ∑ _l : κ, ix (η := fun _ : E => (1 : ℂ)) (η' := fun _ : O => (-1 : ℂ)) Pa_sq (fun _ => by norm_num) C +
      ∑ _l : E, ix (η := s) (η' := fun _ : κ => (1 : ℂ)) Pa_sq (fun _ => by norm_num) N =
    ∑ _l : O, ix (η := fun i => - s i) (η' := fun _ : κ => (-1 : ℂ)) Pa_sq (fun _ => by norm_num) N +
      ∑ l : κ, ix (η := fun _ : E => s l) (η' := fun _ : O => - s l) Pa_sq
        (fun _ => by rw [neg_mul_neg]; exact hs l) C := by
  have hs' : ∀ i, - s i * - s i = 1 := fun i => by rw [neg_mul_neg]; exact hs i
  have gc : ∀ c : ℂ, Hg Pa (fun _ : E => c) (fun _ : O => -c) C := fun c i j => by
    rw [gC, neg_smul, smul_neg, neg_neg]
  have gn : Hg Pa (fun i => - s i) (fun _ => -1) N := fun i j => by
    rw [neg_smul, neg_smul, gN i j]
  let fe : κ × E ≃ E × κ := Equiv.prodComm _ _
  let fo : κ × O ≃ O × κ := Equiv.prodComm _ _
  let re : κ × E ≃ κ × E := Equiv.refl _
  let ro : κ × O ≃ κ × O := Equiv.refl _
  have p1 : Pm (kr ro re C) (kr re ro C') := kr_pm ro re hC
  have p2 : Pm (kr fe fe N) (kr fe fe W) := kr_pm fe fe hN
  have p3 : Pm (kr fo fo N) (kr fo fo W) := kr_pm fo fo hN
  have a1 : Hg Pa (fun _ : κ × E => (1 : ℂ)) (fun _ : κ × O => (-1 : ℂ)) (kr ro re C) :=
    kr_hg ro re fun _ => gc 1
  have a2 : Hg Pa (fun x : κ × E => s x.1) (fun _ : κ × E => (1 : ℂ)) (kr fe fe N) :=
    kr_hg fe fe fun _ => gN
  have a3 : Hg Pa (fun x : κ × O => - s x.1) (fun _ : κ × O => (-1 : ℂ)) (kr fo fo N) :=
    kr_hg fo fo fun _ => gn
  have a4 : Hg Pa (fun x : κ × E => s x.1) (fun x : κ × O => - s x.1) (kr ro re C) :=
    kr_hg ro re fun l => gc (s l)
  have o1 : ∀ {X : Type} (_ : X), (1 : ℂ) * 1 = 1 := fun _ => by norm_num
  have o2 : ∀ {X : Type} (_ : X), (-1 : ℂ) * -1 = 1 := fun _ => by norm_num
  have m1 := ix_mul (η := fun x : κ × E => s x.1) (η' := fun _ : κ × E => (1 : ℂ))
    (η'' := fun _ : κ × O => (-1 : ℂ)) Pa_sq (fun x => hs x.1) o1 o2 p1 p2 a1 a2
  have m2 := ix_mul (η := fun x : κ × E => s x.1) (η' := fun x : κ × O => - s x.1)
    (η'' := fun _ : κ × O => (-1 : ℂ)) Pa_sq (fun x => hs x.1) (fun x => hs' x.1) o2 p3 p1 a3 a4
  have k1 := ix_kron (P := Pa) Pa_sq re ro (η := fun _ => (1 : ℂ)) (η' := fun _ => (-1 : ℂ)) o1 o2 hC
    (K := kr ro re C) (fun _ _ => rfl) (fun _ => gc 1) a1
  have k2 := ix_kron (P := Pa) Pa_sq fe fe (η := fun x => s x.1) (η' := fun _ => (1 : ℂ)) (fun x => hs x.1) o1 hN
    (K := kr fe fe N) (fun _ _ => rfl) (fun _ => gN) a2
  have k3 := ix_kron (P := Pa) Pa_sq fo fo (η := fun x => - s x.1) (η' := fun _ => (-1 : ℂ)) (fun x => hs' x.1) o2 hN
    (K := kr fo fo N) (fun _ _ => rfl) (fun _ => gn) a3
  have k4 := ix_kron (P := Pa) Pa_sq re ro (η := fun x => s x.1) (η' := fun x => - s x.1) (fun x => hs x.1)
    (fun x => hs' x.1) hC (K := kr ro re C) (fun _ _ => rfl) (fun l => gc (s l)) a4
  have e1 : ∀ x y, (kr ro re C * kr fe fe N : Matrix (κ × O) (κ × E) (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) x y = C x.2 y.2 * N x.1 y.1 := by
    intro x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (x.1, y.2)]
    · change (if x.1 = x.1 then C x.2 y.2 else 0) * (if y.2 = y.2 then N x.1 y.1 else 0) = _
      rw [if_pos rfl, if_pos rfl]
    · intro z _ hz
      change (if x.1 = z.1 then C x.2 z.2 else 0) * (if z.2 = y.2 then N z.1 y.1 else 0) = _
      by_cases h1 : x.1 = z.1
      · rw [if_neg (fun h2 : z.2 = y.2 => hz (Prod.ext h1.symm h2)), mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e2 : ∀ x y, (kr fo fo N * kr ro re C : Matrix (κ × O) (κ × E) (Hs (Fin q → ℕ) →L[ℂ] Hs (Fin q → ℕ))) x y = N x.1 y.1 * C x.2 y.2 := by
    intro x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (y.1, x.2)]
    · change (if x.2 = x.2 then N x.1 y.1 else 0) * (if y.1 = y.1 then C x.2 y.2 else 0) = _
      rw [if_pos rfl, if_pos rfl]
    · intro z _ hz
      change (if x.2 = z.2 then N x.1 z.1 else 0) * (if z.1 = y.1 then C z.2 y.2 else 0) = _
      by_cases h1 : x.2 = z.2
      · rw [if_neg (fun h2 : z.1 = y.1 => hz (Prod.ext h2 h1.symm)), mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have pp : Pm (kr ro re C * kr fe fe N) (kr fe fe W * kr re ro C') := p1.mul p2
  have gg : Hg Pa (fun x : κ × E => s x.1) (fun _ : κ × O => (-1 : ℂ)) (kr ro re C * kr fe fe N) := by
    intro x y
    have t1 := gN x.1 y.1
    rw [one_smul] at t1
    rw [e1, ← mul_assoc, gC, neg_mul, mul_assoc, t1, mul_smul_comm, neg_smul, one_smul, neg_neg, mul_assoc]
  have cc := ix_congr (η := fun x : κ × E => s x.1) (η' := fun _ : κ × O => (-1 : ℂ)) Pa_sq (fun x => hs x.1) o2
    pp gg (N := kr fo fo N * kr ro re C) (fun x y => by
      rw [Matrix.sub_apply, e1, e2]; exact hc _ _ _ _)
  rw [m1, m2, k1, k2, k3, k4] at cc
  exact cc.symm
end

theorem final (k m q : ℕ) (hm : Odd m)
    (F : C({a : Fin (2 * k + 3) → ℝ // dotProduct a a = 1},
      Matrix (Fin (2 ^ k * m) ⊕ Fin q) (Fin (2 ^ k * m) ⊕ Fin q) ℂ))
    (hF : ∀ a, IsUnit (F a).det)
    (hc : ∀ a b : {a : Fin (2 * k + 3) → ℝ // dotProduct a a = 1}, b.val = -a.val →
      F b = F a * Matrix.fromBlocks (-1) 0 0 1) : False := by
  let κ := Fin (2 ^ k * m) ⊕ Fin q
  let s : κ → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)
  have hs : ∀ i, s i * s i = 1 := by rintro (i | i) <;> simp [s]
  have e : Fin (2 * k + 3) ≃ I0 (k + 1) := Fintype.equivOfCardEq (by simp [I0]; try ring)
  let g : {x : I0 (k + 1) → ℝ // ∑ i, x i * x i = 1} → {a : Fin (2 * k + 3) → ℝ // dotProduct a a = 1} :=
    fun x => ⟨fun i => x.1 (e i), by
      have := e.sum_comp fun i => x.1 i * x.1 i
      exact this.trans x.2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val
  have hd : (Matrix.fromBlocks (-1) 0 0 1 : Matrix κ κ ℂ) = Matrix.diagonal s := by
    have h1 : (-1 : Matrix (Fin (2 ^ k * m)) (Fin (2 ^ k * m)) ℂ) = Matrix.diagonal (fun _ => -1) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_neg]
    rw [h1, ← Matrix.diagonal_one, Matrix.fromBlocks_diagonal]
  obtain ⟨M, m1, m2⟩ := matSW (F.comp ⟨g, hg⟩) s (by rintro (i | i) <;> simp [s]) (fun x => hF _)
    (fun x y h a b => by
      change F (g y) a b = F (g x) a b * s b
      rw [hc (g x) (g y) (by funext i; exact congrFun h (e i)), hd, Matrix.mul_diagonal])
  have hq : 1 ≤ k + 1 := by omega
  obtain ⟨N, W, n1, n2, n3, n4⟩ := mainF hq M s m1 m2
  obtain ⟨c1, c2⟩ := Kf_odd (q := k + 1) hq
  have o1 : ∀ {X : Type} (_ : X), (1 : ℂ) * 1 = 1 := fun _ => by norm_num
  have o2 : ∀ {X : Type} (_ : X), (-1 : ℂ) * -1 = 1 := fun _ => by norm_num
  have o3 : ∀ {X : Type} (_ : X), (- -1 : ℂ) * - -1 = 1 := fun _ => by norm_num
  have hN' := ix_total (P := Pa) Pa_sq hs o1 (fun i => by rw [neg_mul_neg]; exact hs i) o2 n1 n2
  have hC' := ix_total (P := Pa) (η := fun _ => (1 : ℂ)) (η' := fun _ => (-1 : ℂ)) Pa_sq o1 o2 o2 o3 c1
    (fun i j => by change (-1 : ℂ) • (Pa * Cf i.1 j.1) = (1 : ℂ) • (Cf i.1 j.1 * Pa); rw [Cf_Pa]; simp)
  have key := count N W s hs n1 n2 _ _ c1 (fun i j => Cf_Pa _ _) (fun i j a b =>
    n4 i j _ (fun l => (Cf_cm _ (fun l' => Cm.of_eq (SuSu l' l)) (fun l' => (SuTd l l').symm) _ _).symm)
      (fun l => (Cf_cm _ (fun l' => SuTd l' l) (fun l' => Cm.of_eq (TdTd l' l)) _ _).symm))
  have k5 : (∑ l : κ, ix (η := fun _ : {A : Finset (Fin (k + 1)) // Even A.card} => s l)
      (η' := fun _ : {A : Finset (Fin (k + 1)) // ¬ Even A.card} => - s l) Pa_sq
        (fun _ => by rw [neg_mul_neg]; exact hs l) (Kf (fun A => Even A.card) (fun A => ¬ Even A.card))) =
      ((2 ^ k * m : ℕ) : ℤ) * ix (η := fun _ : {A : Finset (Fin (k + 1)) // Even A.card} => (-1 : ℂ))
        (η' := fun _ : {A : Finset (Fin (k + 1)) // ¬ Even A.card} => (- -1 : ℂ)) Pa_sq o3
        (Kf (fun A => Even A.card) (fun A => ¬ Even A.card)) +
      (q : ℤ) * ix (η := fun _ : {A : Finset (Fin (k + 1)) // Even A.card} => (1 : ℂ))
        (η' := fun _ : {A : Finset (Fin (k + 1)) // ¬ Even A.card} => (-1 : ℂ)) Pa_sq o2
        (Kf (fun A => Even A.card) (fun A => ¬ Even A.card)) := by
    rw [Fintype.sum_sum_type]
    have gs : ∀ (n : ℕ) (f : Fin n → ℤ) (K : ℤ), (∀ l, f l = K) → ∑ l, f l = (n : ℤ) * K := by
      intro n f K h
      rw [Finset.sum_congr rfl fun l _ => h l]; simp
    exact congrArg₂ (· + ·) (gs _ _ _ fun _ => rfl) (gs _ _ _ fun _ => rfl)
  rw [k5] at key
  simp only [Finset.sum_const, Finset.card_univ, card_half.1, card_half.2, nsmul_eq_mul] at key
  have hk : Fintype.card κ = 2 ^ k * m + q := by simp [κ]
  rw [hk] at key
  rw [n3] at hN'
  rw [hC'] at c2
  obtain ⟨c, hc2⟩ := c2
  obtain ⟨d, rfl⟩ := hm
  generalize ix (η := fun _ : {A : Finset (Fin (k + 1)) // Even A.card} => (1 : ℂ))
        (η' := fun _ : {A : Finset (Fin (k + 1)) // ¬ Even A.card} => (-1 : ℂ)) Pa_sq o2
        (Kf (fun A => Even A.card) (fun A => ¬ Even A.card)) = Kp at *
  generalize ix (η := fun _ : {A : Finset (Fin (k + 1)) // Even A.card} => (-1 : ℂ))
        (η' := fun _ : {A : Finset (Fin (k + 1)) // ¬ Even A.card} => (- -1 : ℂ)) Pa_sq o3
        (Kf (fun A => Even A.card) (fun A => ¬ Even A.card)) = Km at *
  generalize ix (η := s) (η' := fun _ : κ => (1 : ℂ)) Pa_sq o1 N = Np at *
  generalize ix (η := fun i => - s i) (η' := fun _ : κ => (-1 : ℂ)) Pa_sq o2 N = Nm at *
  push_cast at key
  have h2 : (2 ^ k : ℤ) ≠ 0 := by positivity
  have h3 : (2 ^ k : ℤ) * ((2 * d + 1) * (Kp - Km)) = 2 ^ k * (Nm - Np) := by linear_combination key
  have h4 := mul_left_cancel₀ h2 h3
  have h5 : Kp = 2 * c + 1 - Km := by omega
  have h6 : Nm = - Np := by omega
  rw [h5, h6] at h4
  have h7 : 2 * ((2 * d + 1) * (c - Km) + d + Np) = -1 := by linear_combination h4
  omega
end Osc
end

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

open Matrix in
/-- A real odd clutching matrix gives a complex one. -/
theorem OMA_main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro k m q hm S
  rintro ⟨F, h1, h2⟩
  have hc : Continuous fun a : S => (F a).map (fun x : ℝ => (x : ℂ)) :=
    F.continuous.matrix_map Complex.continuous_ofReal
  refine Osc.final k m q hm ⟨fun a => (F a).map (fun x : ℝ => (x : ℂ)), hc⟩ (fun a => ?_) (fun a b hab => ?_)
  · change IsUnit ((F a).map (fun x : ℝ => (x : ℂ))).det
    have e : ((F a).map (fun x : ℝ => (x : ℂ))).det = (((F a).det : ℝ) : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (F a)).symm
    rw [e]
    exact (h1 a).map Complex.ofRealHom
  · change (F b).map (fun x : ℝ => (x : ℂ)) = (F a).map (fun x : ℝ => (x : ℂ)) * _
    rw [h2 a b hab]
    have e : (F a * Matrix.fromBlocks (-1) 0 0 1).map (fun x : ℝ => (x : ℂ)) =
        (F a).map (fun x : ℝ => (x : ℂ)) * (Matrix.fromBlocks (-1) 0 0 1 : Matrix (Fin (2 ^ k * m) ⊕ Fin q) (Fin (2 ^ k * m) ⊕ Fin q) ℝ).map (fun x : ℝ => (x : ℂ)) :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [e]
    congr 1
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, apply_ite]
end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.OMA_main

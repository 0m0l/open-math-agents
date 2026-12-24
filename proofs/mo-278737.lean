import OMAStatements.S_mo_278737
import Mathlib
-- Credit: @pankajarm
open scoped ContDiff

namespace OMA.X274w3D

open OMA.S_mo_278737

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem lin_single {I : Type} [Fintype I] [DecidableEq I] (w : I → E) (j : I) :
    lin w (Pi.single j (1 : ℝ)) = w j := by
  simp [lin, Pi.single_apply]

theorem lin_add {I : Type} [Fintype I] (w : I → E) (t t' : V I) :
    lin w (t + t') = lin w t + lin w t' := by
  simp [lin, add_smul, Finset.sum_add_distrib]

theorem lin_smul {I : Type} [Fintype I] (w : I → E) (c : ℝ) (t : V I) :
    lin w (c • t) = c • lin w t := by
  simp [lin, Finset.smul_sum, smul_smul]

theorem lin_zero {I : Type} [Fintype I] (w : I → E) : lin w (0 : V I) = 0 := by
  simp [lin]

theorem aff_zero {I : Type} [Fintype I] (x : E) (w : I → E) : aff x w (0 : V I) = x := by
  simp [aff, lin_zero]

theorem aff_comp {J : Type} [Fintype J] {k : ℕ} (x : E) (w : J → E) (u : K k → V J) :
    aff x w ∘ aff (0 : V J) u = aff x (fun l => lin w (u l)) := by
  funext t
  simp only [Function.comp, aff, lin, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

end

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {k : ℕ}

noncomputable def th {C : Calculus E k} (w : PlotForm C) (x : E) (v : K k → E) : ℝ :=
  w.val (aff x v) 0 basis

theorem key {C : Calculus E k} (w : PlotForm C) {J : Type} [Fintype J] (x : E) (W : J → E)
    (u : K k → V J) : th w x (fun l => lin W (u l)) = w.val (aff x W) 0 u := by
  unfold th
  rw [← aff_comp]
  exact (w.slice _ (C.affine x W) 0 u).symm

theorem upd {C : Calculus E k} (w : PlotForm C) [DecidableEq (K k)] (x : E) (v : K k → E)
    (a b : E) (i : K k) (ξ : V (K k ⊕ Fin 2)) :
    th w x (Function.update v i (lin (Sum.elim v ![a, b]) ξ)) =
      w.val (aff x (Sum.elim v ![a, b])) 0
        (Function.update (fun l => Pi.single (Sum.inl l) (1 : ℝ)) i ξ) := by
  rw [← key]
  congr 1
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [Function.update_of_ne h, lin_single]

theorem th_add {C : Calculus E k} (w : PlotForm C) [DecidableEq (K k)] (x : E) (v : K k → E)
    (i : K k) (a b : E) :
    th w x (Function.update v i (a + b)) =
      th w x (Function.update v i a) + th w x (Function.update v i b) := by
  have ha : lin (Sum.elim v ![a, b]) (Pi.single (Sum.inr 0) 1) = a := by
    rw [lin_single]; simp
  have hb : lin (Sum.elim v ![a, b]) (Pi.single (Sum.inr 1) 1) = b := by
    rw [lin_single]; simp
  have hab : lin (Sum.elim v ![a, b])
      (Pi.single (Sum.inr 0) 1 + Pi.single (Sum.inr 1) 1) = a + b := by
    rw [lin_add, ha, hb]
  have e1 := upd w x v a b i (Pi.single (Sum.inr 0) 1)
  have e2 := upd w x v a b i (Pi.single (Sum.inr 1) 1)
  have e3 := upd w x v a b i (Pi.single (Sum.inr 0) 1 + Pi.single (Sum.inr 1) 1)
  rw [ha] at e1
  rw [hb] at e2
  rw [hab] at e3
  rw [e1, e2, e3, AlternatingMap.map_update_add]

theorem th_smul {C : Calculus E k} (w : PlotForm C) [DecidableEq (K k)] (x : E) (v : K k → E)
    (i : K k) (c : ℝ) (a : E) :
    th w x (Function.update v i (c • a)) = c • th w x (Function.update v i a) := by
  have ha : lin (Sum.elim v ![a, a]) (Pi.single (Sum.inr 0) 1) = a := by
    rw [lin_single]; simp
  have hca : lin (Sum.elim v ![a, a]) (c • Pi.single (Sum.inr 0) 1) = c • a := by
    rw [lin_smul, ha]
  have e1 := upd w x v a a i (Pi.single (Sum.inr 0) 1)
  have e2 := upd w x v a a i (c • Pi.single (Sum.inr 0) 1)
  rw [ha] at e1
  rw [hca] at e2
  rw [e1, e2, AlternatingMap.map_update_smul]

theorem th_alt {C : Calculus E k} (w : PlotForm C) (x : E) (v : K k → E) (i j : K k)
    (hv : v i = v j) (hij : i ≠ j) : th w x v = 0 := by
  have h1 : (fun l => lin v (Pi.single (if l = j then i else l) (1 : ℝ))) = v := by
    funext l
    rw [lin_single]
    by_cases h : l = j
    · subst h; simp [hv]
    · simp [h]
  rw [← h1, key]
  apply AlternatingMap.map_eq_zero_of_eq _ _ (i := i) (j := j) _ hij
  simp [hij]

noncomputable def theta {C : Calculus E k} (w : PlotForm C) (x : E) :
    AlternatingMap ℝ E ℝ (K k) where
  toFun v := th w x v
  map_update_add' := fun v i a b => th_add w x v i a b
  map_update_smul' := fun v i c a => th_smul w x v i c a
  map_eq_zero_of_eq' := fun v i j hv hij => th_alt w x v i j hv hij

theorem smooth_th {C : Calculus E k} (w : PlotForm C) {I : Type} [Fintype I]
    (x : V I → E) (v : K k → V I → E) (hx : C.plot x) (hv : ∀ i, C.plot (v i)) :
    ContDiff ℝ ∞ (fun t => th w (x t) (fun i => v i t)) := by
  classical
  let F := family x v
  have hF : C.plot F := C.families x v hx hv
  let a : V I → V (I ⊕ K k) := fun t => Sum.elim t 0
  let u : K k → V (I ⊕ K k) := fun l => Pi.single (Sum.inr l) 1
  have hinl : ∀ t s, (aff (a t) u s) ∘ Sum.inl = t := by
    intro t s
    funext m
    simp [aff, lin, a, u, Finset.sum_apply]
  have hinr : ∀ t s, (aff (a t) u s) ∘ Sum.inr = s := by
    intro t s
    funext m
    simp [aff, lin, a, u, Finset.sum_apply, Pi.single_apply]
  have hclaim : ∀ t, th w (x t) (fun i => v i t) = w.val F (a t) u := by
    intro t
    rw [w.slice F hF (a t) u]
    have hfun : F ∘ aff (a t) u = aff (x t) (fun i => v i t) := by
      funext s
      simp only [Function.comp, F, family]
      rw [hinl, hinr]
    rw [hfun]
    rfl
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_pi.mpr
    intro j
    cases j with
    | inl m => exact contDiff_apply ℝ ℝ m
    | inr m => exact contDiff_const
  have : (fun t => th w (x t) (fun i => v i t)) = (fun b => w.val F b u) ∘ a := by
    funext t; exact hclaim t
  rw [this]
  exact (w.smooth F hF u).comp ha

theorem rep_th {C : Calculus E k} (w : PlotForm C) {I : Type} [Fintype I] (p : V I → E)
    (hp : C.plot p) (a : V I) (u : K k → V I) :
    w.val p a u = th w (p a) (C.D p a ∘ u) := by
  obtain ⟨r, hr, ht⟩ := C.taylor p hp a u
  let Q := extend (p a) (C.D p a ∘ u) r
  have hQ : C.plot Q := C.extendPlot _ _ r hr
  have h1 : p ∘ aff a u = Q ∘ graph true := by
    funext t
    simp only [Function.comp, Q, extend, graph, ht]
    simp
  have h2 : Q ∘ graph false = aff (p a) (C.D p a ∘ u) := by
    funext t
    simp [Q, extend, graph]
  rw [w.slice p hp a u, h1, w.graphs Q hQ true, ← w.graphs Q hQ false, h2]
  rfl

theorem allParts {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (k : ℕ) (C : Calculus E k) (w : PlotForm C) : ∃! θ, Represents w θ := by
  refine ⟨theta w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact C.detect (fun v => th w x v)
      (fun v hv => smooth_th w (fun _ => x) v (C.constant x) hv)
  · intro I _ x v hx hv
    exact smooth_th w x v hx hv
  · intro I _ p hp a u
    exact rep_th w p hp a u
  · intro θ' h
    funext x
    ext v
    have := h.2.2 (aff x v) (C.affine x v) 0 basis
    rw [aff_zero] at this
    have hv : C.D (aff x v) 0 ∘ basis = v := by
      funext i
      simp only [Function.comp, C.daff, basis]
      exact lin_single v i
    rw [hv] at this
    exact this.symm

end OMA.X274w3D

theorem OMA.solution : type_of% @OMA.S_mo_278737.main :=
  fun {_} _ _ _ k C w => OMA.X274w3D.allParts k C w

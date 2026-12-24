import OMAStatements.S_mo_471869
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_471869
open scoped unitInterval
noncomputable section

lemma circ (K : ℝ × ℝ → Circle) (hK : Continuous K) (h0 : ∀ t, K (0, t) = Circle.exp (-(2 * t)))
    (h1 : ∀ t, K (1, t) = Circle.exp (2 * t)) (hp : ∀ s, K (s, Real.pi) = K (s, 0)) : False := by
  have cov := Circle.isCoveringMap_exp
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (⟨K, hK⟩ : C(ℝ × ℝ, Circle))
    (0, 0) 0 (by simp [h0])
  have hF' : ∀ z, Circle.exp (F z) = K z := fun z => congrFun hF z
  have a := cov.const_of_comp (g := fun s : ℝ => F (s, Real.pi) - F (s, 0)) (by fun_prop)
    (fun a b => by simp [Circle.exp_sub, hF', hp]) 0 1
  have b := cov.const_of_comp (g := fun t : ℝ => F (0, t) + 2 * t) (by fun_prop)
    (fun a b => by simp [Circle.exp_add, hF', h0, Circle.exp_neg]) 0 Real.pi
  have c := cov.const_of_comp (g := fun t : ℝ => F (1, t) - 2 * t) (by fun_prop)
    (fun a b => by simp [Circle.exp_sub, hF', h1]) 0 Real.pi
  have := Real.pi_pos
  linarith

/-- reflection on the projective line -/
def reflV (x : Vectors 1) : Vectors 1 :=
  ⟨fun j => if j = 1 then -x.val j else x.val j, by
    refine ⟨fun j hj => ?_, ?_⟩
    · simp [x.property.1 j hj]
    · have := x.property.2
      simp [Finset.sum_range_succ] at this ⊢
      exact this⟩

lemma reflV_cont : Continuous reflV := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have : Continuous fun x : Vectors 1 => x.val j := (continuous_apply j).comp continuous_subtype_val
  have e := this.neg
  split_ifs
  · exact e
  · exact this

def refl : C(RP 1, RP 1) :=
  ⟨Quot.map reflV (fun x y h j => by
    have := h j
    by_cases hj : j = 1 <;> simp [reflV, hj] <;> simp_all), continuous_quot_map _ reflV_cont⟩

lemma refl_refl (x : RP 1) : refl (refl x) = x := by
  induction x using Quot.ind with
  | _ x =>
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun j => ?_))
    by_cases hj : j = 1 <;> simp [reflV, hj]

lemma refl_origin : refl (origin 1) = origin 1 := by
  refine congrArg (Quot.mk _) (Subtype.ext (funext fun j => ?_))
  by_cases hj : j = 1 <;> simp [reflV, hj]

lemma rp0 (x : RP 0) : x = origin 0 := by
  induction x using Quot.ind with
  | _ x =>
    have h := x.property.2
    simp at h
    have hz : ∀ j, j ≠ 0 → x.val j = 0 := fun j hj => x.property.1 j (by omega)
    rcases h with h | h
    · refine congrArg (Quot.mk _) (Subtype.ext (funext fun j => ?_))
      by_cases hj : j = 0
      · simp [hj, h]
      · simp [hj, hz j hj]
    · refine Quot.sound fun j => ?_
      by_cases hj : j = 0
      · simp [hj, h]
      · simp [hj, hz j hj]

lemma skel (x : RP 1) (h : x ∈ Set.range (skeleton 0)) : x = origin 1 := by
  obtain ⟨y, rfl⟩ := h
  rw [rp0 y]; rfl

def back : C(TopSphere 0, RP 1) :=
  ⟨Quot.lift id (fun x y h => (skel x h.1).trans (skel y h.2).symm),
    continuous_quot_lift _ continuous_id⟩

lemma collapse_back (x : TopSphere 0) : collapse 0 (back x) = x := by
  induction x using Quot.ind with
  | _ x => rfl

def p : C(Q (origin 1), Q (pole 0)) :=
  Qmap (origin 1) (pole 0) ((collapse 0).comp refl) (congrArg (collapse 0) refl_origin)
def q : C(Q (pole 0), Q (origin 1)) :=
  Qmap (pole 0) (origin 1) (refl.comp back) refl_origin

lemma qp (x) : q (p x) = x := by
  induction x using Quot.ind with
  | _ x =>
    refine congrArg (Quot.mk _) ?_
    rcases x with ⟨dk, c, l⟩
    simp only [relabel]
    congr 2
    funext i
    exact refl_refl (l i)
lemma pq (x) : p (q x) = x := by
  induction x using Quot.ind with
  | _ x =>
    refine congrArg (Quot.mk _) ?_
    rcases x with ⟨dk, c, l⟩
    simp only [relabel]
    congr 2
    funext i
    exact (congrArg (collapse 0) (refl_refl (back (l i)))).trans (collapse_back _)

lemma q0 (x : Q (origin 0)) : x = empty (origin 0) := by
  induction x using Quot.ind with
  | _ x =>
    refine (Quot.sound ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i _ => rp0 _⟩).symm

lemma map_empty {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
    (f : C(X, Y)) (hf : f x = y) : Qmap x y f hf (empty x) = empty y := by
  refine congrArg (Quot.mk _) ?_
  simp only [relabel]
  congr 2
  funext i
  exact Fin.elim0 i

def z0 : Fiber p (empty (pole 0)) :=
  ⟨(empty (origin 1), ContinuousMap.const _ (empty (pole 0))), (map_empty _ _ _ _).symm, rfl⟩

def slide (B : Type) [TopologicalSpace B] : C(I × C(I, B), C(I, B)) :=
  ContinuousMap.curry ⟨fun z : (I × C(I, B)) × I => z.1.2 (z.1.1 ⊔ z.2), by fun_prop⟩

def contr : (ContinuousMap.id (Fiber p (empty (pole 0)))).Homotopy (ContinuousMap.const _ z0) where
  toFun z := ⟨(q (z.2.val.2 z.1), slide _ (z.1, z.2.val.2)), by
    refine ⟨?_, ?_⟩
    · change z.2.val.2 (z.1 ⊔ 0) = p (q _)
      rw [pq, sup_eq_left.2 (unitInterval.nonneg')]
    · change z.2.val.2 (z.1 ⊔ 1) = _
      rw [sup_eq_right.2 (unitInterval.le_one')]
      exact z.2.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · fun_prop
    · fun_prop
  map_zero_left z := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change q (z.val.2 0) = z.val.1
      rw [z.property.1, qp]
    · ext t
      change z.val.2 (0 ⊔ t) = z.val.2 t
      rw [sup_eq_right.2 (unitInterval.nonneg')]
  map_one_left z := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change q (z.val.2 1) = empty _
      rw [z.property.2]
      exact map_empty _ _ _ _
    · ext t
      change z.val.2 (1 ⊔ t) = empty _
      rw [sup_eq_left.2 (unitInterval.le_one'), z.property.2]

lemma fib : FiberSequence (empty (origin 0)) (first 0) p (empty (pole 0)) := by
  refine ⟨⟨ContinuousMap.const _ z0, ContinuousMap.const _ (empty (origin 0)), ?_, ?_⟩, ?_, ?_⟩
  · have : (ContinuousMap.const (Fiber p (empty (pole 0))) (empty (origin 0))).comp
        (ContinuousMap.const _ z0) = ContinuousMap.id (Q (origin 0)) := by
      ext x; exact (q0 x).symm
    rw [this]
  · exact ⟨contr.symm⟩
  · intro z
    rw [q0 z]
    exact (map_empty _ _ _ _).symm
  · intro t; rfl

def phiV (x : Vectors 1) : Circle :=
  ⟨((x.val 0 : ℂ) + x.val 1 * Complex.I) ^ 2, mem_sphere_zero_iff_norm.2 (by
    have h := x.property.2
    simp [Finset.sum_range_succ] at h
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    exact h)⟩

def phi : C(RP 1, Circle) :=
  ⟨Quot.lift phiV (fun x y h => by
      apply Subtype.ext
      simp only [phiV, h 0, h 1]
      push_cast; ring), by
    refine continuous_quot_lift _ ?_
    refine Continuous.subtype_mk ?_ _
    have (j : ℕ) : Continuous fun x : Vectors 1 => x.val j :=
      (continuous_apply j).comp continuous_subtype_val
    exact ((Complex.continuous_ofReal.comp (this 0)).add
      ((Complex.continuous_ofReal.comp (this 1)).mul continuous_const)).pow 2⟩

lemma phi_origin : phi (origin 1) = 1 := by
  apply Subtype.ext
  change ((_ : ℂ) + _ * Complex.I) ^ 2 = 1
  simp

def sig : C(Q (pole 0), Circle) :=
  ⟨Quot.lift (fun a => ∏ i, phi (back (a.2.2 i))) (by
      rintro a b ⟨j, -, hl, he⟩
      refine Fintype.prod_of_injective j j.injective _ _ (fun i hi => ?_) (fun i => ?_)
      · rw [he i hi]; exact phi_origin
      · rw [hl i]), by
    refine continuous_quot_lift _ ?_
    refine continuous_sigma fun dk => ?_
    change Continuous fun a : Cubes dk.1 dk.2 × (Fin dk.2 → TopSphere 0) =>
      ∏ i, phi (back (a.2 i))
    fun_prop⟩

def one : Cubes 0 1 := ⟨fun _ _ => (0, 1), by
  refine ⟨fun _ _ => by norm_num, fun _ _ _ => rfl, fun i l h => absurd (Subsingleton.elim i l) h⟩⟩

def iota : C(RP 1, Q (origin 1)) :=
  ⟨fun x => Quot.mk _ ⟨(0, 1), one, fun _ => x⟩, by
    refine continuous_quot_mk.comp ?_
    refine (@continuous_sigmaMk (ℕ × ℕ) (fun dk => Cubes dk.1 dk.2 × (Fin dk.2 → RP 1))
      _ (0, 1)).comp ?_
    exact continuous_const.prodMk (continuous_pi fun _ => continuous_id)⟩

def loopV (t : ℝ) : Vectors 1 :=
  ⟨fun j => if j = 0 then Real.cos t else if j = 1 then Real.sin t else 0, by
    refine ⟨fun j hj => ?_, ?_⟩
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
    · simp [Finset.sum_range_succ]⟩

lemma loopV_cont : Continuous loopV := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  split_ifs <;> fun_prop

def loop (t : ℝ) : RP 1 := Quot.mk _ (loopV t)

lemma loop_pi : loop Real.pi = loop 0 := by
  refine Quot.sound fun j => ?_
  simp only [loopV]
  split_ifs <;> simp

lemma phi_loop (t : ℝ) : phi (loop t) = Circle.exp (2 * t) := by
  apply Subtype.ext
  change ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) ^ 2 = Complex.exp (_ * Complex.I)
  push_cast
  rw [← Complex.exp_mul_I, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma refl_loop (t : ℝ) : refl (loop t) = loop (-t) := by
  refine congrArg (Quot.mk _) (Subtype.ext (funext fun j => ?_))
  simp only [reflV, loopV]
  split_ifs <;> simp_all

lemma sig_can (x : RP 1) : sig (canonical 0 (iota x)) = phi x := by
  change ∏ _i : Fin 1, phi x = _
  simp

lemma sig_p (x : RP 1) : sig (p (iota x)) = phi (refl x) := by
  change ∏ _i : Fin 1, phi (refl x) = _
  simp

lemma not_hom : ¬ p.Homotopic (canonical 0) := by
  rintro ⟨H⟩
  have hl : Continuous loop := continuous_quot_mk.comp loopV_cont
  refine circ (fun z => sig (H (Set.projIcc 0 1 zero_le_one z.1, iota (loop z.2)))) ?_ ?_ ?_ ?_
  · have : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
    fun_prop
  · intro t
    have : Set.projIcc (0:ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left _
    simp only [this]
    rw [H.apply_zero, sig_p, refl_loop, phi_loop, mul_neg]
  · intro t
    have : Set.projIcc (0:ℝ) 1 zero_le_one 1 = 1 := Set.projIcc_right _
    simp only [this]
    rw [H.apply_one, sig_can, phi_loop]
  · intro s
    simp only [loop_pi]

end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471869.main) := by
  intro h
  exact OMA_Helpers.not_hom (h 0 OMA_Helpers.p OMA_Helpers.fib)

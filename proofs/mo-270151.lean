import OMAStatements.S_mo_270151
import Mathlib

-- Problem: mo-270151
-- Upstream: https://mathoverflow.net/questions/270151
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_270151
open OMA.S_mo_270151
universe u v
variable {X : Type u} {Y : Type v}

lemma ep (f : Y → ℝ) (T : X → Y) (m : Molecule X) :
    evalMol f (pushMol T m) = evalMol (fun x => f (T x)) m := by
  induction m with
  | nil => rfl
  | cons p l ih => simp [pushMol, evalMol] at ih ⊢; exact ih

lemma ea (f : X → ℝ) (m n : Molecule X) :
    evalMol f (addMol m n) = evalMol f m + evalMol f n := by
  induction m with
  | nil => simp [addMol, evalMol]
  | cons p l ih => simp [addMol, evalMol, add_assoc] at ih ⊢; exact ih

lemma en (f : X → ℝ) (m : Molecule X) :
    evalMol f (negMol m) = -evalMol f m := by
  induction m with
  | nil => simp [negMol, evalMol]
  | cons p l ih => simp only [negMol, List.map_cons, evalMol] at ih ⊢; rw [ih]; ring

lemma ez (m : Molecule X) : evalMol (fun _ => 0) m = 0 := by
  induction m <;> simp_all [evalMol]

lemma ed (f : X → ℝ) (m : Molecule X) (c : ℝ) :
    evalMol (fun x => f x / c) m = evalMol f m / c := by
  induction m with
  | nil => simp [evalMol]
  | cons p l ih => simp only [evalMol, ih]; ring

lemma radial (A : PointedMetric X) (y : X) :
    IsLip0Unit A (fun x => A.dist x y - A.dist A.base y) := by
  refine ⟨sub_self _, fun x z => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [A.dist_triangle z x y, A.dist_symm x z]
  · linarith [A.dist_triangle x z y]

lemma delta (A : PointedMetric X) (x y : X) :
    IsExactKRNorm A [(1,x),(-1,y)] (A.dist x y) := by
  constructor
  · intro f h
    simpa [evalMol, sub_eq_add_neg] using h.2 x y
  · intro k h
    have e := h _ (radial A y)
    simp only [evalMol, A.dist_self, one_mul, neg_mul, add_zero] at e
    exact le_trans (by linarith) ((le_abs_self _).trans e)

lemma transfer {A : PointedMetric X} {B : PointedMetric Y}
    (T : X → Y) (hb : T A.base = B.base)
    (ht : ∀ x y, B.dist (T x) (T y) ≤ A.dist x y)
    {m : Molecule X} {k : ℝ} (h : KRBound A m k) : KRBound B (pushMol T m) k := by
  intro f hf
  rw [ep]
  exact h _ ⟨by simpa only [hb] using hf.1, fun x y => (hf.2 _ _).trans (ht x y)⟩

lemma left (A : PointedMetric X) (B : PointedMetric Y) (m : Molecule X) (k : ℝ) :
    KRBound A m k ↔ KRBound (prodMaxMetric A B) (pushMol (incl₁ B) m) k := by
  constructor
  · apply transfer (A := A) (B := prodMaxMetric A B) (incl₁ B) rfl
    intro x y
    simp [prodMaxMetric, incl₁, B.dist_self, A.dist_nonneg]
  · intro h f hf
    have e := h (fun p => f p.1) ⟨hf.1, fun p q => (hf.2 _ _).trans (le_max_left _ _)⟩
    rw [ep] at e
    exact e

lemma right (A : PointedMetric X) (B : PointedMetric Y) (m : Molecule Y) (k : ℝ) :
    KRBound B m k ↔ KRBound (prodMaxMetric A B) (pushMol (incl₂ A) m) k := by
  constructor
  · apply transfer (A := B) (B := prodMaxMetric A B) (incl₂ A) rfl
    intro x y
    simp [prodMaxMetric, incl₂, A.dist_self, B.dist_nonneg]
  · intro h f hf
    have e := h (fun p => f p.2) ⟨hf.1, fun p q => (hf.2 _ _).trans (le_max_right _ _)⟩
    rw [ep] at e
    exact e

end OMA.Aux_mo_270151
open OMA.S_mo_270151 OMA.Aux_mo_270151

theorem OMA.solution : type_of% @OMA.S_mo_270151.main := by
  refine ⟨fun _ => delta, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y A B T c hc hb ht m k h f hf
    rw [ep]
    rcases hc.eq_or_lt with rfl | hp
    · have e : (fun x => f (T x)) = fun _ => 0 := by
        funext x
        have a := (hf.2 (T x) (T A.base)).trans (ht x A.base)
        simpa [hb, hf.1] using a
      rw [e, ez, abs_zero, zero_mul]
    · have a := h (fun x => f (T x) / c) (by
        refine ⟨by simp [hb, hf.1], fun x y => ?_⟩
        rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
        exact (hf.2 _ _).trans (ht x y))
      rw [ed (fun x => f (T x)), abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm] at a
      exact a
  · intro X Y A B M
    refine ⟨left A B, right A B, ?_, ?_, ?_⟩
    · intro m
      simp [pushMol, Function.comp_def, incl₁]
    · intro m k h
      exact (left A B _ _).mp (transfer Prod.fst rfl (fun _ _ => le_max_left _ _) h)
    · intro m k h
      exact (right A B _ _).mp (transfer Prod.snd rfl (fun _ _ => le_max_right _ _) h)
  · intro X Y A B m n a b M J
    constructor
    · intro hm hn f hf
      unfold J
      rw [ea]
      exact (abs_add_le _ _).trans (add_le_add ((left A B m a).mp hm f hf)
        ((right A B n b).mp hn f hf))
    · intro k h f g hf hg
      have u := h (fun p => f p.1) ⟨hf.1, fun p q => (hf.2 _ _).trans (le_max_left _ _)⟩
      have v := h (fun p => g p.2) ⟨hg.1, fun p q => (hg.2 _ _).trans (le_max_right _ _)⟩
      simp only [J, ea, ep, incl₁, incl₂, hf.1, hg.1, ez, add_zero, zero_add] at u v
      linarith
  · intro M
    have d : M.dist (true,false) (false,true) = 1 := by
      simp [M, prodMaxMetric, twoPointMetric]
    constructor
    · have e := delta M (true,false) (false,true)
      rw [d] at e
      exact e
    · constructor
      · intro f hf
        have u := hf.2 (true,false) M.base
        have v := hf.2 (false,true) M.base
        rw [hf.1, sub_zero] at u v
        have w := (abs_add_le _ _).trans (add_le_add u v)
        norm_num [M, prodMaxMetric, twoPointMetric, addMol, pushMol, incl₁, incl₂, evalMol] at w ⊢
        exact w
      · intro k h
        have w := h _ (radial M M.base)
        norm_num [M, prodMaxMetric, twoPointMetric, addMol, pushMol, incl₁, incl₂, evalMol] at w
        exact w
  · intro X Y A B x y m n k M s h
    let f := fun p : X × Y => min (A.dist p.1 A.base) (B.dist p.2 B.base)
    have step (p q : X × Y) : f p - f q ≤ M.dist p q := by
      rw [sub_le_iff_le_add]
      unfold f
      rw [add_min]
      exact le_min
        ((min_le_left _ _).trans ((A.dist_triangle _ q.1 _).trans
          (add_le_add (le_max_left _ _) le_rfl)))
        ((min_le_right _ _).trans ((B.dist_triangle _ q.2 _).trans
          (add_le_add (le_max_right _ _) le_rfl)))
    have hf : IsLip0Unit M f := by
      refine ⟨by simp [f, M, prodMaxMetric, A.dist_self, B.dist_self], fun p q =>
        abs_le.mpr ⟨?_, step p q⟩⟩
      linarith [step q p, M.dist_symm p q]
    have w := h f hf
    have u : (fun z : X => f (incl₁ B z)) = fun _ => 0 := by
      funext z
      simp [f, incl₁, B.dist_self, min_eq_right (A.dist_nonneg z A.base)]
    have v : (fun z : Y => f (incl₂ A z)) = fun _ => 0 := by
      funext z
      simp [f, incl₂, A.dist_self, min_eq_left (B.dist_nonneg z B.base)]
    rw [ea, en] at w
    unfold s at w
    rw [ea, ep, ep, u, v, ez, ez] at w
    simp only [evalMol, one_mul, add_zero, neg_zero] at w
    exact (le_abs_self _).trans w

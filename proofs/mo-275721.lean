import OMAStatements.S_mo_275721
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w1c
open OMA.S_mo_275721

theorem agree (D : ChartData) (hT : FrameTest D) (i j : D.I) (W : D.O)
    (k : D.sub W (D.chart i)) (k' : D.sub W (D.chart j)) (y : D.E W) :
    D.eval i k y = D.eval j k' y := by
  refine D.spans i W k (fun y => D.eval i k y = D.eval j k' y) ?_ ?_ ?_ ?_ y
  · rw [D.evalZero, D.evalZero]
  · intro b
    have c : D.sub W (D.cut (D.chart i) j) := D.both k k'
    have e : D.pull k (D.frame i b) =
        D.pull c (D.pull (D.left (D.chart i) j) (D.frame i b)) := by
      rw [D.pullComp]
    rw [e, ← D.natural i c (D.left (D.chart i) j), ← D.natural j c (D.right (D.chart i) j)]
    have := hT i j b
    simp only at this
    rw [this]
  · intro x y hx hy
    rw [D.evalAdd, D.evalAdd, hx, hy]
  · intro a x hx
    rw [D.evalSmul, D.evalSmul, hx]

theorem compat (D : ChartData) (hT : FrameTest D) (V : D.O) (x : D.E V) :
    ∀ i j W (hi : D.sub W (D.cut V i)) (hj : D.sub W (D.cut V j)),
      D.res hi (D.eval i (D.right V i) (D.pull (D.left V i) x)) =
        D.res hj (D.eval j (D.right V j) (D.pull (D.left V j) x)) := by
  intro i j W hi hj
  rw [D.natural, D.natural, D.pullComp, D.pullComp]
  exact agree D hT i j W _ _ _

noncomputable def ff (D : ChartData) (hT : FrameTest D) (V : D.O) (x : D.E V) : D.R V :=
  Classical.choose (D.glue V (fun i => D.eval i (D.right V i) (D.pull (D.left V i) x))
    (compat D hT V x))

theorem ff_spec (D : ChartData) (hT : FrameTest D) (V : D.O) (x : D.E V) (i : D.I) :
    D.res (D.left V i) (ff D hT V x) = D.eval i (D.right V i) (D.pull (D.left V i) x) :=
  Classical.choose_spec (D.glue V (fun i => D.eval i (D.right V i) (D.pull (D.left V i) x))
    (compat D hT V x)) i

theorem fres (D : ChartData) (hT : FrameTest D) (V W : D.O) (x : D.E V) (j : D.I)
    (k : D.sub W V) (k' : D.sub W (D.chart j)) :
    D.res k (ff D hT V x) = D.eval j k' (D.pull k x) := by
  have c : D.sub W (D.cut V j) := D.both k k'
  have e : D.res k (ff D hT V x) = D.res c (D.res (D.left V j) (ff D hT V x)) := by
    rw [D.resComp]
  rw [e, ff_spec, D.natural, D.pullComp]

theorem ext_eq (D : ChartData) (f g : ∀ V, D.E V → D.R V) (hf : ExtendsEval D f)
    (hg : ExtendsEval D g) : g = f := by
  funext V x
  apply D.separated
  intro j
  rw [hf.2.1, hg.2.1, hf.1 j _ (D.right V j), hg.1 j _ (D.right V j)]

theorem ff_ext (D : ChartData) (hT : FrameTest D) : ExtendsEval D (ff D hT) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i V h x
    have := fres D hT V V x i (D.refl V) h
    rw [D.resId, D.pullId] at this
    exact this
  · intro W V h x
    apply D.separated
    intro j
    rw [D.resComp, fres D hT V _ x j _ (D.right W j), ff_spec, D.pullComp]
  · intro V x y
    apply D.separated
    intro j
    rw [ff_spec, D.resPlus, ff_spec, ff_spec, D.pullAdd, D.evalAdd]
  · intro V a x
    apply D.separated
    intro j
    rw [ff_spec, D.resMul, ff_spec, D.pullSmul, D.evalSmul]

end OMA.X241w1c

open OMA.S_mo_275721 OMA.X241w1c in
theorem OMA.solution : type_of% @OMA.S_mo_275721.main := by
  intro D
  refine ⟨⟨fun hT => ⟨ff D hT, ff_ext D hT, fun g hg => ext_eq D _ g (ff_ext D hT) hg⟩, ?_⟩, ?_⟩
  · rintro ⟨f, hf, -⟩ i j b
    simp only
    rw [← hf.1 i _ (D.left (D.chart i) j), ← hf.1 j _ (D.right (D.chart i) j)]
  · intro hone f hf V a i
    obtain ⟨x0, hx0⟩ := hone i (D.cut V i) (D.right V i)
    refine ⟨D.smul (D.res (D.left V i) a) x0, ?_⟩
    rw [hf.2.2.2, hf.1 i _ (D.right V i), hx0, D.mulOne]

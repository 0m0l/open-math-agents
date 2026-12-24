import OMAStatements.S_mo_277153

open OMA.S_mo_277153
open OMA.S_mo_277153.CherryTree
open scoped BigOperators

namespace OMA.P_mo_277153

universe u
abbrev X := ULift.{u} ℝ

def edge (t : Interval) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t.val * p.2, (1 - t.val) * p.2)

def val : CherryTree X Interval → ℝ × ℝ
  | .cherry x => (x.down + 1, 0)
  | .vertex l c =>
    (∑ i, (edge (l i) (val (c i))).1, ∏ i, (edge (l i) (val (c i))).2)

def out (T : CherryTree X Interval) : X := ULift.up ((val T).1 + (val T).2 - 1)

def branch (p : Interval × CherryTree X Interval) : ℝ × ℝ :=
  edge p.1 (val p.2)

lemma node_val (l : List (Interval × CherryTree X Interval)) :
    val (node l) = ((l.map (fun p => (branch p).1)).sum,
      (l.map (fun p => (branch p).2)).prod) := by
  rw [node, val]
  congr 1
  · rw [← List.sum_ofFn]
    apply congrArg List.sum
    change List.ofFn (fun i => (branch (l.get i)).1) = _
    rw [List.ofFn_comp' l.get (fun p => (branch p).1), List.ofFn_get]
  · rw [← List.prod_ofFn]
    apply congrArg List.prod
    change List.ofFn (fun i => (branch (l.get i)).2) = _
    rw [List.ofFn_comp' l.get (fun p => (branch p).2), List.ofFn_get]

@[simp] lemma edge_zero (p : ℝ × ℝ) : edge 0 p = p := by
  rcases p with ⟨a,b⟩
  simp [edge]

lemma edge_join (s t : Interval) (p : ℝ × ℝ) :
    edge s (edge t p) = edge (joinLength s t) p := by
  apply Prod.ext <;> simp [edge, joinLength] <;> ring

lemma edge_cherry (s : Interval) (x : X) :
    edge s (val (cherry x)) = (x.down + 1, 0) := by
  simp [edge, val]

lemma edge_cut (T : CherryTree X Interval) :
    edge 1 (val T) = edge 1 (val (cherry (out T))) := by
  apply Prod.ext <;> simp [edge, val, out]

lemma replace_branch (b a : List (Interval × CherryTree X Interval))
    (p q : Interval × CherryTree X Interval) (h : branch p = branch q) :
    val (node (b ++ p :: a)) = val (node (b ++ q :: a)) := by
  simp [node_val, h]

lemma move_val {T T' : CherryTree X Interval} (h : TreeMove out T T') :
    val T = val T' := by
  induction h with
  | contract b a l =>
    apply Prod.ext <;>
      simp [node_val, branch, add_assoc, mul_assoc]
  | removeUnary b a s t T =>
    apply replace_branch
    simp [branch, node_val, edge_join]
  | twig b a s x =>
    apply replace_branch
    simp [branch, edge_cherry]
  | cut b a T =>
    apply replace_branch
    exact edge_cut T
  | withinBranch b a s h ih =>
    apply replace_branch
    simp [branch, ih]

lemma cont_val {P : Type u} [TopologicalSpace P]
    (T : CherryTree C(P, X.{u}) C(P, Interval)) :
    Continuous (fun p : P => val (T.mapLabels (fun x => x p) (fun t => t p))) := by
  induction T with
  | cherry x =>
    exact ((continuous_uliftDown.comp x.continuous).add continuous_const).prodMk continuous_const
  | @vertex n l c ih =>
    have hl (i : Fin n) : Continuous (fun p : P => (l i p).val) :=
      continuous_subtype_val.comp (l i).continuous
    have h₁ (i : Fin n) : Continuous (fun p : P =>
        (edge (l i p) (val ((c i).mapLabels (fun x => x p) (fun t => t p)))).1) := by
      exact (continuous_fst.comp (ih i)).add ((hl i).mul (continuous_snd.comp (ih i)))
    have h₂ (i : Fin n) : Continuous (fun p : P =>
        (edge (l i p) (val ((c i).mapLabels (fun x => x p) (fun t => t p)))).2) := by
      exact (continuous_const.sub (hl i)).mul (continuous_snd.comp (ih i))
    exact (continuous_finsetSum _ (fun i _ => h₁ i)).prodMk
      (continuous_finsetProd _ (fun i _ => h₂ i))

def counter : WUSpace X.{u} where
  eval := out
  eval_cherry x := by simp [out, val]
  eval_unary_root s T := by
    apply ULift.down_injective
    simp [out, node_val, branch, edge]
    ring
  eval_move h := by
    simp only [out, move_val h]
  continuous_eval P _ _ _ T := by
    exact continuous_uliftUp.comp (((continuous_fst.comp (cont_val T)).add
      (continuous_snd.comp (cont_val T))).sub continuous_const)

end OMA.P_mo_277153

open OMA.P_mo_277153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277153.main) := by
  intro h
  have hh := (h X counter 1).1
  change out (leftUnitTree 1 (out stump)) = out stump at hh
  have hh' := congrArg ULift.down hh
  norm_num [leftUnitTree, stump, out, node_val, branch, edge, val] at hh'

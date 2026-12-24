import OMAReductions.R_mo_382335_R1
import Mathlib

-- Credit: @queelius

namespace OMA.Proof_mo_382335_R1_H1

open OMA.S_mo_382335

private def updEdge (A : Nat → Nat → Bool) (i j : Nat) (a b : Bool) : Nat → Nat → Bool :=
  fun u v =>
    if u == i && v == j then a
    else if u == j && v == i then b
    else A u v

private def signedAssignments : List (Nat × Nat) → List ((Nat → Nat → Bool) × Int)
  | [] => [(fun _ _ => false, 1)]
  | (i, j) :: rest =>
    (signedAssignments rest).flatMap fun p =>
      [(updEdge p.1 i j false true, p.2), (updEdge p.1 i j true false, -p.2)]

private def ValidEdges : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: rest => i ≠ j ∧ (i, j) ∉ rest ∧ (j, i) ∉ rest ∧ ValidEdges rest

private lemma updEdge_ne (A : Nat → Nat → Bool) (i j u v : Nat) (a b : Bool)
    (h1 : (u, v) ≠ (i, j)) (h2 : (u, v) ≠ (j, i)) :
    updEdge A i j a b u v = A u v := by
  have h1' : (u == i && v == j) = false := by
    cases hu : (u == i) <;> cases hv : (v == j) <;> simp_all
  have h2' : (u == j && v == i) = false := by
    cases hu : (u == j) <;> cases hv : (v == i) <;> simp_all
  simp [updEdge, h1', h2']

private lemma omegaProd_updEdge (rest : List (Nat × Nat)) (A : Nat → Nat → Bool)
    (i j : Nat) (a b : Bool) (h1 : (i, j) ∉ rest) (h2 : (j, i) ∉ rest) :
    omegaProd rest (updEdge A i j a b) = omegaProd rest A := by
  unfold omegaProd
  congr 1
  apply List.map_congr_left
  intro e he
  have he1 : (e.1, e.2) ≠ (i, j) := by
    intro h
    apply h1
    rw [← h]
    exact he
  have he2 : (e.1, e.2) ≠ (j, i) := by
    intro h
    apply h2
    rw [← h]
    exact he
  have he3 : (e.2, e.1) ≠ (i, j) := by
    intro h
    apply h2
    have : e = (j, i) := by cases e; simp_all
    rw [← this]
    exact he
  have he4 : (e.2, e.1) ≠ (j, i) := by
    intro h
    apply h1
    have : e = (i, j) := by cases e; simp_all
    rw [← this]
    exact he
  rw [updEdge_ne A i j e.1 e.2 a b he1 he2, updEdge_ne A i j e.2 e.1 a b he3 he4]

private lemma omegaProd_cons_updEdge (rest : List (Nat × Nat)) (A : Nat → Nat → Bool)
    (i j : Nat) (a b : Bool) (hij : i ≠ j) (h1 : (i, j) ∉ rest) (h2 : (j, i) ∉ rest) :
    omegaProd ((i, j) :: rest) (updEdge A i j a b) = omegaForm a b * omegaProd rest A := by
  have hji : (j == i) = false := beq_false_of_ne hij.symm
  have h_ij : updEdge A i j a b i j = a := by simp [updEdge]
  have h_ji : updEdge A i j a b j i = b := by simp [updEdge, hji]
  have hrest := omegaProd_updEdge rest A i j a b h1 h2
  change omegaForm (updEdge A i j a b i j) (updEdge A i j a b j i) *
      omegaProd rest (updEdge A i j a b) = _
  rw [h_ij, h_ji, hrest]

private lemma list_sum_flatMap {α : Type} (l : List α) (g : α → List Int) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_allEdgeAssignments_eq_signed :
    ∀ (edges : List (Nat × Nat)), ValidEdges edges →
    ∀ (f : (Nat → Nat → Bool) → Int),
      ((allEdgeAssignments edges).map fun A => omegaProd edges A * f A).sum =
      ((signedAssignments edges).map fun p => p.2 * f p.1).sum
  | [], _, f => by
    simp [allEdgeAssignments, signedAssignments, omegaProd]
  | (i, j) :: rest, ⟨hij, h1, h2, hrest⟩, f => by
    have step1 :
        ((allEdgeAssignments ((i, j) :: rest)).map fun A => omegaProd ((i, j) :: rest) A * f A).sum =
        ((allEdgeAssignments rest).map fun A =>
          omegaProd rest A * (f (updEdge A i j false true) - f (updEdge A i j true false))).sum := by
      simp only [allEdgeAssignments, List.map_flatMap, list_sum_flatMap, List.map_map]
      congr 1
      apply List.map_congr_left
      intro A _
      have e00 := omegaProd_cons_updEdge rest A i j false false hij h1 h2
      have e01 := omegaProd_cons_updEdge rest A i j false true hij h1 h2
      have e10 := omegaProd_cons_updEdge rest A i j true false hij h1 h2
      have e11 := omegaProd_cons_updEdge rest A i j true true hij h1 h2
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change omegaProd ((i, j) :: rest) (updEdge A i j false false) * f (updEdge A i j false false) +
          (omegaProd ((i, j) :: rest) (updEdge A i j false true) * f (updEdge A i j false true) +
          (omegaProd ((i, j) :: rest) (updEdge A i j true false) * f (updEdge A i j true false) +
          (omegaProd ((i, j) :: rest) (updEdge A i j true true) * f (updEdge A i j true true) + 0))) = _
      rw [e00, e01, e10, e11]
      simp only [omegaForm]
      ring
    rw [step1]
    rw [sum_allEdgeAssignments_eq_signed rest hrest (fun A => f (updEdge A i j false true) - f (updEdge A i j true false))]
    simp only [signedAssignments, List.map_flatMap, list_sum_flatMap, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    congr 1
    apply List.map_congr_left
    intro p _
    ring

private def vtx1 (xa : Int) (ba : Bool) : Int :=
  if ba then xa else 1

private def vtx2 (xa xb : Int) (ba bb : Bool) : Int :=
  match ba, bb with
  | false, false => 2
  | true, false => xa + xb
  | false, true => xa + xb
  | true, true => 2 * xa * xb

private def vtx3 (xa xb xc : Int) (ba bb bc : Bool) : Int :=
  match ba, bb, bc with
  | false, false, false => 6
  | true, false, false => 2 * (xa + xb + xc)
  | false, true, false => 2 * (xa + xb + xc)
  | false, false, true => 2 * (xa + xb + xc)
  | true, true, false => 2 * (xa * xb + xa * xc + xb * xc)
  | true, false, true => 2 * (xa * xb + xa * xc + xb * xc)
  | false, true, true => 2 * (xa * xb + xa * xc + xb * xc)
  | true, true, true => 6 * xa * xb * xc

private lemma vertexTensor_one (edges : List (Nat × Nat)) (x : Nat → Int) (A : Nat → Nat → Bool)
    (v a : Nat) (h : neighbors edges v = [a]) :
    vertexTensorHom edges (fun _ => 1) x A v = vtx1 (x a) (A v a) := by
  unfold vertexTensorHom
  rw [h]
  cases h1 : A v a <;> simp [perms, insertEverywhere, spinorHom, vtx1, h1]

private lemma vertexTensor_two (edges : List (Nat × Nat)) (x : Nat → Int) (A : Nat → Nat → Bool)
    (v a b : Nat) (h : neighbors edges v = [a, b]) :
    vertexTensorHom edges (fun _ => 1) x A v = vtx2 (x a) (x b) (A v a) (A v b) := by
  unfold vertexTensorHom
  rw [h]
  cases h1 : A v a <;> cases h2 : A v b <;> simp [perms, insertEverywhere, spinorHom, vtx2, h1, h2] <;> ring

private lemma vertexTensor_three (edges : List (Nat × Nat)) (x : Nat → Int) (A : Nat → Nat → Bool)
    (v a b c : Nat) (h : neighbors edges v = [a, b, c]) :
    vertexTensorHom edges (fun _ => 1) x A v = vtx3 (x a) (x b) (x c) (A v a) (A v b) (A v c) := by
  unfold vertexTensorHom
  rw [h]
  cases h1 : A v a <;> cases h2 : A v b <;> cases h3 : A v c <;>
    simp [perms, insertEverywhere, spinorHom, vtx3, h1, h2, h3] <;> ring

private lemma k3_edges_eq : completeEdges 3 = [(0, 1), (0, 2), (1, 2)] := by decide
private lemma k4_edges_eq : completeEdges 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide

private lemma k3_id (x0 x1 x2 : Int) :
    spinorIG 3 (completeEdges 3) (vec3 x0 x1 x2) =
      4 * (x0 - x1) * (x0 - x2) * (x1 - x2) := by
  rw [spinorIG, spinorIGHom, k3_edges_eq]
  have hv : ValidEdges [(0, 1), (0, 2), (1, 2)] := by simp [ValidEdges]
  rw [sum_allEdgeAssignments_eq_signed _ hv]
  have hf : ∀ A, fullTensorHom 3 [(0, 1), (0, 2), (1, 2)] (fun _ => 1) (vec3 x0 x1 x2) A =
      vtx2 x1 x2 (A 0 1) (A 0 2) * vtx2 x0 x2 (A 1 0) (A 1 2) * vtx2 x0 x1 (A 2 0) (A 2 1) := by
    intro A
    have h0 : neighbors [(0, 1), (0, 2), (1, 2)] 0 = [1, 2] := by decide
    have h1 : neighbors [(0, 1), (0, 2), (1, 2)] 1 = [0, 2] := by decide
    have h2 : neighbors [(0, 1), (0, 2), (1, 2)] 2 = [0, 1] := by decide
    have r3 : List.range 3 = [0, 1, 2] := by decide
    simp only [fullTensorHom, r3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [vertexTensor_two _ _ _ 0 1 2 h0, vertexTensor_two _ _ _ 1 0 2 h1, vertexTensor_two _ _ _ 2 0 1 h2]
    simp only [vec3]
    ring
  simp only [hf, signedAssignments, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    updEdge, vtx2]
  simp only [beq_self_eq_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
  ring

private lemma p3_id (x0 x1 x2 : Int) :
    spinorIG 3 [(0, 1), (0, 2)] (vec3 x0 x1 x2) =
      2 * (x0 - x1) * (x0 - x2) := by
  rw [spinorIG, spinorIGHom]
  have hv : ValidEdges [(0, 1), (0, 2)] := by simp [ValidEdges]
  rw [sum_allEdgeAssignments_eq_signed _ hv]
  have hf : ∀ A, fullTensorHom 3 [(0, 1), (0, 2)] (fun _ => 1) (vec3 x0 x1 x2) A =
      vtx2 x1 x2 (A 0 1) (A 0 2) * vtx1 x0 (A 1 0) * vtx1 x0 (A 2 0) := by
    intro A
    have h0 : neighbors [(0, 1), (0, 2)] 0 = [1, 2] := by decide
    have h1 : neighbors [(0, 1), (0, 2)] 1 = [0] := by decide
    have h2 : neighbors [(0, 1), (0, 2)] 2 = [0] := by decide
    have r3 : List.range 3 = [0, 1, 2] := by decide
    simp only [fullTensorHom, r3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [vertexTensor_two _ _ _ 0 1 2 h0, vertexTensor_one _ _ _ 1 0 h1, vertexTensor_one _ _ _ 2 0 h2]
    simp only [vec3]
    ring
  simp only [hf, signedAssignments, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    updEdge, vtx2, vtx1]
  simp only [beq_self_eq_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
  ring

private lemma k22_id (x0 x1 x2 x3 : Int) :
    spinorIG 4 [(0, 2), (0, 3), (1, 2), (1, 3)] (vec4 x0 x1 x2 x3) =
      16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
      2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
      16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
      40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
      16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
      2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
      16 * x2 ^ 2 * x3 ^ 2 := by
  rw [spinorIG, spinorIGHom]
  have hv : ValidEdges [(0, 2), (0, 3), (1, 2), (1, 3)] := by simp [ValidEdges]
  rw [sum_allEdgeAssignments_eq_signed _ hv]
  have hf : ∀ A, fullTensorHom 4 [(0, 2), (0, 3), (1, 2), (1, 3)] (fun _ => 1) (vec4 x0 x1 x2 x3) A =
      vtx2 x2 x3 (A 0 2) (A 0 3) * vtx2 x2 x3 (A 1 2) (A 1 3) *
      vtx2 x0 x1 (A 2 0) (A 2 1) * vtx2 x0 x1 (A 3 0) (A 3 1) := by
    intro A
    have h0 : neighbors [(0, 2), (0, 3), (1, 2), (1, 3)] 0 = [2, 3] := by decide
    have h1 : neighbors [(0, 2), (0, 3), (1, 2), (1, 3)] 1 = [2, 3] := by decide
    have h2 : neighbors [(0, 2), (0, 3), (1, 2), (1, 3)] 2 = [0, 1] := by decide
    have h3 : neighbors [(0, 2), (0, 3), (1, 2), (1, 3)] 3 = [0, 1] := by decide
    have r4 : List.range 4 = [0, 1, 2, 3] := by decide
    simp only [fullTensorHom, r4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [vertexTensor_two _ _ _ 0 2 3 h0, vertexTensor_two _ _ _ 1 2 3 h1,
      vertexTensor_two _ _ _ 2 0 1 h2, vertexTensor_two _ _ _ 3 0 1 h3]
    simp only [vec4]
    ring
  simp only [hf, signedAssignments, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    updEdge, vtx2]
  simp only [beq_self_eq_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
  ring

private lemma k4_id (x0 x1 x2 x3 : Int) :
    spinorIG 4 (completeEdges 4) (vec4 x0 x1 x2 x3) =
      144 * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x1 - x2) * (x1 - x3) * (x2 - x3) := by
  rw [spinorIG, spinorIGHom, k4_edges_eq]
  have hv : ValidEdges [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by simp [ValidEdges]
  rw [sum_allEdgeAssignments_eq_signed _ hv]
  have hf : ∀ A, fullTensorHom 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (fun _ => 1)
      (vec4 x0 x1 x2 x3) A =
      vtx3 x1 x2 x3 (A 0 1) (A 0 2) (A 0 3) * vtx3 x0 x2 x3 (A 1 0) (A 1 2) (A 1 3) *
      vtx3 x0 x1 x3 (A 2 0) (A 2 1) (A 2 3) * vtx3 x0 x1 x2 (A 3 0) (A 3 1) (A 3 2) := by
    intro A
    have h0 : neighbors [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 0 = [1, 2, 3] := by decide
    have h1 : neighbors [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 1 = [0, 2, 3] := by decide
    have h2 : neighbors [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 2 = [0, 1, 3] := by decide
    have h3 : neighbors [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 3 = [0, 1, 2] := by decide
    have r4 : List.range 4 = [0, 1, 2, 3] := by decide
    simp only [fullTensorHom, r4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [vertexTensor_three _ _ _ 0 1 2 3 h0, vertexTensor_three _ _ _ 1 0 2 3 h1,
      vertexTensor_three _ _ _ 2 0 1 3 h2, vertexTensor_three _ _ _ 3 0 1 2 h3]
    simp only [vec4]
    ring
  simp only [hf, signedAssignments, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    updEdge]
  simp only [beq_self_eq_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
  simp only [vtx3]
  ring

end OMA.Proof_mo_382335_R1_H1

theorem OMA.solution : OMA.R_mo_382335_R1.H1 := by
  refine ⟨fun x0 x1 x2 => ⟨OMA.Proof_mo_382335_R1_H1.k3_id x0 x1 x2,
    OMA.Proof_mo_382335_R1_H1.p3_id x0 x1 x2⟩,
    fun x0 x1 x2 x3 => ⟨OMA.Proof_mo_382335_R1_H1.k4_id x0 x1 x2 x3,
    OMA.Proof_mo_382335_R1_H1.k22_id x0 x1 x2 x3⟩⟩

import OMAStatements.S_mo_273297
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace OMA.P_mo_273297

open OMA.S_mo_273297

/-! ### Part 1: James reduced product `J(X, e)` -/

private theorem jamesReduce_append {X : PointedSpace} (a b : JamesRaw X) :
    jamesReduce X (jamesRawAppend a b) = jamesReduce X a ++ jamesReduce X b := by
  unfold jamesReduce jamesRawAppend
  classical
  rw [List.ofFn_fin_append, List.filter_append]

private theorem jamesMul_assoc (X : PointedSpace) (a b c : (JamesSpace X).carrier) :
    jamesMul X (jamesMul X a b) c = jamesMul X a (jamesMul X b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change jamesReduce X (jamesRawAppend (jamesRawAppend x y) z) =
    jamesReduce X (jamesRawAppend x (jamesRawAppend y z))
  rw [jamesReduce_append, jamesReduce_append, jamesReduce_append, jamesReduce_append,
    List.append_assoc]

private theorem jamesMul_one_left (X : PointedSpace) (a : (JamesSpace X).carrier) :
    jamesMul X (jamesOne X) a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change jamesReduce X (jamesRawAppend ⟨0, Fin.elim0⟩ x) = jamesReduce X x
  rw [jamesReduce_append]
  have h0 : jamesReduce X ⟨0, Fin.elim0⟩ = [] := by
    unfold jamesReduce
    classical
    simp
  rw [h0, List.nil_append]

private theorem jamesMul_one_right (X : PointedSpace) (a : (JamesSpace X).carrier) :
    jamesMul X a (jamesOne X) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change jamesReduce X (jamesRawAppend x ⟨0, Fin.elim0⟩) = jamesReduce X x
  rw [jamesReduce_append]
  have h0 : jamesReduce X ⟨0, Fin.elim0⟩ = [] := by
    unfold jamesReduce
    classical
    simp
  rw [h0, List.append_nil]

private theorem jamesIncl_pt (X : PointedSpace) :
    jamesIncl X X.pt = jamesOne X := by
  refine Quotient.sound ?_
  change jamesReduce X ⟨1, fun _ => X.pt⟩ = jamesReduce X ⟨0, Fin.elim0⟩
  unfold jamesReduce
  classical
  simp

private theorem list_map_prod_filter_ne_pt {X : PointedSpace} {M : Type} [Monoid M]
    (f : X.carrier → M) (hf : f X.pt = 1) (l : List X.carrier) :
    (l.map f).prod = (by classical exact ((l.filter (fun x => decide (x ≠ X.pt))).map f).prod) := by
  classical
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = X.pt
    · subst hx
      simp [hf, ih]
    · simp [hx, ih]

private theorem continuous_list_ofFn_prod {α M : Type}
    [TopologicalSpace α] [TopologicalSpace M] [Monoid M] [ContinuousMul M] (f : C(α, M)) :
    ∀ n : ℕ, Continuous (fun v : Fin n → α => (List.ofFn (fun i => f (v i))).prod)
  | 0 => by
    simpa using (continuous_const : Continuous fun _ : Fin 0 → α => (1 : M))
  | n + 1 => by
    have hEq : (fun v : Fin (n + 1) → α => (List.ofFn (fun i => f (v i))).prod) =
        fun v => f (v 0) * (List.ofFn (fun i : Fin n => f (v i.succ))).prod := by
      funext v
      rw [List.ofFn_succ, List.prod_cons]
    rw [hEq]
    exact (f.continuous.comp (continuous_apply 0)).mul
      ((continuous_list_ofFn_prod f n).comp (continuous_pi fun i => continuous_apply i.succ))

private theorem james_cons_eq_mul {X : PointedSpace} {n : ℕ} (v : Fin (n + 1) → X.carrier) :
    (Quotient.mk (jamesSetoid X) ⟨n + 1, v⟩ : (JamesSpace X).carrier) =
      jamesMul X (jamesIncl X (v 0))
        (Quotient.mk (jamesSetoid X) ⟨n, fun i => v i.succ⟩) := by
  refine Quotient.sound ?_
  change jamesReduce X ⟨n + 1, v⟩ =
    jamesReduce X (jamesRawAppend ⟨1, fun _ => v 0⟩ ⟨n, fun i => v i.succ⟩)
  rw [jamesReduce_append]
  unfold jamesReduce
  classical
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.filter_cons, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp

private theorem james_universal (X : PointedSpace) (M : Type)
    [TopologicalSpace M] [Monoid M] [ContinuousMul M]
    (f : C(X.carrier, M)) (hf : f X.pt = 1) :
    ∃! F : C((JamesSpace X).carrier, M),
      (∀ x : X.carrier, F (jamesIncl X x) = f x) ∧
      F (jamesOne X) = 1 ∧
      (∀ a b : (JamesSpace X).carrier, F (jamesMul X a b) = F a * F b) := by
  let rawProd : JamesRaw X → M := fun p => (List.ofFn (fun i => f (p.2 i))).prod
  have hraw : ∀ p : JamesRaw X, rawProd p = ((jamesReduce X p).map f).prod := by
    intro p
    have hmap : List.ofFn (fun i => f (p.2 i)) = (List.ofFn p.2).map f := by
      rw [List.map_ofFn]
      rfl
    change (List.ofFn (fun i => f (p.2 i))).prod = _
    rw [hmap]
    exact list_map_prod_filter_ne_pt f hf (List.ofFn p.2)
  let Ffun : (JamesSpace X).carrier → M :=
    Quotient.lift rawProd fun a b hab => by
      rw [hraw a, hraw b]
      exact congrArg (fun l => (l.map f).prod) hab
  have hFcont : Continuous Ffun :=
    continuous_quot_lift _ (continuous_sigma_iff.mpr fun n => continuous_list_ofFn_prod f n)
  let F : C((JamesSpace X).carrier, M) := ⟨Ffun, hFcont⟩
  have hFincl : ∀ x : X.carrier, F (jamesIncl X x) = f x := fun x => by
    change (List.ofFn (fun _ : Fin 1 => f x)).prod = f x
    simp
  have hFone : F (jamesOne X) = 1 := by
    change (List.ofFn (fun i : Fin 0 => f (Fin.elim0 i))).prod = 1
    simp
  have hFmul : ∀ a b : (JamesSpace X).carrier, F (jamesMul X a b) = F a * F b := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    change (List.ofFn (fun i => f (Fin.append x.2 y.2 i))).prod =
      (List.ofFn (fun i => f (x.2 i))).prod * (List.ofFn (fun i => f (y.2 i))).prod
    have h1 : (fun i => f (Fin.append x.2 y.2 i)) =
        Fin.append (fun i => f (x.2 i)) (fun i => f (y.2 i)) := by
      funext i
      exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
    rw [h1, List.ofFn_fin_append, List.prod_append]
  refine ⟨F, ⟨hFincl, hFone, hFmul⟩, ?_⟩
  intro G ⟨hGincl, hGone, hGmul⟩
  ext q
  refine Quotient.inductionOn q fun ⟨n, v⟩ => ?_
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    change G (jamesOne X) = F (jamesOne X)
    rw [hGone, hFone]
  | succ n ih =>
    let tail : (JamesSpace X).carrier := Quotient.mk (jamesSetoid X) ⟨n, fun i => v i.succ⟩
    have hcons : (Quotient.mk (jamesSetoid X) ⟨n + 1, v⟩ : (JamesSpace X).carrier) =
        jamesMul X (jamesIncl X (v 0)) tail := james_cons_eq_mul v
    change G (Quotient.mk (jamesSetoid X) ⟨n + 1, v⟩) =
      F (Quotient.mk (jamesSetoid X) ⟨n + 1, v⟩)
    rw [hcons, hGmul, hFmul, hGincl, hFincl, ih (fun i => v i.succ)]

/-! ### Part 2: Graev free topological group `F_G(X, e)` -/

private theorem graevEvalFree_append {X : PointedSpace} (a b : GraevRaw X) :
    graevEvalFree X (graevRawAppend a b) = graevEvalFree X a * graevEvalFree X b := by
  unfold graevEvalFree graevRawAppend
  have h1 : (fun i => graevLetterEval X (Fin.append a.2 b.2 i)) =
      Fin.append (fun i => graevLetterEval X (a.2 i)) (fun i => graevLetterEval X (b.2 i)) := by
    funext i
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  rw [h1, List.ofFn_fin_append, List.prod_append]

private theorem graevEvalFree_inv {X : PointedSpace} (p : GraevRaw X) :
    graevEvalFree X (graevRawInv p) = (graevEvalFree X p)⁻¹ := by
  rcases p with ⟨n, v⟩
  unfold graevEvalFree graevRawInv
  have hletter : ∀ l : X.carrier × Bool,
      graevLetterEval X (l.1, !l.2) = (graevLetterEval X l)⁻¹ := by
    intro ⟨x, b⟩
    unfold graevLetterEval
    classical
    split_ifs with h
    · simp
    · cases b <;> rfl
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : List.ofFn (fun i : Fin (n + 1) =>
        graevLetterEval X ((v i.rev).1, !(v i.rev).2)) =
        graevLetterEval X ((v (Fin.last n)).1, !(v (Fin.last n)).2) ::
          List.ofFn (fun i : Fin n =>
            graevLetterEval X ((v i.rev.castSucc).1, !(v i.rev.castSucc).2)) := by
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons (by simp)
        (congrArg List.ofFn (funext fun i => by simp [Fin.rev_succ]))
    have hR : List.ofFn (fun i : Fin (n + 1) => graevLetterEval X (v i)) =
        List.ofFn (fun i : Fin n => graevLetterEval X (v i.castSucc)) ++
          [graevLetterEval X (v (Fin.last n))] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    change (List.ofFn (fun i : Fin (n + 1) =>
        graevLetterEval X ((v i.rev).1, !(v i.rev).2))).prod =
      (List.ofFn (fun i : Fin (n + 1) => graevLetterEval X (v i))).prod⁻¹
    rw [hL, hR, List.prod_cons, List.prod_append, List.prod_singleton, mul_inv_rev,
      hletter, ih (fun i => v i.castSucc)]

private theorem graevMul_assoc (X : PointedSpace) (a b c : (GraevGroup X).carrier) :
    graevMul X (graevMul X a b) c = graevMul X a (graevMul X b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change graevEvalFree X (graevRawAppend (graevRawAppend x y) z) =
    graevEvalFree X (graevRawAppend x (graevRawAppend y z))
  rw [graevEvalFree_append, graevEvalFree_append, graevEvalFree_append, graevEvalFree_append,
    mul_assoc]

private theorem graevMul_one_left (X : PointedSpace) (a : (GraevGroup X).carrier) :
    graevMul X (graevOne X) a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change graevEvalFree X (graevRawAppend ⟨0, Fin.elim0⟩ x) = graevEvalFree X x
  rw [graevEvalFree_append]
  have h0 : graevEvalFree X ⟨0, Fin.elim0⟩ = 1 := by simp [graevEvalFree]
  rw [h0, one_mul]

private theorem graevMul_one_right (X : PointedSpace) (a : (GraevGroup X).carrier) :
    graevMul X a (graevOne X) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change graevEvalFree X (graevRawAppend x ⟨0, Fin.elim0⟩) = graevEvalFree X x
  rw [graevEvalFree_append]
  have h0 : graevEvalFree X ⟨0, Fin.elim0⟩ = 1 := by simp [graevEvalFree]
  rw [h0, mul_one]

private theorem graevMul_inv_left (X : PointedSpace) (a : (GraevGroup X).carrier) :
    graevMul X (graevInv X a) a = graevOne X := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change graevEvalFree X (graevRawAppend (graevRawInv x) x) = graevEvalFree X ⟨0, Fin.elim0⟩
  rw [graevEvalFree_append, graevEvalFree_inv, inv_mul_cancel]
  simp [graevEvalFree]

private theorem graevMul_inv_right (X : PointedSpace) (a : (GraevGroup X).carrier) :
    graevMul X a (graevInv X a) = graevOne X := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change graevEvalFree X (graevRawAppend x (graevRawInv x)) = graevEvalFree X ⟨0, Fin.elim0⟩
  rw [graevEvalFree_append, graevEvalFree_inv, mul_inv_cancel]
  simp [graevEvalFree]

private theorem continuous_graevInv (X : PointedSpace) :
    Continuous (graevInv X) := by
  have hraw : Continuous (fun p : Σ n : ℕ, Fin n → X.carrier × Bool =>
      Quotient.mk (graevSetoid X) (graevRawInv p)) := by
    refine continuous_sigma_iff.mpr fun n => ?_
    have hfun : Continuous (fun (v : Fin n → X.carrier × Bool) (i : Fin n) =>
        ((v i.rev).1, !(v i.rev).2)) :=
      continuous_pi fun i =>
        (continuous_fst.comp (continuous_apply i.rev)).prodMk
          ((continuous_of_discreteTopology (f := Bool.not)).comp
            (continuous_snd.comp (continuous_apply i.rev)))
    exact continuous_quotient_mk'.comp
      ((continuous_sigmaMk (σ := fun k => Fin k → X.carrier × Bool) (i := n)).comp hfun)
  exact continuous_quot_lift _ hraw

private theorem graevToFreeGroup_mul (X : PointedSpace) (a b : (GraevGroup X).carrier) :
    graevToFreeGroup X (graevMul X a b) = graevToFreeGroup X a * graevToFreeGroup X b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  exact graevEvalFree_append x y

private theorem graevToFreeGroup_bijective (X : PointedSpace) :
    Function.Bijective (graevToFreeGroup X) := by
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun x y h => Quotient.sound h) hab
  · intro w
    induction w using FreeGroup.induction_on with
    | C1 =>
      refine ⟨graevOne X, ?_⟩
      change graevEvalFree X ⟨0, Fin.elim0⟩ = 1
      simp [graevEvalFree]
    | of a =>
      refine ⟨graevIncl X a.1, ?_⟩
      change (List.ofFn (fun _ : Fin 1 => graevLetterEval X (a.1, true))).prod = FreeGroup.of a
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      unfold graevLetterEval
      classical
      rw [dif_neg a.2]
      rfl
    | inv_of a ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨graevInv X q, ?_⟩
      refine Quotient.inductionOn q (fun x hx => ?_) hq
      change graevEvalFree X (graevRawInv x) = (FreeGroup.of a)⁻¹
      change graevEvalFree X x = FreeGroup.of a at hx
      rw [graevEvalFree_inv, hx]
    | mul u v ihu ihv =>
      rcases ihu with ⟨q₁, hq₁⟩
      rcases ihv with ⟨q₂, hq₂⟩
      refine ⟨graevMul X q₁ q₂, ?_⟩
      rw [graevToFreeGroup_mul, hq₁, hq₂]

private theorem graev_cons_eq_mul {X : PointedSpace} {n : ℕ} (v : Fin (n + 1) → X.carrier × Bool) :
    (Quotient.mk (graevSetoid X) ⟨n + 1, v⟩ : (GraevGroup X).carrier) =
      graevMul X (Quotient.mk (graevSetoid X) ⟨1, fun _ => v 0⟩)
        (Quotient.mk (graevSetoid X) ⟨n, fun i => v i.succ⟩) := by
  refine Quotient.sound ?_
  change graevEvalFree X ⟨n + 1, v⟩ =
    graevEvalFree X (graevRawAppend ⟨1, fun _ => v 0⟩ ⟨n, fun i => v i.succ⟩)
  rw [graevEvalFree_append]
  unfold graevEvalFree
  simp [List.ofFn_succ]

private theorem graev_single_false_eq_inv {X : PointedSpace} (x : X.carrier) :
    (Quotient.mk (graevSetoid X) ⟨1, fun _ => (x, false)⟩ : (GraevGroup X).carrier) =
      graevInv X (graevIncl X x) := by
  refine Quotient.sound ?_
  change graevEvalFree X ⟨1, fun _ => (x, false)⟩ = graevEvalFree X (graevRawInv ⟨1, fun _ => (x, true)⟩)
  rfl

private theorem graev_universal (X : PointedSpace) (G : Type)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (f : C(X.carrier, G)) (hf : f X.pt = 1) :
    ∃! F : C((GraevGroup X).carrier, G),
      (∀ x : X.carrier, F (graevIncl X x) = f x) ∧
      F (graevOne X) = 1 ∧
      (∀ a b : (GraevGroup X).carrier, F (graevMul X a b) = F a * F b) := by
  let letterCont : C(X.carrier × Bool, G) :=
    ⟨fun l => if l.2 then f l.1 else (f l.1)⁻¹, by
      rw [continuous_iff_continuousAt]
      rintro ⟨x, b⟩
      cases b with
      | true =>
        have hopen : IsOpen ((Set.univ : Set X.carrier) ×ˢ ({true} : Set Bool)) :=
          isOpen_univ.prod (isOpen_discrete _)
        have hmem : (x, true) ∈ (Set.univ : Set X.carrier) ×ˢ ({true} : Set Bool) := ⟨trivial, rfl⟩
        have hcont : ContinuousAt (fun l : X.carrier × Bool => f l.1) (x, true) :=
          (f.continuous.comp continuous_fst).continuousAt
        refine hcont.congr ?_
        filter_upwards [hopen.mem_nhds hmem] with p hp
        have hb : p.2 = true := hp.2
        simp [hb]
      | false =>
        have hopen : IsOpen ((Set.univ : Set X.carrier) ×ˢ ({false} : Set Bool)) :=
          isOpen_univ.prod (isOpen_discrete _)
        have hmem : (x, false) ∈ (Set.univ : Set X.carrier) ×ˢ ({false} : Set Bool) := ⟨trivial, rfl⟩
        have hcont : ContinuousAt (fun l : X.carrier × Bool => (f l.1)⁻¹) (x, false) :=
          ((f.continuous.comp continuous_fst).inv).continuousAt
        refine hcont.congr ?_
        filter_upwards [hopen.mem_nhds hmem] with p hp
        have hb : p.2 = false := hp.2
        simp [hb]⟩
  let rawProd : GraevRaw X → G := fun p => (List.ofFn (fun i => letterCont (p.2 i))).prod
  let freeLift : FreeGroup {x : X.carrier // x ≠ X.pt} →* G :=
    FreeGroup.lift (fun a => f a.1)
  have hraw : ∀ p : GraevRaw X, rawProd p = freeLift (graevEvalFree X p) := by
    intro ⟨n, v⟩
    change (List.ofFn (fun i => letterCont (v i))).prod =
      freeLift (List.ofFn (fun i => graevLetterEval X (v i))).prod
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    dsimp only [Function.comp_apply, letterCont, ContinuousMap.coe_mk]
    unfold graevLetterEval
    classical
    by_cases hx : (v i).1 = X.pt
    · rw [dif_pos hx, map_one, hx, hf]
      cases (v i).2 <;> simp
    · rw [dif_neg hx]
      change (if (v i).2 = true then f (v i).1 else (f (v i).1)⁻¹) =
        FreeGroup.lift (fun a : {x : X.carrier // x ≠ X.pt} => f a.1)
          (FreeGroup.mk [(⟨(v i).1, hx⟩, (v i).2)])
      rw [FreeGroup.lift_mk]
      cases (v i).2 <;> simp
  let Ffun : (GraevGroup X).carrier → G :=
    Quotient.lift rawProd fun a b hab => by
      rw [hraw a, hraw b, hab]
  have hFcont : Continuous Ffun :=
    continuous_quot_lift _ (continuous_sigma_iff.mpr fun n => continuous_list_ofFn_prod letterCont n)
  let F : C((GraevGroup X).carrier, G) := ⟨Ffun, hFcont⟩
  have hFincl : ∀ x : X.carrier, F (graevIncl X x) = f x := fun x => by
    change (List.ofFn (fun _ : Fin 1 => letterCont (x, true))).prod = f x
    simp [letterCont]
  have hFone : F (graevOne X) = 1 := by
    change (List.ofFn (fun i : Fin 0 => letterCont (Fin.elim0 i))).prod = 1
    simp
  have hFmul : ∀ a b : (GraevGroup X).carrier, F (graevMul X a b) = F a * F b := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    change rawProd (graevRawAppend x y) = rawProd x * rawProd y
    rw [hraw, hraw, hraw, graevEvalFree_append, map_mul]
  refine ⟨F, ⟨hFincl, hFone, hFmul⟩, ?_⟩
  intro H ⟨hHincl, hHone, hHmul⟩
  have hHinv : ∀ a : (GraevGroup X).carrier, H (graevInv X a) = (H a)⁻¹ := fun a => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hHmul, graevMul_inv_left, hHone]
  have hFinv : ∀ a : (GraevGroup X).carrier, F (graevInv X a) = (F a)⁻¹ := fun a => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hFmul, graevMul_inv_left, hFone]
  ext q
  refine Quotient.inductionOn q fun ⟨n, v⟩ => ?_
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    change H (graevOne X) = F (graevOne X)
    rw [hHone, hFone]
  | succ n ih =>
    let head : (GraevGroup X).carrier := Quotient.mk (graevSetoid X) ⟨1, fun _ => v 0⟩
    let tail : (GraevGroup X).carrier := Quotient.mk (graevSetoid X) ⟨n, fun i => v i.succ⟩
    have hcons : (Quotient.mk (graevSetoid X) ⟨n + 1, v⟩ : (GraevGroup X).carrier) =
        graevMul X head tail := graev_cons_eq_mul v
    change H (Quotient.mk (graevSetoid X) ⟨n + 1, v⟩) =
      F (Quotient.mk (graevSetoid X) ⟨n + 1, v⟩)
    rw [hcons, hHmul, hFmul, ih (fun i => v i.succ)]
    congr 1
    change H (Quotient.mk (graevSetoid X) ⟨1, fun _ => v 0⟩) =
      F (Quotient.mk (graevSetoid X) ⟨1, fun _ => v 0⟩)
    rcases hv0 : v 0 with ⟨x, b⟩
    cases b with
    | true =>
      change H (graevIncl X x) = F (graevIncl X x)
      rw [hHincl, hFincl]
    | false =>
      have hsf : (Quotient.mk (graevSetoid X) ⟨1, fun _ => (x, false)⟩ : (GraevGroup X).carrier) =
          graevInv X (graevIncl X x) := graev_single_false_eq_inv x
      rw [hsf, hHinv, hFinv, hHincl, hFincl]

/-! ### Part 3: Canonical comparison `ι : J(X, e) → F_G(X, e)` -/

private theorem reduce_of_all_true {α : Type} [DecidableEq α] :
    ∀ L : List (α × Bool), (∀ p ∈ L, p.2 = true) → FreeGroup.reduce L = L
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: rest, h => by
    have htl : FreeGroup.reduce (y :: rest) = y :: rest :=
      reduce_of_all_true (y :: rest) fun p hp => h p (List.mem_cons_of_mem x hp)
    rw [FreeGroup.reduce.cons, htl]
    have hx : x.2 = true := h x List.mem_cons_self
    have hy : y.2 = true := h y (List.mem_cons_of_mem x List.mem_cons_self)
    simp [hx, hy]

private noncomputable def posToSigned (X : PointedSpace) :
    List X.carrier → List ({x : X.carrier // x ≠ X.pt} × Bool)
  | [] => []
  | x :: xs => by
    classical
    exact if h : x = X.pt then posToSigned X xs else (⟨x, h⟩, true) :: posToSigned X xs

private theorem graevEvalFree_pos_toWord (X : PointedSpace) [DecidableEq {x : X.carrier // x ≠ X.pt}]
    (p : JamesRaw X) :
    (FreeGroup.toWord (graevEvalFree X ⟨p.1, fun i => (p.2 i, true)⟩)).map (fun q => q.1.1) =
      jamesReduce X p := by
  have hprod : ∀ l : List X.carrier,
      (l.map fun x => graevLetterEval X (x, true)).prod = FreeGroup.mk (posToSigned X l) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      change graevLetterEval X (x, true) * FreeGroup.mk (posToSigned X xs) =
        FreeGroup.mk (by classical exact if h : x = X.pt then posToSigned X xs else (⟨x, h⟩, true) :: posToSigned X xs)
      classical
      by_cases hx : x = X.pt
      · rw [dif_pos hx]
        have h1 : graevLetterEval X (x, true) = 1 := by
          unfold graevLetterEval
          classical
          rw [dif_pos hx]
        rw [h1, one_mul]
      · rw [dif_neg hx]
        have h1 : graevLetterEval X (x, true) = FreeGroup.mk [(⟨x, hx⟩, true)] := by
          unfold graevLetterEval
          classical
          rw [dif_neg hx]
        rw [h1]
        rfl
  have hall : ∀ l : List X.carrier, ∀ q ∈ posToSigned X l, q.2 = true := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      unfold posToSigned
      classical
      by_cases hx : x = X.pt
      · rw [dif_pos hx]
        exact ih
      · rw [dif_neg hx]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · rfl
        · exact ih q hmem
  have hmap : ∀ l : List X.carrier,
      (posToSigned X l).map (fun q => q.1.1) =
        (by classical exact l.filter (fun x => decide (x ≠ X.pt))) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold posToSigned
      classical
      by_cases hx : x = X.pt
      · rw [dif_pos hx, ih]
        simp [hx]
      · rw [dif_neg hx, List.map_cons, ih]
        simp [hx]
  have hlist : graevEvalFree X ⟨p.1, fun i => (p.2 i, true)⟩ =
      ((List.ofFn p.2).map fun x => graevLetterEval X (x, true)).prod := by
    unfold graevEvalFree
    rw [List.map_ofFn]
    rfl
  rw [hlist, hprod (List.ofFn p.2), FreeGroup.toWord_mk,
    reduce_of_all_true _ (hall (List.ofFn p.2)), hmap (List.ofFn p.2)]
  rfl

private theorem jamesToGraev_props (X : PointedSpace) :
    (∀ x : X.carrier, jamesToGraev X (jamesIncl X x) = graevIncl X x) ∧
    jamesToGraev X (jamesOne X) = graevOne X ∧
    (∀ a b : (JamesSpace X).carrier,
      jamesToGraev X (jamesMul X a b) = graevMul X (jamesToGraev X a) (jamesToGraev X b)) ∧
    Function.Injective (jamesToGraev X) ∧
    (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        (Φ : C((JamesSpace X).carrier, G)),
      Φ (jamesOne X) = 1 →
      (∀ a b : (JamesSpace X).carrier, Φ (jamesMul X a b) = Φ a * Φ b) →
      ∃! Ψ : C((GraevGroup X).carrier, G),
        (∀ a : (JamesSpace X).carrier, Ψ (jamesToGraev X a) = Φ a) ∧
        Ψ (graevOne X) = 1 ∧
        (∀ a b : (GraevGroup X).carrier, Ψ (graevMul X a b) = Ψ a * Ψ b)) := by
  have hincl : ∀ x : X.carrier, jamesToGraev X (jamesIncl X x) = graevIncl X x := fun _ => rfl
  have hone : jamesToGraev X (jamesOne X) = graevOne X := by
    refine Quotient.sound ?_
    change graevEvalFree X ⟨0, fun i => (Fin.elim0 i, true)⟩ = graevEvalFree X ⟨0, Fin.elim0⟩
    simp [graevEvalFree]
  have hmul : ∀ a b : (JamesSpace X).carrier,
      jamesToGraev X (jamesMul X a b) = graevMul X (jamesToGraev X a) (jamesToGraev X b) := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change graevEvalFree X ⟨x.1 + y.1, fun i => (Fin.append x.2 y.2 i, true)⟩ =
      graevEvalFree X (graevRawAppend ⟨x.1, fun i => (x.2 i, true)⟩ ⟨y.1, fun i => (y.2 i, true)⟩)
    congr 1
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    exact Fin.addCases (fun _ => by simp [graevRawAppend]) (fun _ => by simp [graevRawAppend]) i
  have hinj : Function.Injective (jamesToGraev X) := by
    classical
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun x y h => Quotient.sound ?_) hab
    have hev : graevEvalFree X ⟨x.1, fun i => (x.2 i, true)⟩ =
        graevEvalFree X ⟨y.1, fun i => (y.2 i, true)⟩ := Quotient.exact h
    have h1 := graevEvalFree_pos_toWord X x
    have h2 := graevEvalFree_pos_toWord X y
    change jamesReduce X x = jamesReduce X y
    rw [← h1, ← h2, hev]
  refine ⟨hincl, hone, hmul, hinj, ?_⟩
  intro G _ _ _ Φ hΦone hΦmul
  let f : C(X.carrier, G) := Φ.comp (jamesIncl X)
  have hfpt : f X.pt = 1 := by
    change Φ (jamesIncl X X.pt) = 1
    rw [jamesIncl_pt, hΦone]
  rcases graev_universal X G f hfpt with ⟨Ψ, ⟨hΨincl, hΨone, hΨmul⟩, hΨuniq⟩
  have hΨcomp : ∀ a : (JamesSpace X).carrier, Ψ (jamesToGraev X a) = Φ a := by
    rcases james_universal X G f hfpt with ⟨F, _, hFuniq⟩
    have h1 : Ψ.comp (jamesToGraev X) = F := hFuniq (Ψ.comp (jamesToGraev X))
      ⟨fun x => by
        change Ψ (jamesToGraev X (jamesIncl X x)) = f x
        rw [hincl, hΨincl],
       by
        change Ψ (jamesToGraev X (jamesOne X)) = 1
        rw [hone, hΨone],
       fun a b => by
        change Ψ (jamesToGraev X (jamesMul X a b)) = Ψ (jamesToGraev X a) * Ψ (jamesToGraev X b)
        rw [hmul, hΨmul]⟩
    have h2 : Φ = F := hFuniq Φ ⟨fun _ => rfl, hΦone, hΦmul⟩
    intro a
    exact congrArg (fun g : C((JamesSpace X).carrier, G) => g a) (h1.trans h2.symm)
  refine ⟨Ψ, ⟨hΨcomp, hΨone, hΨmul⟩, ?_⟩
  intro Ψ' ⟨hΨ'comp, hΨ'one, hΨ'mul⟩
  refine hΨuniq Ψ' ⟨fun x => ?_, hΨ'one, hΨ'mul⟩
  rw [← hincl x, hΨ'comp]
  rfl

/-! ### Part 4: Graev filtration, exact reduced-word counting, and `S⁰` -/

private theorem graevFiltration_props (X : PointedSpace) :
    (∀ m n : ℕ, m ≤ n → graevFiltration X m ⊆ graevFiltration X n) ∧
    (⋃ m : ℕ, graevFiltration X m) = Set.univ ∧
    graevFiltration X 0 = {graevOne X} ∧
    graevFiltration X 1 =
      Set.range (graevIncl X) ∪ Set.range (fun x => graevInv X (graevIncl X x)) ∧
    (∀ m : ℕ, ∀ q ∈ graevFiltration X m, graevInv X q ∈ graevFiltration X m) ∧
    (∀ m n : ℕ, ∀ a ∈ graevFiltration X m, ∀ b ∈ graevFiltration X n,
      graevMul X a b ∈ graevFiltration X (m + n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n hmn q ⟨k, v, hkm, hq⟩
    exact ⟨k, v, le_trans hkm hmn, hq⟩
  · refine Set.eq_univ_iff_forall.mpr fun q => ?_
    refine Quotient.inductionOn q fun ⟨n, v⟩ => Set.mem_iUnion.mpr ⟨n, n, v, le_rfl, rfl⟩
  · ext q
    constructor
    · rintro ⟨n, v, hn, rfl⟩
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst hv
      rfl
    · rintro rfl
      exact ⟨0, Fin.elim0, le_rfl, rfl⟩
  · ext q
    constructor
    · rintro ⟨n, v, hn, rfl⟩
      cases n with
      | zero =>
        left
        refine ⟨X.pt, ?_⟩
        refine Quotient.sound ?_
        change graevEvalFree X ⟨1, fun _ => (X.pt, true)⟩ = graevEvalFree X ⟨0, v⟩
        unfold graevEvalFree graevLetterEval
        classical
        simp
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0
        rcases hv0 : v 0 with ⟨x, b⟩
        have hv : v = fun _ : Fin 1 => (x, b) := by
          funext i
          have hi : i = 0 := Fin.eq_zero i
          rw [hi, hv0]
        subst hv
        cases b with
        | true =>
          left
          exact ⟨x, rfl⟩
        | false =>
          right
          exact ⟨x, (graev_single_false_eq_inv x).symm⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨1, fun _ => (x, true), le_rfl, rfl⟩
      · exact ⟨1, fun _ => (x, false), le_rfl, (graev_single_false_eq_inv x).symm⟩
  · rintro m q ⟨n, v, hnm, rfl⟩
    exact ⟨n, (graevRawInv ⟨n, v⟩).2, hnm, rfl⟩
  · rintro m n a ⟨k₁, v₁, hk₁, rfl⟩ b ⟨k₂, v₂, hk₂, rfl⟩
    exact ⟨k₁ + k₂, Fin.append v₁ v₂, Nat.add_le_add hk₁ hk₂, rfl⟩

private abbrev ReducedWord (α : Type) [DecidableEq α] (k : ℕ) : Type :=
  {L : List (α × Bool) // FreeGroup.reduce L = L ∧ L.length = k}

private theorem freeWordsOfLen_equiv_reducedWord (α : Type) [DecidableEq α] (k : ℕ) :
    Nonempty (freeWordsOfLen α k ≃ ReducedWord α k) :=
  ⟨{ toFun := fun ⟨w, hw⟩ => ⟨FreeGroup.toWord w, FreeGroup.reduce_toWord w, hw⟩
     invFun := fun ⟨L, hred, hlen⟩ =>
       ⟨FreeGroup.mk L, by
         change (FreeGroup.toWord (FreeGroup.mk L)).length = k
         rw [FreeGroup.toWord_mk, hred]
         exact hlen⟩
     left_inv := fun ⟨w, _⟩ => Subtype.ext FreeGroup.mk_toWord
     right_inv := fun ⟨L, hred, _⟩ => Subtype.ext (by change FreeGroup.toWord (FreeGroup.mk L) = L; rw [FreeGroup.toWord_mk, hred]) }⟩

private theorem reducedWord_succ_equiv (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) :
    Nonempty (ReducedWord α (m + 2) ≃
      Σ w : ReducedWord α (m + 1),
        {x : α × Bool //
          match w.1 with
          | [] => False
          | hd :: _ => x ≠ (hd.1, !hd.2)}) := by
  refine ⟨{
    toFun := fun ⟨L, hred, hlen⟩ =>
      match L, hred, hlen with
      | [], _, hlen => by simp at hlen
      | [_], _, hlen => by simp at hlen
      | x :: hd :: tl, hred, hlen => by
        have htl_red : FreeGroup.reduce (hd :: tl) = hd :: tl := by
          have hcons := FreeGroup.reduce.cons x (L := hd :: tl)
          rw [hred] at hcons
          cases hrec : FreeGroup.reduce (hd :: tl) with
          | nil =>
            rw [hrec] at hcons
            simp at hcons
          | cons hd' tl' =>
            rw [hrec] at hcons
            dsimp only at hcons
            split_ifs at hcons with hcancel
            · have hlen_le : ∀ {L₁ L₂ : List (α × Bool)}, FreeGroup.Red L₁ L₂ → L₂.length ≤ L₁.length := by
                intro L₁ L₂ hrel
                induction hrel with
                | refl => exact le_rfl
                | tail _ hstep ih =>
                  cases hstep with
                  | not =>
                    simp only [List.length_append, List.length_cons] at ih ⊢
                    omega
              have hle : (FreeGroup.reduce (hd :: tl)).length ≤ (hd :: tl).length :=
                hlen_le FreeGroup.reduce.red
              rw [hrec] at hle
              have hlen_eq := congrArg List.length hcons
              simp only [List.length_cons] at hlen_eq hle
              omega
            · injection hcons with _ htail
              exact htail.symm
        have hne : x ≠ (hd.1, !hd.2) := by
          intro heq
          have hcons := FreeGroup.reduce.cons x (L := hd :: tl)
          rw [hred, htl_red] at hcons
          have hcond : x.1 = hd.1 ∧ x.2 = !hd.2 := by
            rw [heq]; exact ⟨rfl, rfl⟩
          simp only [hcond, and_self, ↓reduceIte] at hcons
          have hlen_eq := congrArg List.length hcons
          simp at hlen_eq
          omega
        exact ⟨⟨hd :: tl, htl_red, by simpa using hlen⟩, ⟨x, hne⟩⟩
    invFun := fun ⟨⟨L, hred, hlen⟩, ⟨x, hne⟩⟩ =>
      match L, hred, hlen, hne with
      | [], _, hlen, _ => by simp at hlen
      | hd :: tl, hred, hlen, hne =>
        ⟨x :: hd :: tl, by
          rw [FreeGroup.reduce.cons, hred]
          have hnc : ¬ (x.1 = hd.1 ∧ x.2 = !hd.2) := by
            intro ⟨h1, h2⟩
            exact hne (Prod.ext h1 h2)
          simp [hnc], by simpa using hlen⟩
    left_inv := fun ⟨L, hred, hlen⟩ => by
      cases L with
      | nil => simp at hlen
      | cons x rest =>
        cases rest with
        | nil => simp at hlen
        | cons hd tl => rfl
    right_inv := fun ⟨⟨L, hred, hlen⟩, ⟨x, hne⟩⟩ => by
      cases L with
      | nil => simp at hlen
      | cons hd tl => rfl }⟩

private theorem freeWordsOfLen_count (α : Type) [Fintype α] [DecidableEq α] :
    Nonempty (freeWordsOfLen α 0 ≃ Fin 1) ∧
    ∀ k : ℕ, 1 ≤ k →
      Nonempty (freeWordsOfLen α k ≃
        Fin (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (k - 1))) := by
  constructor
  · rcases freeWordsOfLen_equiv_reducedWord α 0 with ⟨e0⟩
    refine ⟨e0.trans {
      toFun := fun _ => 0
      invFun := fun _ => ⟨[], rfl, rfl⟩
      left_inv := fun ⟨L, _, hlen⟩ => by
        cases L with
        | nil => rfl
        | cons _ _ => simp at hlen
      right_inv := fun i => Subsingleton.elim _ _ }⟩
  · intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have hcard : ∀ n : ℕ,
          Nonempty (ReducedWord α (n + 1) ≃
            Fin (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n)) := by
        intro n
        induction n with
        | zero =>
          let e1 : ReducedWord α 1 ≃ α × Bool :=
            { toFun := fun ⟨L, _, hlen⟩ =>
                match L, hlen with
                | [x], _ => x
                | [], hlen => by simp at hlen
                | _ :: _ :: _, hlen => by simp at hlen
              invFun := fun x => ⟨[x], rfl, rfl⟩
              left_inv := fun ⟨L, _, hlen⟩ => by
                cases L with
                | nil => simp at hlen
                | cons x rest =>
                  cases rest with
                  | nil => rfl
                  | cons _ _ => simp at hlen
              right_inv := fun _ => rfl }
          have hc : Fintype.card (α × Bool) =
              2 * Fintype.card α * (2 * Fintype.card α - 1) ^ 0 := by
            simp [Fintype.card_prod, mul_comm]
          exact ⟨e1.trans (Fintype.equivFinOfCardEq hc)⟩
        | succ n ih =>
          rcases ih with ⟨en⟩
          rcases reducedWord_succ_equiv α n with ⟨es⟩
          have hfiber : ∀ w : ReducedWord α (n + 1),
              Nonempty ({x : α × Bool //
                match w.1 with
                | [] => False
                | hd :: _ => x ≠ (hd.1, !hd.2)} ≃ Fin (2 * Fintype.card α - 1)) := by
            intro ⟨L, _, hlen⟩
            cases L with
            | nil => simp at hlen
            | cons hd tl =>
              have hc : Fintype.card {x : α × Bool // x ≠ (hd.1, !hd.2)} =
                  2 * Fintype.card α - 1 := by
                rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
                  Fintype.card_bool, mul_comm]
              exact ⟨Fintype.equivFinOfCardEq hc⟩
          let eSig : (Σ w : ReducedWord α (n + 1),
                {x : α × Bool //
                  match w.1 with
                  | [] => False
                  | hd :: _ => x ≠ (hd.1, !hd.2)}) ≃
              (Fin (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n) ×
                Fin (2 * Fintype.card α - 1)) :=
            (Equiv.sigmaCongr en fun w => Classical.choice (hfiber w)).trans
              (Equiv.sigmaEquivProd _ _)
          have hc : Fintype.card (Fin (2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n) ×
              Fin (2 * Fintype.card α - 1)) =
              2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (n + 1) := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_succ, mul_assoc]
          exact ⟨(es.trans eSig).trans (Fintype.equivFinOfCardEq hc)⟩
      rcases freeWordsOfLen_equiv_reducedWord α (m + 1) with ⟨er⟩
      rcases hcard m with ⟨ec⟩
      exact ⟨er.trans ec⟩

private theorem jamesReduce_sphere0_const (n : ℕ) :
    jamesReduce sphere0 ⟨n, fun _ => true⟩ = List.replicate n true := by
  unfold jamesReduce
  dsimp only [sphere0]
  rw [List.ofFn_const]
  exact List.filter_eq_self.mpr fun x hx => by
    rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    simp

private theorem sphere0_obstruction :
    Nonempty ((JamesSpace sphere0).carrier ≃ ℕ) ∧
    Nonempty ((GraevGroup sphere0).carrier ≃ ℤ) ∧
    graevInv sphere0 (graevIncl sphere0 true) ∉ Set.range (jamesToGraev sphere0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{
      toFun := Quotient.lift (fun p => (jamesReduce sphere0 p).length) fun _ _ h =>
        congrArg List.length h
      invFun := fun n => Quotient.mk (jamesSetoid sphere0) ⟨n, fun _ => true⟩
      left_inv := fun q => Quotient.inductionOn q fun p => Quotient.sound <| by
        change jamesReduce sphere0 ⟨(jamesReduce sphere0 p).length, fun _ => true⟩ =
          jamesReduce sphere0 p
        rw [jamesReduce_sphere0_const]
        exact (List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by
          unfold jamesReduce at hx
          classical
          have hmem := (List.mem_filter.mp hx).2
          cases x with
          | true => rfl
          | false => simp [sphere0] at hmem⟩).symm
      right_inv := fun n => by
        change (jamesReduce sphere0 ⟨n, fun _ => true⟩).length = n
        rw [jamesReduce_sphere0_const]; exact List.length_replicate }⟩
  · let e1 : (GraevGroup sphere0).carrier ≃ FreeGroup {x : Bool // x ≠ false} :=
      Equiv.ofBijective (graevToFreeGroup sphere0) (graevToFreeGroup_bijective sphere0)
    let toInt : FreeGroup {x : Bool // x ≠ false} →* Multiplicative ℤ :=
      FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
    let tgen : {x : Bool // x ≠ false} := ⟨true, by decide⟩
    let ofInt : ℤ → FreeGroup {x : Bool // x ≠ false} := fun z => (FreeGroup.of tgen) ^ z
    let e2 : FreeGroup {x : Bool // x ≠ false} ≃ ℤ :=
      { toFun := fun w => Multiplicative.toAdd (toInt w)
        invFun := ofInt
        left_inv := fun w => by
          induction w using FreeGroup.induction_on with
          | C1 =>
            change (FreeGroup.of tgen) ^ (0 : ℤ) = 1
            exact zpow_zero _
          | of a =>
            have ha : a = tgen := by
              rcases a with ⟨b, hb⟩
              cases b with
              | true => rfl
              | false => exact (hb rfl).elim
            subst ha
            change (FreeGroup.of tgen) ^ (Multiplicative.toAdd (toInt (FreeGroup.of tgen))) =
              FreeGroup.of tgen
            have h1 : Multiplicative.toAdd (toInt (FreeGroup.of tgen)) = 1 := by
              change Multiplicative.toAdd (FreeGroup.lift _ (FreeGroup.of tgen)) = 1
              rw [FreeGroup.lift_apply_of]
              rfl
            rw [h1, zpow_one]
          | inv_of a ih =>
            change (FreeGroup.of tgen) ^ (Multiplicative.toAdd (toInt (FreeGroup.of a)⁻¹)) =
              (FreeGroup.of a)⁻¹
            rw [map_inv, toAdd_inv, zpow_neg]
            exact congrArg Inv.inv ih
          | mul u v ihu ihv =>
            change (FreeGroup.of tgen) ^ (Multiplicative.toAdd (toInt (u * v))) = u * v
            rw [map_mul, toAdd_mul, zpow_add]
            exact congrArg₂ (· * ·) ihu ihv
        right_inv := fun z => by
          change Multiplicative.toAdd (toInt ((FreeGroup.of tgen) ^ z)) = z
          rw [map_zpow]
          have h1 : toInt (FreeGroup.of tgen) = Multiplicative.ofAdd (1 : ℤ) :=
            FreeGroup.lift_apply_of
          rw [h1, ← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, mul_one] }
    exact ⟨e1.trans e2⟩
  · classical
    rintro ⟨a, ha⟩
    refine Quotient.inductionOn a (fun p hp => ?_) ha
    have hev : graevEvalFree sphere0 ⟨p.1, fun i => (p.2 i, true)⟩ =
        graevEvalFree sphere0 (graevRawInv ⟨1, fun _ => (true, true)⟩) := Quotient.exact hp
    have htf : (true : sphere0.carrier) ≠ sphere0.pt := Bool.noConfusion
    let tgen : {x : sphere0.carrier // x ≠ sphere0.pt} := ⟨true, htf⟩
    have hR : FreeGroup.toWord (graevEvalFree sphere0 (graevRawInv ⟨1, fun _ => (true, true)⟩)) =
        [(tgen, false)] := by
      have h1 : graevEvalFree sphere0 (graevRawInv ⟨1, fun _ => (true, true)⟩) =
          FreeGroup.mk [(tgen, false)] := by
        change (List.ofFn (fun _ : Fin 1 => graevLetterEval sphere0 (true, false))).prod = _
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        unfold graevLetterEval
        classical
        exact dif_neg htf
      rw [h1, FreeGroup.toWord_mk]
      rfl
    have hL : ∀ q ∈ FreeGroup.toWord (graevEvalFree sphere0 ⟨p.1, fun i => (p.2 i, true)⟩),
        q.2 = true := by
      have hprod : ∀ l : List Bool,
          (l.map fun x : Bool => graevLetterEval sphere0 (x, true)).prod =
            FreeGroup.mk (List.replicate (l.count true) (tgen, true)) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.prod_cons, ih]
          cases x with
          | false =>
            have h1 : graevLetterEval sphere0 (false, true) = 1 := by
              unfold graevLetterEval
              classical
              exact dif_pos rfl
            rw [h1, one_mul]
            have hcnt : List.count (true : Bool) (false :: xs) = List.count (true : Bool) xs := by
              simp
            exact congrArg (fun k => FreeGroup.mk (List.replicate k (tgen, true))) hcnt.symm
          | true =>
            have h1 : graevLetterEval sphere0 (true, true) = FreeGroup.mk [(tgen, true)] := by
              unfold graevLetterEval
              classical
              exact dif_neg htf
            rw [h1]
            have hcnt : List.count (true : Bool) (true :: xs) = List.count (true : Bool) xs + 1 := by
              simp
            change FreeGroup.mk ((tgen, true) :: List.replicate (List.count (true : Bool) xs) (tgen, true)) =
              FreeGroup.mk (List.replicate (List.count (true : Bool) (true :: xs)) (tgen, true))
            rw [hcnt, List.replicate_succ]
      have hEq : graevEvalFree sphere0 ⟨p.1, fun i => (p.2 i, true)⟩ =
          FreeGroup.mk (List.replicate ((List.ofFn fun i => (p.2 i : Bool)).count true) (tgen, true)) :=
        (congrArg List.prod (List.map_ofFn (f := fun i => (p.2 i : Bool))
          (g := fun x : Bool => graevLetterEval sphere0 (x, true))).symm).trans (hprod _)
      rw [hEq, FreeGroup.toWord_mk, FreeGroup.reduce_replicate]
      intro q hq
      rw [List.mem_replicate] at hq
      rw [hq.2]
    have hmem : (tgen, false) ∈
        FreeGroup.toWord (graevEvalFree sphere0 ⟨p.1, fun i => (p.2 i, true)⟩) := by
      rw [hev, hR]
      exact List.mem_singleton_self _
    exact Bool.false_ne_true (hL _ hmem)

/-! ### Part 5: Milnor's free simplicial group `F(K)` adjunction -/

private theorem milnorFK_map_of_eq (K : PointedSimpSet) {m n : ℕ}
    (f : Fin (m + 1) →o Fin (n + 1)) (a : {x : K.obj n // x ≠ K.pt n})
    (h : K.map f a.1 = K.pt m) :
    ((milnorFK K).map f (FreeGroup.of a) : FreeGroup {x : K.obj m // x ≠ K.pt m}) = 1 := by
  classical
  let g : {y : K.obj n // y ≠ K.pt n} → FreeGroup {x : K.obj m // x ≠ K.pt m} :=
    fun x => if h' : K.map f x.1 = K.pt m then 1 else FreeGroup.of (⟨K.map f x.1, h'⟩ : {x : K.obj m // x ≠ K.pt m})
  have h1 : ((milnorFK K).map f (FreeGroup.of a) : FreeGroup {x : K.obj m // x ≠ K.pt m}) =
      FreeGroup.lift g (FreeGroup.of a) := rfl
  rw [h1, FreeGroup.lift_apply_of]
  exact dif_pos h

private theorem milnorFK_map_of_ne (K : PointedSimpSet) {m n : ℕ}
    (f : Fin (m + 1) →o Fin (n + 1)) (a : {x : K.obj n // x ≠ K.pt n})
    (h : K.map f a.1 ≠ K.pt m) :
    ((milnorFK K).map f (FreeGroup.of a) : FreeGroup {x : K.obj m // x ≠ K.pt m}) =
      FreeGroup.of ⟨K.map f a.1, h⟩ := by
  classical
  let g : {y : K.obj n // y ≠ K.pt n} → FreeGroup {x : K.obj m // x ≠ K.pt m} :=
    fun x => if h' : K.map f x.1 = K.pt m then 1 else FreeGroup.of (⟨K.map f x.1, h'⟩ : {x : K.obj m // x ≠ K.pt m})
  have h1 : ((milnorFK K).map f (FreeGroup.of a) : FreeGroup {x : K.obj m // x ≠ K.pt m}) =
      FreeGroup.lift g (FreeGroup.of a) := rfl
  rw [h1, FreeGroup.lift_apply_of]
  exact dif_neg h

private theorem milnorFK_adjunction (K : PointedSimpSet) (G : SimpGroup) :
    Nonempty (PointedSimpHom K G ≃ SimpGroupHom (milnorFK K) G) := by
  refine ⟨{
    toFun := fun φ =>
      { app := fun n => FreeGroup.lift fun a => φ.app n a.1
        natural := fun {m n} f x => by
          let lhs : FreeGroup {y : K.obj n // y ≠ K.pt n} →* G.obj m :=
            (FreeGroup.lift fun a : {y : K.obj m // y ≠ K.pt m} => φ.app m a.1).comp
              ((milnorFK K).map f)
          let rhs : FreeGroup {y : K.obj n // y ≠ K.pt n} →* G.obj m :=
            (G.map f).comp (FreeGroup.lift fun a : {y : K.obj n // y ≠ K.pt n} => φ.app n a.1)
          have hl : lhs x = FreeGroup.lift (fun a : {y : K.obj n // y ≠ K.pt n} => G.map f (φ.app n a.1)) x :=
            FreeGroup.lift_unique lhs fun a => by
              change FreeGroup.lift (fun b : {y : K.obj m // y ≠ K.pt m} => φ.app m b.1)
                ((milnorFK K).map f (FreeGroup.of a)) = G.map f (φ.app n a.1)
              classical
              by_cases h : K.map f a.1 = K.pt m
              · have hmap : ((milnorFK K).map f (FreeGroup.of a) : FreeGroup {y : K.obj m // y ≠ K.pt m}) = 1 :=
                  milnorFK_map_of_eq K f a h
                have h1 : FreeGroup.lift (fun b : {y : K.obj m // y ≠ K.pt m} => φ.app m b.1)
                    (1 : FreeGroup {y : K.obj m // y ≠ K.pt m}) = 1 := map_one _
                calc
                  FreeGroup.lift (fun b : {y : K.obj m // y ≠ K.pt m} => φ.app m b.1)
                      ((milnorFK K).map f (FreeGroup.of a))
                    = FreeGroup.lift (fun b : {y : K.obj m // y ≠ K.pt m} => φ.app m b.1)
                        (1 : FreeGroup {y : K.obj m // y ≠ K.pt m}) := congrArg _ hmap
                  _ = 1 := h1
                  _ = φ.app m (K.pt m) := (φ.map_pt m).symm
                  _ = φ.app m (K.map f a.1) := congrArg (φ.app m) h.symm
                  _ = G.map f (φ.app n a.1) := φ.natural f a.1
              · rw [milnorFK_map_of_ne K f a h, FreeGroup.lift_apply_of, φ.natural f a.1]
          have hr : rhs x = FreeGroup.lift (fun a : {y : K.obj n // y ≠ K.pt n} => G.map f (φ.app n a.1)) x :=
            FreeGroup.lift_unique rhs fun a => by
              change G.map f (FreeGroup.lift (fun b : {y : K.obj n // y ≠ K.pt n} => φ.app n b.1)
                (FreeGroup.of a)) = G.map f (φ.app n a.1)
              rw [FreeGroup.lift_apply_of]
          exact hl.trans hr.symm }
    invFun := fun Ψ =>
      { app := fun n x => by
          classical
          exact if h : x = K.pt n then 1 else Ψ.app n (FreeGroup.of ⟨x, h⟩)
        map_pt := fun n => by
          classical
          simp
        natural := fun {m n} f x => by
          classical
          by_cases hx : x = K.pt n
          · subst hx
            rw [dif_pos (K.map_pt f), dif_pos rfl, map_one]
          · rw [dif_neg hx]
            let ax : {y : K.obj n // y ≠ K.pt n} := ⟨x, hx⟩
            have hnat := Ψ.natural f (FreeGroup.of ax)
            rw [← hnat]
            by_cases hfx : K.map f x = K.pt m
            · rw [dif_pos hfx, milnorFK_map_of_eq K f ax hfx, map_one]
            · rw [dif_neg hfx, milnorFK_map_of_ne K f ax hfx] }
    left_inv := fun φ => by
      cases φ with
      | mk app map_pt natural =>
        dsimp only
        congr 1
        funext n x
        classical
        by_cases hx : x = K.pt n
        · subst hx
          rw [dif_pos rfl, map_pt n]
        · rw [dif_neg hx]
          exact FreeGroup.lift_apply_of
    right_inv := fun Ψ => by
      cases Ψ with
      | mk app natural =>
        dsimp only
        congr 1
        funext n
        ext a
        classical
        exact FreeGroup.lift_apply_of.trans (dif_neg a.2) }⟩

end OMA.P_mo_273297

theorem OMA.solution : type_of% @OMA.S_mo_273297.main :=
  ⟨fun X =>
     ⟨OMA.P_mo_273297.jamesMul_assoc X,
      OMA.P_mo_273297.jamesMul_one_left X,
      OMA.P_mo_273297.jamesMul_one_right X,
      OMA.P_mo_273297.james_universal X⟩,
   fun X =>
     ⟨OMA.P_mo_273297.graevMul_assoc X,
      OMA.P_mo_273297.graevMul_one_left X,
      OMA.P_mo_273297.graevMul_one_right X,
      OMA.P_mo_273297.graevMul_inv_left X,
      OMA.P_mo_273297.graevMul_inv_right X,
      OMA.P_mo_273297.continuous_graevInv X,
      OMA.P_mo_273297.graevToFreeGroup_bijective X,
      OMA.P_mo_273297.graevToFreeGroup_mul X,
      OMA.P_mo_273297.graev_universal X⟩,
   OMA.P_mo_273297.jamesToGraev_props,
   OMA.P_mo_273297.graevFiltration_props,
   OMA.P_mo_273297.freeWordsOfLen_count,
   OMA.P_mo_273297.sphere0_obstruction,
   OMA.P_mo_273297.milnorFK_adjunction⟩

import OMAStatements.S_mo_133154

open OMA.S_mo_133154
open scoped Topology

namespace OMA.P_mo_133154

abbrev origin (n : ℕ) : Simplex n := stdSimplex.vertex 0

def singleChain {I : Type} [Preorder I] {i j : I} (h : j ≤ i) : Chain i 0 :=
  ⟨OrderHom.const _ j, fun _ => h⟩

def edgeChain {I : Type} [Preorder I] {i j : I} (h : j ≤ i) : Chain i 1 :=
  ⟨⟨fun v => if v = 0 then j else i, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩, by
    intro v
    fin_cases v
    · exact h
    · exact le_rfl⟩

def readVertex {I : Type} [Preorder I] {D : Diagram I}
    (z : Holim D) (i : I) : D.obj i :=
  z.1 i 0 (singleChain (le_refl i)) (origin 0)

lemma continuous_coordinate {I : Type} [Preorder I] {D : Diagram I}
    (i : I) (d : ℕ) (c : Chain i d) (t : Simplex d) :
    Continuous (fun z : Holim D => z.1 i d c t) :=
  (continuous_eval_const t).comp
    ((continuous_apply c).comp
      ((continuous_apply d).comp ((continuous_apply i).comp continuous_subtype_val)))

lemma continuous_readVertex {I : Type} [Preorder I] {D : Diagram I} (i : I) :
    Continuous (fun z : Holim D => readVertex z i) :=
  continuous_coordinate i 0 (singleChain (le_refl i)) (origin 0)

def SimplexConstant (X : TopCat) : Prop :=
  ∀ (d : ℕ) (g : C(Simplex d, X)) (x y : Simplex d), g x = g y

lemma discrete_simplexConstant (X : TopCat) [DiscreteTopology X] :
    SimplexConstant X := by
  intro d g x y
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Simplex d)) g.continuous

lemma singleton_readVertex {I : Type} [Preorder I] {D : Diagram I}
    (z : Holim D) {i j : I} (h : j ≤ i) (hc : SimplexConstant (D.obj i)) :
    z.1 i 0 (singleChain h) (origin 0) = readVertex z i := by
  let a : Fin 1 →o Fin 2 := OrderHom.const _ 0
  let b : Fin 1 →o Fin 2 := OrderHom.const _ 1
  calc
    _ = z.1 i 1 (edgeChain h) (stdSimplex.map a (origin 0)) :=
      z.2.1 i 0 1 (edgeChain h) a (origin 0)
    _ = z.1 i 1 (edgeChain h) (stdSimplex.map b (origin 0)) := hc _ _ _ _
    _ = readVertex z i := (z.2.1 i 0 1 (edgeChain h) b (origin 0)).symm

lemma coordinate_eq_readVertex {I : Type} [Preorder I] {D : Diagram I}
    (z : Holim D) (i : I) (hc : SimplexConstant (D.obj i))
    (d : ℕ) (c : Chain i d) (t : Simplex d) : z.1 i d c t = readVertex z i := by
  let a : Fin 1 →o Fin (d + 1) := OrderHom.const _ 0
  calc
    _ = z.1 i d c (stdSimplex.map a (origin 0)) := hc _ _ _ _
    _ = z.1 i 0 (singleChain (c.2 0)) (origin 0) :=
      (z.2.1 i 0 d c a (origin 0)).symm
    _ = readVertex z i := singleton_readVertex z (c.2 0) hc

lemma readVertex_natural {I : Type} [Preorder I] {D : Diagram I}
    (z : Holim D) {i j : I} (h : i ≤ j) (hc : SimplexConstant (D.obj j)) :
    D.map h (readVertex z i) = readVertex z j :=
  (z.2.2 i j h 0 (singleChain (le_refl i)) (origin 0)).trans
    (singleton_readVertex z h hc)

lemma open_simplexConstant {m n k : ℕ} (s : Opens m k) :
    SimplexConstant ((openDiagram m n k).obj s) := by
  exact discrete_simplexConstant _

lemma tower_simplexConstant {m n : ℕ} (k : ℕᵒᵈ) :
    SimplexConstant ((tower m n).obj k) := by
  intro d g x y
  apply Subtype.ext
  funext s e c
  apply ContinuousMap.ext
  intro t
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Simplex d))
    ((continuous_coordinate (D := openDiagram m n k) s e c t).comp g.continuous)

def fullOpen {m k : ℕ} (h : m ≤ k) : Opens m k :=
  ⟨Finset.univ, by simpa using h⟩

def extendFull {m n k : ℕ} (h : m ≤ k) (f : Emb (OpenPoints (fullOpen h)) n) :
    Emb (Fin m) n :=
  ⟨fun x => f.1 ⟨x, Finset.mem_univ _⟩,
    fun _ _ hxy => congrArg Subtype.val (f.2 hxy)⟩

lemma read_full {m n k : ℕ} (h : m ≤ k) (z : Stage m n k) (s : Opens m k)
    (x : OpenPoints s) :
    (readVertex z s).1 x = (extendFull h (readVertex z (fullOpen h))).1 x.1 := by
  have hs : fullOpen h ≤ s := fun _ _ => Finset.mem_univ _
  have he := readVertex_natural z hs (open_simplexConstant (n := n) s)
  exact (congrArg (fun f : Emb (OpenPoints s) n => f.1 x) he).symm

def recover {m n : ℕ} (z : TaylorLimit m n) : Emb (Fin m) n :=
  extendFull (le_refl m) (readVertex (readVertex z (OrderDual.toDual m)) (fullOpen (le_refl m)))

lemma continuous_recover {m n : ℕ} : Continuous (recover (m := m) (n := n)) := by
  have hExtend : Continuous (extendFull (n := n) (le_refl m)) :=
    continuous_of_discreteTopology
  exact hExtend.comp
    ((continuous_readVertex (D := openDiagram m n m) (fullOpen (le_refl m))).comp
      (continuous_readVertex (D := tower m n) (OrderDual.toDual m)))

lemma recover_comparison {m n : ℕ} (f : Emb (Fin m) n) : recover (comparison f) = f := rfl

lemma stage_comparison_recover {m n : ℕ} (z : TaylorLimit m n) (k : ℕ) :
    comparisonStage k (recover z) = readVertex z (OrderDual.toDual k) := by
  let l := m + k
  have hm : m ≤ l := Nat.le_add_right m k
  have hk : k ≤ l := Nat.le_add_left k m
  let w : Stage m n l := readVertex z (OrderDual.toDual l)
  have eqm : stageRestrict hm w = readVertex z (OrderDual.toDual m) :=
    readVertex_natural z (show OrderDual.toDual l ≤ OrderDual.toDual m from hm)
      (tower_simplexConstant (OrderDual.toDual m))
  have eqk : stageRestrict hk w = readVertex z (OrderDual.toDual k) :=
    readVertex_natural z (show OrderDual.toDual l ≤ OrderDual.toDual k from hk)
      (tower_simplexConstant (OrderDual.toDual k))
  have hfull : recover z = extendFull hm (readVertex w (fullOpen hm)) := by
    unfold recover
    rw [← eqm]
    rfl
  apply Subtype.ext
  funext s d c
  apply ContinuousMap.ext
  intro t
  refine Eq.trans ?_ (coordinate_eq_readVertex (readVertex z (OrderDual.toDual k)) s
    (open_simplexConstant s) d c t).symm
  apply Subtype.ext
  funext x
  change (recover z).1 x.1 = (readVertex (readVertex z (OrderDual.toDual k)) s).1 x
  rw [hfull, ← eqk]
  exact (read_full hm w (includeOpens hk s) x).symm

lemma comparison_recover {m n : ℕ} (z : TaylorLimit m n) : comparison (recover z) = z := by
  apply Subtype.ext
  funext k d c
  apply ContinuousMap.ext
  intro t
  calc
    _ = readVertex z k := stage_comparison_recover z k
    _ = z.1 k d c t :=
      (coordinate_eq_readVertex z k (tower_simplexConstant k) d c t).symm

end OMA.P_mo_133154

open OMA.P_mo_133154 in
theorem OMA.solution : type_of% @OMA.S_mo_133154.main := by
  refine ⟨by norm_num, ?_⟩
  exact ⟨
    { toFun := comparison
      invFun := recover
      left_inv := recover_comparison
      right_inv := comparison_recover
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_recover },
    fun _ => rfl⟩

import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1
import Mathlib

/-! # Five to twelve independent exceptions at a dominating pentagon

Compress a hypothetical counterexample into the five roots, five regular
cells and five exceptional cells. Each optional triangle in the template
costs at least its lightest edge group in any weighted family of cuts.
This gives a convex bound in each exceptional cell size. A single price
for their total lets us check whole intervals at once.

For the remaining profiles we optimize the color of each vertex in one
cell at a time. Two local degrees suffice. Triangle-freeness excludes a
rectangle of pairs and bounds the degree sums across every edge. All
numerical witnesses below are checked by the kernel with integer arithmetic.

The cell decomposition, flexible cut and dihedral symmetry lemmas, and
the five-coordinate and interval utilities are adapted from PR 181385.
The weighted interval and local degree certificates are specific to H2.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.H1.lean#L358-L1918 (via LTS Wiki)
namespace PentagonIndependent
open SimpleGraph Finset
open scoped Classical

abbrev Vertex := Fin 25
abbrev Cell := Fin 15
abbrev Phase := Fin 5

def rootCell (i : Phase) : Cell := ⟨i.val, by omega⟩
def coreCell (i : Phase) : Cell := ⟨5+i.val, by omega⟩
def excCell (i : Phase) : Cell := ⟨10+i.val, by omega⟩
def anchor (a : Cell) : Phase := ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩

def cycleMask (i : Phase) : Finset Phase := univ.filter fun j => j=i+1 ∨ i=j+1

def cellMask (a : Cell) : Finset Phase :=
  if a.val<10 then cycleMask (anchor a) else {anchor a}

def fixedEdge (a b : Cell) : Bool := decide
  ((a.val<5 ∧ anchor a ∈ cellMask b) ∨ (b.val<5 ∧ anchor b ∈ cellMask a))

def variableEdge (a b : Cell) : Bool := decide
  (5≤a.val ∧ 5≤b.val ∧ (a.val<10 ∨ b.val<10) ∧ Disjoint (cellMask a) (cellMask b))

structure Cellulation (G : SimpleGraph Vertex) (v : Phase → Vertex) (g : Vertex → Cell) : Prop where
  root : ∀ i x, g x = rootCell i ↔ x = v i
  neighbors : ∀ x i, G.Adj x (v i) ↔ i ∈ cellMask (g x)

private theorem mask_root : ∀ i, cellMask (rootCell i) = cycleMask i := by decide +kernel
private theorem mask_core : ∀ i, cellMask (coreCell i) = cycleMask i := by decide +kernel
private theorem mask_exc : ∀ i, cellMask (excCell i) = {i} := by decide +kernel
private theorem root_case : ∀ a : Cell, a.val<5 → a=rootCell (anchor a) := by decide +kernel
private theorem core_not_root : ∀ a b, coreCell a ≠ rootCell b := by decide +kernel
private theorem exc_not_root : ∀ a b, excCell a ≠ rootCell b := by decide +kernel
private theorem root_eq : ∀ a b, rootCell a=rootCell b ↔ a=b := by decide +kernel

/-- The five cycle vertices are distinct even though the hypotheses give only a closed walk. -/
theorem classify (G : SimpleGraph Vertex) (htri : G.CliqueFree 3)
    (v : Phase → Vertex) (hcycle : ∀ i, G.Adj (v i) (v (i+1)))
    (hdom : ∀ x, ∃ i, G.Adj x (v i)) : ∃ g, Cellulation G v g := by
  classical
  let T (x : Vertex) := univ.filter fun i : Phase => G.Adj x (v i)
  have mem (x i) : i ∈ T x ↔ G.Adj x (v i) := by simp [T]
  have separate x : ∀ i ∈ T x, i+1 ∉ T x := by
    intro i hi hj
    exact htri _ (is3Clique_triple_iff.mpr ⟨(mem x i).mp hi,(mem x _).mp hj,hcycle i⟩)
  have characterize : ∀ (i : Phase) (s : Finset Phase), (∀ j ∈ s, j+1 ∉ s) →
      i+1 ∈ s → i-1 ∈ s → s = cycleMask i := by decide +kernel
  have tv (i : Phase) : T (v i) = cycleMask i := by
    apply characterize i _ (separate _) ((mem _ _).mpr (hcycle i))
    apply (mem _ _).mpr
    simpa using (hcycle (i-1)).symm
  have uniqueMask : ∀ a b, cycleMask a=cycleMask b → a=b := by decide +kernel
  have vinj : Function.Injective v := by
    intro i j he
    apply uniqueMask i j
    rw [← tv, ← tv, he]
  have casesMask : ∀ s : Finset Phase, s.Nonempty → (∀ j ∈ s, j+1 ∉ s) →
      (∃ i, s={i}) ∨ ∃ i, s=cycleMask i := by decide +kernel
  have pick (x : Vertex) : ∃ a, (∀ i, a = rootCell i ↔ x = v i) ∧ T x=cellMask a := by
    by_cases h : ∃ i, x=v i
    · obtain ⟨i,rfl⟩ := h
      exact ⟨rootCell i,fun j => (root_eq i j).trans vinj.eq_iff.symm,(tv i).trans (mask_root i).symm⟩
    · obtain ⟨j,hj⟩ := hdom x
      rcases casesMask (T x) ⟨j,(mem x j).mpr hj⟩ (separate x) with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact ⟨excCell i,fun j => iff_of_false (exc_not_root i j) (fun he => h ⟨j,he⟩),hi.trans (mask_exc i).symm⟩
      · exact ⟨coreCell i,fun j => iff_of_false (core_not_root i j) (fun he => h ⟨j,he⟩),hi.trans (mask_core i).symm⟩
  choose g hg using pick
  exact ⟨g,fun i x => (hg x).1 i,fun x i => (mem x i).symm.trans (by rw [(hg x).2])⟩

theorem unique_exc {G v g} (h : Cellulation G v g) (x : Vertex)
    (hx : 10 ≤ (g x).val) : ∃! i, G.Adj x (v i) := by
  have hm : cellMask (g x) = {anchor (g x)} := if_neg (by omega)
  refine ⟨anchor (g x), (h.neighbors _ _).2 (by simp [hm]), ?_⟩
  intro j hj
  simpa [hm] using (h.neighbors _ _).1 hj

/-- Every graph edge belongs to one of the 20 forced or 20 variable cell pairs. -/
theorem edge_allowed {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    {x y : Vertex} (hxy : G.Adj x y) : fixedEdge (g x) (g y) = true ∨ variableEdge (g x) (g y) = true := by
  by_cases hx : (g x).val < 5
  · left; apply decide_eq_true
    left; refine ⟨hx,(h.neighbors _ _).1 ?_⟩
    exact (h.root _ _).1 (root_case _ hx) ▸ hxy.symm
  by_cases hy : (g y).val < 5
  · left; apply decide_eq_true
    right; refine ⟨hy,(h.neighbors _ _).1 ?_⟩
    exact (h.root _ _).1 (root_case _ hy) ▸ hxy
  right
  apply decide_eq_true
  refine ⟨by omega,by omega,?_,Finset.disjoint_left.mpr ?_⟩
  · by_contra! hn
    exact hind x (unique_exc h _ hn.1) y (unique_exc h _ hn.2) hxy
  · intro i hi hj
    exact htri _ (is3Clique_triple_iff.mpr ⟨hxy,(h.neighbors _ _).2 hi,(h.neighbors _ _).2 hj⟩)

def fiber (g : Vertex → Cell) (a : Cell) : Finset Vertex := univ.filter fun x => g x=a

def cellSize (g : Vertex → Cell) (a : Cell) := (fiber g a).card

noncomputable def cellEdges (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) : ℕ :=
  ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, if G.Adj x y then 1 else 0

@[simp] theorem mem_fiber {g : Vertex → Cell} {x : Vertex} {a : Cell} :
    x ∈ fiber g a ↔ g x=a := by simp [fiber]

theorem root_size {G v g} (h : Cellulation G v g) (i : Phase) : cellSize g (rootCell i)=1 := by
  have e : fiber g (rootCell i) = {v i} := by ext x; simp [h.root]
  simp [cellSize,e]

theorem fiber_sum (g : Vertex → Cell) (f : Vertex → ℕ) :
    (∑ a, ∑ x ∈ fiber g a, f x) = ∑ x, f x := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem total_size (g : Vertex → Cell) : ∑ a, cellSize g a = 25 := by
  simpa [cellSize] using fiber_sum g (fun _ => 1)

theorem cell_edges_symm (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) :
    cellEdges G g a b = cellEdges G g b a := by
  unfold cellEdges
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  rw [G.adj_comm]

/-- Move any test on two cell labels outside both vertex sums. `P` need not be symmetric. -/
theorem count_where (G : SimpleGraph Vertex) (g : Vertex → Cell) (P : Cell → Cell → Prop) [DecidableRel P] :
    (∑ x, ∑ y, if G.Adj x y ∧ P (g x) (g y) then 1 else 0) =
      ∑ a, ∑ b, if P a b then cellEdges G g a b else 0 := by
  classical
  let F (x y : Vertex) : ℕ := if G.Adj x y ∧ P (g x) (g y) then 1 else 0
  change (∑ x, ∑ y, F x y) = _
  rw [← fiber_sum g (fun x => ∑ y, F x y)]
  apply sum_congr rfl; intro a _
  calc
    _ = ∑ x ∈ fiber g a, ∑ b, ∑ y ∈ fiber g b, F x y := by
      apply sum_congr rfl; intro x _; exact (fiber_sum g (F x)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro b _
      by_cases ok : P a b
      · rw [if_pos ok]
        apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
        simp [F,mem_fiber.mp hx,mem_fiber.mp hy,ok]
      · rw [if_neg ok]
        apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
        simp [F,mem_fiber.mp hx,mem_fiber.mp hy,ok]

/-- Twice the number of monochromatic edges for the cut induced by `paint`. -/
theorem cut_cost (G : SimpleGraph Vertex) (g : Vertex → Cell) (paint : Cell → Bool) :
    (∑ x, ∑ y, if G.Adj x y ∧ paint (g x)=paint (g y) then 1 else 0) =
      ∑ a, ∑ b, if paint a=paint b then cellEdges G g a b else 0 := by
  exact count_where G g (fun a b => paint a=paint b)

noncomputable def neighborsIn (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (x : Vertex) (a : Cell) : ℕ := ∑ u ∈ fiber g a, if G.Adj x u then 1 else 0

theorem neighborsIn_le (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (x : Vertex) (a : Cell) : neighborsIn G g x a ≤ cellSize g a := by
  change _ ≤ (fiber g a).card
  calc _ ≤ ∑ u ∈ fiber g a, 1 := by
         apply sum_le_sum; intro u _; split <;> omega
       _ = _ := by simp

/-- The neighbors of a vertex in two cells form a rectangle of forced missing edges. -/
theorem missing_rectangle (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (x : Vertex) (a b : Cell) :
    cellEdges G g a b + neighborsIn G g x a * neighborsIn G g x b ≤
      cellSize g a * cellSize g b := by
  classical
  let wa (u v : Vertex) : ℕ := if G.Adj u v then 1 else 0
  have each (u v : Vertex) : wa u v + wa x u * wa x v ≤ 1 := by
    by_cases hu : G.Adj x u <;> by_cases hv : G.Adj x v
    · have huv : ¬G.Adj u v := fun h => tri _ (is3Clique_triple_iff.mpr ⟨hu,hv,h⟩)
      simp [wa,hu,hv,huv]
    all_goals by_cases huv : G.Adj u v <;> simp [wa,hu,hv,huv]
  have bounds := sum_le_sum (s:=fiber g a) (fun u _ =>
    sum_le_sum (s:=fiber g b) (fun v _ => each u v))
  simp only [sum_add_distrib,← Finset.mul_sum] at bounds
  rw [← Finset.sum_mul] at bounds
  simpa [wa,cellEdges,neighborsIn,cellSize] using bounds

/-- Adjacent vertices have disjoint neighborhoods in any chosen cell. -/
theorem adjacent_neighbors_bound (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) {x y : Vertex} (he : G.Adj x y) (C : Cell) :
    neighborsIn G g x C + neighborsIn G g y C ≤ cellSize g C := by
  unfold neighborsIn
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ z ∈ fiber g C, 1 := by
      apply sum_le_sum; intro z _
      by_cases hx : G.Adj x z
      · have hy : ¬G.Adj y z := fun h => tri _ (is3Clique_triple_iff.mpr ⟨he,hx,h⟩)
        simp [hx,hy]
      · simp [hx]; split <;> omega
    _ = _ := by simp [cellSize]

noncomputable def monoAt (G : SimpleGraph Vertex) (b : Vertex → Bool) (x y : Vertex) : ℕ :=
  if G.Adj x y ∧ b x = b y then 1 else 0

noncomputable def crossAt (G : SimpleGraph Vertex) (b : Vertex → Bool) (x y : Vertex) : ℕ :=
  if G.Adj x y ∧ b x ≠ b y then 1 else 0

noncomputable def monoDegree (G : SimpleGraph Vertex) (b : Vertex → Bool) (x : Vertex) : ℕ :=
  ∑ y, monoAt G b x y

noncomputable def vertexDegree (G : SimpleGraph Vertex) (x : Vertex) : ℕ :=
  ∑ y, if G.Adj x y then 1 else 0

private theorem sum_incident (S : Finset Vertex) (f : Vertex → Vertex → ℕ) :
    (∑ x, ∑ y, if x∈S then f x y else 0) = ∑ x ∈ S, ∑ y, f x y := by
  calc
    _ = ∑ x, (if x∈S then ∑ y, f x y else 0) := by
      apply sum_congr rfl; intro x _
      by_cases h : x∈S <;> simp [h]
    _ = _ := by classical simp

private theorem sum_incident_rev (S : Finset Vertex) (f : Vertex → Vertex → ℕ)
    (hs : ∀ x y, f x y=f y x) :
    (∑ x, ∑ y, if y∈S then f x y else 0) = ∑ x ∈ S, ∑ y, f x y := by
  rw [sum_comm]
  conv_lhs => enter [2,y,2,x]; rw [hs x y]
  exact sum_incident S f

/-- Flipping precisely the profitable vertices of an independent set improves
the cut by the sum of their individual improvements. -/
theorem flexible_cut (G : SimpleGraph Vertex) (b : Vertex → Bool) (I : Finset Vertex)
    (indep : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    ∃ b' : Vertex → Bool,
      (∑ x, ∑ y, monoAt G b' x y) +
        2*(∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x)) =
      ∑ x, ∑ y, monoAt G b x y := by
  classical
  let S := I.filter fun x => vertexDegree G x < 2*monoDegree G b x
  let b' (x : Vertex) : Bool := if x ∈ S then !(b x) else b x
  refine ⟨b',?_⟩
  have localId (x y : Vertex) :
      monoAt G b' x y + (if x ∈ S then monoAt G b x y else 0) +
          (if y ∈ S then monoAt G b x y else 0) =
        monoAt G b x y + (if x ∈ S then crossAt G b x y else 0) +
          (if y ∈ S then crossAt G b x y else 0) := by
    by_cases ex : x∈S <;> by_cases ey : y∈S
    · have h := indep x (mem_filter.mp ex).1 y (mem_filter.mp ey).1
      simp [monoAt,crossAt,h]
    all_goals
      by_cases h : G.Adj x y <;> cases hx : b x <;> cases hy : b y <;>
        simp [monoAt,crossAt,b',ex,ey,h,hx,hy]
  have symMono (x y : Vertex) : monoAt G b x y=monoAt G b y x := by
    simp [monoAt,G.adj_comm y x,@eq_comm _ (b y) (b x)]
  have symCross (x y : Vertex) : crossAt G b x y=crossAt G b y x := by
    simp [crossAt,G.adj_comm y x,@ne_comm _ (b y) (b x)]
  have agg := congrArg (fun f : Vertex → Vertex → ℕ => ∑ x, ∑ y, f x y)
    (funext fun x => funext fun y => localId x y)
  simp only [sum_add_distrib, sum_incident, sum_incident_rev _ _ symMono,
    sum_incident_rev _ _ symCross] at agg
  have deg (x : Vertex) : monoDegree G b x + (∑ y, crossAt G b x y) = vertexDegree G x := by
    unfold monoDegree vertexDegree
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y _
    by_cases e : G.Adj x y <;> by_cases c : b x=b y <;> simp [monoAt,crossAt,e,c]
  have gain : (∑ x ∈ S, monoDegree G b x) =
        (∑ x ∈ S, ∑ y, crossAt G b x y) + ∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x) := by
    have restr : (∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x)) =
        ∑ x ∈ S, (2*monoDegree G b x - vertexDegree G x) := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro x hx hxs
      have hn : ¬vertexDegree G x < 2*monoDegree G b x := fun h => hxs (mem_filter.mpr ⟨hx,h⟩)
      omega
    rw [restr, ← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    have pos := (mem_filter.mp hx).2
    have hd := deg x
    omega
  change (∑ x, ∑ y, monoAt G b' x y) + (∑ x ∈ S, monoDegree G b x) +
      (∑ x ∈ S, monoDegree G b x) = _ at agg
  omega

/-- The cellwise degree vector recovers the monochromatic degree of a vertex
for any cut which is constant on cells. -/
theorem monoDegree_cells (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (b : Cell → Bool) (x : Vertex) :
    monoDegree G (fun y => b (g y)) x =
      ∑ a, if b (g x) = b a then neighborsIn G g x a else 0 := by
  rw [monoDegree, ← fiber_sum g]
  apply sum_congr rfl; intro a _
  by_cases he : b (g x)=b a
  · rw [if_pos he]
    apply sum_congr rfl; intro y hy
    simp [monoAt, mem_fiber.mp hy, he]
  · rw [if_neg he]
    apply sum_eq_zero; intro y hy
    simp [monoAt, mem_fiber.mp hy, he]

theorem vertexDegree_cells (G : SimpleGraph Vertex) (g : Vertex → Cell) (x : Vertex) :
    vertexDegree G x = ∑ a, neighborsIn G g x a := (fiber_sum g _).symm

theorem neighborsIn_impossible {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y)
    (x : Vertex) (a : Cell) (hf : fixedEdge (g x) a=false) (hv : variableEdge (g x) a=false) :
    neighborsIn G g x a = 0 := by
  apply sum_eq_zero; intro y hy
  apply if_neg; intro he
  have allowed := edge_allowed h htri hind he
  rw [mem_fiber.mp hy, hf, hv] at allowed
  exact allowed.elim Bool.false_ne_true Bool.false_ne_true

/-- Summing the independent-neighbor rectangle over one cell gives a linear
constraint on the three actual edge counts of a possible cell triangle. -/
theorem triangle_capacity (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (A B C : Cell) :
    cellSize g A * cellEdges G g B C + cellSize g C * cellEdges G g A B +
      cellSize g B * cellEdges G g A C ≤ 2 * cellSize g A * cellSize g B * cellSize g C := by
  have point (x : Vertex) : cellEdges G g B C + cellSize g C * neighborsIn G g x B +
      cellSize g B * neighborsIn G g x C ≤ 2 * cellSize g B * cellSize g C := by
    have hb := neighborsIn_le G g x B
    have hc := neighborsIn_le G g x C
    have rect := missing_rectangle G tri g x B C
    zify at hb hc rect ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  have allBounds := sum_le_sum (s:=fiber g A) (fun x _ => point x)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at allBounds
  change _ + _ * cellEdges G g A B + _ * cellEdges G g A C ≤ _ at allBounds
  simpa only [cellSize, mul_assoc, mul_left_comm, mul_comm] using allBounds

end PentagonIndependent

namespace PentagonCover
structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr, Inhabited

def V.get (v : V) (i : Fin 5) : ℕ :=
  match i.val with | 0 => v.a | 1 => v.b | 2 => v.c | 3 => v.d | _ => v.e
def V.tab (f : Fin 5 → ℕ) : V := ⟨f 0,f 1,f 2,f 3,f 4⟩
@[simp] theorem V.get_tab (f : Fin 5 → ℕ) (i : Fin 5) : (V.tab f).get i=f i := by fin_cases i <;> rfl
@[simp] theorem V.tab_get (v : V) : V.tab v.get=v := by cases v; rfl

def V.total (v : V) := v.a+v.b+v.c+v.d+v.e
def V.code (v : V) := (((v.a*32+v.b)*32+v.c)*32+v.d)*32+v.e
def V.fill (n : ℕ) : V := ⟨n,n,n,n,n⟩
def V.relabel (v : V) (k : ℕ) : V :=
  V.tab fun i => v.get ((Fin.ofNat 5 k) + if k<5 then i else -i)
def V.le (v w : V) := v.a≤w.a ∧ v.b≤w.b ∧ v.c≤w.c ∧ v.d≤w.d ∧ v.e≤w.e
instance (v w : V) : Decidable (v.le w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
theorem V.le_get {v w : V} : v.le w ↔ ∀ i, v.get i ≤ w.get i := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he⟩ i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
  · intro h; exact ⟨h 0,h 1,h 2,h 3,h 4⟩

def V.update (v : V) (axis bound : ℕ) : V :=
  match axis with
  | 0 => {v with a:=bound} | 1 => {v with b:=bound} | 2 => {v with c:=bound}
  | 3 => {v with d:=bound} | _ => {v with e:=bound}

lemma split_le {lo hi t : V} (hl : lo.le t) (hh : t.le hi) (axis bound : ℕ) :
    t.le (hi.update axis bound) ∨ (lo.update axis (bound+1)).le t := by
  rcases hl with ⟨a,b,c,d,e⟩; rcases hh with ⟨f,g,h,i,j⟩
  match axis with
  | 0|1|2|3|_+4 => simp only [V.update,V.le]; omega

def lowOne (n total upper original : ℕ) := max original (n-(total-upper))
def highOne (n total lower original : ℕ) := min original (n-(total-lower))
def V.lower (lo hi : V) (n : ℕ) : V := V.tab fun i => lowOne n hi.total (hi.get i) (lo.get i)
def V.upper (lo hi : V) (n : ℕ) : V := V.tab fun i => highOne n lo.total (lo.get i) (hi.get i)

lemma tightens {lo hi t : V} (hl : lo.le t) (hh : t.le hi) :
    (lo.lower hi t.total).le t ∧ t.le (lo.upper hi t.total) := by
  rcases hl with ⟨a,b,c,d,e⟩;rcases hh with ⟨f,g,h,i,j⟩
  change (max lo.a (t.total-(hi.total-hi.a)) ≤ t.a ∧ max lo.b (t.total-(hi.total-hi.b)) ≤ t.b ∧ max lo.c (t.total-(hi.total-hi.c)) ≤ t.c ∧ max lo.d (t.total-(hi.total-hi.d)) ≤ t.d ∧ max lo.e (t.total-(hi.total-hi.e)) ≤ t.e) ∧ (t.a ≤ min hi.a (t.total-(lo.total-lo.a)) ∧ t.b ≤ min hi.b (t.total-(lo.total-lo.b)) ∧ t.c ≤ min hi.c (t.total-(lo.total-lo.c)) ∧ t.d ≤ min hi.d (t.total-(lo.total-lo.d)) ∧ t.e ≤ min hi.e (t.total-(lo.total-lo.e)))
  simp only [V.total,max_le_iff,le_min_iff]
  omega

lemma V.le_antisymm {v w : V} (h : v.le w) (h' : w.le v) : v=w := by
  cases v; cases w
  simp_all [V.le]; omega

def regCanon (c : V) : Bool :=
  (List.range 10).all fun k => decide (c.code ≤ (c.relabel k).code)
end PentagonCover

namespace PentagonIndependent

open SimpleGraph Finset
open scoped Classical

/-- Index the five rotations first, then the five reflections. This map sends
a new phase index to its old index. -/
def dihedralIndex (d : Fin 10) (i : Phase) : Phase :=
  (⟨d.val % 5, by omega⟩ : Phase) + (if d.val < 5 then i else -i)

private def indexBack (d : Fin 10) (i : Phase) : Phase :=
  if d.val < 5 then i - (⟨d.val % 5, by omega⟩ : Phase) else (⟨d.val % 5, by omega⟩ : Phase) - i

private theorem index_cancel : ∀ (d : Fin 10) (i : Phase),
    dihedralIndex d (indexBack d i) = i ∧ indexBack d (dihedralIndex d i) = i := by
  decide +kernel

private theorem index_comp : ∀ (d e : Fin 10), ∃ u : Fin 10,
    ∀ i : Phase, dihedralIndex d (dihedralIndex e i) = dihedralIndex u i := by
  decide +kernel

private theorem consecutive : ∀ (d : Fin 10) (i : Phase),
    dihedralIndex d (i+1) = dihedralIndex d i + 1 ∨
    dihedralIndex d i = dihedralIndex d (i+1) + 1 := by decide +kernel

private def relabel (d : Fin 10) (a : Cell) : Cell :=
  let i := indexBack d (anchor a)
  if a.val < 5 then rootCell i else if a.val < 10 then coreCell i else excCell i

private theorem relabel_facts : ∀ (d : Fin 10) (a : Cell) (i : Phase),
    (relabel d a = rootCell i ↔ a = rootCell (dihedralIndex d i)) ∧
    (relabel d a = coreCell i ↔ a = coreCell (dihedralIndex d i)) ∧
    (relabel d a = excCell i ↔ a = excCell (dihedralIndex d i)) ∧
    (i ∈ cellMask (relabel d a) ↔ dihedralIndex d i ∈ cellMask a) := by
  decide +kernel

private theorem recell {G v g} (h : Cellulation G v g) (d : Fin 10) :
    Cellulation G (v ∘ dihedralIndex d) (relabel d ∘ g) := by
  constructor
  · intro i x
    exact (relabel_facts d (g x) i).1.trans (h.root _ _)
  · intro x i
    exact (h.neighbors x _).trans (relabel_facts d (g x) i).2.2.2.symm

private theorem reindex_unique (d : Fin 10) (P : Phase → Prop) :
    (∃! i, P (dihedralIndex d i)) ↔ ∃! i, P i := by
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨dihedralIndex d i, hi, fun j hj => ?_⟩
    have h : indexBack d j = i := hu _ (by change P (dihedralIndex d (indexBack d j)); rwa [(index_cancel d j).1])
    rw [← h,(index_cancel d j).1]
  · rintro ⟨i, hi, hu⟩
    refine ⟨indexBack d i, by change P (dihedralIndex d (indexBack d i)); rwa [(index_cancel d i).1], fun j hj => ?_⟩
    rw [← hu (dihedralIndex d j) hj,(index_cancel d j).2]

private theorem recell_size (g : Vertex → Cell) (d : Fin 10) (i : Phase) :
    cellSize (relabel d ∘ g) (coreCell i) = cellSize g (coreCell (dihedralIndex d i)) ∧
    cellSize (relabel d ∘ g) (excCell i) = cellSize g (excCell (dihedralIndex d i)) := by
  constructor
  · apply congrArg Finset.card; ext x
    simpa only [mem_fiber,Function.comp_apply] using (relabel_facts d (g x) i).2.1
  · apply congrArg Finset.card; ext x
    simpa only [mem_fiber,Function.comp_apply] using (relabel_facts d (g x) i).2.2.1

/-- Choose a rotation or reflection of the given dominating pentagon minimizing
any numerical score on the regular and exceptional cell sizes. The vertices with
a unique pentagon neighbor are preserved as an actual finset. -/
theorem canonical_cellulation {G : SimpleGraph Vertex} {v : Phase → Vertex} {g : Vertex → Cell}
    (h : Cellulation G v g) (hc : ∀ i, G.Adj (v i) (v (i+1)))
    (hd : ∀ x, ∃ i, G.Adj x (v i)) (score : (Phase → ℕ) → (Phase → ℕ) → ℕ) :
    ∃ (v' : Phase → Vertex) (g' : Vertex → Cell),
      Cellulation G v' g' ∧ (∀ i, G.Adj (v' i) (v' (i+1))) ∧
      (∀ x, ∃ i, G.Adj x (v' i)) ∧
      (univ.filter (fun x => ∃! i, G.Adj x (v' i))) =
        univ.filter (fun x => ∃! i, G.Adj x (v i)) ∧
      ∀ e : Fin 10,
        score (fun i => cellSize g' (coreCell i)) (fun i => cellSize g' (excCell i)) ≤
        score (fun i => cellSize g' (coreCell (dihedralIndex e i)))
              (fun i => cellSize g' (excCell (dihedralIndex e i))) := by
  let cost (d : Fin 10) := score (fun i => cellSize g (coreCell (dihedralIndex d i)))
                                (fun i => cellSize g (excCell (dihedralIndex d i)))
  obtain ⟨d, _, hmin⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨v ∘ dihedralIndex d, relabel d ∘ g, recell h d, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    rcases consecutive d i with h | h
    · rw [h]; exact hc _
    · rw [h]; exact (hc _).symm
  · intro x
    obtain ⟨i, hi⟩ := hd x
    exact ⟨indexBack d i, by simpa only [Function.comp_apply,(index_cancel d i).1] using hi⟩
  · ext x
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact reindex_unique d (fun i => G.Adj x (v i))
  · intro e
    obtain ⟨u, hu⟩ := index_comp d e
    simp_rw [(recell_size g d _).1,(recell_size g d _).2,hu]
    exact hmin u (mem_univ _)

end PentagonIndependent
namespace PentagonIndependent

open PentagonCover SimpleGraph Finset
open scoped Classical

theorem tab_dihedral (f : Phase → ℕ) (e : Fin 10) :
    V.tab (fun i => f (dihedralIndex e i)) = (V.tab f).relabel e.val := by
  simp only [V.relabel,V.get_tab]
  rfl
private theorem finiteMaskUnique : ∀ a : Cell, (∃! i, i ∈ cellMask a) ↔ 10 ≤ a.val := by
  unfold ExistsUnique
  decide +kernel

lemma unique_iff_exc {G v g} (h : Cellulation G v g) (x : Vertex) :
    (∃! i, G.Adj x (v i)) ↔ 10 ≤ (g x).val := by
  simpa only [h.neighbors] using finiteMaskUnique (g x)

private theorem size_split (f : Cell → ℕ) :
    (∑ i, f i) = (V.tab (fun i => f (rootCell i))).total +
      (V.tab (fun i => f (coreCell i))).total +
      (V.tab (fun i => f (excCell i))).total := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,V.tab,V.total]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14)))))))))))))) =
    (f 0 + f 1 + f 2 + f 3 + f 4) + (f 5 + f 6 + f 7 + f 8 + f 9) + (f 10 + f 11 + f 12 + f 13 + f 14)
  ac_rfl

theorem core_exc_total {G v g} (h : Cellulation G v g) :
    (V.tab (fun i => cellSize g (coreCell i))).total +
    (V.tab (fun i => cellSize g (excCell i))).total = 20 := by
  have H := total_size g
  rw [size_split] at H
  simp only [root_size h,V.tab,V.total] at H ⊢
  omega

theorem exc_total {G v g} (h : Cellulation G v g) :
    (V.tab (fun i => cellSize g (excCell i))).total =
      (univ.filter (fun x => ∃! i, G.Adj x (v i))).card := by
  let f (x : Vertex) : ℕ := if 10 ≤ (g x).val then 1 else 0
  have hf (a : Cell) : (∑ x ∈ fiber g a, f x) = if 10 ≤ a.val then cellSize g a else 0 := by
    by_cases ha : 10 ≤ a.val
    · rw [if_pos ha]
      calc
        _ = ∑ _x ∈ fiber g a, 1 := by
          apply sum_congr rfl
          intro x hx
          simp [f,mem_fiber.mp hx,ha]
        _ = _ := by simp [cellSize]
    · rw [if_neg ha]
      exact sum_eq_zero fun x hx => by simp [f,mem_fiber.mp hx,ha]
  have H := fiber_sum g f
  simp_rw [hf] at H
  rw [size_split] at H
  have r (i : Phase) : ¬ 10 ≤ (rootCell i).val := by change ¬10 ≤ i.val; omega
  have c (i : Phase) : ¬ 10 ≤ (coreCell i).val := by change ¬10 ≤ 5+i.val; omega
  have e (i : Phase) : 10 ≤ (excCell i).val := by change 10 ≤ 10+i.val; omega
  simpa only [r,c,e,if_true,if_false,V.tab,V.total,add_zero,zero_add,unique_iff_exc h,
    card_eq_sum_ones,sum_filter,f] using H

end PentagonIndependent

namespace PentagonIndependent
open SimpleGraph Finset PentagonCover
open scoped Classical

structure Obstruction (G : SimpleGraph Vertex) (v : Phase → Vertex) (g : Vertex → Cell) : Prop where
  shape : Cellulation G v g
  tri : G.CliqueFree 3
  ind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y
  bad : ∀ b : Vertex → Bool, 50 < ∑ x, ∑ y, monoAt G b x y

def edgePair (z : Phase × Fin 8) : Cell × Cell :=
  let i := z.1
  ![(rootCell i,rootCell (i+1)), (rootCell i,coreCell (i+1)),
    (rootCell i,coreCell (i+4)), (rootCell i,excCell i), (excCell i,coreCell i),
    (coreCell (i+2),coreCell (i+3)), (excCell i,coreCell (i+2)),
    (excCell i,coreCell (i+3))] z.2

private def oriented (q : (Phase × Fin 8) × Bool) : Cell × Cell :=
  if q.2 then edgePair q.1 else (edgePair q.1).swap

private def allEdges : Finset (Cell × Cell) := univ.image oriented

set_option maxHeartbeats 4000000 in
private theorem contains_edge : ∀ a b, (a,b) ∈ allEdges ↔ (fixedEdge a b=true ∨ variableEdge a b=true) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem orient_inj : Function.Injective oriented := by
  change ∀ a b, oriented a = oriented b → a=b
  decide +kernel

/-- Any symmetric cell statistic vanishing off the template can be evaluated by summing
its values once over the forty pairs and multiplying by two. -/
theorem sum_edges (F : Cell → Cell → ℕ) (hsym : ∀ a b, F a b = F b a)
    (hoff : ∀ a b, fixedEdge a b=false → variableEdge a b=false → F a b=0) :
    (∑ a, ∑ b, F a b) = 2 * ∑ e : (Phase × Fin 8), F (edgePair e).1 (edgePair e).2 := by
  classical
  let ff (z : Cell × Cell) := F z.1 z.2
  have hzero : ∀ z ∈ (univ : Finset (Cell × Cell)), z ∉ allEdges → ff z=0 := by
    rintro ⟨a,b⟩ _ h
    have hn := mt (contains_edge a b).mpr h
    apply hoff <;> simp_all
  calc
    _ = ∑ z, ff z := (Fintype.sum_prod_type ff).symm
    _ = ∑ z ∈ allEdges, ff z := (Finset.sum_subset (subset_univ _) hzero).symm
    _ = ∑ z, ff (oriented z) := Finset.sum_image (fun _ _ _ _ he => orient_inj he)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply sum_congr rfl; intro e _
      rw [Fintype.sum_bool]
      change F (edgePair e).1 (edgePair e).2 + F (edgePair e).2 (edgePair e).1 = _
      rw [hsym (edgePair e).2 (edgePair e).1, two_mul]

def slot (F : Cell → Cell → ℕ) (i : Phase) :=
  F (rootCell i) (rootCell (i+1)) + F (rootCell i) (coreCell (i+1)) +
  F (rootCell i) (coreCell (i+4)) + F (rootCell i) (excCell i) +
  F (excCell i) (coreCell i) + F (coreCell (i+2)) (coreCell (i+3)) +
  F (excCell i) (coreCell (i+2)) + F (excCell i) (coreCell (i+3))

theorem slots (F : Cell → Cell → ℕ) (hs : ∀ a b, F a b = F b a)
    (hoff : ∀ a b, fixedEdge a b=false → variableEdge a b=false → F a b=0) :
    (∑ a, ∑ b, F a b) = 2 * ∑ i, slot F i := by
  rw [sum_edges F hs hoff,Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl; intro i _
  simp [Fin.sum_univ_succ,slot,edgePair,add_assoc]

lemma V.total_as_sum (f : Phase → ℕ) : (V.tab f).total = ∑ i, f i := by
  simp [V.tab,V.total,Fin.sum_univ_succ,add_assoc]

def paint (m : ℕ) (a : Cell) := m.testBit a.val
def same (m : ℕ) (a b : Cell) : ℕ := if paint m a = paint m b then 1 else 0
def allowed (a b : Cell) := fixedEdge a b || variableEdge a b

variable {G : SimpleGraph Vertex} {v : Phase → Vertex} {g : Vertex → Cell}

lemma Obstruction.le (H : Obstruction G v g) (a b : Cell) :
    cellEdges G g a b ≤ cellSize g a * (if allowed a b then cellSize g b else 0) := by
  have hh (x : Vertex) (hx : x ∈ fiber g a) : neighborsIn G g x b ≤
      if allowed a b then cellSize g b else 0 := by
    split
    · exact neighborsIn_le G g x b
    · rename_i h
      rw [← mem_fiber.mp hx] at h
      simp only [allowed,Bool.or_eq_true,not_or,Bool.not_eq_true] at h
      exact (neighborsIn_impossible H.shape H.tri H.ind x b h.1 h.2).le
  exact sum_le_card_nsmul (fiber g a) (fun x => neighborsIn G g x b) _ hh

lemma Obstruction.zero (H : Obstruction G v g) (a b : Cell)
    (ha : fixedEdge a b=false) (hb : variableEdge a b=false) : cellEdges G g a b=0 := by
  simpa [allowed,ha,hb] using H.le a b

lemma cut_lower (H : Obstruction G v g) (m : ℕ) :
    26 ≤ ∑ i, slot (fun a b => same m a b * cellEdges G g a b) i := by
  have bad := H.bad (fun x => paint m (g x))
  unfold monoAt at bad
  rw [cut_cost] at bad
  have eq (a b : Cell) : (if paint m a=paint m b then cellEdges G g a b else 0) =
      same m a b * cellEdges G g a b := by simp [same,ite_mul]
  simp_rw [eq] at bad
  rw [slots] at bad
  · omega
  · intro a b; rw [cell_edges_symm G g a b]; simp [same,eq_comm]
  · intro a b ha hb; rw [H.zero a b ha hb,mul_zero]

/- ## Weighted cuts on intervals -/

abbrev Mix := List (ℕ × ℕ)

def weight : Mix → ℕ
  | [] => 0
  | (_,w)::l => w + weight l

def coeff : Mix → Cell → Cell → ℕ
  | [], _, _ => 0
  | (m,w)::l, a, b => w * same m a b + coeff l a b

lemma weighted (H : Obstruction G v g) (l : Mix) :
    26 * weight l ≤ ∑ i, slot (fun a b => coeff l a b * cellEdges G g a b) i := by
  induction l with
  | nil => simp [weight]
  | cons mw l ih =>
    obtain ⟨m,w⟩ := mw
    have e (i : Phase) :
        slot (fun a b => coeff ((m,w)::l) a b * cellEdges G g a b) i =
        w * slot (fun a b => same m a b * cellEdges G g a b) i +
        slot (fun a b => coeff l a b * cellEdges G g a b) i := by
      simp only [slot,coeff]; ring
    simp_rw [e]
    rw [sum_add_distrib,← Finset.mul_sum,weight,mul_add,mul_comm 26 w]
    exact Nat.add_le_add (Nat.mul_le_mul_left w (cut_lower H m)) ih

/-- At least one edge in every triple is missing. Charge it the smallest
of the three full edge weights, after scaling to a common denominator. -/
lemma triangle_price {a b c f g h : ℕ} (X Y Z : ℕ)
    (hf : f ≤ b*c) (hg : g ≤ a*b) (hh : h ≤ a*c)
    (cut : a*f + c*g + b*h ≤ 2*a*b*c) :
    X*f + Y*g + Z*h ≤ max ((Y*b + Z*c)*a) (X*b*c + max (Y*b) (Z*c)*a) := by
  let m := min (X*b*c) (min (Y*a*b) (Z*a*c))
  have A : m ≤ X*b*c := min_le_left _ _
  have B : m ≤ Y*a*b := (min_le_right _ _).trans (min_le_left _ _)
  have C : m ≤ Z*a*c := (min_le_right _ _).trans (min_le_right _ _)
  have aux : X*f + Y*g + Z*h + m ≤ X*b*c + Y*a*b + Z*a*c := by
    by_cases hz : 0 < a*b*c
    · apply Nat.le_of_mul_le_mul_right _ hz
      have p := Nat.mul_le_mul_left (X*b*c-m) (Nat.mul_le_mul_left a hf)
      have q := Nat.mul_le_mul_left (Y*a*b-m) (Nat.mul_le_mul_left c hg)
      have r := Nat.mul_le_mul_left (Z*a*c-m) (Nat.mul_le_mul_left b hh)
      have u := Nat.mul_le_mul_left m cut
      zify [A,B,C] at p q r u ⊢
      linarith only [p,q,r,u]
    · have eq : a*b*c=0 := by omega
      have z : m=0 := by
        simp only [mul_eq_zero] at eq
        rcases eq with (e|e)|e <;> simp [m,e]
      rw [z,add_zero]
      simpa only [mul_assoc] using Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left X hf) (Nat.mul_le_mul_left Y hg))
        (Nat.mul_le_mul_left Z hh)
  have e : (Y*b+Z*c)*a = Y*a*b + Z*a*c := by ring
  have d : max (Y*b) (Z*c)*a = max (Y*a*b) (Z*a*c) := by
    rw [max_mul_of_nonneg _ _ (Nat.zero_le a)]
    congr 1 <;> ring
  rw [e,d]
  unfold m at aux
  omega

def line (u p lo hi : ℕ) := u*lo + (u-p)*(hi-lo)

lemma line_bound {l t h : ℕ} (hl : l ≤ t) (hh : t ≤ h) (u p : ℕ) :
    u*t + p*l ≤ p*t + line u p l h := by
  unfold line
  rcases le_total u p with e|e
  · rw [Nat.sub_eq_zero_of_le e,zero_mul,add_zero]
    nlinarith
  · zify [e,hl.trans hh]
    nlinarith

def bound (c lo hi : V) (w : Cell → Cell → ℕ) (p : ℕ) (i : Phase) :=
  let r := rootCell i
  let a := excCell i
  let b := coreCell (i+2)
  let d := coreCell (i+3)
  let x := w b d * c.get (i+2) * c.get (i+3)
  let y := w a b * c.get (i+2)
  let z := w a d * c.get (i+3)
  let u := w r a + w a (coreCell i) * c.get i
  w r (rootCell (i+1)) + w r (coreCell (i+1)) * c.get (i+1) +
    w r (coreCell (i+4)) * c.get (i+4) +
    max (line (u+(y+z)) p (lo.get i) (hi.get i))
        (x + line (u+max y z) p (lo.get i) (hi.get i))

lemma combine_price {l t h u x y z j : ℕ} (p : ℕ) (hl : l ≤ t) (hh : t ≤ h)
    (hj : j ≤ max ((y+z)*t) (x+max y z*t)) :
    u*t+j+p*l ≤ p*t+max (line (u+(y+z)) p l h) (x+line (u+max y z) p l h) := by
  have a := line_bound hl hh (u+(y+z)) p
  have b := line_bound hl hh (u+max y z) p
  rw [add_mul] at a b
  omega

def coreV (g : Vertex → Cell) := V.tab fun i => cellSize g (coreCell i)
def excV (g : Vertex → Cell) := V.tab fun i => cellSize g (excCell i)

lemma capacity (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) :
    cellEdges G g a b ≤ cellSize g a * cellSize g b :=
  sum_le_card_nsmul (fiber g a) (fun x => neighborsIn G g x b) _
    (fun x _ => neighborsIn_le G g x b)

set_option maxHeartbeats 1500000 in
lemma slot_bound (H : Obstruction G v g) {lo hi : V} (hl : lo.le (excV g))
    (hh : (excV g).le hi) (w : Cell → Cell → ℕ) (p : ℕ) (i : Phase) :
    slot (fun a b => w a b * cellEdges G g a b) i + p * lo.get i ≤
      p * (excV g).get i + bound (coreV g) lo hi w p i := by
  let r := rootCell i
  let a := excCell i
  let b := coreCell (i+2)
  let d := coreCell (i+3)
  have tri := triangle_price (w b d) (w a b) (w a d) (capacity G g b d)
    (capacity G g a b) (capacity G g a d) (triangle_capacity G H.tri g a b d)
  have hy : lo.get i ≤ cellSize g a := by
    simpa [excV,a] using (V.le_get.mp hl i)
  have hz : cellSize g a ≤ hi.get i := by
    simpa [excV,a] using (V.le_get.mp hh i)
  have z := combine_price (u:=w r a + w a (coreCell i)*cellSize g (coreCell i)) p hy hz tri
  have q (A B : Cell) := Nat.mul_le_mul_left (w A B) (capacity G g A B)
  have q0 := q r (rootCell (i+1))
  have q1 := q r (coreCell (i+1))
  have q2 := q r (coreCell (i+4))
  have q3 := q r a
  have q4 := q a (coreCell i)
  simp only [r,a,b,d,root_size H.shape,one_mul,mul_one,slot,bound,coreV,excV,V.get_tab]
    at q0 q1 q2 q3 q4 z ⊢
  linarith only [q0,q1,q2,q3,q4,z]

def rejects (c lo hi : V) (n p : ℕ) (l : Mix) : Bool :=
  decide (p*n + (V.tab (bound c lo hi (coeff l) p)).total < 26*weight l + p*lo.total)

lemma rejects_sound (H : Obstruction G v g) {lo hi : V} (hl : lo.le (excV g))
    (hh : (excV g).le hi) (p : ℕ) (l : Mix)
    (ok : rejects (coreV g) lo hi (excV g).total p l) : False := by
  have a := of_decide_eq_true ok
  have b := sum_le_sum (s:=univ) (fun i _ => slot_bound H hl hh (coeff l) p i)
  have total (x : V) : (∑ i, x.get i) = x.total := by rw [← V.total_as_sum,V.tab_get]
  simp only [sum_add_distrib, ← Finset.mul_sum,total] at b
  rw [V.total_as_sum] at a
  have t := weighted H l
  omega

/- ## Moving individual vertices in one cell -/

abbrev Sizes := Cell → ℕ
def topRow (s : Sizes) (a b : Cell) := if allowed a b then s b else 0
def mono (m : ℕ) (E : Cell → Cell → ℕ) (a b : Cell) :=
  if paint m a = paint m b then E a b else 0
def full (s : Sizes) (a b : Cell) := s a * topRow s a b
def price (s : Sizes) (m : ℕ) := (V.tab (slot (mono m (full s)))).total
noncomputable def miss (G : SimpleGraph Vertex) (g : Vertex → Cell) (m : ℕ) (a b : Cell) :=
  mono m (full (cellSize g)) a b - mono m (cellEdges G g) a b

theorem allowed_symm : ∀ a b, allowed a b=allowed b a := by decide +kernel
theorem no_loop : ∀ a, allowed a a=false := by decide +kernel
lemma full_symm (s : Sizes) (a b : Cell) : full s a b = full s b a := by
  simp only [full,topRow,allowed_symm a b]
  split <;> simp [mul_comm]

/-- Every missing monochromatic edge incident to A lowers the price by one.
Both orientations occur in the sum and the diagonal is zero. -/
lemma deficit (H : Obstruction G v g) (m : ℕ) (A : Cell) :
    2 * (∑ b, miss G g m A b) +
    (∑ x,∑ y, monoAt G (fun x => paint m (g x)) x y) ≤ 2 * price (cellSize g) m := by
  let D := miss G g m
  have sym (a b : Cell) : D a b = D b a := by
    simp only [D,miss,mono,full_symm (cellSize g) a b,cell_edges_symm G g a b,eq_comm]
  have diag : D A A = 0 := by simp [D,miss,mono,full,topRow,no_loop]
  have twice : 2 * (∑ b, D A b) ≤ ∑ a,∑ b, D a b := by
    have le (a b : Cell) :
        (if a=A then D a b else 0) + (if b=A then D b a else 0) ≤ D a b := by
      by_cases ha : a=A <;> by_cases hb : b=A <;> simp [ha,hb,diag,sym A a]
    have z := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => le a b))
    simpa [sum_add_distrib,← ite_sum_zero,two_mul] using z
  have add (a b : Cell) : D a b + mono m (cellEdges G g) a b =
      mono m (full (cellSize g)) a b := by
    apply Nat.sub_add_cancel
    unfold mono
    split
    · exact H.le _ _
    · exact le_rfl
  have eq := slots (mono m (full (cellSize g)))
    (by intro a b; unfold mono; rw [full_symm _ a b]; simp only [eq_comm])
    (by intro a b ha hb; simp [mono,full,topRow,allowed,ha,hb])
  unfold monoAt
  rw [cut_cost,price,V.total_as_sum,← eq]
  refine (Nat.add_le_add_right twice _).trans_eq ?_
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => add a b

def row (m : ℕ) (side : Bool) (n : Sizes) :=
  let f (a : Cell) := if side = paint m a then n a else 0
  (V.tab fun i => f (rootCell i)).total + (V.tab fun i => f (coreCell i)).total +
    (V.tab fun i => f (excCell i)).total

lemma row_eq (m : ℕ) (side : Bool) (n : Sizes) :
    row m side n = ∑ a, if side=paint m a then n a else 0 := by
  let f (a : Cell) := if side=paint m a then n a else 0
  change _ = ∑ a, f a
  show (V.tab fun i => f (rootCell i)).total + (V.tab fun i => f (coreCell i)).total +
    (V.tab fun i => f (excCell i)).total = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,V.tab,V.total,add_assoc]
  rfl

def localRow (s : Sizes) (A B C : Cell) (p q : ℕ) (a : Cell) :=
  if a=B then p else if a=C then q else topRow s A a

def best (s : Sizes) (A B C : Cell) (m p q : ℕ) :=
  let n := localRow s A B C p q
  min (row m (paint m A) n) (row m (!paint m A) n)

def need (s : Sizes) (A : Cell) (m : ℕ) :=
  26 + s A * row m (paint m A) (topRow s A)

lemma best_bound (H : Obstruction G v g) (A B C : Cell) (m : ℕ)
    (x : Vertex) (hx : x ∈ fiber g A) :
    let b := fun x => paint m (g x)
    monoDegree G b x ≤ (2*monoDegree G b x - vertexDegree G x) +
      best (cellSize g) A B C m (neighborsIn G g x B) (neighborsIn G g x C) := by
  let n := neighborsIn G g x
  let d := localRow (cellSize g) A B C (n B) (n C)
  have he := mem_fiber.mp hx
  have h (a : Cell) : n a ≤ d a := by
    unfold d localRow
    split_ifs with hb hc
    · exact le_of_eq (congrArg n hb)
    · exact le_of_eq (congrArg n hc)
    · unfold topRow
      split
      · exact neighborsIn_le G g x a
      · rename_i oh
        rw [← he] at oh
        simp only [allowed,Bool.or_eq_true,not_or,Bool.not_eq_true] at oh
        exact (neighborsIn_impossible H.shape H.tri H.ind x a oh.1 oh.2).le
  have low (s : Bool) : row m s n ≤ row m s d := by
    rw [row_eq,row_eq]
    exact sum_le_sum fun a _ => by split <;> [exact h a; exact le_rfl]
  have both : row m (paint m A) n + row m (!paint m A) n = ∑ a,n a := by
    rw [row_eq,row_eq,← sum_add_distrib]
    apply sum_congr rfl; intro a _
    cases paint m A <;> cases paint m a <;> simp
  have e : monoDegree G (fun x => paint m (g x)) x = row m (paint m A) n := by
    rw [monoDegree_cells,he,row_eq]
  have f := low (paint m A)
  have k := low (!paint m A)
  dsimp only [best]
  rw [e,vertexDegree_cells]
  change row m (paint m A) n ≤ (2*row m (paint m A) n - ∑ a,n a) +
    min (row m (paint m A) d) (row m (!paint m A) d)
  omega

lemma incident (H : Obstruction G v g) (A : Cell) (m : ℕ) :
    (∑ b, miss G g m A b) +
      (∑ x ∈ fiber g A, monoDegree G (fun x => paint m (g x)) x) =
    cellSize g A * row m (paint m A) (topRow (cellSize g) A) := by
  have eq (x : Vertex) (hx : x ∈ fiber g A) :
      monoDegree G (fun x => paint m (g x)) x =
      ∑ b, if paint m A = paint m b then neighborsIn G g x b else 0 := by
    rw [monoDegree_cells,mem_fiber.mp hx]
  rw [sum_congr rfl eq,Finset.sum_comm (s:=fiber g A),← sum_add_distrib,row_eq,Finset.mul_sum]
  apply sum_congr rfl; intro b _
  by_cases e : paint m A = paint m b
  · simp only [miss,mono,e,if_true]
    exact Nat.sub_add_cancel (H.le A b)
  · simp [miss,mono,e]

lemma local_cut (H : Obstruction G v g) (A B C : Cell) (m : ℕ) :
    need (cellSize g) A m ≤ price (cellSize g) m +
      ∑ x ∈ fiber g A, best (cellSize g) A B C m (neighborsIn G g x B) (neighborsIn G g x C) := by
  have ind : ∀ x ∈ fiber g A, ∀ y ∈ fiber g A, ¬ G.Adj x y := by
    intro x hx y hy e
    have u := edge_allowed H.shape H.tri H.ind e
    rw [mem_fiber.mp hx,mem_fiber.mp hy] at u
    exact Bool.false_ne_true ((no_loop A).symm.trans (by simpa only [allowed,Bool.or_eq_true] using u))
  obtain ⟨b,hb⟩ := flexible_cut G (fun x => paint m (g x)) (fiber g A) ind
  have a := H.bad b
  have r := deficit H m A
  have y := incident H A m
  have z := sum_le_sum (s:=fiber g A) (fun x hx => best_bound H A B C m x hx)
  rw [sum_add_distrib] at z
  unfold need
  omega

lemma rectangle_bound (H : Obstruction G v g) (B C : Cell) (m : ℕ)
    (allowedBC : allowed B C=true) (eq : paint m B=paint m C) (x : Vertex) :
    neighborsIn G g x B * neighborsIn G g x C ≤ price (cellSize g) m - 26 := by
  have a := H.bad (fun x => paint m (g x))
  have b := deficit H m B
  have c := single_le_sum (f:=miss G g m B) (fun i _ => Nat.zero_le _) (mem_univ C)
  have e := missing_rectangle G H.tri g x B C
  have d : miss G g m B C = cellSize g B * cellSize g C - cellEdges G g B C := by
    simp [miss,mono,full,topRow,eq,allowedBC]
  rw [d] at c
  omega

/- ## A local certificate on three cells -/

noncomputable def pairs (G : SimpleGraph Vertex) (g : Vertex → Cell) (A B C : Cell) :=
  ∑ x ∈ fiber g A, neighborsIn G g x B * neighborsIn G g x C

lemma cross_bound (H : Obstruction G v g) (A B C : Cell) :
    pairs G g A B C + pairs G g B C A ≤ cellSize g C * cellEdges G g A B := by
  let w (x y : Vertex) : ℕ := if G.Adj x y then 1 else 0
  have p (x y : Vertex) :
      w x y * neighborsIn G g x C + neighborsIn G g y C * w y x ≤ cellSize g C * w x y := by
    by_cases h : G.Adj x y
    · simpa [w,h,h.symm] using adjacent_neighbors_bound G H.tri g h C
    · have h' : ¬ G.Adj y x := fun f => h f.symm
      simp [w,h,h']
  have z := sum_le_sum (s:=fiber g A) fun x _ => sum_le_sum (s:=fiber g B) fun y _ => p x y
  have e : (∑ x ∈ fiber g A,∑ y ∈ fiber g B, neighborsIn G g y C * w y x) =
      pairs G g B C A := by
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum]; rfl
  simp only [sum_add_distrib] at z
  rw [e] at z
  simp only [← Finset.mul_sum,← Finset.sum_mul] at z
  exact z

def score (s : Sizes) (A B C : Cell) (p q : ℕ) : Mix → ℕ
  | [] => 0
  | (m,w)::l => w * best s A B C m p q + score s A B C p q l

def due (s : Sizes) (A : Cell) : Mix → ℤ
  | [] => 0
  | (m,w)::l => w * ((need s A m : ℤ) - price s m) + due s A l

lemma due_le (H : Obstruction G v g) (A B C : Cell) (l : Mix) :
    due (cellSize g) A l ≤
      ((∑ x ∈ fiber g A, score (cellSize g) A B C
        (neighborsIn G g x B) (neighborsIn G g x C) l : ℕ) : ℤ) := by
  induction l with
  | nil => simp [due,score]
  | cons mw l ih =>
    obtain ⟨m,w⟩ := mw
    simp only [due,score,sum_add_distrib,← Finset.mul_sum,Nat.cast_add,Nat.cast_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    have e := local_cut H A B C m
    omega

/-- Each row uses a cut for the missing rectangle, a nonnegative multiplier
for the next pair, a signed transfer across it, and a family of flexible cuts. -/
structure Row where
  cell : Cell
  mask : ℕ
  mul : ℕ
  send : ℤ
  cap : ℕ
  mix : Mix
  deriving Inhabited

def checkRow (s : Sizes) (a b c : Row) : Bool :=
  let A := a.cell
  let B := b.cell
  let C := c.cell
  allowed B C && (paint a.mask B == paint a.mask C) &&
  (List.range (s B+1)).all fun p => (List.range (s C+1)).all fun q =>
    decide (p*q ≤ price s a.mask - 26 →
      (score s A B C p q a.mix : ℤ) + a.send*p + ((c.mul:ℤ)*s B-c.send)*q ≤
        a.cap + ((a.mul:ℤ)+c.mul)*p*q)

def bill (s : Sizes) (a : Row) := due s a.cell a.mix - (s a.cell:ℤ)*a.cap

noncomputable def flow (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b c : Row) : ℤ :=
  a.send * cellEdges G g a.cell b.cell - (a.mul:ℤ) * pairs G g a.cell b.cell c.cell

set_option maxHeartbeats 1500000 in
lemma good_row (H : Obstruction G v g) (a b c : Row)
    (test : checkRow (cellSize g) a b c) :
    bill (cellSize g) a + flow G g a b c ≤ flow G g c a b := by
  let A := a.cell
  let B := b.cell
  let C := c.cell
  let s := cellSize g
  let d := neighborsIn G g
  simp only [checkRow,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at test
  obtain ⟨⟨ok,col⟩,le⟩ := test
  have z := sum_le_sum (s:=fiber g A) fun x _ =>
    le (d x B) (Nat.lt_succ_of_le (neighborsIn_le G g x B))
       (d x C) (Nat.lt_succ_of_le (neighborsIn_le G g x C))
       (rectangle_bound H B C _ ok col x)
  simp only [sum_add_distrib,← Finset.mul_sum, mul_assoc ((a.mul:ℤ)+c.mul),
    ← Nat.cast_mul,← Nat.cast_sum,sum_const,smul_eq_mul] at z
  have src : (∑ x ∈ fiber g A, d x B) = cellEdges G g A B := rfl
  have dst : (∑ x ∈ fiber g A, d x C) = cellEdges G g C A := cell_edges_symm G g A C
  have prod : (∑ x ∈ fiber g A, d x B * d x C) = pairs G g A B C := rfl
  have mass : (fiber g A).card = s A := rfl
  rw [src,dst,prod,mass] at z
  have cross := Nat.mul_le_mul_left c.mul (cross_bound H C A B)
  zify at cross
  have q := due_le H A B C a.mix
  change due s A a.mix ≤ ((∑ x ∈ fiber g A, score s A B C (d x B) (d x C) a.mix : ℕ) : ℤ) at q
  unfold bill flow
  dsimp only [s,d,A,B,C] at z q cross ⊢
  simp only [Nat.cast_mul] at z
  linarith only [z,q,cross]

def localTest (s : Sizes) (a b c : Row) :=
  checkRow s a b c && checkRow s b c a && checkRow s c a b &&
    decide (0 < bill s a + bill s b + bill s c)

lemma local_sound (H : Obstruction G v g) (a b c : Row)
    (test : localTest (cellSize g) a b c) : False := by
  simp only [localTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨x,y⟩,z⟩,w⟩ := test
  have u := good_row H a b c x
  have v₁ := good_row H b c a y
  have v₂ := good_row H c a b z
  omega
/- ## Exhaustion of the size profiles -/

def cells (c t : V) (a : Cell) :=
  if a.val < 5 then 1 else if a.val < 10 then c.get (anchor a) else t.get (anchor a)

lemma cells_eq (H : Obstruction G v g) : cells (coreV g) (excV g) = cellSize g := by
  have split : ∀ a : Cell, (∃ i, a=rootCell i) ∨ (∃ i, a=coreCell i) ∨ (∃ i, a=excCell i) := by
    decide +kernel
  have tags : ∀ i, (rootCell i).val < 5 ∧ ¬(coreCell i).val < 5 ∧ (coreCell i).val < 10 ∧
      ¬(excCell i).val < 5 ∧ ¬(excCell i).val < 10 ∧
      anchor (coreCell i) = i ∧ anchor (excCell i) = i := by decide +kernel
  funext a
  rcases split a with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [cells,coreV,excV,tags i,if_true,if_false,V.get_tab,root_size H.shape]

def Excluded (c t : V) := ∀ G v g, Obstruction G v g → coreV g = c → excV g = t → False

/-- Entries are little-endian. Each cut uses 14 color bits (the last
cell can be fixed by complementing the cut), then its weight. -/
def readMix (u len width : ℕ) : Mix :=
  (List.range len).map fun i =>
    let v := u >>> (width*i)
    (v%16384, (v >>> 14) % (2^(width-14)))

def readRow (u : ℕ) : Row × ℕ :=
  let n := (u >>> 31)%8
  let r : Row := ⟨Fin.ofNat 15 (u%16), (u >>> 4)%16384, (u >>> 18)%4,
    (((u >>> 20)%16:ℕ):ℤ)-4, (u >>> 24)%128, readMix (u >>> 34) n 18⟩
  (r, u >>> (34+n*18))

def leaf (c l h : V) (n code : ℕ) : Option ℕ :=
  if code%16=15 then
    let a := readRow (code >>> 4)
    let b := readRow a.2
    let d := readRow b.2
    if l=h ∧ localTest (cells c l) a.1 b.1 d.1 then some d.2 else none
  else
    let small := code%32 < 16
    let bits := if small then 5 else 14
    let width := if small then 18 else 25
    let p := (code >>> 5) % (2^bits)
    let lmix := readMix (code >>> (5+bits)) (code%16) width
    if rejects c l h n p lmix then some (code >>> (5+bits+code%16*width)) else none

lemma leaf_sound (c t l h : V) (hl : l.le t) (hh : t.le h) {code tail : ℕ}
    (test : leaf c l h t.total code=some tail) : Excluded c t := by
  intro G v g H ec et
  subst c t
  unfold leaf at test
  split at test
  · dsimp only at test
    split at test
    · rename_i ok
      obtain ⟨eq,a⟩ := ok
      rw [← eq] at hh
      have e := V.le_antisymm hl hh
      rw [e,cells_eq H] at a
      exact local_sound H _ _ _ a
    · contradiction
  · dsimp only at test
    split at test <;> split at test <;> first | contradiction | exact rejects_sound H hl hh _ _ (by assumption)

/-- Zero splits a box on one axis. Tag 15 checks a single profile.
The other tags give the number of cuts in a weighted interval bound. -/
def tree (c : V) (n : ℕ) : ℕ → V → V → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel+1, lo, hi, code =>
    let l := lo.lower hi n
    let h := lo.upper hi n
    if code%16=0 then
      let axis := (code >>> 4)%8
      let mid := (code >>> 7)%16
      match tree c n fuel l (h.update axis mid) (code >>> 11) with
      | none => none
      | some rest => tree c n fuel (l.update axis (mid+1)) h rest
    else leaf c l h n code

lemma tree_sound (c t : V) (fuel : ℕ) {lo hi : V} {code tail : ℕ}
    (hl : lo.le t) (hh : t.le hi) (test : tree c t.total fuel lo hi code=some tail) :
    Excluded c t := by
  induction fuel generalizing lo hi code tail with
  | zero => simp [tree] at test
  | succ f ih =>
    obtain ⟨a,b⟩ := tightens hl hh
    simp only [tree] at test
    split at test
    · split at test
      · contradiction
      · rename_i rest sub
        rcases split_le a b ((code >>> 4)%8) ((code >>> 7)%16) with left|right
        · exact ih a left sub
        · exact ih right b test
    · exact leaf_sound _ _ _ _ a b test

lemma row_sound (c t : V) (code : ℕ)
    (h : (tree c t.total 16 (V.fill 0) (V.fill t.total) code).isSome) : Excluded c t := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  apply tree_sound c t _ _ _ hu
  · simp [V.fill,V.le]
  · simp only [V.fill,V.le,V.total]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.H1.lean#L2319-L2371 (via LTS Wiki)
def rowShapes (n a b : ℕ) : List V :=
  let rem := 20-n-a-b
  (List.range (rem+1)).flatMap fun c =>
    (List.range (rem-c+1)).map fun d => V.mk a b c d (rem-c-d)

lemma mem_shapes {v t : V} (total : v.total+t.total=20) : v ∈ rowShapes t.total v.a v.b := by
  rcases v with ⟨a,b,c,d,e⟩
  change a+b+c+d+e+t.total=20 at total
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr ?_,List.mem_map.mpr ⟨d,List.mem_range.mpr ?_,?_⟩⟩
  · dsimp;omega
  · dsimp;omega
  · dsimp;congr 1;omega

def runMany (n : ℕ) : List V → ℕ → Option ℕ
  | [], tape => some tape
  | c::cs, tape =>
    if regCanon c then
      match tree c n 16 (V.fill 0) (V.fill n) tape with
      | none => none
      | some tail => runMany n cs tail
    else runMany n cs tape

lemma runMany_sound (cs : List V) (c t : V) {tape tail : ℕ}
    (hc : c ∈ cs) (hcan : regCanon c=true) (h : runMany t.total cs tape=some tail) :
    Excluded c t := by
  induction cs generalizing tape with
  | nil => simp at hc
  | cons z zs ih =>
    simp only [runMany] at h
    split at h
    · split at h
      · contradiction
      · rename_i u hu
        rcases List.mem_cons.mp hc with eq | yz
        · subst z
          exact row_sound c t tape (Option.isSome_iff_exists.mpr ⟨u,hu⟩)
        · exact ih yz h
    · rename_i hz
      rcases List.mem_cons.mp hc with eq | yz
      · subst z; contradiction
      · exact ih yz h

def checkedBand (tapes : ℕ → ℕ → ℕ → ℕ) (n b : ℕ) : Bool :=
  (List.range (20-n-b+1)).all fun a =>
    (runMany n (rowShapes n a b) (tapes n a b)).isSome

lemma checkedBand_sound {tapes : ℕ → ℕ → ℕ → ℕ} (c t : V) (total : c.total+t.total=20)
    (canon : regCanon c=true) (ok : checkedBand tapes t.total c.b=true) : Excluded c t := by
  have sz : c.a<20-t.total-c.b+1 := by change c.a+c.b+c.c+c.d+c.e+t.total=20 at total;omega
  obtain ⟨tail,ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok c.a (List.mem_range.mpr sz))
  exact runMany_sound _ c t (mem_shapes total) canon ht

lemma finish (all : ∀ c t : V, c.total+t.total=20 → 5≤t.total → t.total≤12 →
    regCanon c=true → Excluded c t) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1.H2 := by
  intro G tri w d m _ _ _ _ _ _ _ v cycle dom X _ few many ind
  by_contra! bad
  obtain ⟨g,h⟩ := classify G tri v cycle dom
  obtain ⟨v',g',h',_,_,hX,hmin⟩ := canonical_cellulation h cycle dom
    (fun c _ => (V.tab c).code)
  have member (x : Vertex) (hx : ∃! i, G.Adj x (v' i)) : x∈X := by
    rw [←show univ.filter (fun x => ∃! i, G.Adj x (v' i)) = X from hX]
    exact mem_filter.mpr ⟨mem_univ _,hx⟩
  have ob : Obstruction G v' g' :=
    ⟨h',tri,fun x hx y hy => ind x (member x hx) y (member y hy),bad⟩
  have eq : (excV g').total=X.card := (exc_total h').trans (congrArg Finset.card hX)
  have canon : regCanon (coreV g') = true := by
    apply List.all_eq_true.mpr
    intro k hk
    apply decide_eq_true
    have e : k < 10 := List.mem_range.mp hk
    simpa only [coreV,← tab_dihedral _ (⟨k,e⟩ : Fin 10)] using hmin ⟨k,e⟩
  exact all (coreV g') (excV g') (core_exc_total h') (by omega) (by omega) canon G v' g' ob rfl rfl

/-- Witnesses for 1572 regular profiles, in the order of rowShapes.
The search used linear programming to choose cuts. Only this data and the
integer checks above enter the proof. -/
def tapes (n a b : ℕ) : ℕ :=
  if n=5 then
    if a=0 then
      if b=0 then 0x314a002314a002214a102214a0c2314a002314a00201361601374a008aa5000d16a030506e9419a50472a30c400ecac534a14529818d528334a08e147188010a508110a506118a500118a50011ba508100f74a0019a5000b9ea012ccae9429a584cd5b0c00ee44012e9401134a0018e88032a19019a588110a508110a506118a580118a58011ba50611ba50811f2d4ee9419a5a031ba50c100b981006ba50034d2c0124c4008d28608dd28534b0a604a188019a588119a586110a506118a580118a58011ba50011ba50611ba50811cc88ae9419a59431ba50011042c0110808421210a4842968390042e1030b40c092584296940424810b44190c0afd2e9419bd896f621c8b044202006e940048810019a500111a58010010042e0430b10c09094029691042c8030302bf3ba50689d19c892696c110808019a50012204006e9429a58630250c669620466961846696004629600462960046e940046e940046e940046e94204ae9419a58532250c6e94004410b004420220848429662d0042e00040296900100c0afe2e9436524d70214f08c6b6f95080801ba50012204006e94004410b00442021084882966310042e1c30b20c28830269a10a5a40040302bf1f075ee9429c89e69610e8a054202006e940048810019a580111a58010010042e0430b10c090540296900100c0afceed439a58638218a5853825150808019a580122040002dd2802669600a1b1005b319a588119a580119a580119a580118a580119858011185801208084212608598d1010b840c2c830a40c09a684216920424810b469d0c0afcae1429858430208d08080198580122040066160044616004004010b810c2c43024110085a40040302bf1985801420200661600488100198580111858010010042e0430a2050085a40040302bf198580142020066160048810019858011985801198580119858011985801 else
      if b=1 then 0x18a54011aa540118a54011aa544110a506118a54011aa54611aa506110a506118a54011aa54811aa546110a508110a506118a50011ba50aa9514685431aa54811aa508110a508110a506118a500100100a55c439510605054014b800100606bcae942aa54667e58d000dd28009003ba50ea9524686a31f9792a9513a52831aa54811dd28e2947884294204429418462940047e5e2ba506a9550cae941aa544e7e50d2e941aa545e5ea0c045d28006a95002cc4805331ba50665612a51c32e2d476561ba50ea9419a52c5200354a2c5282ba56c6214a102214a0c2216a002374a102374a102374a102374a10201ee9400364a8019a500259804ba5002cd2800d76a00c26574a0c780514a0acacc21101ba516294122776310b506110b504110b58011ba50611ba50611ba50611ba50813ba506696172d6032ba506694199d8576271076564ba51269614d88c742e944014dac274a08ec4f18dd28734a08e850199019b586110b506110b504110b58011ba50011ba50411ba50611ba50812ba5066d614d894300f74a0069b5802a6840154c02f93a016e9401336b005b31ba506c9d29b594319b586119b584110b504110b58011ba50011ba50011ba50611ba50812ba5066f614d89431ba50011052c011090842d64150052e000402d6900100d0afc7e942dd08ee9439bdaa44202006e940048810019b580111b58010010052e0434a20d00b5a40040342bf3ba5126d621d0a6342020066d6004881001f2f4ee9459b58634214d8b2519b588119b586119b580119b580110b580119958011052c01209084252209599a6014b840d2c434a20d0993642569204248040342bf2b850a65610d08634202006656004881001995801119580110958854014b810d2c43424150095a40040342bf2bad0a65610d0863420200665600488100005e5e804a85004ccac00d36200271a005b51995881199580119958011995801 else
      if b=2 then 0x214a0c2354a0c2214a0c2354a0c2214a102214a0c2354a8c2354a102214a102214a0c2354a902354a10233b50cd28514a3c6214a102214a0c2774a0d52a2b2f3c6974a0d52a2cd0d06354a9023bb51d528314a4c63bb50c528214a286214a102214a0c2374a102374a102374a10204ee940113a50039a5002ccac034500d6ec4042a9400d34a00a995812c528091546a9411d48829470c42d410442d60046e941846e941846e94204065d2800e34a0044848010b5803ca004b27403cdac014e9400d66374a0c244002dd2801a8bd00b36a00c9a5001268402ed442d418442d410442d60046e941046e941846e942047cbd2ba5066f458cbc9d4ba5126d618d8b442ba50ac9d59b5ac319b5861199584110b504110b58011ba50411ba50611ba50813ba506c9d29b5847427916e9459b58d34211d8be42ba50e6d620d09e31ba50674229b594319b586119948411194841199580111958010010052e0434b10d090540256900100d0afcae1419958625610f09044202006656004881001bad0a65615f8943199588119958611995801 else
      if b=3 then 0x214a102354a102214a102354a10239b51c5290108528408d5284095d2833a50c528f19452821b92c42168042374a102374a10200f67600574a00eaa5002aed40092f20142a396a0d52873b124528216a78a514a08ea4a1085a0108dd28308dd2840801dd08045d280096d6002b3b0020da8028a804d9d803dd2800aa9400736a0068d08039a802aa5004cd2801536200da621680822168042374a0c2374a102b74a12dac61a164600bcbd0079a1006ba50034da8015506e941a2f526d410d0a04119486111958411ba50611ba50811ba5066d614d88c31ba5066d614d88c31ba50a6d610d89231994861119486111948411b850665615f08c31b850a65610d894319958811994861 else
      if b=4 then 0x1dde8629410b40c31aa50574a10b40c318a50577210f48e32aa54675210b494338a50575220f48835291042d00846a95204ee9421d88474a31b488652b94aa9528bc8a29435dcac4219c862b45086e94204b6d22cd096e94c8c6e9419b48434238c465218446561046e94204ae9415b58474250c6e9419b58474230d66521bad2c2119486111948411b850665615f88c31994881 else
      if b=5 then 0x1aa50c672708b3725ba5096d2c8c4652184465610472d42ba50434258d06521bad242119486111948411b850667210f08c3 else
      if b=6 then 0x11948611194841 else
      0
    else
    if a=1 then
      if b=1 then 0x62941846a9419d28629468c02cd28012294008b2b00433220314a102314a0c2374a102006e9400545a8049b500122d60125079a96ba50ea943195bc422000ae9400d34a0035d08010cac012d0629420462941846e941846e942046e94284ae9419d0866d650c40005ba5005cdac01874200832b007d419b586119a586118a50611ba50411ba50611ba50811f2f4ae9419b59431ba50a6d610d09431ba50a6d611d094319b586119b584119a58412e2f56e9459b589342f907cbd2ba50e6d610d09e419b588119b586119b584119b5801 else
      if b=2 then 0x6a941846a95184a294122d5421aad4611e2d4aa9518a518328a50475a508b9a12ba516ab5c8c76561ba51aab5c8c6e942aa50574a1595a2400374a003aad402552800a65a0023a50041522001374a00555a8018ad4044528017d06296184ee941aad451a968c76564ba506ab5145aee44ba50665611d2a2306bba506bba500d4da809e65609568354a2c5284ba90acadc20c52c308dd28308dd28308e694b74a0cda97194dac23a10a2d6d19dd28336b0ccac245ebc86406e9439b586656162f5c419b506118a58611ba50411ba50612ba5066d618d28516b691ae942b2f4e6d610d0bc41ba50e6d610d09a319b586119b484119b48411ba5066d610d08c31ba50a6d611d092319b58611995841 else
      if b=3 then 0x15d696a94a8872d45aad462d421d2ac41aad0575210b50c31d9686e946aad7231d958ae942aad6633ba50974a21b51e31005b292556833a90cda8516a12e95b310ca4714a444374a0c2036e9400336b0019958018e9401a5000ee9402ee9400736b0051d48018cac01c546e9439d4866d439a52a41995866963086e94184ee9419b58434268d2e9419d08a6d61995887421195b061ba50a6d611d092319958611ba5066d610d08a31ba5066d611d08c31994861 else
      if b=4 then 0x6ab415d4842d030c046ca4026e9400d55a80a9b50062ea4030546e942aad0a6d4199488752994bddd282a26d61303a10d4f32bad06e9429b58665625d4a4511b586e9421949831ba5066d610d08a3 else
      if b=5 then 0x11d4846d21aad4e3 else
      0
    else
    if a=2 then
      if b=2 then 0x1d9586e941aad0a6d625d2a454d9592e943aad0a6d4d904802cd9481a55680b68ad0a736a03f741ba506100bcd480add2812dd2800e6d60252800b9a900374a002a2b4084dac01b50a6d619a50465658c6e9429b58475211b59a419b586119b5841 else
      if b=3 then 0xbb29003ba5003556a01e6d400ebad007551d958ee941aad4974a11b5a852d958ae942aad4a6d479048002d948055d2802e6d600eba5009d41d9486e941aad466d43904816ca4574a1d568536b1aea5b28cdac374a0aea4818dd68374a0cdac332b0ae94a29101ba5166d610d4a23 else
      0
    else
    if a=3 then
      if b=3 then 0x3b290cdac355a8dd284bad34a3b290ddac374b0d56a72010 else
      0
    else
    0
  else
  if n=6 then
    if a=0 then
      if b=0 then 0xc5280088528308c528008c52800803ba5001d52800e89500534a004185802ca8dd28330b0c5287189000d74a012aa500dcd2800e61601b1c101322d4020e14049dc80085284088528308c52c008c52c008dd2840821fa5028ec6c0126940628858313a501f11aa0b8294119ae374a0cc6c316a89d28b20903225446d42185842b44052c054ba51276a39a5849a9f10400dd280099020001ee9400b3a10059a50038cac01bd000f87a0178fd01334b0047ad0011d28024d46694004c810010a508110a506118a580118a58011ba50611ba5081331f5470aa1a5b016b0106e94184c800dba5005c6d402596900497b00fd41ba5001420200025d280053a20023910061b50028a014bb500c4d2c0543620362600770201174a0059a50024cac014742009ea8408015d68934b1ae05e18dd28344ebcd2dc1a1019a586110a506118a580118a58011ba50011ba50611ba50811ba50a133bd08c9d21a58030010042e0430b10c090840296900100c0afcaa941a2f462f628d480001ba5001420200004010b800101a5a4410b21100c0afc820210848421610a484296a554042e1430b50c093494296990424c10b48660c0afdaa9468a595302f0d480003ba50e696170f4589d711080dde8209903ba50670249a584382b90004010b810c2c430241500a5a40040302bf01574a00e9a5802b93a015322013a8a406696005080802ba50ecbd69a5b2319a586119a584118a580118a58011ba50011ba50011ba50011ba50811ba50011042c012084842964210042e00040296900100c0afcae9419a58432228d480801ba50013206006e94004532223a50892900cc20250848821640a5a277810b850c2cc30a50c09ac84296970425810b51b60c0afc4a94004410b0044a94004420231849106010b840c2d030249611a5a581092042d1064302bf2ba50a69610e082342021090852c832054a40008052d200201815fb3252ab9138a160188424214b20c815290002014b4800806057e0c0100d52800a10000300580a05202006e94004c818019a5801230f506b6305ac031080842121085942968508042e1030b40c092084296920424810b44190c0afc8a9410e08829600c890911c88450b00c8eb421a58438200c004010b810c2c830242901a5a4410b200c0c0afcae9429a58438208d08000815290244a0860482a014b4800806057ee4a4b0a96a1a1006002054a409128218120a8052d200201815f830040557a1452c21c1046840000c01602814808019a580132060066960044696004004010b810c2c8340296900100c0afc7ef479a58512b23bd103029954808019a58013206007cdd2ba51669620d0a8419a586119a580119a580118a5801198580121ad843222062c0360808c21250859ab9810b850c2cc30a60c09af84216980426010b52760c0afc8e1421858432200d02022084902166b6128521481412054430a10c0a0a442169228588a14465c0c0afcaa142885843a208d08000266a4850b10d0803238d0861610e88031080842121184946168504042e1030b20c28c302689d185a481092042d1974302bf2b850a61610c88234202101084242486a92130a08085c18616418518604cf3a484c902124085a32e86057e810110424810b35b094290a40a0902a218508605052210b49142c450a232e06057e0c0aad4289d843a200d080001802c010290100330b002640c00cc2c0088c2c009040421090842ccab8085c18616418518604d04210b4b82124085a24c86057e230b002002050a409028218520c8042d200201815f8c42c00a100002484802210b0020020085c08616218120880c2d200201815f8cc2c00a100010042e0430b10c090440909900100c0afc0040a14812050430a4190085a40040302bf060310b002840000c016008148080198580132060066160044616004004010b810c2c43024110085a40040302bf1bad0a61610c08235202006616004c818019858011985801198580119858011985801 else
      if b=1 then 0x62950046a9410462950046a95104429418462950046a951846a94184429418462950046e945aa549181a0c6a951846a9518a544a94122554410a506118a54012040441091042c814b83d50a55c839510654418520606125014b830a50c29548650606bd6e945aa5501a1b0d400d56a10980035f2f019ba500f552a06b4c6ab5104c00dd28d54a8d3039195d28d54a9b30381890003b2d001ba5004d52a00e76a00314a805551e254629520ad18310a506110a504100100a55c439510605054014b800100606bcae941aa54418130d400dd681098002574a0099528013cfc015a9501c4c08010a540a4b35d28754a91303e1a0000974a004aa5401b3120144c04dd2800ac5e00b54a801268402ea1801ba50aa951a6a60300bb2b007ba5004d52801889501228954a9cd28314a90780a21103005b3b0d528334a0c6d4614a6ca00ea9401514a0065da8032990010b506110b504110b58011f9f8ee941aa5461a1610ae941b9786a9550dae941aa544189d0c015d2800ea95006b2b0033a50008e94014556e9429da86656a0c80003dd28025d2800e6d600532b00222d4023a96cac574a0d52833a5448574a14da823a5186400c80048a50011d2800c76200866574a14cac51e11c528e219010b506110b504110b58011ba50611ba50611ba506101374a0019b500106940134d274a419d842d69052c044ba50a76219b50a676159daa53203f4a1592a536b09d294215d28536a10e8491a10100006e9400b36b0039958021d2801c76200a2a574a0cda8333b08ec4b21901ba50a74229b50a67671042d418442d410442d60046e941046e941046e94184b3625ba5066f6a0d2e941b074689d39b5ae400974a0079b58042684014e9400e68374a0428404019d28664ea0dac01a5528b16b28685918003ba50a6d621d0846767910815d28536b0a7849199000974a00d9b580306c401a4c66d618466d610442d410442d60046e940046e941046e94184ae9419b58834240c6e94004414b004424210b59054014b800100b5a40040342bf2ba5066d614d08a35202006e94084c81801ba500123074474251959414b010824220948825620b5a185414b840d2c834a40d09a2842d6950425414b4ba50d0afdae9469b594362b0d480801bad02132060066d600486d610f08414b00c004014b810d2883402d6900100d0afc73622ba50e6d611d098452020066d6084c81802ba5126d628d88476281066d618466d610466d600442d600466560044e1421958434200d024220948c256669d052e1434b50d092c94256930424810b4052da064342bf2242443421072c030010052e0434220d0242640040342bf2a850a25610d88634200004e1421958434200c0040a1481205043424150095a40040342bf1285043e220958434200018e3471959436228c2003052020066f6084c8180199580111958010010052e0434b10d090540256900100d0afc6e3429958434218d480801995801320600ae3429f89665614d0a84199586119958011995801 else
      if b=2 then 0x214a0c2354a0c2214a0c2354a0c2514a0b12aa108528308d52a309d528314a0912af18f12a714a344214a0c23f2f0dd28354aa46374a08260001ecfc00ae9402554a809136aa54629525dab6300b54a0029da801c52800534a008e8216a082216804238c09dd28354ab86d74a0d52a24d4e863b2b0d52a274a30600b67601774a0031d2802d9980003b6a007ba50024cac01a2d400e45a8010d28044b15d28f54a0c7a4632b7484406a9438a50875288c42d410442d00846e941846e9418401792a026e9400334b004d31f2f4ee9429d88a6d61995aa52d95aae9419d0bc3320574a24da8732b20ec5921ee84374a2452961885a820885ac008dd28208dd2830808ba5001ce9400a65600826574a0d93a536b0c684f20dd68209901dd08ae9429b58a65620d0a051ba51e6d621d8ac3199584110b504110b58011ba50411ba50611f27473424ba50a6d611d0a255ba5126d650d8b234ba5166d650d0b231cd88ae9449b58534211d8a0519b5861199484111948411995801130744656107ac034090902564821052e0c34b30d091a7425692042481493052d9430342bf3b8506a1449958c3c2591480801b8d066d6108c8180199580111958010010052e0434b10d090540256900100d0afc6eb429958476228d4808019b5841320600756b69958d3e21472f0419958611994841 else
      if b=3 then 0x68a5059b5c886c956aa506294e0c735a58a52a201754a0028da800c5280184c774a2aa50574a30b49a410b40211ba516a951995ac31aa5066f2199c8974a12a51c5007ba500daa54014de800665600da86400ed52a0462f2026ba5012931cfc86a9439d496294e1042d00846e9418400edec00767601b74a0031d28034a0dd2843a108dec232b2c83b2915d2823a908da8a21101aa5462d418a54875259042d010442d00846e94184b7626ba5066f6c0c016cac022e940033a10049b50030684016d46e9429b50665221d09641ba5066d419a50874261046561046e941846e9419b58434230c6e9419b58434228c6e9419b58434230c6e9429b48834240c465218446521046e1419958434230c783d2aa51265624f0a441994861 else
      if b=4 then 0x1c9c8a2d028a50567a6106a9418b48475230c42d008476522ba50974a11b49e44ba50a6d415bd0965221d4b05220006cb502f54a805aa50084ea40386f20236a314a10ca421682860176d401774a0029b5004069401e5076f21cd08ee9411bc8434281506721ba51c211958413ba50a6d444d0842d49906e9419b58436228c6e9429b48576210d0944119486111948411b850665611f08a31b8d0665210f08c3 else
      if b=5 then 0xc6721aa556211958411ba5046d210d08c311968411194841 else
      if b=6 then 0x1194841 else
      0
    else
    if a=1 then
      if b=1 then 0x1aa50a8b519a50a65658a53a518a5061005b2b004ba5002516a00e6d60028b5804d55ba50a65615d2a83220574a14dac332b1116b32003ba5002cd2800a656002cd48025d28021a9101e6a4669428b594318a50611ba50611ba50592915d298301174a0019b5800ae940104d0815d28736b12e95719dd28336b0ccac23a53886406e9469b5887422195b2419a586118a50611ba50411ba50612f2f56e9419b5a831ba50a11ba5066d610d09031ba5021320400055d2805a6d600ecd480262f406868403a5466d618466d610466961052e9459b594342c8c6e9429b5846d620d098419b586119b584119b5821 else
      if b=2 then 0x354a0c2354a8c25c5a8cd28b14a6063c5a8ecb4374a4556bd201ddd680665a80eaab500d16a0025d68012cb40046d403f2e714a08eb4c135d28555a8ccac2e2f688022e9400555a803395802098901d9586ab51ba51431d959ae941aad468b5b90c00dd28355a0cdac4ba508cacf28956a332b0dd28819dd28554a0acace190022000aab400916b0075d2802498ecac555a0cda82ba92c8440675218b58a2b448c6e941846e941846e9419b58574a50dae9419b58a65621d2b24320574a14dac43a508cad2215d28355a0cda8532b2c8440a6d619958a2d6166a5841995866d619a50c31ba50411ba506100be5a810ba50024dac005342010282ba10dd28336b206574a14dac23a1306640b8ad1ba5166d61995a8419b484119b48411ba5066d610d08a31ba5066d610d08c319b58611995841 else
      if b=3 then 0x1aad4575a10b48a32aad466d411d49431d948eab519b48974a690a0145a8515a1aea4f195d28336b0ae942b2b08e94f28ccac355a8dd2891814ba5005d56a01e65601836a00c14200440ae9429b5859a925d2a245ba50a6d425d489652c1088001dd4800eca4026ab400b36a0039958038ea401bd8a2b431d48c6d490c00fda8026e9400236a0030d28022a006ba50034dac01534200b66336b15d2861110009e56806ba50064dac00e656006ba10075528b58a65219a59a31ba5066d611d08c31ba5066d610d48c3 else
      if b=4 then 0x575a005ba50034dac00e65600c3a5005951ba506ab519b48875211b59851ba5066d610d08a3 else
      0
    else
    if a=2 then
      if b=2 then 0x2dd48f6523ba506ab52aad052d4f186e943aad0e6d445d6a841005b2b3dd282ba56463b2b4dd284ba5746400ee9449b58d74af0c1c6ca4066e9408355a8299b58132ea40d3d48816ca5136b0c569918aea4374a0cdac818dd28209101ba51a6d6132b68319b5841 else
      if b=3 then 0x16ca4374a0d56a336a0ae94e29cdac6bad15d28555ac48200b6522aad068b529b58975ab1526d44d948eab54ba53841203ba915d28736b0aea52216ca4574a1d56a536b12ea562910 else
      0
    else
    0
  else
  if n=7 then
    if a=0 then
      if b=0 then 0x10a504118a580119a50a294170f4989522a52e502354a011a25405cd2806229403430b01af5320214a0c2214a082314b00200ba95015b3b003aa54051d2800c8b50142a26b4b916ac30b502d602003d8d807dd2800a296006cc48013a5005116a021d88015d28544a88dec818801ba50811ba50810086b580126240c0e5406c61605008581495040100c820043bd0890b41ca8c616010045d2802a6960071c10075c28028a1002ba50e76a39a59e310001669403731b00a8a5007316a04ce9402eaa574a1452821e1046600c80f83a539114d2c514b115e992807aa5001ce1401a69400f30b0018a50030744018d908085283088528208c52c008dd2830b5d2833950931381808f0f40f5d2803e74a02934b0018e0800a78403c588015d28334b106148188036624970233a50030010042e0430b20d01a5a40040302bf1ba5001320600ae9419d08a63650c8820404434b2004021702185906148bc034b4882124085a1ac86057e052e9400331b0154c28018e1404c6960326a374a14d2c274a10e1482290100974a14e04934a08704b2210200774a1ce44534a14c2c430b68a3c5e95d28734b14685b20f3d2577a24d2c2b2b11d28839108705b3a901ba50674229a588342040066961844294184629600462960046e941046e941856e9439a59530af8c6e9410548002dc8804dd2801a696006e1e805b40010042e0430b10c090640696900100c0afc004010b800100a5a4410b20d00c0afc86962008042e0c30a30c091540696910424410b441d0c0afd2a9438bd9034260c003104ba50a89d39a5843c2591480801ba5001420400ae9429a5853a260c004010b810c2c430241501a5a40040302bf4ba51669615c0883e2a1108000802170002014b4882122085a0c806057e0020085c08616218120c80d2d22084908806057e975a1c52ca1811052d12000620774a24d2c6391246a40400cd2c00990300334b102016ef401334b001637403a60401cd12ef429d89e69635c0b8452040066961846696104629600462960046e940046e940046e94184045d2801269600e1a1004131ba5001011e0e808e4a4076d6c07ee9400f1c10071c8809bb000802170002034b4882122085a0e806057e610118424610b2052d132a085c38616818538604ec7414b4b8212a085a53506057e21090852c832054a40008052d200201815fa9ad2e285b06040188424214b20c815290002014b4800806057e0c010310000774a14d6c23910870432290100374a002640c00dd28608983a436b102d601800802170002034b48821242201815f95d28534b0874411a10200210108424230908c2c234b52ca021708185a0604904234b4a82124085a28e86057ea10108424210b1052d0bb2085c10616218510604c93014b4a02128085a49286057e210110424210b1052d082a54a411128244a886144181424a052d2654b1952890ca1815f8840424c689212c320085c18616618123ce12132a084882168a3a1815f88404410908524414b420a95290444a0912a218510605092814b49952c654a243286057e0c010310000d74a34d2c31d118e4421c128aa40400dd2800990300334b002b34b0bd282ba10a256274a10705930840421092852ccd10085c20616618530604d8c214b4902126085a20a86057e0020085c08616218120a80d2d200201815f800815290244a0860482a014b4800806057e0020085c08616218120a81213200201815f800815290244a0860482a014b4800806057e0c010000620774a0ce04b34b10e0472290100334b002640c00cd2c008cd2c00a1d29048498e4461c10080020085c0861621812088052d200201815f8dd28514b106c441b10000334b002a40400cd2c00990300334b0c2334b002334b002314b002330b00200be1400d30b0033bd0020604015d0820261859142010b830c2c830a30c09a084616910424810b44190c0afd82023084982166ae2042e1830b30c2943026be5085a581098042d42c8302bf1080842121243549098508042e0c30b20c28c30268212426441092042d1064302bf40808821230859a674a14832050481540c28830286d9085a50a16528512a94302bf40808821230859a674a14832050481540c28830286d9085a50a16528512a94302bf0400c1880005bbd1a61640c08835202006616004c818019858011b8d0a61610c09430010042e0430b10c090440616900100c0afc82021084882166558042e1430b20c2943026be5085a601093042d1c64302bf001028520481410c290640216900100c0afc004010b810c2c43024110242640040302bf001028520481410c290640216900100c0afc180206200006e542985847c208d480801985801320600661600466160044616004004010b810c288240216900100c0afc62160058800019858015202006616004c81801985801198580119858011985801 else
      if b=1 then 0x314a802354a082314a802354a882214a0c2214a082354a8c2354a0c2214a0c2214a082574a1d52a68d0d86355a8828006a9518478951aa54629438c42d410442d40858e5e52a55814b00d869450a55818100c410110424410b1052e0d54295710e54419510614c181834c052e1429410a551e84181af155a8514b10604436001000816cbcd74a2d52a31e09278312a801bad0214009f2f1dd28754af06574a1552a24c0887c2922806ba516a9534e844981e91001dd28354a9d312544a8b52bf29dd28354a9ccec654a887038289002974a011aa5404d12a0063c2002b2b0074f880313120385cc0001fa5001d92a02267601454a8021b50042a95528544a88da8232b3c8374a1d5282b2b08e94f2190300354a8c52a714a12e9522085a820885a810a7cfcf74a1d52a34c0f483f4a15d2870c08a56a22a578a774a0d52a28d4b06a0000f12a012e9400773b002aa5400b312010d476563ba50ce9411d2b041bad021220800ae941aa5468952595a0401dc4a80bdd2800edac05ee94016b2b00b1b580b5b003cf08085d28042a940051e1007595803ea990300754a1cdac532b22e95e20dd28334a0c5a823b510cece28d528336a0cd28316a087a432900320006a9401114a0035d480219885a820885ac008dd28308dd28308dd2830add282b2b08e9541805ba50014dac006656002b3b0034d28018e94010d86e9408508100003f4a005e27400dd2801265600674a0021b5802db25d28b36b2468443b568820000ecac01ee940073a10049b50024cac0083c2008ec640e6d617ad0876290c6e9419b504742119d9044203b3b1cdac91085a820885ac008dd28208dd28208dd2830825cd8826dd280466d6008b6b02694011e1e809ba50094dac050e940164c48131d080c4b2dd28b36b38685918801ba50413203f5a1cdac274a18685320dd28336b0ccac23a11c88406e9469b58a342a0c66d610442d410442d60046e940046e941046e94184ae9419b58834240c6e942847c1d1e4a478bd3db596e9428f0b4651b5983626052c0350908825210b598c5414b820d2c434a10d0995702d6910425410b47e10d0afd2a9439b59036248d880001ba5066d610d88635202006e94084c818019958a13ba5068bd2995886d620d8a8561b5983625052c034090842521095842d68355052e0834b20d0912602d695042c414b479d0d0afd2a9458b59434250d880002ba50e6d621d08a352020066f6084c8180005e4e802cd88025d2800a74201136b0015d88020b0cdac308cdac208cdac00885ac008ccac008dc28332b087846188484212908ca4232b424a0297081a5a0684904232b4a021260a5a30e86857e6121104a4812b340c8297081a59069461a1334e84ad2a084a8296964a1a15fa0484812b24d094290240a0902a21a508685062a12b4994ac850a22ea06857e4121084a42486912130ba80a5c2069681a1241092132a084982968d3a1a15fa0484812b24d094290240a0902a21a508685062a12b4994ac850a22ea06857e0c010310000370a0ccac21a1086a40400cdec374a044640c00ccac009ccac274a1068420a5bc800200a5c0869621a120a80cad200201a15f884842129284accc100a5c2069641a520684d24212b49021260a5a28c86857e002050a40902821a120a804ad200201a15f80080297021a58868482a0484c800806857e002050a40902821a120a804ad200201a15f830040c40000dc28532b08ec431a90100332b002640c000bea50104cac01554b0381b101014199586119958011995801 else
      if b=2 then 0x10a50611aa506110a50611aa50613aa50629417255e310b40211aa546102754a0018da802452801974a0162801374a00354a00c8a500329885a0108f342374a0d52a918dd6820a001aa544e941262543009ba5017ba5001d52a01567601728600ae9419958874a11b59e43d9d8ee944aa57431db50ae944aa54465610f49c520064002552802629401aba90021b50038cac0242d40176c216a0822168042374a0c2374a0c2974a14dec43b510cac61a578a036e940053a500399d802b99901ba5066d621d084656590f7525ba50a6d43995b44320374a14e84532b1c5a8314b0aea543085a820885a0108dd28208dd2830815ba5000ae9402d34a00836b0031958054a8051b58028684012e9400866374a0cdac333b08ec4721902ba50674269b58a67634d8b45199584110b504110b58011ba50411ba50612ba5066d620d09032ba50a6d630d09431ba50a6d620d89031f2f46e9449b5857426906652104465210466560046e1419958434230c498910d08416b00c004014b80010095a441091052d0540342bf1fa50aa14489590342611880001ba50665610d88635202006e141995842320600bc3d4aa5067e279958636234f0be619958611994841 else
      if b=3 then 0x629415d2883d038c776a2aa54574a30b498410b40211aa5062f225d29436aa54675a20b5283220314a10e94417a2862168042374a0c25b2b1dd28536b1ae9582001db5002ece4016e9400954a8039b500207a40105888005ba50014ea40087520083690031948021a8d52853b9147a4914b0a7a532885a0108dd28308dd28237b08684819dd2833a108dacc19902ba50e6d429958976221d0a851e2746e9419a50975231b520511958411ba50612ba50a6d630d89631ba50a6d620d89031ba5066d220d08c3599584d4b80846521056e14599585c1d55f8b841b850a65620d09031994861 else
      if b=4 then 0x62951196843d030c6a9419b40865248c02dd280126d40023a900319480286a40115546521aad1e211958411ba5066d611d08c31ba5046d210d08a3119684111948411b850665210f08c3 else
      if b=5 then 0x11968411194841 else
      0
    else
    if a=1 then
      if b=1 then 0x18a506100774a002aad002d16a0126d600732b005551aad466561ba50e31dd28ae941aad066d41995985300440a8b528b58575212ad2242aad066d43995862d438ad09752c18c80c528308dd28309dd28745a94dac332b609374a1516a732b78664000edac00ee9400936b0041d28024a0dd28b36b1335223a14c8640a6d611958c218a50611ba50411ba50612ba50665611d09234ba50a6d6166a4d34a11d2b851ba50214204006e9449b58516b40d08416bf14ee9439b5859a911d0883c2895080dd2853a134dad418cdac208cd2c209797a774a1cdac51a1488336b042640bcbd2ba5166d628d0a8419b586119b584119b5821 else
      if b=2 then 0x1a2d4ea941aa55a32aad4ea95122d5e31dd68a2d228ad462b411d69c51d9586ab51ba51031d9592e942aad603300374a0ecb4355aa46755a94dac2b2b18e9552007d9580b5d28042ab500a1e900c54220600016cb400ea94008ba50011b580185a801054036ca401eab500b36a0045d68018da8017d4880c5682ba9085a861809ba5000d56a00a6560028b5804141fa50b6565ba50574ab9001ee9403ae9400532b005d3300774a1516a736b0ae94232b60ab74a0cda8532b0aea522110003c5a81b9b5806ccac00e2d6015e8316b0c52c232b186374a0823e5aadd28f10dd282ba108dac819dd28336b08e94232b2c8640025d2801a8ad03136b003995801b15a028d466d210466d2104ae9439b58c34270c78bd1ba5126d615d49c41995841 else
      if b=3 then 0x1aad462d415d68a3119686e941aad5231aad466d411d68c31d9486e942aad466d625d2985280400036ca4012e9401555a80b9b5006aea402b546ab429b50a6d238ad11752c15ae9435d2896d611b5bc46ba50a6d611d2a83220936b1dd286ba56063b291dd28536b2864406e9419b58475230d2e9429b58634214d08474289478bd2ba5126d621d2a04 else
      if b=4 then 0xc6d231d48ae942aad684 else
      0
    else
    if a=2 then
      if b=2 then 0xee9439958575222ad6c4147b29056ba5075556a3aa6d623abad0df152003b290d568336b0ae9482004d948015d28016ab400736b0035d48021a91029b589752145ac4e94810015d28006cad00345680c9b58024a19019b5841 else
      if b=3 then 0xdd28336b0ae947196ca4774a1556a736b12eb562910 else
      0
    else
    0
  else
  if n=8 then
    if a=0 then
      if b=0 then 0x629500442941844294104629600412dd2800e6d404a38501f185801852809ad4ae942aa51289549a58c382a14801ec2c575a1552bc18dd28408dd284080ca25407cc6c040e9400414a80d944ba512ab55985a83220300502801ba5001300641269618a58ca9421d2903c2d146ab419ca8a69429959e41aa50669418a5043a2090c021010a506110a504118a58011ba506113075474a619da412b010b72a4ba50e63688cc80f312774a0ac2c23853084400cdd28056cb50133b500698d8070d6c064d4e6d633a50870a10e8aa43ba50a69618e08570a61108000802170002034b48821641a01855f815ba500a8e1401c69601430b00e54200774a0cc2c247a9c6840102903006b1b22216846e90d2c21e100a007c3d01176a00a9a5801c7c400538200e3a100516200072e9404734b0300c880c198802ba506694398588722890ea9449a50c38218cc02102e3f46eb429a59e33ba512696498d8e3e221c8b05520214a0c2214a082314b002374a082374a0c2676a1992a437b006026e9401766a8061a5803098801ba508104974a00eb07402cd2c009909018b950111b580207040455cc029002774a004a37407cd2c020c5d018280020085c08616218120c80d2d200201815f99528a3b118dac0188d2c4018085c08616402034b480ca06057e554a14d6c6181246001c825d28934b147046391348c40400dd28008dd28008dd28008d528334b08704718dd28334b08654718dd28334b0c76451904044020085c1861446b034b4a02122085a20e86057e574a14d2c238108704421003ba50e69620e0843420374a0d528534b10704220802804c0900dd28009104808c11029030025a6960148a585a3bd01e8e041643c20986a00b34200d75a0099a58038e0400c3820092a200ae9439a58a3c260d080fd69134b12e45918cd2c2088528208c52c008dd28008dd28008dd28308dd280095d28536b0ae0449d112217029ad2ca74a28604018852c42a0085c08604401814b4800806057e554a0c52c41a1106e40004dd28544e94d2c236b10704c2b10100374a002841000dd2800a4d2c81c1282d60180080217021858860483a034b4800806057e574a0cdac21e1046a4080000802170002034b48821641a01815f800802170002014b4882122085a0a806057e002054a40008052d2254a106806057e0020085c08616218120a81213240848821686281815f800815290002014b48952841a01815f830040e40002dd28934b28604a1b10100374a002841000cd2c009a296662ea0d6c0188d2c4018085c10614218121480d2d220848821685a01815f8fd283e0e8d5a8934b09d6841c12cca4080000802170002034b48821241a01815f800802170002014b4882122085a0a806057e002054a40008052d2254a106806057e0020085c08616218120c81213200201815f800815290002014b48952841a01815f830040e400025d28b34b28604a1b10100374a14d2c21d1106841000cd2c008f5e8934b0a21661c1408e35b3860480b58060020085c08604412014b4902122085a14a06057e354a1452c4181106e400015d28339124d2c4381188c40400cd2c00a104003f5a2cd2c919109d69320cd2c208cd2c008c52c008cc2c0088d6c21b10831601800802170218588604832030b4800806057e570a14c2c31b10a68472290200210108424230910c2d0bb2085c10616218528604c69030b4982126085a43286057e210108424410b32ac82170418588614e18132a2042d26084982168dc21815f8840421091042cc62a50a411028240a88614a18142e6042d2650b1942890ca1815f9040441091121a6484c48e82170618590614618133ae921326084982168aba1815f9840441092042ccd3250a419028440a9061441814490842d2850b214288eba1815f830040e400009d28234b086c40188404210b20c814290002010b4800806057e350a0c46c21b1046a40000b352219108396018008021702185886048320484c800806057e350a0c42c21e1046a40000ac2c271a086040188404210b20c814290002010b4800806057e350a0c42c21e1046a400000081c290002030b489c2c270a20e806057e0020085c08616218120c81213200201815f80081c290002030b489c2c270a20e806057e0c0100dc28330b0860411a900010442e00041909914424510b41d00c0afc4202108590640a1480010085a40040302bf060002150a40008442d2350b0d42883a01815f8201a850625610c0803520000600b0140c40400cc2c00a10400330b00200bc1d00b71a0079858024784011d102023084942166de5042e1430b20c28830269e5085a4c1095042d1364302bf10808421211849461686c4042e1030b20c2903026921185a441092042d1064302bf60809021260859ddd8a14842050c81530c28c302885e085a50a16628512284302bf10808421212435490986c4042e1030b20c29030269212426441092042d1064302bf60809021260859ddd8a14842050c81530c28c302885e085a50a16628512284302bf060080003905bad1e61660d88c362020066160050820019858011985801438d2094970c08030010042e0430b10c090540216900100c0afd2ad488859c76238dc800019858016202006616005082001985801198580119858011985801 else
      if b=1 then 0x10a50411aa504110a50411aa544110b504110b50212d9e86e946aa56831e254aa9538842d410442d408404f56a046e9401055a81a0604073a2dd28b54aac30220c0f08c00fe5e2bb50ae944aa5664400374a0d52a344a89302921ecbc574a1d52b61a5d28b54a94cbc61e0d08a00c800eb2501bd52a0416f400ab2d02d2694151a803ba5007552a01298100a44a807344007c5a8d52a316a2452b42085a820885a81081ff9780ddd2804aa9502a66374a042a00ee943b958aa95b0c7e942ba506c951a25449a1895ae944aa54898130e0704320a00ee942aa5468954995b6401174a004a25401acac0124d2e944aa54965614f0443c1894c820001374a006aa5001ae9403874a01232b0030f480585ac03d5cae94199d88a9511d28465610f86262aa50a69418a5083d2290c019000354a0049d2800cd2801a2d400314a0031958021b085a820885a8109dd28573b0d52aa1a5d28272b304574a12cac274a10e953216cacd74a0c7422ba54886416e94199585cb5122d6042000076d601b74a0071d28028dac01c6760161a500cb61d5b3b186ba506baed4138a950a833b11d552ba50a6f618f88474a390802101ba5066d6199d8874259005dd2801a76a01336a00b99d801c7c400476a00a1e9008b7420316b08cac41085a820885ac008dd28208dd28209dd2828a5886d4c182be424375d280b46d60fc1a1060d46ba50a6d639958a3e214f08874aa990816e84574a0cdac532b58801389d01f74a0079d0808cdac00a65600aba100e0f0804db9003ba5126d620f0a0332000ae9400d36b00599580246840057420021a10043619b584110b504110b58011ba50211ba50411ba50436a188ae9419b58836240c03dd2801e6d60161a1004932ba50e6d640d09a31f2746e9449b58634214d898519b5841199582110b580119958011b850665617075030010052e0434b10d090640656900100d0afc004014b80010095a441091052d0540342bf409084252209598d54a14812050481510d2843428354095a4ca56428512084342bf0010052e000409099105248340342bf00102852000402569129508340342bf060081c80001ba50665610d08436202006e1419958434210d0820019958011f0746e14299586342510865620d08414b00c004014b80010095a441091052d0440342bf1a8d0a25620d0883720000783d2b851265625d09e462020066b6199d8224208006e9419d88a65611d090419958411995801 else
      if b=2 then 0x10b40211d9696a9480842d0084aa953aa50489578c78b51aa5523d218a54a29415d2847d279c42d0084765a1bad06a9540d2e946aa54e3e11597b0440001765a00364a804aa54014da801050ea95199d9174a21b5b443ba526a9528f489656f10c82001aa5469a5499c88a9511b5365009bb500baa5403cdec00565a0063a50090f4802db18000554a0079d2808452800d7f20043e90085510b402101574a001aa540143120104cbeb44ba50674a2995b046ba50574a15958436ab9001ecac036e9400554a804f3320800ae9419b58665625d29c402174a006aa5409ccac0262d402a1e9009d532001f8bd00554a0029b58014d2c03e65602b16b0014fc8054b885a820885a0108dd28208e694774a244774a0ccac69a508e94437b54a375a08264077422ba5126d6499d90342c94665610442d410442d60046e94104ee9418d09222ba5066d620d09032ba50a6d6199d903426106e9419b58665620d08e4199484111948411b850665620d88a31b850a65614d084762410665610d88621994841 else
      if b=3 then 0x2aa50574a14968c3f0590774a1aa546a9411d28c2d261442d008476522ba50aa9514f49a4003bb5005ba5002d52a0266f40103a50090f4802eb10007bba9151aa543bcde41907520ca32b1190f48544b0cea4314a886a4216a2082168042374a0cdac21a51c6774a0a6a4236a2c6640ee9439b51265615d494752d946e9419b50874a11b58465249446561046e9411b58834a30c6e9429b58534210d09041ba50a6d219958836a51066d210d286211948411b850665614d8847623107e143995887ea11f8944 else
      if b=4 then 0x6e9421d2886d4119494411958412ba54934221b59631aad28652105afc311948411b850665615d88c3 else
      if b=5 then 0x1194841 else
      0
    else
    if a=1 then
      if b=1 then 0xb75200bb2b001aad001cd2800a2b400314a004762aad0a8b549b58a2d618ad0574a20f4883a5aa0800c5ac315a0aca45196cacd74a1d16a23a570801765601f74a001a6a4022e9401a50c8004ba5002d16a0126d600332b00166a4024a8ee94974a0b352232b449174a14dac4b291916be21803205cd4a4dac316b386332b0c5ac315a146374a0825f4a2dd28336b122d6465af0a01ae9400f65a8049b5800b35200574200232b0063601374a0059b5801ccac00974200c1f10045542000ae9401736b0029958028ea40145066d61046696104ee9479b598342e0c78bd1ba50e6d618d094419b584119b5821 else
      if b=2 then 0x1556a345a945a891a556a2bad085a8e1a556a545a9cdac2ba51acb5729401aad462d415d48a31ba506ab51995903009b2b013ba5001556a00574a00ea8800ae9425d28565611b59a4259586ab51ba51631d958ae943aad466d620f4965300640ae943a2d526d61195ac44d9486e944aad526d4a10881c5ac515a0c52c2cd490cad128dd282095d284ba508cacc18ecad374a0cdac4ba56c88406e9429b589742145adc43ba5066d6199584742590c80cda4208cda42080df2f4065d280766d60071a10044d08020e8403ad8bcbd1ba5166d614d4a241995841 else
      if b=3 then 0xeab525d68c6d270caab5199591752159485352a14b6565ba506ab549b5a64220006e9400b55a8069b58014cac00574a00a3a5004761ba50e6d620d2943 else
      0
    else
    if a=2 then
      if b=2 then 0x1f65200ebad0089b5804556a00ee9400eaa336b0dd282ba51c6755a9eca4574a14dacf211019b5841 else
      0
    else
    0
  else
  if n=9 then
    if a=0 then
      if b=0 then 0x8528208c52e00acc2c514a91d28445a88d29d2802ba5002d5e80068d500d34b003985803c7c40148f500bae354a0cd28314a0870a12190400514b08c2c6108528208c52c00a5d28545a8ccac31c188c2d12bdd28544aa4cac41f0d48641ee944a2d4a67628e0aa4300007909003b7b003985803ae5401ce9400430b0020e08036b9dd28745a9cd2c41c14c84016e9439c296616e0cee941aa50a69619858638318e08872a118da08400841bf716b02a6960f2f6a2627075232744f2cef462834b4d9d76ba51665658a5203a3c91080cd2c230b104214a082314b002374a083374a0cd286985746f74a24cac51f198e15c2003fa5001dd28014696012181006345ba50669621d88c67640c8b05620574a14d2c2381087c4422903005e0e96744976a14e04b34b58a022e9400361e80a9a58048e440203e200aaa400bc1c5ba51a69615d8883e2c1508003f07401717a0133c200774a00e9a5802aa8cd2c2088528208c52c008dd28008dd282095d28337b10604818dd2840806f274045d280166d600a181004741ba50015206014eb451a59c30200c004010b800101a5a4410b20900c0afc004010b800100a5a441091042d0340302bf3ab50e29650c0943820000ae9429a58c30230dc80801e3f62e942b1f6269638e88570220f0b076203e2e8e784574a14d2c722101ba50a696398585722a900a5d2801ec7d03d34b0041d8802874407430201e2c6006ed419a58661630c090419a584119a580118a580119858011b950661618d88c310808421220859976410b820c2c430a50c098e10216930425010b47210c0afc004010b80010185a441091042d0540302bf00102852000402169128584a1441500c0afc004010b800102426441091042d0540302bf00102852000402169128584a1441500c0afc180200010416e5469859c30238dc8100198580142080066160046616005c9e980d8901cb00c004010b80010085a4410920900c0afd2a547995a030240e080001ab51661614c0851cb138d10302699c81001985801420800758b1a8d1261650e8a04198580119858011985801 else
      if b=1 then 0x216a042354a082216a042354a882344a8c5a841085a810805ba5010d52a03d98100cc5a80eb42aa54689530842d410442d40840a5d2801289500514a80a2ad40e830204054be5e5ba50ea951a606645007f2b0f12a357a91d6824c4cca3b2b16782974a2552a34c490743633001e6a5ae941b071aa9538f0c53c3c19000f12abb2b1dd68754af88374a15528544a8acacf216cac974a2d52a71f14c88410015d28332b147a4714a8b312254aa07852396e94354a94d28316a187a4c298010b504110b50213ba506a9524625633f9587895199588e949107c1c2cf8cb3e19ba50ea951995b46600022e9400732b0055d2802599712a9b2b2dd29919dd2833a50ccaca1a0042004ee9401b36b01a1d28060cec04c50ee943aa5526d44995983e3a94c80dd2873b13c5a823a520cadd2885a820885a8108dd28208dd2820d5d28334b1992bf1a5d28536b08e84432b28685c28ecac774a0ced4536b10784d2a103ba50e6d6299d887621195843d250f0a6719b584110b504110b58011ba50211ba50411e2d56e9419b588c9d890ee9429b59034268cae9429b58667618d08536220d09a61ba506c9d29d0926d669066d6104665608442d600466562846e141995843c250c490920d88416b00c004014b80010095a441091052d0340342bf1aa50625620d0863820000834219bd86e3418dc8100199d86e14089082002b850e65611d0903e2610665620d886219958411995801 else
      if b=2 then 0x42d0084774a2aa54a2d240c42d008419d52a00a6f201a3b50090f480285e404cd4776a18a54629430fc90410b40214d958ee941ab545895b92ae942aa54865610f8fe4500774a1552a932b08e95a20dd28354a8cdac2ba5107a46298000dbb5008ba5008552a02a6560083a501a0f480305ec0305c629521d4882d440c42d00846e9410405dd280066d60061b5004336ba50a6d449958c74270f48c3c2d98bcbd1aa51e6d63994ac410b504110b40211ba50413ba5066d618d08474a5906e9419b58834230c78bd1ba50e6d6199589762694665210443d2084ee14599585c3d51d0aa419958661660d89031994841 else
      if b=3 then 0x42d00846a9411d4842d428c42d00846e941aa54665230f48c41ba50a6f419948874a51042d421948c21ba50a6d620d09031ba50a6d619958534a10da9451aad0876a11b48465639043d20846e1429958936240ca65214d8851cb11d8904 else
      if b=4 then 0x476a11b486210f4821 else
      0
    else
    if a=1 then
      if b=1 then 0x316b0c5682b2d1463b2b15d28336b12e94d21556a732b15d28e18dd28109803207ba90d56a536b386574a0d56a736b0ccac2ba908cac61d2c4e64062d618ad0465628c6e9410478b53ba50e65615d2a645ba50665625d2843e2791001cdac48b5a0ea561803ba5005cdac00e6560083a1004f4420336b082334b082374a0cdac41a1206336b0428407cad1ba50e6d618d494419b584119b5821 else
      if b=2 then 0x6ab518b48575a28c66561aad46e9438c76564ba50eab528f4a0430000775a01fb2900daad409cdac03175a018ea5b29245ac515a0935b020dd2820add28532b0aea449a9508774a0cdac2ba908caca21901ba50e6d6199584752590665619a58a6d630c6eb41ba52a6d655d0be41995841 else
      if b=3 then 0x1d948a6d625d686e941aad5852bad06e9429b58a65644d2a65 else
      0
    else
    if a=2 then
      if b=2 then 0xcbad006aad401eca400ee9400736b00475 else
      0
    else
    0
  else
  if n=10 then
    if a=0 then
      if b=0 then 0x18a5c011f070aa9429a51e38328a58a29514e0e2710a504118a5c0100f74a006a254014dec00e61600c1c10047502974a006a35405cc2c02438300f28840ae9439da8e6945985b645aa52669688e09074a40e0b85400334b3c52c630b586214a082314b802374a0823b7b15d28564ab06d74a1cd2ca1c1c86a407c1c1ce8d2e9429da8e6169940cdd2803276a03134b0081c281407c403255001dd28934b10e84633b38705628cd2c2088528208c52c008dd28008dd28209792a59952dd28334b3c808bc1d0cb74a007a3f4204d2c0893c20aa1b1032961f075ae9479a58a382272f4472280e0bc71bbd0669619858c36241066961046696004629600466160046e5419958830228c004010b80010185a441091042d0340302bf0010042e0004021691042c8240302bf00102852000402169128584a1440d00c0afc004010b800102426441091042d0340302bf00102852000402169128584a1440d00c0afc180209200006e1419858830210e081001e374ae142985863823114828019858011b850a61620c89032442cc63650c08030010042e0004021691042c8140302bf2abd0e21650c08a39200006e7429858830210e081001985801520a006ad439858a3421327524198580119858011985801 else
      if b=1 then 0x85a8108d52820885a8108d52a208d52a316a0912a51885a810add28b54a8ccfd61e0d489b3b1dd28354a9952a41e1dca754a8912a612003e2562a9518a54474ad10a2d618a54a210b50215ba506a95339f9e32e2556e943b9586656b91ae943aa5543c390d400edacb74a2512a31e910cada2a6cac974a2d52ab36a60787c2a101aa54a6f41995862b61195983d269842d410442d40846e941046e941040a5d280066d60071e1006595800a78401474a01c1e1007b72ba50a6d6299d8474a50f89a51e274775249b58665659042d410442d40846e940846e941046e9410d08624ba50a6d628d08d3428106e9419b58665630d090419b5841199582110b58011b850665620d88a31e0746a1439958636214d894519958411995801 else
      if b=2 then 0x2168042554a88ed441691c62168042333b0d56a375a1c63b3d1dd28d54aa2784236a58a800ae944aa5463d215d28965260f4a461e254774a18a54977250bd20510b40211ba50413ba506a95299d983d2610a6d6199d8474a30c43d008442d00846e9410473622ba5066d610d29042ba50a6d618d089342590665611dc86210f48211b850665614d888342310665611d08621994841 else
      if b=3 then 0x42d0084ae9421d28c6d621949e420fc86ab52086e9419b58537228c46d210d286210f482110d0821 else
      if b=4 then 0x10f4821 else
      0
    else
    if a=1 then
      if b=1 then 0x374a1556a732b1eca55200add2808d56a0428b504b36b00dd4300332b0c5ac217a146374a082774a0ccac4ba5306774a0d16a232b24684068ad49b58665658c66961046e9459b589cbd10d09e419b584119b5821 else
      if b=2 then 0x18b50575a1aad4a3023ba9010d95811dd2802a6d60043ad011352aad4e8b569b58a656a90665619a58a6d630c6e9419b58435228ca6d610d28a2 else
      0
    else
    if a=2 then
      if b=2 then 0x1d9486ab51ba50575a19b5905 else
      0
    else
    0
  else
  if n=11 then
    if a=0 then
      if b=0 then 0x10e502118a5c012aa54a6d660e0ce319a58629630f0c8310e502118a5c011ba50413ba50a6961625543e3510ee9449a58e616170f4889570e4ac619a584110e502118a5c011ba50011ba50413ba50669634c29431ba50669618f8853622906e9429a58665638c892419a584119a580118a5c013f0752e145985923a235f8ac500be2e805cf0809cc2c02234201a38100735198580119858011985801 else
      if b=1 then 0x10b50211aa504110b50211aa544118b50629516254a310b50213ce056e941aa54518179076561bb512e942aa5583c37946e941aa54665630f48c410f402110b50211ba50411ba50413ba5068951995863c230f494519da8e6d6299d8477251043d008442df0046e940846e9410473622ba50534a30c6e9419b58665630d090429b585742288665608442df0046e141995883c228c6e14499585cbd24d098419958411995801 else
      if b=2 then 0x10b40211aa54a2f411d28c310b40211ba504129b58665615d28c310f402110b40211ba50411cd88ae9419b58474a41066d619958474a20c43d2084783d1b850e65624f094410d0821 else
      if b=3 then 0x83d21bad06210f482110d0821 else
      0
    else
    if a=1 then
      if b=1 then 0x1dd4862d618ad4629515949055ba5066561595888b5790774a49b58665650c62b419958a6d630c6e9419b5883e220ca6d611d48a219b5821 else
      if b=2 then 0x1d94866d615d686e941aad5051aad4575a19b58831f2b46e9439b5903 else
      0
    else
    0
  else
  if n=12 then
    if a=0 then
      if b=0 then 0xc52e008f352374a0c52861c91c821ca042314b802374a082574a0cd2c2b9520706721cd2c531b0c6a42c7ea8821ca042314b802374a002374a0827e6e9dd28334b28639c10dd28734b0c6842e0ea8a334b0cc2c3181106334b042314b802016e1401530b0084e88040e4401450661620f0862198580119858011985801 else
      if b=1 then 0x42d40846a9518b50589528c42df0046e941aa5483c120d2a9515958489550c43d008442df004ae9417958a2aba50ec9519d291656f10676a39b58a65611da94410f402110b7c011ba50211ba50436a1887c952ba50a6d628d894419b58665611d4883199582110b7c011e2746e142995863c214d090510d08211994821 else
      if b=2 then 0x42d008466d619958575a20c43d008442df004ae951ba5066d618da90419b58665610da88310f482110d082110d0821 else
      if b=3 then 0x10f4821 else
      0
    else
    if a=1 then
      if b=1 then 0xa6d615d28565a30ca6d61995862b530ce6d610d48c219b5821 else
      if b=2 then 0x57521ba5062 else
      0
    else
    0
  else
  0

/- Separate kernel computations keep peak memory bounded. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band5 : ∀ b≤15, checkedBand tapes 5 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band6 : ∀ b≤15, checkedBand tapes 6 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band7 : ∀ b≤15, checkedBand tapes 7 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band8 : ∀ b≤15, checkedBand tapes 8 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band9 : ∀ b≤15, checkedBand tapes 9 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band10 : ∀ b≤15, checkedBand tapes 10 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band11 : ∀ b≤15, checkedBand tapes 11 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem band12 : ∀ b≤15, checkedBand tapes 12 b = true := by
  intro b hb
  interval_cases b <;> decide +kernel

theorem exhaustive (c t : V) (total : c.total+t.total=20) (lo : 5≤t.total) (hi : t.total≤12)
    (canon : regCanon c=true) : Excluded c t := by
  have hb : c.b ≤ 15 := by unfold V.total at total lo; omega
  apply checkedBand_sound (tapes:=tapes) c t total canon
  generalize he : t.total = n at lo hi ⊢
  interval_cases n
  · exact band5 c.b hb
  · exact band6 c.b hb
  · exact band7 c.b hb
  · exact band8 c.b hb
  · exact band9 c.b hb
  · exact band10 c.b hb
  · exact band11 c.b hb
  · exact band12 c.b hb

end PentagonIndependent

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1.H2 :=
  PentagonIndependent.finish PentagonIndependent.exhaustive

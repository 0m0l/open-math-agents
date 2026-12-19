import OMAStatements.S_mo_306209

open Set Filter Topology OMA.S_mo_306209
universe u v w
namespace Example306209

abbrev F := Multiplicative (ZMod 2)
instance : TopologicalSpace F := ⊥
instance : DiscreteTopology F := ⟨rfl⟩
abbrev G := ℕ → ULift.{u} F
abbrev J := {p : ℕ × ℕ // p.1 ≠ p.2}
abbrev L := ULift.{v} (J × F)

def chi (g : ℕ → F) (i : J) : F := g i.1.1 / g i.1.2

theorem exists_quiet (s : Finset (ℕ → F)) : ∃ i : J, ∀ g ∈ s, chi g i = 1 := by
  let f : ℕ → (s → F) := fun n g => g.1 n
  obtain ⟨a, _, b, _, hab, he⟩ := (Set.infinite_univ : (univ : Set ℕ).Infinite).exists_ne_map_eq_of_mapsTo
    (f := f) (Set.mapsTo_univ _ _) (Set.finite_univ : (univ : Set (s → F)).Finite)
  exact ⟨⟨(a,b), hab⟩, fun g hg => div_eq_one.mpr (congrFun he ⟨g,hg⟩)⟩

inductive A : Type v
  | root : A
  | node : L.{v} → A

def tail (s : Finset (ℕ → F)) : Set A.{v} := fun a =>
  match a with
  | .root => True
  | .node l => ∀ g ∈ s, chi g l.down.1 = 1

instance : TopologicalSpace A.{v} where
  IsOpen U := A.root ∈ U → ∃ s, tail s ⊆ U
  isOpen_univ := fun _ => ⟨∅, subset_univ _⟩
  isOpen_inter := by
    classical
    intro U V hU hV h
    obtain ⟨s, hs⟩ := hU h.1
    obtain ⟨t, ht⟩ := hV h.2
    refine ⟨s ∪ t, fun a ha => ⟨hs ?_, ht ?_⟩⟩
    all_goals
      cases a with
      | root => trivial
      | node l => exact fun g hg => ha g (by simp [hg])
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, hU, ha⟩ := mem_sUnion.mp h
    obtain ⟨s, hs⟩ := hS U hU ha
    exact ⟨s, hs.trans (subset_sUnion_of_mem hU)⟩

theorem open_tail (s : Finset (ℕ → F)) : IsOpen (tail s : Set A.{v}) := fun _ => ⟨s, subset_rfl⟩

theorem open_node (l : L.{v}) : IsOpen ({A.node l} : Set A.{v}) := by
  intro h
  cases h

theorem exists_active (i : J) (b : F) : ∃ g : G.{u}, chi (fun n => (g n).down) i = b := by
  refine ⟨fun n => ULift.up (if n = i.1.1 then b else 1), ?_⟩
  simp [chi, Ne.symm i.2]

def flip : F := Multiplicative.ofAdd (1 : ZMod 2)
theorem flip_ne : flip ≠ 1 := by decide

instance : T2Space A.{v} := by
  classical
  constructor
  intro a b h
  have sep (l : L.{v}) : ∃ U V : Set A.{v}, IsOpen U ∧ IsOpen V ∧ A.root ∈ U ∧ A.node l ∈ V ∧ Disjoint U V := by
    obtain ⟨g, hg⟩ := exists_active.{0} l.down.1 flip
    refine ⟨tail {(fun n => (g n).down)}, {A.node l}, open_tail _, open_node _, trivial, rfl, ?_⟩
    rw [Set.disjoint_singleton_right]
    intro hl
    exact flip_ne (hg.symm.trans (hl _ (Finset.mem_singleton_self _)))
  cases a with
  | root =>
    cases b with
    | root => contradiction
    | node l => exact sep l
  | node l =>
    cases b with
    | root =>
      obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := sep l
      exact ⟨V,U,hV,hU,hb,ha,hd.symm⟩
    | node m =>
      exact ⟨{A.node l},{A.node m},open_node _,open_node _,rfl,rfl,Set.disjoint_singleton.mpr h⟩

abbrev X := {p : A.{v} × ℝ // p.1 = A.root → p.2 = 0 ∨ p.2 = 1}

def base (x : X.{v}) : A.{v} := x.1.1
def time (x : X.{v}) : ℝ := x.1.2
def line (l : L.{v}) (t : ℝ) : X.{v} := ⟨(A.node l,t), by simp⟩
def root0 : X.{v} := ⟨(A.root,0), fun _ => Or.inl rfl⟩
def root1 : X.{v} := ⟨(A.root,1), fun _ => Or.inr rfl⟩

@[simp] theorem base_line (l : L.{v}) (t : ℝ) : base (line l t) = A.node l := rfl
@[simp] theorem time_line (l : L.{v}) (t : ℝ) : time (line l t) = t := rfl
@[simp] theorem time_root0 : time (root0 : X.{v}) = 0 := rfl
@[simp] theorem time_root1 : time (root1 : X.{v}) = 1 := rfl

theorem cont_base : Continuous (base : X.{v} → A.{v}) := continuous_fst.comp continuous_subtype_val
theorem cont_time : Continuous (time : X.{v} → ℝ) := continuous_snd.comp continuous_subtype_val
theorem cont_line (l : L.{v}) : Continuous (line l) := (continuous_const.prodMk continuous_id).subtype_mk _

def box (B : Set A.{v}) (W : Set ℝ) : Set X.{v} := base ⁻¹' B ∩ time ⁻¹' W

theorem open_box {B : Set A.{v}} {W : Set ℝ} (hB : IsOpen B) (hW : IsOpen W) : IsOpen (box B W) :=
  (hB.preimage cont_base).inter (hW.preimage cont_time)

theorem open_rectangle {U : Set X.{v}} (hU : IsOpen U) {x : X.{v}} (hx : x ∈ U) :
    ∃ B W, IsOpen B ∧ base x ∈ B ∧ IsOpen W ∧ time x ∈ W ∧ box B W ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨B,W,hB,hb,hW,hw,hsub⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds (show x.val ∈ V from hx))
  exact ⟨B,W,hB,hb,hW,hw,fun _ hy => hsub hy⟩

theorem splitX (x : X.{v}) : x = root0 ∨ x = root1 ∨ ∃ l t, x = line l t := by
  rcases x with ⟨⟨a,t⟩,h⟩
  cases a with
  | root =>
    rcases h rfl with ht | ht
    · exact Or.inl (Subtype.ext (Prod.ext rfl ht))
    · exact Or.inr (Or.inl (Subtype.ext (Prod.ext rfl ht)))
  | node l => exact Or.inr (Or.inr ⟨l,t,rfl⟩)

def rpoint (b : Bool) : X.{v} := if b then root1 else root0

instance : ParacompactSpace X.{v} := by
  classical
  constructor
  intro ι U hU hcover
  have covers (x : X.{v}) : ∃ i, x ∈ U i := by
    have hx : x ∈ ⋃ i, U i := by rw [hcover]; trivial
    exact mem_iUnion.mp hx
  choose ir hir using fun b : Bool => covers (rpoint b)
  choose B W hB hb hW hw hrect using fun b => open_rectangle (hU (ir b)) (hir b)
  choose K hKn hK hKW using fun b => exists_mem_nhds_isClosed_subset ((hW b).mem_nhds (hw b))
  let T := B false ∩ B true
  have hT : IsOpen T := (hB false).inter (hB true)
  have hsub (b : Bool) : T ⊆ B b := by cases b <;> first | exact (fun _ hy => hy.1) | exact (fun _ hy => hy.2)
  have hroot : A.root ∈ T := ⟨hb false,hb true⟩
  let D : L.{v} → Set ℝ := fun l => if A.node l ∈ T then (K false ∪ K true)ᶜ else univ
  have hD (l : L.{v}) : IsOpen (D l) := by
    dsimp [D]; split
    · exact ((hK false).union (hK true)).isOpen_compl
    · exact isOpen_univ
  have refs (l : L.{v}) := precise_refinement (fun i => line l ⁻¹' U i)
    (fun i => (hU i).preimage (cont_line l)) (by
      ext t; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]; exact covers (line l t))
  choose V hV hVc hVF hVU using refs
  let P : L.{v} × ι → Set X.{v} := fun (l,i) => box {A.node l} (V l i ∩ D l)
  let R : Bool ⊕ (L.{v} × ι) → Set X.{v} := Sum.elim (fun b => box T (W b)) P
  have hPF : LocallyFinite P := by
    have atRoot (b : Bool) : ∃ S ∈ nhds (rpoint b), {p | (P p ∩ S).Nonempty}.Finite := by
      let S := box T (interior (K b))
      refine ⟨S, (open_box hT isOpen_interior).mem_nhds ⟨?_, mem_interior_iff_mem_nhds.mpr (hKn b)⟩, ?_⟩
      · cases b <;> exact hroot
      · apply Set.finite_empty.subset
        rintro ⟨l,i⟩ ⟨x,hxP,hxS⟩
        have hx : base x = A.node l := hxP.1
        have hl : A.node l ∈ T := hx ▸ hxS.1
        have hd : time x ∈ D l := hxP.2.2
        have hn : time x ∉ K false ∪ K true := by simpa only [D, if_pos hl, mem_compl_iff] using hd
        exfalso
        apply hn
        cases b with
        | false => exact Or.inl (interior_subset hxS.2)
        | true => exact Or.inr (interior_subset hxS.2)
    intro x
    rcases splitX x with rfl | rfl | ⟨l,t,rfl⟩
    · exact atRoot false
    · exact atRoot true
    · obtain ⟨S,hS,hf⟩ := hVF l t
      have hn : {A.node l} ∈ nhds (base (line l t)) := (open_node l).mem_nhds rfl
      refine ⟨box {A.node l} S, inter_mem (cont_base.continuousAt.preimage_mem_nhds hn)
        (cont_time.continuousAt.preimage_mem_nhds (show S ∈ nhds (time (line l t)) from hS)), ?_⟩
      apply (hf.image (fun i => (l,i))).subset
      rintro ⟨m,i⟩ ⟨y,hyP,hyS⟩
      have he : A.node m = A.node l := (show base y = A.node m from hyP.1).symm.trans hyS.1
      have hm := A.node.inj he
      subst m
      exact ⟨i, ⟨time y, hyP.2.1, hyS.2⟩, rfl⟩
  refine ⟨_, R, ?_, ?_, ?_, ?_⟩
  · rintro (b|⟨l,i⟩)
    · exact open_box hT (hW b)
    · exact open_box (open_node l) ((hV l i).inter (hD l))
  · apply eq_univ_of_forall
    intro x
    have rootCover (b : Bool) : rpoint b ∈ ⋃ j, R j :=
      mem_iUnion.mpr ⟨Sum.inl b, ⟨by cases b <;> exact hroot, hw b⟩⟩
    rcases splitX x with rfl | rfl | ⟨l,t,rfl⟩
    · exact rootCover false
    · exact rootCover true
    · have hh : t ∈ ⋃ i, V l i := by rw [hVc]; trivial
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      by_cases hl : A.node l ∈ T
      · by_cases hKx : t ∈ K false ∪ K true
        · rcases hKx with hh | hh
          · exact mem_iUnion.mpr ⟨Sum.inl false, hl, hKW false hh⟩
          · exact mem_iUnion.mpr ⟨Sum.inl true, hl, hKW true hh⟩
        · exact mem_iUnion.mpr ⟨Sum.inr (l,i), rfl, hi, by simpa [D,hl] using hKx⟩
      · exact mem_iUnion.mpr ⟨Sum.inr (l,i), rfl, hi, by simp [D,hl]⟩
  · intro x
    obtain ⟨S,hS,hf⟩ := hPF x
    refine ⟨S,hS, ((Set.finite_range (Sum.inl : Bool → Bool ⊕ (L.{v} × ι))).union (hf.image Sum.inr)).subset ?_⟩
    rintro (b|p) h
    · exact Or.inl ⟨b,rfl⟩
    · exact Or.inr ⟨p,h,rfl⟩
  · rintro (b|⟨l,i⟩)
    · exact ⟨ir b,fun x hx => hrect b ⟨hsub b hx.1,hx.2⟩⟩
    · refine ⟨i,fun x hx => ?_⟩
      have he : x = line l (time x) := Subtype.ext (Prod.ext hx.1 rfl)
      exact he ▸ hVU l i hx.2.1

def moveA (r : J → F) : A.{v} → A.{v}
  | .root => .root
  | .node l => .node (ULift.up (l.down.1, r l.down.1 * l.down.2))

theorem moveA_root (r : J → F) (a : A.{v}) : moveA r a = A.root ↔ a = A.root := by
  cases a <;> simp [moveA]

def move (r : J → F) (x : X.{v}) : X.{v} :=
  ⟨(moveA r (base x), time x), fun h => x.2 ((moveA_root r (base x)).mp h)⟩

theorem move_mem_tail (r : J → F) (a : A.{v}) (s : Finset (ℕ → F)) :
    moveA r a ∈ tail s ↔ a ∈ tail s := by cases a <;> rfl

def rho (g : G.{u}) (i : J) : F := chi (fun n => (g n).down) i

theorem cont_rho (i : J) : Continuous (fun g : G.{u} => rho g i) := by
  have h (n : ℕ) : Continuous (fun g : G.{u} => (g n).down) :=
    continuous_of_discreteTopology.comp (continuous_apply n)
  exact (continuous_of_discreteTopology (f := fun p : F × F => p.1 / p.2)).comp
    ((h i.1.1).prodMk (h i.1.2))

instance : MulAction G.{u} X.{v} where
  smul g x := move (rho g) x
  one_smul x := by
    change move (rho (1 : G.{u})) x = x
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change moveA (rho (1 : G.{u})) (base x) = base x
    cases base x with
    | root => rfl
    | node l => simp [moveA,rho,chi]
  mul_smul g h x := by
    change move (rho (g*h)) x = move (rho g) (move (rho h) x)
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change moveA (rho (g*h)) (base x) = moveA (rho g) (moveA (rho h) (base x))
    cases base x with
    | root => rfl
    | node l => simp [moveA,rho,chi,mul_div_mul_comm,mul_assoc]

theorem cont_joint : Continuous (fun p : G.{u} × A.{v} => moveA (rho p.1) p.2) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨g,a⟩ ha
  cases a with
  | root =>
    obtain ⟨s,hs⟩ := hU (show A.root ∈ U from ha)
    apply Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem ((open_tail s).mem_nhds (show A.root ∈ tail s from trivial)))
    intro p hp
    exact hs ((move_mem_tail (rho p.1) p.2 s).mpr hp.2)
  | node l =>
    let B := (fun z : G.{u} => rho z l.down.1) ⁻¹' {rho g l.down.1}
    have hB : IsOpen B := (isOpen_discrete _).preimage (cont_rho _)
    apply Filter.mem_of_superset (prod_mem_nhds (hB.mem_nhds rfl) ((open_node l).mem_nhds rfl))
    rintro ⟨z,a⟩ hz
    have hh : a = A.node l := hz.2
    have he : rho z l.down.1 = rho g l.down.1 := hz.1
    change moveA (rho z) a ∈ U
    rw [hh, moveA, he]
    exact ha

instance : ContinuousSMul G.{u} X.{v} where
  continuous_smul := ((cont_joint.comp (continuous_fst.prodMk (cont_base.comp continuous_snd))).prodMk
    (cont_time.comp continuous_snd)).subtype_mk _

theorem quiet_move (g : G.{u}) (x : X.{v}) (hx : base x ∈ tail {(fun n => (g n).down)}) : g • x = x := by
  have ha (a : A.{v}) (hh : a ∈ tail {(fun n => (g n).down)}) : moveA (rho g) a = a := by
    cases a with
    | root => rfl
    | node l =>
      have h : ∀ z ∈ ({fun n => (g n).down} : Finset (ℕ → F)), chi z l.down.1 = 1 := hh
      have he : rho g l.down.1 = 1 := h _ (Finset.mem_singleton_self _)
      simp [moveA,he]
  exact Subtype.ext (Prod.ext (ha _ hx) rfl)

section LowDegree
variable {Y Z K : Type*} [Field K]

def edge (x y : Y) : Fin 2 → Y := Fin.cases x (fun _ => y)
def dc (b : Y → K) : TupleCochains K Y 2 := fun t => b (t 1) - b (t 0)

theorem d_one (b : TupleCochains K Y 1) : incoming K Y 1 b = dc (fun x => b (fun _ => x)) := by
  ext t
  change (∑ i : Fin 2, (-1 : K)^i.val * b (fun j => t (i.succAbove j))) = _
  rw [Fin.sum_univ_two]
  have e0 : (fun j : Fin 1 => t ((0 : Fin 2).succAbove j)) = fun _ => t 1 := by
    funext j; fin_cases j; rfl
  have e1 : (fun j : Fin 1 => t ((1 : Fin 2).succAbove j)) = fun _ => t 0 := by
    funext j; fin_cases j; rfl
  rw [e0,e1]
  change ((-1 : K)^0 * b _ + (-1 : K)^1 * b _) = _
  simp [dc, sub_eq_add_neg]

theorem d_two (c : TupleCochains K Y 2) (t : Fin 3 → Y) :
    differential K Y 2 c t = c (edge (t 1) (t 2)) - c (edge (t 0) (t 2)) + c (edge (t 0) (t 1)) := by
  change (∑ i : Fin 3, (-1 : K)^i.val * c (fun j => t (i.succAbove j))) = _
  rw [Fin.sum_univ_three]
  have e0 : (fun j : Fin 2 => t ((0 : Fin 3).succAbove j)) = edge (t 1) (t 2) := by
    funext j; fin_cases j <;> rfl
  have e1 : (fun j : Fin 2 => t ((1 : Fin 3).succAbove j)) = edge (t 0) (t 2) := by
    funext j; fin_cases j <;> rfl
  have e2 : (fun j : Fin 2 => t ((2 : Fin 3).succAbove j)) = edge (t 0) (t 1) := by
    funext j; fin_cases j <;> rfl
  rw [e0,e1,e2]
  change ((-1 : K)^0 * c _ + (-1 : K)^1 * c _ + (-1 : K)^2 * c _) = _
  ring

theorem dc_null (b : Y → K) : dc b ∈ LinearMap.range (incoming K Y 1) := by
  refine ⟨fun t => b (t 0), ?_⟩
  rw [d_one]

variable [TopologicalSpace Y] [TopologicalSpace Z]

theorem local_eq {c : TupleCochains K Y 2} (h : c ∈ nullCochains K Y 1) :
    ∃ b : Y → K, ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, c (edge y z) = b z - b y := by
  obtain ⟨l, hl, _, ⟨b, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
  refine ⟨fun x => b (fun _ => x), fun x => ?_⟩
  obtain ⟨U,hU,hx,he⟩ := hl x
  refine ⟨U,hU,hx,fun y hy z hz => ?_⟩
  rw [← hsum, d_one]
  have hh := he (edge y z) (by intro i; fin_cases i <;> assumption)
  change l (edge y z) + (b (fun _ => z) - b (fun _ => y)) = _
  rw [hh, zero_add]

theorem null_mem {c : TupleCochains K Y 2} {b : Y → K} (h : c - dc b ∈ locallyZero K Y 2) :
    c ∈ nullCochains K Y 1 :=
  Submodule.mem_sup.mpr ⟨_, h, _, dc_null b, sub_add_cancel _ _⟩

noncomputable def mkC (c : cocycles K Y 1) : Cech K Y 1 := (nullCocycles K Y 1).mkQ c

theorem mkC_eq {c d : cocycles K Y 1} :
    mkC c = mkC d ↔ c.val - d.val ∈ nullCochains K Y 1 := by
  change (nullCocycles K Y 1).mkQ c = (nullCocycles K Y 1).mkQ d ↔ _
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

theorem mkC_surj : Function.Surjective (mkC (Y := Y) (K := K)) := Submodule.mkQ_surjective _

theorem pb_mkC (f : ContinuousMap Y Z) (c : cocycles K Z 1) :
    ∃ d : cocycles K Y 1, (d.val = fun t => c.val (fun i => f (t i))) ∧
      cechPullback K 1 f (mkC c) = mkC d := by
  dsimp [cechPullback, mkC]
  exact ⟨_,rfl,rfl⟩
end LowDegree

section Class
variable (K : Type w) [Field K]

noncomputable def step (t : ℝ) : K := by classical exact if t < 1/2 then 0 else 1
noncomputable def sign : A.{v} → K
  | .root => 0
  | .node l => if l.down.2 = 1 then 1 else -1
noncomputable def prim (x : X.{v}) : K := sign K (base x) * step K (time x)
noncomputable def cochain (t : Fin 2 → X.{v}) : K := by
  classical exact if base (t 0) = base (t 1) then dc (prim K) t else 0

theorem step_zero : step K 0 = 0 := if_pos (by norm_num)
theorem step_one : step K 1 = 1 := if_neg (by norm_num)

theorem c_same (t : Fin 2 → X.{v}) (h : base (t 0) = base (t 1)) : cochain K t = dc (prim K) t := by
  simp [cochain,h]

theorem c_flat (t : Fin 2 → X.{v}) (h : step K (time (t 1)) = step K (time (t 0))) : cochain K t = 0 := by
  unfold cochain dc prim
  split
  · rename_i he
    rw [he,h,sub_self]
  · rfl

theorem root_step (b : Bool) : ∃ U : Set X.{v}, IsOpen U ∧ rpoint b ∈ U ∧
    ∀ x ∈ U, step K (time x) = step K (time (rpoint b : X.{v})) := by
  cases b with
  | false =>
    refine ⟨time ⁻¹' Iio (1/2), isOpen_Iio.preimage cont_time, ?_, ?_⟩
    · change (0 : ℝ) < 1/2
      norm_num
    · intro x hx
      rw [show time (rpoint false : X.{v}) = 0 from rfl, step_zero]
      exact if_pos (show time x < 1/2 from hx)
  | true =>
    refine ⟨time ⁻¹' Ioi (1/2), isOpen_Ioi.preimage cont_time, ?_, ?_⟩
    · change (1/2 : ℝ) < 1
      norm_num
    · intro x hx
      rw [show time (rpoint true : X.{v}) = 1 from rfl, step_one]
      exact if_neg (not_lt_of_ge (show (1/2 : ℝ) < time x from hx).le)

theorem c_closed : cochain K ∈ cocycles K X.{v} 1 := by
  change differential K X.{v} 2 (cochain K) ∈ locallyZero K X.{v} 3
  have hr (b : Bool) := root_step.{v,w} K b
  intro x
  rcases splitX x with rfl | rfl | ⟨l,s,rfl⟩
  · obtain ⟨U,hU,hx,hf⟩ := hr false
    refine ⟨U,hU,hx,fun t ht => ?_⟩
    rw [d_two, c_flat K _ ((hf _ (ht 2)).trans (hf _ (ht 1)).symm),
      c_flat K _ ((hf _ (ht 2)).trans (hf _ (ht 0)).symm), c_flat K _ ((hf _ (ht 1)).trans (hf _ (ht 0)).symm)]
    simp
  · obtain ⟨U,hU,hx,hf⟩ := hr true
    refine ⟨U,hU,hx,fun t ht => ?_⟩
    rw [d_two, c_flat K _ ((hf _ (ht 2)).trans (hf _ (ht 1)).symm),
      c_flat K _ ((hf _ (ht 2)).trans (hf _ (ht 0)).symm), c_flat K _ ((hf _ (ht 1)).trans (hf _ (ht 0)).symm)]
    simp
  · refine ⟨base ⁻¹' {A.node l}, (open_node l).preimage cont_base, rfl,fun t ht => ?_⟩
    have hh (i : Fin 3) : base (t i) = A.node l := ht i
    rw [d_two, c_same K _ ((hh 1).trans (hh 2).symm), c_same K _ ((hh 0).trans (hh 2).symm),
      c_same K _ ((hh 0).trans (hh 1).symm)]
    change (prim K (t 2) - prim K (t 1)) - (prim K (t 2) - prim K (t 0)) + (prim K (t 1) - prim K (t 0)) = 0
    ring

noncomputable def cRep : cocycles K X.{v} 1 := ⟨cochain K, c_closed K⟩

theorem c_fixed (g : G.{u}) :
    cechPullback K 1 (⟨fun x : X.{v} => g • x, continuous_const_smul g⟩ : ContinuousMap X.{v} X.{v})
      (mkC (cRep K)) = mkC (cRep K) := by
  obtain ⟨d,hd,hq⟩ := pb_mkC (⟨fun x : X.{v} => g • x, continuous_const_smul g⟩ : ContinuousMap X.{v} X.{v}) (cRep K)
  rw [hq, mkC_eq]
  let f : X.{v} → K := fun x => prim K (g • x) - prim K x
  apply null_mem (b := f)
  have hr (x : X.{v}) (hx : base x = A.root) : ∃ U : Set X.{v}, IsOpen U ∧ x ∈ U ∧
      ∀ t : Fin 2 → X.{v}, (∀ i, t i ∈ U) → (d.val - (cRep K).val - dc f) t = 0 := by
    refine ⟨base ⁻¹' tail {(fun n => (g n).down)}, (open_tail _).preimage cont_base, ?_, ?_⟩
    · change base x ∈ tail _
      rw [hx]
      trivial
    · intro t ht
      have hq (i : Fin 2) : g • t i = t i := quiet_move g (t i) (ht i)
      change d.val t - cochain K t - (f (t 1) - f (t 0)) = 0
      rw [hd]
      change cochain K (fun i => g • t i) - cochain K t - (f (t 1) - f (t 0)) = 0
      simp [hq, f]
  intro x
  rcases splitX x with rfl | rfl | ⟨l,s,rfl⟩
  · exact hr root0 rfl
  · exact hr root1 rfl
  · refine ⟨base ⁻¹' {A.node l}, (open_node l).preimage cont_base, rfl,fun t ht => ?_⟩
    have hh : base (t 0) = base (t 1) := (show base (t 0) = A.node l from ht 0).trans (ht 1).symm
    have hact : base (g • t 0) = base (g • t 1) := congrArg (moveA (rho g)) hh
    change d.val t - cochain K t - (f (t 1) - f (t 0)) = 0
    rw [hd]
    change cochain K (fun i => g • t i) - cochain K t - (f (t 1) - f (t 0)) = 0
    rw [c_same K _ hact, c_same K _ hh]
    dsimp [dc,f]
    ring

def ln (i : J) (b : F) (t : ℝ) : X.{v} := line (ULift.up (i,b)) t

theorem paired_orbit (i : J) (t : ℝ) : (MulAction.orbitRel G.{u} X.{v}) (ln i flip t) (ln i 1 t) := by
  obtain ⟨g,hg⟩ := exists_active.{u} i flip
  refine ⟨g, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change A.node (ULift.up (i,rho g i * 1)) = A.node (ULift.up (i,flip))
  rw [mul_one, show rho g i = flip from hg]

theorem c_not_range [CharZero K] {Y : Type*} [TopologicalSpace Y] (p : ContinuousMap X.{v} Y)
    (hp : ∀ i t, p (ln i flip t) = p (ln i 1 t)) : mkC (cRep K) ∉ range (cechPullback K 1 p) := by
  classical
  rintro ⟨a,ha⟩
  obtain ⟨e,rfl⟩ := mkC_surj a
  obtain ⟨d,hd,hdq⟩ := pb_mkC p e
  have hc : (cRep K).val - d.val ∈ nullCochains K X.{v} 1 := mkC_eq.mp (ha.symm.trans hdq)
  obtain ⟨b,hb⟩ := local_eq hc
  have eq_loc : ∀ x : X.{v}, ∃ U : Set X.{v}, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, cochain K (edge y z) - d.val (edge y z) = b z - b y := hb
  choose U hU hu hEq using fun j : Bool => eq_loc (rpoint j)
  choose B W hB hBr hW hw hsub using fun j => open_rectangle (hU j) (hu j)
  have hbr (j : Bool) : A.root ∈ B j := by cases j <;> exact hBr _
  choose s hs using fun j => hB j (hbr j)
  obtain ⟨i,hi⟩ := exists_quiet (s false ∪ s true)
  have end_mem (j : Bool) (f : F) : ln i f (time (rpoint j : X.{v})) ∈ U j := by
    apply hsub j
    refine ⟨hs j ?_, hw j⟩
    intro g hg
    apply hi g
    cases j <;> simp [hg]
  have edge_pair (y z y' z' : X.{v}) (hy : p y = p y') (hz : p z = p z') :
      d.val (edge y z) = d.val (edge y' z') := by
    have he : (fun j => p (edge y z j)) = (fun j => p (edge y' z' j)) := by
      funext j
      fin_cases j
      · exact hy
      · exact hz
    rw [hd]
    exact congrArg e.val he
  have ends (j : Bool) : b (ln i flip (time (rpoint j : X.{v}))) = b (ln i 1 (time (rpoint j : X.{v}))) := by
    have h1 := hEq j (rpoint j) (hu j) _ (end_mem j flip)
    have h2 := hEq j (rpoint j) (hu j) _ (end_mem j 1)
    rw [c_flat K _ rfl, edge_pair _ _ _ _ rfl (hp i _)] at h1
    rw [c_flat K _ rfl] at h2
    linear_combination h2 - h1
  let funDiff : ℝ → K := fun t =>
    b (ln i flip t) - b (ln i 1 t) - (prim K (ln i flip t) - prim K (ln i 1 t))
  have hlc : IsLocallyConstant funDiff := by
    intro Q
    rw [isOpen_iff_mem_nhds]
    intro t htQ
    obtain ⟨S,hS,ht,he⟩ := eq_loc (ln i flip t)
    obtain ⟨T,hT,ht',he'⟩ := eq_loc (ln i 1 t)
    have hOp : IsOpen (ln i flip ⁻¹' S ∩ ln i 1 ⁻¹' T) :=
      (hS.preimage (cont_line _)).inter (hT.preimage (cont_line _))
    apply Filter.mem_of_superset (hOp.mem_nhds (show t ∈ _ from ⟨ht,ht'⟩))
    intro t' ht'2
    have h1 := he (ln i flip t) ht (ln i flip t') ht'2.1
    have h2 := he' (ln i 1 t) ht' (ln i 1 t') ht'2.2
    rw [c_same K _ rfl, edge_pair _ _ _ _ (hp i _) (hp i _)] at h1
    rw [c_same K _ rfl] at h2
    change (prim K (ln i flip t') - prim K (ln i flip t)) - d.val (edge (ln i 1 t) (ln i 1 t')) = _ at h1
    change (prim K (ln i 1 t') - prim K (ln i 1 t)) - d.val (edge (ln i 1 t) (ln i 1 t')) = _ at h2
    have heq : funDiff t' = funDiff t := by
      dsimp [funDiff]
      linear_combination -h1 + h2
    change funDiff t' ∈ Q
    rw [heq]
    exact htQ
  have hfin := hlc.apply_eq_of_preconnectedSpace (1 : ℝ) (0 : ℝ)
  have hh0 : b (ln i flip 0) = b (ln i 1 0) := ends false
  have hh1 : b (ln i flip 1) = b (ln i 1 1) := ends true
  have p0 (f : F) : prim K (ln i f 0) = 0 := by
    change sign K (A.node (ULift.up (i,f))) * step K 0 = 0
    rw [step_zero, mul_zero]
  have p1 (f : F) : prim K (ln i f 1) = if f = 1 then 1 else -1 := by
    change (if f = 1 then 1 else -1) * step K 1 = _
    rw [step_one,mul_one]
  change b (ln i flip 1) - b (ln i 1 1) - (prim K (ln i flip 1) - prim K (ln i 1 1)) =
    b (ln i flip 0) - b (ln i 1 0) - (prim K (ln i flip 0) - prim K (ln i 1 0)) at hfin
  rw [hh0,hh1,p0,p0,p1,p1,if_neg flip_ne, if_pos rfl] at hfin
  have hbad : (2 : K) = 0 := by linear_combination hfin
  exact two_ne_zero hbad
end Class

instance : CharZero (ULift.{w} ℚ) where
  cast_injective _ _ h := Nat.cast_injective (R := ℚ) (congrArg ULift.down h)

end Example306209

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306209.main) := by
  intro h
  have hh := h Example306209.G Example306209.X (ULift ℚ) 1
  let π : ContinuousMap Example306209.X (Quotient (MulAction.orbitRel Example306209.G Example306209.X)) :=
    ⟨Quotient.mk _, by rw [continuous_def]; intro U hU; exact hU⟩
  have hmem : Example306209.mkC (Example306209.cRep (ULift ℚ)) ∈ range (cechPullback (ULift ℚ) 1 π) := by
    rw [hh.2]
    exact Example306209.c_fixed (ULift ℚ)
  exact Example306209.c_not_range _ π (fun i t => Quotient.sound (Example306209.paired_orbit i t)) hmem

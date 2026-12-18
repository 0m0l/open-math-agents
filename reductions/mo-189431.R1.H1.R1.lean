import OMAReductions.R_mo_189431_R1

-- Reduction mo-189431.R1.H1.R1 of step mo-189431.R1.H1
-- Credit: @para1lel

/-!
# Grimmett-Marstrand/Pisztora Block Renormalization + Liggett-Schonmann-Stacey Domination Split

Reduces `OMA.R_mo_189431_R1.H1` (coarse graining of supercritical bond percolation in `d ≥ 3`
into a minor model dominating high-density independent site percolation) into two classical,
independent theorems:

1. `H1` (Grimmett-Marstrand 1990 / Pisztora 1996 block renormalization at the origin):
   In supercritical bond percolation (`d ≥ 3`, `Supercritical d p`), for every `ε > 0` there is a
   block side length `B > 0` such that with probability at least `1 - ε`, the fine box `Q_B(0)`
   and each of its `2d` adjacent boxes `Q_B(y)` contain a unique open connected component touching
   all `2d` faces, and each adjacent box's crossing component is directly linked to the origin
   box's crossing component by an open bond.
2. `H2` (Liggett-Schonmann-Stacey 1997 stochastic domination for range-2 local factors):
   For every `d ≥ 3` and `q < 1`, there exists `ε > 0` such that any local factor
   `f : Configuration d → Vertex d → Bool` of `law d p` whose site `x` depends only on a finite
   edge set `S x` with `Disjoint (S x) (S y)` whenever `‖x - y‖_∞ ≥ 3`, and whose site marginals
   all satisfy `law d p {ω | f ω x = true} ≥ 1 - ε`, stochastically dominates i.i.d. Bernoulli(`q`)
   site percolation on `Vertex d`.

Unconditionally proved here:
- Disjoint fine-box tiling `Q_B(x) ⊆ [0, n]^d` at scale `L = 2 * B` for all `n ≥ L` and
  `x ∈ [0, n / L]^d`.
- All four minor-model properties for `parts x := crossingCluster B ω x.val`: box containment,
  induced open connectedness, pairwise disjointness, and direct open edges between adjacent
  occupied coarse sites.
- Finite-edge local dependence of `blockGood B ω x` on `localEdges B x`, range-2 disjointness
  (`‖x - y‖_∞ ≥ 3 → Disjoint (localEdges B x) (localEdges B y)`), measurability of
  `fun ω => blockGood B ω x`, and exact lattice translation invariance of
  `law d p {ω | blockGood B ω x = true}`.
-/

namespace OMA.R_mo_189431_R1_H1_R1

open OMA.S_mo_189431 OMA.R_mo_189431_R1 MeasureTheory ProbabilityTheory Filter
open scoped Topology

private def boxSet {d : ℕ} (B : ℕ) (x : Vertex d) : Set (Vertex d) :=
  {v | ∀ i : Fin d, x i * (B : ℤ) ≤ v i ∧ v i < (x i + 1) * (B : ℤ)}

private def BoxAdj {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d) (u v : Vertex d) : Prop :=
  u ∈ boxSet B x ∧ v ∈ boxSet B x ∧ OpenAdjacent ω u v

private def BoxComponent {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d)
    (C : Set (Vertex d)) : Prop :=
  ∃ u ∈ boxSet B x, C = {v | Relation.ReflTransGen (BoxAdj B ω x) u v}

private def IsCrossingComponent {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d)
    (C : Set (Vertex d)) : Prop :=
  BoxComponent B ω x C ∧
    ∀ i : Fin d, (∃ v ∈ C, v i = x i * (B : ℤ)) ∧ (∃ v ∈ C, v i = (x i + 1) * (B : ℤ) - 1)

private def HasUniqueCrossing {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d) : Prop :=
  ∃! C, IsCrossingComponent B ω x C

private def crossingCluster {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d) : Set (Vertex d) :=
  ⋃ (C : Set (Vertex d)) (_ : IsCrossingComponent B ω x C), C

private def blockGoodProp {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d) : Prop :=
  HasUniqueCrossing B ω x ∧
    ∀ y : Vertex d, (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj x y →
      HasUniqueCrossing B ω y ∧
        ∃ a ∈ crossingCluster B ω x, ∃ b ∈ crossingCluster B ω y, OpenAdjacent ω a b

private noncomputable def blockGood {d : ℕ} (B : ℕ) (ω : Configuration d) (x : Vertex d) : Bool :=
  open Classical in decide (blockGoodProp B ω x)

private lemma openAdjacent_symm {d : ℕ} {ω : Configuration d} {u v : Vertex d}
    (h : OpenAdjacent ω u v) : OpenAdjacent ω v u := by
  rcases h with ⟨i, h1 | h2⟩
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨i, Or.inl h2⟩

private lemma openAdjacent_ne {d : ℕ} {ω : Configuration d} {u v : Vertex d}
    (h : OpenAdjacent ω u v) : u ≠ v := by
  intro heq
  subst heq
  rcases h with ⟨i, ⟨_, h1⟩ | ⟨_, h2⟩⟩
  · have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.single_eq_same] at hi
    omega
  · have hi := congrFun h2 i
    simp only [Pi.add_apply, Pi.single_eq_same] at hi
    omega

private lemma fromRel_openAdjacent_iff {d : ℕ} {ω : Configuration d} {u v : Vertex d} :
    (SimpleGraph.fromRel (OpenAdjacent ω)).Adj u v ↔ OpenAdjacent ω u v := by
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact openAdjacent_symm h
  · intro h
    exact ⟨openAdjacent_ne h, Or.inl h⟩

private lemma lattice_adj_coord_diff {d : ℕ} {x y : Vertex d}
    (h : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj x y) (i : Fin d) :
    |y i - x i| ≤ 1 := by
  rw [fromRel_openAdjacent_iff] at h
  rcases h with ⟨j, ⟨_, hj⟩ | ⟨_, hj⟩⟩
  · by_cases hij : i = j
    · subst hij
      have := congrFun hj i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      rw [this]
      norm_num
    · have := congrFun hj i
      simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at this
      rw [this]
      norm_num
  · by_cases hij : i = j
    · subst hij
      have := congrFun hj i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      rw [this]
      norm_num
    · have := congrFun hj i
      simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at this
      rw [this]
      norm_num

private lemma boxSet_disjoint {d B : ℕ} {x y : Vertex d} (hxy : x ≠ y) :
    Disjoint (boxSet B x) (boxSet B y) := by
  rw [Set.disjoint_left]
  intro v hvx hvy
  apply hxy
  ext i
  have h1 := hvx i
  have h2 := hvy i
  by_cases hB : B = 0
  · subst hB
    simp at h1
    omega
  · have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hB)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : x i + 1 ≤ y i := by omega
      have hmul : (x i + 1) * (B : ℤ) ≤ y i * (B : ℤ) :=
        mul_le_mul_of_nonneg_right hle hBpos.le
      omega
    · have hle : y i + 1 ≤ x i := by omega
      have hmul : (y i + 1) * (B : ℤ) ≤ x i * (B : ℤ) :=
        mul_le_mul_of_nonneg_right hle hBpos.le
      omega

private lemma boxSet_subset_fineBox {d B n : ℕ} (hB : 0 < B) (hn : 2 * B ≤ n)
    {x : Vertex d} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (↑(n / (2 * B)) : ℤ))
    {v : Vertex d} (hv : v ∈ boxSet B x) (i : Fin d) :
    0 ≤ v i ∧ v i ≤ (n : ℤ) := by
  have hvi := hv i
  have hxi := hx i
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hdiv_pos : 1 ≤ n / (2 * B) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hmul_le : 2 * B * (n / (2 * B)) ≤ n := Nat.mul_div_le n (2 * B)
  have hbound : (n / (2 * B) + 1) * B ≤ n := by
    have : (n / (2 * B) + 1) * B ≤ 2 * (n / (2 * B)) * B :=
      Nat.mul_le_mul_right B (by omega)
    linarith
  have hboundZ : ((↑(n / (2 * B)) : ℤ) + 1) * (B : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast hbound
  have hxi_mul : (x i + 1) * (B : ℤ) ≤ ((↑(n / (2 * B)) : ℤ) + 1) * (B : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) hBpos.le
  have hlo : 0 ≤ x i * (B : ℤ) := mul_nonneg hxi.1 hBpos.le
  omega

private lemma boxComponent_subset_boxSet {d B : ℕ} {ω : Configuration d} {x : Vertex d}
    {C : Set (Vertex d)} (hC : BoxComponent B ω x C) : C ⊆ boxSet B x := by
  rcases hC with ⟨u, hu, rfl⟩
  intro v hv
  induction hv with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

private lemma boxComponent_connected {d B : ℕ} {ω : Configuration d} {x : Vertex d}
    {C : Set (Vertex d)} (hC : BoxComponent B ω x C) :
    ((SimpleGraph.fromRel (OpenAdjacent ω)).induce C).Connected := by
  rcases hC with ⟨u, hu, rfl⟩
  set C' : Set (Vertex d) := {v | Relation.ReflTransGen (BoxAdj B ω x) u v}
  have huC : u ∈ C' := Relation.ReflTransGen.refl
  have hreach_from_u : ∀ v (hv : v ∈ C'),
      ((SimpleGraph.fromRel (OpenAdjacent ω)).induce C').Reachable ⟨u, huC⟩ ⟨v, hv⟩ := by
    intro v hv
    induction hv with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail w z hwu hwz ih =>
      have hwC : w ∈ C' := hwu
      have hzC : z ∈ C' := Relation.ReflTransGen.tail hwu hwz
      have hadj : ((SimpleGraph.fromRel (OpenAdjacent ω)).induce C').Adj ⟨w, hwC⟩ ⟨z, hzC⟩ := by
        change (SimpleGraph.fromRel (OpenAdjacent ω)).Adj w z
        exact fromRel_openAdjacent_iff.mpr hwz.2.2
      exact ih.trans hadj.reachable
  have : Nonempty C' := ⟨⟨u, huC⟩⟩
  exact ⟨fun a b => (hreach_from_u a.val a.property).symm.trans (hreach_from_u b.val b.property)⟩

private lemma crossingCluster_eq_of_unique {d B : ℕ} {ω : Configuration d} {x : Vertex d}
    {C : Set (Vertex d)} (hC : IsCrossingComponent B ω x C)
    (huniq : ∀ C', IsCrossingComponent B ω x C' → C' = C) :
    crossingCluster B ω x = C := by
  ext v
  simp only [crossingCluster, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨C', hC', hv⟩
    rwa [huniq C' hC'] at hv
  · intro hv
    exact ⟨C, hC, hv⟩

private lemma crossingCluster_isCrossing_of_unique {d B : ℕ} {ω : Configuration d} {x : Vertex d}
    (hu : HasUniqueCrossing B ω x) :
    IsCrossingComponent B ω x (crossingCluster B ω x) := by
  rcases hu with ⟨C, hC, huniq⟩
  rwa [crossingCluster_eq_of_unique hC huniq]

private noncomputable def nbrBoxes {d : ℕ} (B : ℕ) (x : Vertex d) : Finset (Vertex d) :=
  Fintype.piFinset fun i : Fin d => Finset.Ico ((x i - 1) * (B : ℤ)) ((x i + 2) * (B : ℤ))

private noncomputable def localEdges {d : ℕ} (B : ℕ) (x : Vertex d) : Finset (Vertex d × Fin d) :=
  nbrBoxes B x ×ˢ Finset.univ

private lemma mem_nbrBoxes_iff {d B : ℕ} {x v : Vertex d} :
    v ∈ nbrBoxes B x ↔ ∀ i : Fin d, (x i - 1) * (B : ℤ) ≤ v i ∧ v i < (x i + 2) * (B : ℤ) := by
  simp [nbrBoxes, Fintype.mem_piFinset, Finset.mem_Ico]

private lemma boxSet_subset_nbrBoxes_self {d B : ℕ} {x v : Vertex d} (hB : 0 < B)
    (hv : v ∈ boxSet B x) : v ∈ nbrBoxes B x := by
  rw [mem_nbrBoxes_iff]
  intro i
  have hvi := hv i
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  constructor <;> nlinarith

private lemma boxSet_subset_nbrBoxes_adj {d B : ℕ} {x y v : Vertex d} (hB : 0 < B)
    (hadj : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj x y)
    (hv : v ∈ boxSet B y) : v ∈ nbrBoxes B x := by
  rw [mem_nbrBoxes_iff]
  intro i
  have hvi := hv i
  have hdiff := lattice_adj_coord_diff hadj i
  have hxy1 : x i - 1 ≤ y i := by
    have := neg_le_of_abs_le hdiff
    omega
  have hxy2 : y i + 1 ≤ x i + 2 := by
    have := le_of_abs_le hdiff
    omega
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  constructor <;> nlinarith

private lemma localEdges_disjoint {d B : ℕ} (hB : 0 < B) (x y : Vertex d)
    (hfar : ∃ i : Fin d, 3 ≤ |x i - y i|) :
    Disjoint (localEdges B x) (localEdges B y) := by
  rw [Finset.disjoint_left]
  intro e hex hey
  rcases e with ⟨v, j⟩
  rcases hfar with ⟨i, hi⟩
  have hvx := (mem_nbrBoxes_iff.mp (Finset.mem_product.mp hex).1) i
  have hvy := (mem_nbrBoxes_iff.mp (Finset.mem_product.mp hey).1) i
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  rcases le_or_gt 0 (x i - y i) with hge | hlt
  · rw [abs_of_nonneg hge] at hi
    have hstep : y i + 2 ≤ x i - 1 := by omega
    have hmul : (y i + 2) * (B : ℤ) ≤ (x i - 1) * (B : ℤ) :=
      mul_le_mul_of_nonneg_right hstep hBpos.le
    omega
  · rw [abs_of_neg hlt] at hi
    have hstep : x i + 2 ≤ y i - 1 := by omega
    have hmul : (x i + 2) * (B : ℤ) ≤ (y i - 1) * (B : ℤ) :=
      mul_le_mul_of_nonneg_right hstep hBpos.le
    omega

private lemma openAdjacent_congr_of_mem_nbrBoxes {d B : ℕ} {x u v : Vertex d}
    {ω₁ ω₂ : Configuration d}
    (hagree : ∀ e ∈ localEdges B x, ω₁ e = ω₂ e)
    (hu : u ∈ nbrBoxes B x) (hv : v ∈ nbrBoxes B x) :
    OpenAdjacent ω₁ u v ↔ OpenAdjacent ω₂ u v := by
  have heqU : ∀ i : Fin d, ω₁ (u, i) = ω₂ (u, i) := fun i =>
    hagree (u, i) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩)
  have heqV : ∀ i : Fin d, ω₁ (v, i) = ω₂ (v, i) := fun i =>
    hagree (v, i) (Finset.mem_product.mpr ⟨hv, Finset.mem_univ i⟩)
  unfold OpenAdjacent
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨i, Or.inl ⟨(heqU i).symm.trans h1, h2⟩⟩
    · exact ⟨i, Or.inr ⟨(heqV i).symm.trans h1, h2⟩⟩
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨i, Or.inl ⟨(heqU i).trans h1, h2⟩⟩
    · exact ⟨i, Or.inr ⟨(heqV i).trans h1, h2⟩⟩

private lemma boxAdj_congr_of_subset {d B : ℕ} {x z : Vertex d}
    {ω₁ ω₂ : Configuration d}
    (hagree : ∀ e ∈ localEdges B x, ω₁ e = ω₂ e)
    (hsub : ∀ v ∈ boxSet B z, v ∈ nbrBoxes B x) :
    BoxAdj B ω₁ z = BoxAdj B ω₂ z := by
  funext u v
  apply propext
  constructor
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hu, hv, (openAdjacent_congr_of_mem_nbrBoxes hagree (hsub u hu) (hsub v hv)).mp hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hu, hv, (openAdjacent_congr_of_mem_nbrBoxes hagree (hsub u hu) (hsub v hv)).mpr hadj⟩

private lemma blockGood_local_dep {d B : ℕ} (hB : 0 < B) (x : Vertex d)
    (ω₁ ω₂ : Configuration d) (hagree : ∀ e ∈ localEdges B x, ω₁ e = ω₂ e) :
    blockGood B ω₁ x = blockGood B ω₂ x := by
  have hbox_eq : ∀ z : Vertex d, (∀ v ∈ boxSet B z, v ∈ nbrBoxes B x) →
      (HasUniqueCrossing B ω₁ z ↔ HasUniqueCrossing B ω₂ z) ∧
        crossingCluster B ω₁ z = crossingCluster B ω₂ z := by
    intro z hsub
    have hadj_eq : BoxAdj B ω₁ z = BoxAdj B ω₂ z := boxAdj_congr_of_subset hagree hsub
    have hcomp_eq : ∀ C, BoxComponent B ω₁ z C ↔ BoxComponent B ω₂ z C := fun C => by
      simp only [BoxComponent, hadj_eq]
    have hcross_eq : ∀ C, IsCrossingComponent B ω₁ z C ↔ IsCrossingComponent B ω₂ z C := fun C => by
      simp only [IsCrossingComponent, hcomp_eq]
    constructor
    · simp only [HasUniqueCrossing, hcross_eq]
    · ext v
      simp only [crossingCluster, Set.mem_iUnion, exists_prop, hcross_eq]
  have hx_eq := hbox_eq x (fun v hv => boxSet_subset_nbrBoxes_self hB hv)
  have hprop : blockGoodProp B ω₁ x ↔ blockGoodProp B ω₂ x := by
    unfold blockGoodProp
    rw [hx_eq.1, hx_eq.2]
    refine and_congr Iff.rfl (forall_congr' fun y => imp_congr_right fun hadj => ?_)
    have hy_eq := hbox_eq y (fun v hv => boxSet_subset_nbrBoxes_adj hB hadj hv)
    rw [hy_eq.1, hy_eq.2]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨a, ha, b, hb, hopen⟩
      have ha' : a ∈ nbrBoxes B x := by
        rcases Set.mem_iUnion.mp ha with ⟨C, hC⟩
        rcases Set.mem_iUnion.mp hC with ⟨hcross, haC⟩
        exact boxSet_subset_nbrBoxes_self hB (boxComponent_subset_boxSet hcross.1 haC)
      have hb' : b ∈ nbrBoxes B x := by
        rcases Set.mem_iUnion.mp hb with ⟨C, hC⟩
        rcases Set.mem_iUnion.mp hC with ⟨hcross, hbC⟩
        exact boxSet_subset_nbrBoxes_adj hB hadj (boxComponent_subset_boxSet hcross.1 hbC)
      exact ⟨a, ha, b, hb, (openAdjacent_congr_of_mem_nbrBoxes hagree ha' hb').mp hopen⟩
    · rintro ⟨a, ha, b, hb, hopen⟩
      have ha' : a ∈ nbrBoxes B x := by
        rcases Set.mem_iUnion.mp ha with ⟨C, hC⟩
        rcases Set.mem_iUnion.mp hC with ⟨hcross, haC⟩
        exact boxSet_subset_nbrBoxes_self hB (boxComponent_subset_boxSet hcross.1 haC)
      have hb' : b ∈ nbrBoxes B x := by
        rcases Set.mem_iUnion.mp hb with ⟨C, hC⟩
        rcases Set.mem_iUnion.mp hC with ⟨hcross, hbC⟩
        exact boxSet_subset_nbrBoxes_adj hB hadj (boxComponent_subset_boxSet hcross.1 hbC)
      exact ⟨a, ha, b, hb, (openAdjacent_congr_of_mem_nbrBoxes hagree ha' hb').mpr hopen⟩
  classical
  unfold blockGood
  simp only [decide_eq_decide]
  exact hprop

private lemma measurable_blockGood {d B : ℕ} (hB : 0 < B) (x : Vertex d) :
    Measurable (fun ω : Configuration d => blockGood B ω x) := by
  let proj : Configuration d → (localEdges B x → Bool) := fun ω e => ω e.val
  let eval : (localEdges B x → Bool) → Bool :=
    fun η => blockGood B (fun e => if h : e ∈ localEdges B x then η ⟨e, h⟩ else false) x
  have hcomp : (fun ω : Configuration d => blockGood B ω x) = eval ∘ proj := by
    funext ω
    dsimp [eval, proj]
    refine blockGood_local_dep hB x ω _ fun e he => ?_
    simp [he]
  rw [hcomp]
  have hproj : Measurable proj := measurable_pi_lambda _ fun e => measurable_pi_apply e.val
  have heval : Measurable eval := measurable_of_finite eval
  exact heval.comp hproj

private def shiftEdge {d : ℕ} (t : Vertex d) : (Vertex d × Fin d) ≃ (Vertex d × Fin d) where
  toFun e := (e.1 - t, e.2)
  invFun e := (e.1 + t, e.2)
  left_inv e := by ext i <;> simp
  right_inv e := by ext i <;> simp

private def shiftCfg {d : ℕ} (t : Vertex d) (ω : Configuration d) : Configuration d :=
  fun e => ω (e.1 + t, e.2)

private lemma shiftCfg_eq_piCongrLeft {d : ℕ} (t : Vertex d) :
    (shiftCfg t : Configuration d → Configuration d) =
      MeasurableEquiv.piCongrLeft (fun _ : Vertex d × Fin d => Bool) (shiftEdge t) := by
  funext ω e
  simp [shiftCfg, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, shiftEdge]

private lemma map_shiftCfg_law {d : ℕ} (p : Set.Icc (0 : ℝ) 1) (t : Vertex d) :
    (law d p).map (shiftCfg t) = law d p := by
  rw [shiftCfg_eq_piCongrLeft, law]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => bernoulliMeasure true false p) (shiftEdge t)

private lemma openAdjacent_shiftCfg {d : ℕ} (t : Vertex d) (ω : Configuration d) (u v : Vertex d) :
    OpenAdjacent (shiftCfg t ω) u v ↔ OpenAdjacent ω (u + t) (v + t) := by
  unfold OpenAdjacent shiftCfg
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨i, Or.inl ⟨h1, ?_⟩⟩
      rw [h2]; ext j; simp; ring
    · refine ⟨i, Or.inr ⟨h1, ?_⟩⟩
      rw [h2]; ext j; simp; ring
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨i, Or.inl ⟨h1, ?_⟩⟩
      ext j
      have := congrFun h2 j
      simp only [Pi.add_apply] at this ⊢
      omega
    · refine ⟨i, Or.inr ⟨h1, ?_⟩⟩
      ext j
      have := congrFun h2 j
      simp only [Pi.add_apply] at this ⊢
      omega

private lemma mem_boxSet_shift {d B : ℕ} (x y u : Vertex d) :
    u ∈ boxSet B y ↔ u + (fun i => x i * (B : ℤ)) ∈ boxSet B (y + x) := by
  simp only [boxSet, Set.mem_ofPred_eq, Pi.add_apply]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

private lemma boxAdj_shift {d B : ℕ} (x y : Vertex d) (ω : Configuration d) (u v : Vertex d) :
    BoxAdj B (shiftCfg (fun i => x i * (B : ℤ)) ω) y u v ↔
      BoxAdj B ω (y + x) (u + fun i => x i * (B : ℤ)) (v + fun i => x i * (B : ℤ)) := by
  unfold BoxAdj
  rw [← mem_boxSet_shift x y u, ← mem_boxSet_shift x y v, openAdjacent_shiftCfg]

private lemma reflTransGen_boxAdj_shift {d B : ℕ} (x y : Vertex d) (ω : Configuration d)
    (u v : Vertex d) :
    Relation.ReflTransGen (BoxAdj B (shiftCfg (fun i => x i * (B : ℤ)) ω) y) u v ↔
      Relation.ReflTransGen (BoxAdj B ω (y + x))
        (u + fun i => x i * (B : ℤ)) (v + fun i => x i * (B : ℤ)) := by
  let t : Vertex d := fun i => x i * (B : ℤ)
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail ((boxAdj_shift x y ω _ _).mp hstep)
  · intro h
    have hgen : ∀ a b : Vertex d, Relation.ReflTransGen (BoxAdj B ω (y + x)) a b →
        Relation.ReflTransGen (BoxAdj B (shiftCfg t ω) y) (a - t) (b - t) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c w _ hcw ih =>
        have hstep : BoxAdj B (shiftCfg t ω) y (c - t) (w - t) := by
          rw [boxAdj_shift x y ω (c - t) (w - t)]
          simpa [t, sub_add_cancel] using hcw
        exact ih.tail hstep
    simpa [t, add_sub_cancel_right] using hgen (u + t) (v + t) h

private lemma image_add_sub_cancel {d : ℕ} (t : Vertex d) (C : Set (Vertex d)) :
    (fun v => v + t) '' ((fun v => v - t) '' C) = C := by
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simpa [sub_add_cancel] using hv
  · intro hw
    exact ⟨w - t, ⟨w, hw, rfl⟩, sub_add_cancel w t⟩

private lemma image_sub_add_cancel {d : ℕ} (t : Vertex d) (C : Set (Vertex d)) :
    (fun v => v - t) '' ((fun v => v + t) '' C) = C := by
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simpa [add_sub_cancel_right] using hv
  · intro hw
    exact ⟨w + t, ⟨w, hw, rfl⟩, add_sub_cancel_right w t⟩

private lemma isCrossingComponent_shift {d B : ℕ} (x y : Vertex d) (ω : Configuration d)
    (C : Set (Vertex d)) :
    IsCrossingComponent B (shiftCfg (fun i => x i * (B : ℤ)) ω) y C ↔
      IsCrossingComponent B ω (y + x) ((fun v => v + fun i => x i * (B : ℤ)) '' C) := by
  set t : Vertex d := fun i => x i * (B : ℤ)
  have hinj : Function.Injective (fun v : Vertex d => v + t) := fun a b h => by
    ext i; have := congrFun h i; simp only [Pi.add_apply] at this; omega
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hfaces⟩
    refine ⟨⟨u + t, (mem_boxSet_shift x y u).mp hu, ?_⟩, ?_⟩
    · ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (reflTransGen_boxAdj_shift x y ω u v).mp hv
      · intro hw
        refine ⟨w - t, ?_, sub_add_cancel w t⟩
        exact (reflTransGen_boxAdj_shift x y ω u (w - t)).mpr (by rw [sub_add_cancel]; exact hw)
    · intro i
      obtain ⟨⟨v1, hv1, h1⟩, ⟨v2, hv2, h2⟩⟩ := hfaces i
      refine ⟨⟨v1 + t, ⟨v1, hv1, rfl⟩, ?_⟩, ⟨v2 + t, ⟨v2, hv2, rfl⟩, ?_⟩⟩
      · simp only [Pi.add_apply, t]; linarith
      · simp only [Pi.add_apply, t]; linarith
  · rintro ⟨⟨u', hu', hC'⟩, hfaces⟩
    refine ⟨⟨u' - t, (mem_boxSet_shift x y (u' - t)).mpr (by rw [sub_add_cancel]; exact hu'), ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_ofPred_eq]
      have hmem : v ∈ C ↔ v + t ∈ (fun w => w + t) '' C := hinj.mem_set_image.symm
      rw [hmem, hC', Set.mem_ofPred_eq, reflTransGen_boxAdj_shift x y ω (u' - t) v, sub_add_cancel]
    · intro i
      obtain ⟨⟨w1, ⟨v1, hv1, rfl⟩, h1⟩, ⟨w2, ⟨v2, hv2, rfl⟩, h2⟩⟩ := hfaces i
      refine ⟨⟨v1, hv1, ?_⟩, ⟨v2, hv2, ?_⟩⟩
      · simp only [Pi.add_apply, t] at h1; linarith
      · simp only [Pi.add_apply, t] at h2; linarith

private lemma hasUniqueCrossing_shift {d B : ℕ} (x y : Vertex d) (ω : Configuration d) :
    HasUniqueCrossing B (shiftCfg (fun i => x i * (B : ℤ)) ω) y ↔
      HasUniqueCrossing B ω (y + x) := by
  set t : Vertex d := fun i => x i * (B : ℤ)
  let f : Set (Vertex d) → Set (Vertex d) := fun C => (fun v => v + t) '' C
  let g : Set (Vertex d) → Set (Vertex d) := fun C => (fun v => v - t) '' C
  have hgf : ∀ C, g (f C) = C := image_sub_add_cancel t
  have hfg : ∀ C, f (g C) = C := image_add_sub_cancel t
  constructor
  · rintro ⟨C, hC, huniq⟩
    refine ⟨f C, (isCrossingComponent_shift x y ω C).mp hC, fun C' hC' => ?_⟩
    have hgC' : IsCrossingComponent B (shiftCfg t ω) y (g C') :=
      (isCrossingComponent_shift x y ω (g C')).mpr (by change IsCrossingComponent B ω (y + x) (f (g C')); rw [hfg C']; exact hC')
    have heq := huniq (g C') hgC'
    rw [← hfg C', heq]
  · rintro ⟨C, hC, huniq⟩
    refine ⟨g C, (isCrossingComponent_shift x y ω (g C)).mpr (by change IsCrossingComponent B ω (y + x) (f (g C)); rw [hfg C]; exact hC), fun C' hC' => ?_⟩
    have hfC' : IsCrossingComponent B ω (y + x) (f C') :=
      (isCrossingComponent_shift x y ω C').mp hC'
    have heq := huniq (f C') hfC'
    rw [← hgf C', heq]

private lemma mem_crossingCluster_shift {d B : ℕ} (x y : Vertex d) (ω : Configuration d)
    (v : Vertex d) :
    v ∈ crossingCluster B (shiftCfg (fun i => x i * (B : ℤ)) ω) y ↔
      v + (fun i => x i * (B : ℤ)) ∈ crossingCluster B ω (y + x) := by
  set t : Vertex d := fun i => x i * (B : ℤ)
  simp only [crossingCluster, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨C, hC, hvC⟩
    exact ⟨(fun w => w + t) '' C, (isCrossingComponent_shift x y ω C).mp hC, ⟨v, hvC, rfl⟩⟩
  · rintro ⟨C, hC, hvC⟩
    refine ⟨(fun w => w - t) '' C, ?_, ⟨v + t, hvC, add_sub_cancel_right v t⟩⟩
    exact (isCrossingComponent_shift x y ω _).mpr (by rw [image_add_sub_cancel t C]; exact hC)

private lemma lattice_adj_add_right {d : ℕ} (x y z : Vertex d) :
    (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj y z ↔
      (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj (y + x) (z + x) := by
  rw [fromRel_openAdjacent_iff, fromRel_openAdjacent_iff]
  exact openAdjacent_shiftCfg x (fun _ => true) y z

private lemma blockGood_shift {d B : ℕ} (x : Vertex d) (ω : Configuration d) :
    blockGood B ω x = blockGood B (shiftCfg (fun i => x i * (B : ℤ)) ω) 0 := by
  set t : Vertex d := fun i => x i * (B : ℤ)
  have hprop : blockGoodProp B (shiftCfg t ω) 0 ↔ blockGoodProp B ω x := by
    unfold blockGoodProp
    have h0x : (0 : Vertex d) + x = x := zero_add x
    rw [hasUniqueCrossing_shift x 0 ω, h0x]
    refine and_congr Iff.rfl ?_
    constructor
    · intro hall y hadj
      have hadj0 : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj 0 (y - x) := by
        rw [lattice_adj_add_right x 0 (y - x), zero_add, sub_add_cancel]
        exact hadj
      obtain ⟨hu, a, ha, b, hb, hopen⟩ := hall (y - x) hadj0
      rw [hasUniqueCrossing_shift x (y - x) ω, sub_add_cancel] at hu
      refine ⟨hu, a + t, ?_, b + t, ?_, ?_⟩
      · simpa [h0x] using (mem_crossingCluster_shift x 0 ω a).mp ha
      · simpa [sub_add_cancel] using (mem_crossingCluster_shift x (y - x) ω b).mp hb
      · exact (openAdjacent_shiftCfg t ω a b).mp hopen
    · intro hall y hadj
      have hadjx : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj x (y + x) := by
        simpa [zero_add] using (lattice_adj_add_right x 0 y).mp hadj
      obtain ⟨hu, a, ha, b, hb, hopen⟩ := hall (y + x) hadjx
      refine ⟨(hasUniqueCrossing_shift x y ω).mpr hu, a - t, ?_, b - t, ?_, ?_⟩
      · exact (mem_crossingCluster_shift x 0 ω (a - t)).mpr (by rw [h0x, sub_add_cancel]; exact ha)
      · exact (mem_crossingCluster_shift x y ω (b - t)).mpr (by rw [sub_add_cancel]; exact hb)
      · exact (openAdjacent_shiftCfg t ω (a - t) (b - t)).mpr (by rw [sub_add_cancel, sub_add_cancel]; exact hopen)
  classical
  unfold blockGood
  simp only [decide_eq_decide]
  exact hprop.symm

private lemma law_blockGood_translate {d B : ℕ} (hB : 0 < B) (p : Set.Icc (0 : ℝ) 1)
    (x : Vertex d) :
    law d p {ω | blockGood B ω x = true} = law d p {ω | blockGood B ω 0 = true} := by
  let t : Vertex d := fun i => x i * (B : ℤ)
  let S : Set (Configuration d) := {ω | blockGood B ω 0 = true}
  have hS_meas : MeasurableSet S :=
    (measurable_blockGood hB 0) (measurableSet_singleton true)
  have hpre : {ω | blockGood B ω x = true} = shiftCfg t ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    rw [blockGood_shift x ω]
  have hshift_meas : Measurable (shiftCfg t : Configuration d → Configuration d) := by
    rw [shiftCfg_eq_piCongrLeft]
    exact (MeasurableEquiv.piCongrLeft (fun _ : Vertex d × Fin d => Bool) (shiftEdge t)).measurable
  rw [hpre, ← Measure.map_apply hshift_meas hS_meas, map_shiftCfg_law p t]

private lemma origin_event_eq {d B : ℕ} :
    {ω : Configuration d |
      let box (x : Vertex d) : Set (Vertex d) :=
        {v | ∀ i : Fin d, x i * (B : ℤ) ≤ v i ∧ v i < (x i + 1) * (B : ℤ)}
      let crossing (x : Vertex d) (C : Set (Vertex d)) : Prop :=
        (∃ u ∈ box x, C = {v | Relation.ReflTransGen
          (fun a b => a ∈ box x ∧ b ∈ box x ∧ OpenAdjacent ω a b) u v}) ∧
        ∀ i : Fin d, (∃ v ∈ C, v i = x i * (B : ℤ)) ∧ (∃ v ∈ C, v i = (x i + 1) * (B : ℤ) - 1)
      (∃! C, crossing 0 C) ∧
      ∀ y : Vertex d, (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj 0 y →
        (∃! C, crossing y C) ∧
        ∃ C0 Cy, crossing 0 C0 ∧ crossing y Cy ∧ ∃ a ∈ C0, ∃ b ∈ Cy, OpenAdjacent ω a b} =
    {ω : Configuration d | blockGood B ω 0 = true} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, blockGood, decide_eq_true_eq]
  change (HasUniqueCrossing B ω 0 ∧
      ∀ y : Vertex d, (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj 0 y →
        HasUniqueCrossing B ω y ∧
        ∃ C0 Cy, IsCrossingComponent B ω 0 C0 ∧ IsCrossingComponent B ω y Cy ∧
          ∃ a ∈ C0, ∃ b ∈ Cy, OpenAdjacent ω a b) ↔ blockGoodProp B ω 0
  unfold blockGoodProp
  constructor
  · rintro ⟨hu0, hall⟩
    refine ⟨hu0, fun y hadj => ?_⟩
    obtain ⟨huy, C0, Cy, hC0, hCy, a, ha, b, hb, hopen⟩ := hall y hadj
    rcases hu0 with ⟨C0', _, huniq0⟩
    rcases huy with ⟨Cy', _, huniqy⟩
    have h0eq : crossingCluster B ω 0 = C0 := by
      have h1 := crossingCluster_eq_of_unique (huniq0 C0 hC0 ▸ hC0) huniq0
      rw [h1, huniq0 C0 hC0]
    have hyeq : crossingCluster B ω y = Cy := by
      have h1 := crossingCluster_eq_of_unique (huniqy Cy hCy ▸ hCy) huniqy
      rw [h1, huniqy Cy hCy]
    exact ⟨⟨Cy', huniqy Cy hCy ▸ hCy, huniqy⟩, a, h0eq.symm ▸ ha, b, hyeq.symm ▸ hb, hopen⟩
  · rintro ⟨hu0, hall⟩
    refine ⟨hu0, fun y hadj => ?_⟩
    obtain ⟨huy, a, ha, b, hb, hopen⟩ := hall y hadj
    exact ⟨huy, crossingCluster B ω 0, crossingCluster B ω y,
      crossingCluster_isCrossing_of_unique hu0,
      crossingCluster_isCrossing_of_unique huy, a, ha, b, hb, hopen⟩

/-- Grimmett-Marstrand / Pisztora block renormalization at the origin: in supercritical `d ≥ 3`
bond percolation, for every `ε > 0` there is a block side length `B > 0` such that with
probability at least `1 - ε`, the fine box `Q_B(0)` and each of its `2d` adjacent boxes `Q_B(y)`
contain a unique open connected component touching all `2d` faces, and each adjacent box's crossing
component is directly connected to the origin box's crossing component by an open bond. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ p : Set.Icc (0 : ℝ) 1, Supercritical d p →
    ∀ ε : ℝ, 0 < ε →
      ∃ B : ℕ, 0 < B ∧
        ENNReal.ofReal (1 - ε) ≤ law d p {ω |
          let box (x : Vertex d) : Set (Vertex d) :=
            {v | ∀ i : Fin d, x i * (B : ℤ) ≤ v i ∧ v i < (x i + 1) * (B : ℤ)}
          let crossing (x : Vertex d) (C : Set (Vertex d)) : Prop :=
            (∃ u ∈ box x, C = {v | Relation.ReflTransGen
              (fun a b => a ∈ box x ∧ b ∈ box x ∧ OpenAdjacent ω a b) u v}) ∧
            ∀ i : Fin d, (∃ v ∈ C, v i = x i * (B : ℤ)) ∧ (∃ v ∈ C, v i = (x i + 1) * (B : ℤ) - 1)
          (∃! C, crossing 0 C) ∧
          ∀ y : Vertex d, (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj 0 y →
            (∃! C, crossing y C) ∧
            ∃ C0 Cy, crossing 0 C0 ∧ crossing y Cy ∧ ∃ a ∈ C0, ∃ b ∈ Cy, OpenAdjacent ω a b}

/-- Liggett-Schonmann-Stacey stochastic domination for range-2 finite-edge local factors of i.i.d.
bond percolation on `ℤ^d`. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ q : Set.Icc (0 : ℝ) 1, q.val < 1 →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (p : Set.Icc (0 : ℝ) 1) (f : Configuration d → Vertex d → Bool)
        (S : Vertex d → Finset (Vertex d × Fin d)),
        (∀ x ω₁ ω₂, (∀ e ∈ S x, ω₁ e = ω₂ e) → f ω₁ x = f ω₂ x) →
        (∀ x y : Vertex d, (∃ i : Fin d, 3 ≤ |x i - y i|) → Disjoint (S x) (S y)) →
        (∀ x : Vertex d, ENNReal.ofReal (1 - ε) ≤ law d p {ω | f ω x = true}) →
        ∀ A : Set (Vertex d → Bool), MeasurableSet A →
          (∀ ⦃η ζ⦄, η ≤ ζ → η ∈ A → ζ ∈ A) →
            Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false q) A ≤
              law d p (f ⁻¹' A)

theorem main : H1 → H2 → OMA.R_mo_189431_R1.H1 := by
  intro h1 h2 d hd p hp q hq
  obtain ⟨ε, hε, hdom⟩ := h2 d hd q hq
  obtain ⟨B, hB, hprob0⟩ := h1 d hd p hp ε hε
  rw [origin_event_eq] at hprob0
  refine ⟨2 * B, by omega, fun n hn => ?_⟩
  refine ⟨blockGood B, ?_, ?_⟩
  · intro ω
    let occupied : Set (Vertex d) :=
      {x | (∀ i, 0 ≤ x i ∧ x i ≤ (↑(n / (2 * B)) : ℤ)) ∧ blockGood B ω x = true}
    have hprop_occ : ∀ x : occupied, blockGoodProp B ω x.val := by
      intro x
      have hx := x.property.2
      classical
      unfold blockGood at hx
      exact of_decide_eq_true hx
    refine ⟨fun x => crossingCluster B ω x.val, ?_, ?_, ?_, ?_⟩
    · intro x v hv i
      have hcross := crossingCluster_isCrossing_of_unique (hprop_occ x).1
      have hvbox : v ∈ boxSet B x.val := boxComponent_subset_boxSet hcross.1 hv
      exact boxSet_subset_fineBox hB hn x.property.1 hvbox i
    · intro x
      have hcross := crossingCluster_isCrossing_of_unique (hprop_occ x).1
      exact boxComponent_connected hcross.1
    · intro x y hxy
      have hval_ne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have hx_sub : crossingCluster B ω x.val ⊆ boxSet B x.val :=
        boxComponent_subset_boxSet (crossingCluster_isCrossing_of_unique (hprop_occ x).1).1
      have hy_sub : crossingCluster B ω y.val ⊆ boxSet B y.val :=
        boxComponent_subset_boxSet (crossingCluster_isCrossing_of_unique (hprop_occ y).1).1
      exact (boxSet_disjoint hval_ne).mono hx_sub hy_sub
    · intro x y hadj
      obtain ⟨_, a, ha, b, hb, hopen⟩ := (hprop_occ x).2 y.val hadj
      exact ⟨a, ha, b, hb, fromRel_openAdjacent_iff.mpr hopen⟩
  · refine hdom p (blockGood B) (localEdges B)
      (fun x ω₁ ω₂ hagree => blockGood_local_dep hB x ω₁ ω₂ hagree)
      (fun x y hfar => localEdges_disjoint hB x y hfar)
      (fun x => ?_)
    rw [law_blockGood_translate hB p x]
    exact hprob0

end OMA.R_mo_189431_R1_H1_R1

import OMAStatements.S_mo_331122
import Mathlib.SetTheory.Ordinal.Family

-- Problem: Coloring triples in trees
-- Upstream: formal-conjectures statements/mo-331122.lean:0 (declaration OMA.S_mo_331122.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_331122

open OMA.S_mo_331122
open scoped Classical

/-! ### Section 1: Hessenberg-style strictly monotone ordinal addition -/

/-- Recursive natural sum on `Ordinal.{0}`, strictly monotone in both arguments. -/
noncomputable def nadd (a b : Ordinal.{0}) : Ordinal.{0} :=
  max (⨆ x : Set.Iio a, nadd x.1 b + 1) (⨆ y : Set.Iio b, nadd a y.1 + 1)
termination_by (a, b)
decreasing_by
  · exact Prod.Lex.left _ _ x.2
  · exact Prod.Lex.right _ y.2

private lemma nadd_lt_nadd_right {a' a : Ordinal.{0}} (h : a' < a) (b : Ordinal.{0}) :
    nadd a' b < nadd a b := by
  have h1 : nadd a' b < nadd a' b + 1 := Order.lt_succ (nadd a' b)
  have h2 : nadd a' b + 1 ≤ ⨆ x : Set.Iio a, nadd x.1 b + 1 :=
    Ordinal.le_iSup (fun x : Set.Iio a => nadd x.1 b + 1) ⟨a', h⟩
  have h3 : (⨆ x : Set.Iio a, nadd x.1 b + 1) ≤ nadd a b := by
    conv_rhs => rw [nadd]
    exact le_max_left _ _
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

private lemma nadd_lt_nadd_left (a : Ordinal.{0}) {b' b : Ordinal.{0}} (h : b' < b) :
    nadd a b' < nadd a b := by
  have h1 : nadd a b' < nadd a b' + 1 := Order.lt_succ (nadd a b')
  have h2 : nadd a b' + 1 ≤ ⨆ y : Set.Iio b, nadd a y.1 + 1 :=
    Ordinal.le_iSup (fun y : Set.Iio b => nadd a y.1 + 1) ⟨b', h⟩
  have h3 : (⨆ y : Set.Iio b, nadd a y.1 + 1) ≤ nadd a b := by
    conv_rhs => rw [nadd]
    exact le_max_right _ _
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

private lemma nadd_le_nadd_right {a' a : Ordinal.{0}} (h : a' ≤ a) (b : Ordinal.{0}) :
    nadd a' b ≤ nadd a b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact le_of_lt (nadd_lt_nadd_right hlt b)
  · exact le_rfl

private lemma nadd_le_nadd_left (a : Ordinal.{0}) {b' b : Ordinal.{0}} (h : b' ≤ b) :
    nadd a b' ≤ nadd a b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact le_of_lt (nadd_lt_nadd_left a hlt)
  · exact le_rfl

private lemma nadd_lt_nadd_of_lt_of_le {a' a b' b : Ordinal.{0}}
    (ha : a' < a) (hb : b' ≤ b) : nadd a' b' < nadd a b :=
  lt_of_le_of_lt (nadd_le_nadd_left a' hb) (nadd_lt_nadd_right ha b)

private lemma nadd_lt_nadd_of_le_of_lt {a' a b' b : Ordinal.{0}}
    (ha : a' ≤ a) (hb : b' < b) : nadd a' b' < nadd a b :=
  lt_of_le_of_lt (nadd_le_nadd_right ha b') (nadd_lt_nadd_left a hb)

/-- `k`-fold natural sum of `ξ` (equals `ξ` for `k = 1`). -/
noncomputable def naddMul : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0, _ => 0
  | 1, ξ => ξ
  | m + 2, ξ => nadd (naddMul (m + 1) ξ) ξ

/-! ### Section 2: Theory of `treeDeriv`, `treeRank`, and `nodeRank` -/

/-- Well-foundedness of a subset `Q ⊆ P` in the sense of `treeDeriv`. -/
def IsWF (P : Type) [PartialOrder P] (Q : Set P) : Prop :=
  ∃ η : Ordinal.{0}, treeDeriv P Q η = ∅

private lemma treeDeriv_zero (P : Type) [PartialOrder P] (Q : Set P) :
    treeDeriv P Q 0 = Q := by
  simp [treeDeriv]

private lemma treeDeriv_add_one (P : Type) [PartialOrder P] (Q : Set P) (ξ : Ordinal.{0}) :
    treeDeriv P Q (ξ + 1) =
      treeDeriv P Q ξ \ {x ∈ treeDeriv P Q ξ | ∀ y ∈ treeDeriv P Q ξ, x ≤ y → y = x} := by
  unfold treeDeriv
  rw [Ordinal.limitRecOn_add_one]

private lemma treeDeriv_limit (P : Type) [PartialOrder P] (Q : Set P) {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) :
    treeDeriv P Q o = ⋂ (ζ : Ordinal.{0}) (_ : ζ < o), treeDeriv P Q ζ := by
  unfold treeDeriv
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]

private lemma mem_treeDeriv_add_one {P : Type} [PartialOrder P] {Q : Set P} {ξ : Ordinal.{0}}
    {x : P} :
    x ∈ treeDeriv P Q (ξ + 1) ↔
      x ∈ treeDeriv P Q ξ ∧ ∃ y ∈ treeDeriv P Q ξ, x < y := by
  rw [treeDeriv_add_one]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    by_contra hno
    push Not at hno
    apply hnot
    refine ⟨hx, fun y hy hle => ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd hlt (hno y hy)
  · rintro ⟨hx, y, hy, hlt⟩
    refine ⟨hx, fun ⟨_, hmax⟩ => ne_of_lt hlt (hmax y hy (le_of_lt hlt)).symm⟩

private lemma treeDeriv_mono_set {P : Type} [PartialOrder P] {Q R : Set P} (hQR : Q ⊆ R)
    (ξ : Ordinal.{0}) : treeDeriv P Q ξ ⊆ treeDeriv P R ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    rw [treeDeriv_zero, treeDeriv_zero]
    exact hQR
  | add_one α ih =>
    intro x hx
    rw [mem_treeDeriv_add_one] at hx ⊢
    rcases hx with ⟨hxα, y, hyα, hxy⟩
    exact ⟨ih hxα, y, ih hyα, hxy⟩
  | limit o ho ih =>
    rw [treeDeriv_limit _ _ ho, treeDeriv_limit _ _ ho]
    intro x hx
    simp only [Set.mem_iInter] at hx ⊢
    intro ζ hζ
    exact ih ζ hζ (hx ζ hζ)

private lemma treeDeriv_antitone {P : Type} [PartialOrder P] (Q : Set P)
    {α β : Ordinal.{0}} (h : α ≤ β) : treeDeriv P Q β ⊆ treeDeriv P Q α := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    have hα : α = 0 := le_antisymm h (zero_le : 0 ≤ α)
    subst hα
    exact subset_rfl
  | add_one γ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact subset_rfl
    · have hαγ : α ≤ γ := Order.lt_add_one_iff.mp hlt
      intro x hx
      exact ih hαγ (mem_treeDeriv_add_one.mp hx).1
  | limit o ho ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact subset_rfl
    · rw [treeDeriv_limit _ _ ho]
      intro x hx
      simp only [Set.mem_iInter] at hx
      exact hx α hlt

private lemma treeDeriv_subset_self {P : Type} [PartialOrder P] (Q : Set P) (ξ : Ordinal.{0}) :
    treeDeriv P Q ξ ⊆ Q := by
  simpa [treeDeriv_zero] using treeDeriv_antitone Q (zero_le : 0 ≤ ξ)

private lemma isWF_mono {P : Type} [PartialOrder P] {Q R : Set P} (hQR : Q ⊆ R)
    (hR : IsWF P R) : IsWF P Q := by
  rcases hR with ⟨η, hη⟩
  refine ⟨η, Set.subset_eq_empty ?_ hη⟩
  exact treeDeriv_mono_set hQR η

private lemma treeDeriv_treeRank {P : Type} [PartialOrder P] {Q : Set P} (hWF : IsWF P Q) :
    treeDeriv P Q (treeRank P Q) = ∅ :=
  csInf_mem hWF

private lemma treeRank_le_iff {P : Type} [PartialOrder P] {Q : Set P} (hWF : IsWF P Q)
    {ξ : Ordinal.{0}} : treeRank P Q ≤ ξ ↔ treeDeriv P Q ξ = ∅ := by
  constructor
  · intro hle
    exact Set.subset_eq_empty (treeDeriv_antitone Q hle) (treeDeriv_treeRank hWF)
  · intro hEmpty
    exact csInf_le' hEmpty

private lemma lt_treeRank_iff {P : Type} [PartialOrder P] {Q : Set P} (hWF : IsWF P Q)
    {ξ : Ordinal.{0}} : ξ < treeRank P Q ↔ (treeDeriv P Q ξ).Nonempty := by
  rw [← not_le, treeRank_le_iff hWF, Set.nonempty_iff_ne_empty]

private lemma treeRank_mono {P : Type} [PartialOrder P] {Q R : Set P} (hQR : Q ⊆ R)
    (hR : IsWF P R) : treeRank P Q ≤ treeRank P R := by
  rw [treeRank_le_iff (isWF_mono hQR hR)]
  exact Set.subset_eq_empty (treeDeriv_mono_set hQR (treeRank P R)) (treeDeriv_treeRank hR)

private lemma treeDeriv_empty (P : Type) [PartialOrder P] (ξ : Ordinal.{0}) :
    treeDeriv P (∅ : Set P) ξ = ∅ :=
  Set.subset_eq_empty (treeDeriv_subset_self ∅ ξ) rfl

private lemma isWF_empty (P : Type) [PartialOrder P] : IsWF P (∅ : Set P) :=
  ⟨0, treeDeriv_zero P ∅⟩

private lemma treeRank_empty (P : Type) [PartialOrder P] : treeRank P (∅ : Set P) = 0 :=
  le_antisymm ((treeRank_le_iff (isWF_empty P)).mpr (treeDeriv_zero P ∅)) zero_le

/-- If `W` is upward closed inside `Q`, intersecting with `W` commutes with `treeDeriv`. -/
private lemma treeDeriv_inter_upward {P : Type} [PartialOrder P] (Q W : Set P)
    (hW : ∀ x ∈ Q, x ∈ W → ∀ y ∈ Q, x ≤ y → y ∈ W) (ξ : Ordinal.{0}) :
    treeDeriv P (Q ∩ W) ξ = treeDeriv P Q ξ ∩ W := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    rw [treeDeriv_zero, treeDeriv_zero]
  | add_one α ih =>
    ext x
    rw [mem_treeDeriv_add_one, Set.mem_inter_iff, mem_treeDeriv_add_one, ih]
    constructor
    · rintro ⟨⟨hxα, hxW⟩, y, ⟨hyα, _⟩, hxy⟩
      exact ⟨⟨hxα, y, hyα, hxy⟩, hxW⟩
    · rintro ⟨⟨hxα, y, hyα, hxy⟩, hxW⟩
      have hxQ : x ∈ Q := treeDeriv_subset_self Q α hxα
      have hyQ : y ∈ Q := treeDeriv_subset_self Q α hyα
      exact ⟨⟨hxα, hxW⟩, y, ⟨hyα, hW x hxQ hxW y hyQ (le_of_lt hxy)⟩, hxy⟩
  | limit o ho ih =>
    ext x
    rw [treeDeriv_limit _ _ ho, Set.mem_inter_iff, treeDeriv_limit _ _ ho]
    simp only [Set.mem_iInter]
    constructor
    · intro h
      have h0 : (0 : Ordinal.{0}) < o := ho.pos
      have hxW : x ∈ W := by
        have := h 0 h0
        rw [ih 0 h0] at this
        exact this.2
      exact ⟨fun ζ hζ => (ih ζ hζ ▸ h ζ hζ).1, hxW⟩
    · rintro ⟨h, hxW⟩ ζ hζ
      rw [ih ζ hζ]
      exact ⟨h ζ hζ, hxW⟩

/-- The rank of the strict upper cone of `x` in `Q`. -/
noncomputable def nodeRank (P : Type) [PartialOrder P] (Q : Set P) (x : P) : Ordinal.{0} :=
  treeRank P (Q ∩ {y : P | x < y})

private lemma mem_treeDeriv_iff_le_nodeRank {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) {x : P} (hx : x ∈ Q) (ξ : Ordinal.{0}) :
    x ∈ treeDeriv P Q ξ ↔ ξ ≤ nodeRank P Q x := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    rw [treeDeriv_zero]
    exact ⟨fun _ => zero_le, fun _ => hx⟩
  | add_one α ih =>
    rw [mem_treeDeriv_add_one, Order.add_one_le_iff]
    have hWFx : IsWF P (Q ∩ {y : P | x < y}) := isWF_mono Set.inter_subset_left hWF
    have hup : treeDeriv P (Q ∩ {y : P | x < y}) α = treeDeriv P Q α ∩ {y : P | x < y} :=
      treeDeriv_inter_upward Q {y : P | x < y}
        (fun a _ ha b _ hab => lt_of_lt_of_le ha hab) α
    constructor
    · rintro ⟨_, y, hyα, hxy⟩
      change α < treeRank P (Q ∩ {y : P | x < y})
      rw [lt_treeRank_iff hWFx, hup]
      exact ⟨y, hyα, hxy⟩
    · intro hlt
      refine ⟨ih.mpr (le_of_lt hlt), ?_⟩
      change α < treeRank P (Q ∩ {y : P | x < y}) at hlt
      rw [lt_treeRank_iff hWFx, hup] at hlt
      rcases hlt with ⟨y, hyα, hxy⟩
      exact ⟨y, hyα, hxy⟩
  | limit o ho ih =>
    rw [treeDeriv_limit _ _ ho]
    simp only [Set.mem_iInter]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have hsucc : nodeRank P Q x + 1 < o := ho.add_one_lt hlt
      have hle : nodeRank P Q x + 1 ≤ nodeRank P Q x :=
        (ih (nodeRank P Q x + 1) hsucc).mp (h (nodeRank P Q x + 1) hsucc)
      exact not_lt_of_ge hle (Order.lt_succ _)
    · intro hle ζ hζ
      exact (ih ζ hζ).mpr (le_trans (le_of_lt hζ) hle)

private lemma nodeRank_lt_of_lt {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) {x y : P} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x < y) :
    nodeRank P Q y < nodeRank P Q x := by
  have hyMem : y ∈ treeDeriv P Q (nodeRank P Q y) :=
    (mem_treeDeriv_iff_le_nodeRank hWF hy _).mpr le_rfl
  have hxMem : x ∈ treeDeriv P Q (nodeRank P Q y + 1) := by
    rw [mem_treeDeriv_add_one]
    have hxMem0 : x ∈ treeDeriv P Q (nodeRank P Q y) := by
      have : treeRank P (Q ∩ {z | y < z}) ≤ treeRank P (Q ∩ {z | x < z}) :=
        treeRank_mono (fun z ⟨hzQ, hyz⟩ => ⟨hzQ, lt_trans hxy hyz⟩)
          (isWF_mono Set.inter_subset_left hWF)
      exact (mem_treeDeriv_iff_le_nodeRank hWF hx _).mpr this
    exact ⟨hxMem0, y, hyMem, hxy⟩
  exact Order.add_one_le_iff.mp ((mem_treeDeriv_iff_le_nodeRank hWF hx _).mp hxMem)

private lemma wf_gt_of_isWF {P : Type} [PartialOrder P] {Q : Set P} (hWF : IsWF P Q) :
    WellFounded (fun a b : Q => b.1 < a.1) := by
  have hsub : Subrelation (fun a b : Q => b.1 < a.1)
      (InvImage (· < ·) (fun a : Q => nodeRank P Q a.1)) := by
    intro a b hab
    exact nodeRank_lt_of_lt hWF b.2 a.2 hab
  exact Subrelation.wf hsub (InvImage.wf _ wellFounded_lt)

private lemma treeRank_eq_iSup_nodeRank {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) :
    treeRank P Q = ⨆ x : Q, (nodeRank P Q x.1 + 1) := by
  apply le_antisymm
  · rw [treeRank_le_iff hWF]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxQ : x ∈ Q := treeDeriv_subset_self Q _ hx
    have hle : (⨆ y : Q, (nodeRank P Q y.1 + 1)) ≤ nodeRank P Q x :=
      (mem_treeDeriv_iff_le_nodeRank hWF hxQ _).mp hx
    have hge : nodeRank P Q x + 1 ≤ ⨆ y : Q, (nodeRank P Q y.1 + 1) :=
      Ordinal.le_iSup (fun y : Q => nodeRank P Q y.1 + 1) ⟨x, hxQ⟩
    exact not_lt_of_ge (le_trans hge hle) (Order.lt_succ _)
  · rw [Ordinal.iSup_le_iff]
    rintro ⟨x, hxQ⟩
    rw [Order.add_one_le_iff, lt_treeRank_iff hWF]
    exact ⟨x, (mem_treeDeriv_iff_le_nodeRank hWF hxQ _).mpr le_rfl⟩

private lemma nodeRank_inter_upper {P : Type} [PartialOrder P] (Q : Set P) {x y : P}
    (hxy : x < y) :
    nodeRank P (Q ∩ {z : P | x < z}) y = nodeRank P Q y := by
  unfold nodeRank
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hzQ, _⟩, hyz⟩ => ⟨hzQ, hyz⟩, fun ⟨hzQ, hyz⟩ => ⟨⟨hzQ, lt_trans hxy hyz⟩, hyz⟩⟩

private lemma nodeRank_eq_iSup {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) (x : P) :
    nodeRank P Q x = ⨆ y : ↥(Q ∩ {z : P | x < z}), (nodeRank P Q y.1 + 1) := by
  have hWFx : IsWF P (Q ∩ {z : P | x < z}) := isWF_mono Set.inter_subset_left hWF
  calc nodeRank P Q x
      = treeRank P (Q ∩ {z : P | x < z}) := rfl
    _ = ⨆ y : ↥(Q ∩ {z : P | x < z}), (nodeRank P (Q ∩ {z : P | x < z}) y.1 + 1) :=
          treeRank_eq_iSup_nodeRank hWFx
    _ = ⨆ y : ↥(Q ∩ {z : P | x < z}), (nodeRank P Q y.1 + 1) := by
          congr 1
          ext y
          rw [nodeRank_inter_upper Q y.2.2]

private lemma nodeRank_le_treeRank {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) (x : P) : nodeRank P Q x ≤ treeRank P Q :=
  treeRank_mono Set.inter_subset_left hWF

private lemma nodeRank_lt_treeRank_of_mem {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) {x : P} (hx : x ∈ Q) : nodeRank P Q x < treeRank P Q := by
  rw [lt_treeRank_iff hWF]
  exact ⟨x, (mem_treeDeriv_iff_le_nodeRank hWF hx _).mpr le_rfl⟩

private lemma nodeRank_antitone_pt {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) {x y : P} (hxy : x ≤ y) : nodeRank P Q y ≤ nodeRank P Q x :=
  treeRank_mono (fun _ ⟨hzQ, hyz⟩ => ⟨hzQ, lt_of_le_of_lt hxy hyz⟩)
    (isWF_mono Set.inter_subset_left hWF)

/-- Subadditivity of `treeRank` under binary union via the natural sum `nadd`. -/
private lemma treeRank_union_le_nadd {P : Type} [PartialOrder P] {A B : Set P}
    (hWF : IsWF P (A ∪ B)) :
    treeRank P (A ∪ B) ≤ nadd (treeRank P A) (treeRank P B) := by
  have hWFA : IsWF P A := isWF_mono Set.subset_union_left hWF
  have hWFB : IsWF P B := isWF_mono Set.subset_union_right hWF
  have hnode : ∀ x : ↥(A ∪ B),
      nodeRank P (A ∪ B) x.1 ≤ nadd (nodeRank P A x.1) (nodeRank P B x.1) := by
    intro x
    induction x using (wf_gt_of_isWF hWF).induction with
    | h x ih =>
      rw [nodeRank_eq_iSup hWF x.1, Ordinal.iSup_le_iff]
      rintro ⟨y, hyAB, hxy⟩
      rw [Order.add_one_le_iff]
      have hih := ih ⟨y, hyAB⟩ hxy
      rcases hyAB with hyA | hyB
      · have hA : nodeRank P A y < nodeRank P A x.1 := by
          have h1 : nodeRank P (A ∩ {z | x.1 < z}) y < treeRank P (A ∩ {z | x.1 < z}) :=
            nodeRank_lt_treeRank_of_mem (isWF_mono Set.inter_subset_left hWFA) ⟨hyA, hxy⟩
          rwa [nodeRank_inter_upper A hxy] at h1
        have hB : nodeRank P B y ≤ nodeRank P B x.1 := nodeRank_antitone_pt hWFB (le_of_lt hxy)
        exact lt_of_le_of_lt hih (nadd_lt_nadd_of_lt_of_le hA hB)
      · have hA : nodeRank P A y ≤ nodeRank P A x.1 := nodeRank_antitone_pt hWFA (le_of_lt hxy)
        have hB : nodeRank P B y < nodeRank P B x.1 := by
          have h1 : nodeRank P (B ∩ {z | x.1 < z}) y < treeRank P (B ∩ {z | x.1 < z}) :=
            nodeRank_lt_treeRank_of_mem (isWF_mono Set.inter_subset_left hWFB) ⟨hyB, hxy⟩
          rwa [nodeRank_inter_upper B hxy] at h1
        exact lt_of_le_of_lt hih (nadd_lt_nadd_of_le_of_lt hA hB)
  rw [treeRank_eq_iSup_nodeRank hWF, Ordinal.iSup_le_iff]
  rintro ⟨x, hxAB⟩
  rw [Order.add_one_le_iff]
  have hx := hnode ⟨x, hxAB⟩
  rcases hxAB with hxA | hxB
  · exact lt_of_le_of_lt hx
      (nadd_lt_nadd_of_lt_of_le (nodeRank_lt_treeRank_of_mem hWFA hxA) (nodeRank_le_treeRank hWFB x))
  · exact lt_of_le_of_lt hx
      (nadd_lt_nadd_of_le_of_lt (nodeRank_le_treeRank hWFA x) (nodeRank_lt_treeRank_of_mem hWFB hxB))

/-- Pruning a well-founded subset `Q` of rank `≥ ξ` to a subset of exact rank `ξ`. -/
private lemma exists_subset_treeRank_eq {P : Type} [PartialOrder P] {Q : Set P}
    (hWF : IsWF P Q) {ξ : Ordinal.{0}} (hξ : ξ ≤ treeRank P Q) :
    ∃ Q' : Set P, Q' ⊆ Q ∧ IsWF P Q' ∧ treeRank P Q' = ξ := by
  let W : Set P := (treeDeriv P Q ξ)ᶜ
  have hW : ∀ x ∈ Q, x ∈ W → ∀ y ∈ Q, x ≤ y → y ∈ W := by
    intro x hxQ hxW y hyQ hxy hyD
    apply hxW
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hyD
    · have hle : ξ ≤ nodeRank P Q y := (mem_treeDeriv_iff_le_nodeRank hWF hyQ ξ).mp hyD
      have hlt' : nodeRank P Q y < nodeRank P Q x := nodeRank_lt_of_lt hWF hxQ hyQ hlt
      exact (mem_treeDeriv_iff_le_nodeRank hWF hxQ ξ).mpr (le_trans hle (le_of_lt hlt'))
  let Q' : Set P := Q ∩ W
  have hQ'sub : Q' ⊆ Q := Set.inter_subset_left
  have hWF' : IsWF P Q' := isWF_mono hQ'sub hWF
  have hderiv : ∀ α : Ordinal.{0}, treeDeriv P Q' α = treeDeriv P Q α ∩ W :=
    treeDeriv_inter_upward Q W hW
  refine ⟨Q', hQ'sub, hWF', le_antisymm ?_ ?_⟩
  · rw [treeRank_le_iff hWF', hderiv ξ]
    exact Set.inter_compl_self _
  · by_contra hlt
    push Not at hlt
    have hα : treeRank P Q' < treeRank P Q := lt_of_lt_of_le hlt hξ
    have hne : (treeDeriv P Q (treeRank P Q')).Nonempty := (lt_treeRank_iff hWF).mp hα
    let T : Set Q := {a : Q | a.1 ∈ treeDeriv P Q (treeRank P Q')}
    have hTne : T.Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨⟨x, treeDeriv_subset_self Q _ hx⟩, hx⟩
    have hmin := (wf_gt_of_isWF hWF).has_min T hTne
    rcases hmin with ⟨⟨x, hxQ⟩, hxD, hxmax⟩
    have hxnotSucc : x ∉ treeDeriv P Q (treeRank P Q' + 1) := by
      intro hsucc
      rcases (mem_treeDeriv_add_one.mp hsucc).2 with ⟨y, hyD, hxy⟩
      exact hxmax ⟨y, treeDeriv_subset_self Q _ hyD⟩ hyD hxy
    have hxW : x ∈ W := by
      intro hxξ
      have hle : treeRank P Q' + 1 ≤ ξ := Order.add_one_le_iff.mpr hlt
      exact hxnotSucc (treeDeriv_antitone Q hle hxξ)
    have hxQ' : x ∈ treeDeriv P Q' (treeRank P Q') := by
      rw [hderiv]
      exact ⟨hxD, hxW⟩
    rw [treeDeriv_treeRank hWF'] at hxQ'
    exact hxQ'

/-! ### Section 3: Minimal elements and pairwise incomparable cones in `IsTree P` -/

private lemma exists_min_le {P : Type} [PartialOrder P] (hTree : IsTree P) (S : Set P)
    {x : P} (hx : x ∈ S) :
    ∃ c ∈ S, c ≤ x ∧ ∀ y ∈ S, y ≤ c → y = c := by
  have hfin : {s : P | s ∈ S ∧ s ≤ x}.Finite :=
    (hTree x).1.subset (fun _ hs => hs.2)
  let F : Finset P := hfin.toFinset
  have hxF : x ∈ F := hfin.mem_toFinset.mpr ⟨hx, le_rfl⟩
  have hlin : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a := by
    intro a ha b hb
    exact (hTree x).2 a b (hfin.mem_toFinset.mp ha).2 (hfin.mem_toFinset.mp hb).2
  have hmin : ∀ (A : Finset P), A.Nonempty → (∀ a ∈ A, ∀ b ∈ A, a ≤ b ∨ b ≤ a) →
      ∃ m ∈ A, ∀ b ∈ A, m ≤ b := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _ hlinA
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨a, Finset.mem_singleton_self a, fun b hb => (Finset.mem_singleton.mp hb) ▸ le_rfl⟩
      · have hlins : ∀ u ∈ s, ∀ v ∈ s, u ≤ v ∨ v ≤ u :=
          fun u hu v hv => hlinA u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
        rcases ih hsne hlins with ⟨m, hm, hmle⟩
        rcases hlinA a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with h | h
        · refine ⟨a, Finset.mem_insert_self a s, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact le_rfl
          · exact le_trans h (hmle b hbs)
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact h
          · exact hmle b hbs
  rcases hmin F ⟨x, hxF⟩ hlin with ⟨c, hcF, hcle⟩
  have hcS : c ∈ S := (hfin.mem_toFinset.mp hcF).1
  have hcx : c ≤ x := (hfin.mem_toFinset.mp hcF).2
  refine ⟨c, hcS, hcx, fun y hyS hyc => ?_⟩
  have hyF : y ∈ F := hfin.mem_toFinset.mpr ⟨hyS, le_trans hyc hcx⟩
  exact le_antisymm hyc (hcle y hyF)

private lemma min_cone_unique {P : Type} [PartialOrder P] (hTree : IsTree P) (S : Set P)
    {c₁ c₂ x y : P} (hc₁ : c₁ ∈ S) (hmin₁ : ∀ z ∈ S, z ≤ c₁ → z = c₁)
    (hc₂ : c₂ ∈ S) (hmin₂ : ∀ z ∈ S, z ≤ c₂ → z = c₂)
    (h1 : c₁ ≤ x) (h2 : c₂ ≤ y) (hxy : x ≤ y) : c₁ = c₂ := by
  rcases (hTree y).2 c₁ c₂ (le_trans h1 hxy) h2 with h | h
  · exact hmin₂ c₁ hc₁ h
  · exact (hmin₁ c₂ hc₂ h).symm

private lemma treeRank_closedCone {P : Type} [PartialOrder P] {S : Set P}
    (hWF : IsWF P S) {c : P} (hc : c ∈ S) :
    treeRank P (S ∩ {y : P | c ≤ y}) = nodeRank P S c + 1 := by
  have hWFc : IsWF P (S ∩ {y : P | c ≤ y}) := isWF_mono Set.inter_subset_left hWF
  have hup : ∀ ξ : Ordinal.{0},
      treeDeriv P (S ∩ {y : P | c ≤ y}) ξ = treeDeriv P S ξ ∩ {y : P | c ≤ y} :=
    treeDeriv_inter_upward S {y : P | c ≤ y} (fun _ _ ha _ _ hab => le_trans ha hab)
  apply le_antisymm
  · rw [treeRank_le_iff hWFc, hup]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyD hcy
    have hyS : y ∈ S := treeDeriv_subset_self S _ hyD
    have hle : nodeRank P S c + 1 ≤ nodeRank P S y :=
      (mem_treeDeriv_iff_le_nodeRank hWF hyS _).mp hyD
    have hge : nodeRank P S y ≤ nodeRank P S c := nodeRank_antitone_pt hWF hcy
    exact not_lt_of_ge (le_trans hle hge) (Order.lt_succ _)
  · rw [Order.add_one_le_iff, lt_treeRank_iff hWFc, hup]
    exact ⟨c, (mem_treeDeriv_iff_le_nodeRank hWF hc _).mpr le_rfl, le_rfl⟩

/-! ### Section 4: Iteration function `phi` and the Ramsey ordinal bound -/

/-- Continuous strictly increasing ordinal tower built from a step function `R`. -/
noncomputable def phi (R : Ordinal.{0} → Ordinal.{0}) (δ : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.limitRecOn δ
    0
    (fun _ prev => max (R prev + 1) (prev + 1))
    (fun o _ f => ⨆ β : Set.Iio o, f β.1 β.2)

private lemma phi_zero (R : Ordinal.{0} → Ordinal.{0}) : phi R 0 = 0 := by
  simp [phi]

private lemma phi_add_one (R : Ordinal.{0} → Ordinal.{0}) (δ : Ordinal.{0}) :
    phi R (δ + 1) = max (R (phi R δ) + 1) (phi R δ + 1) := by
  unfold phi
  rw [Ordinal.limitRecOn_add_one]

private lemma phi_limit (R : Ordinal.{0} → Ordinal.{0}) {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) :
    phi R o = ⨆ β : Set.Iio o, phi R β.1 := by
  unfold phi
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]

private lemma phi_strictMono (R : Ordinal.{0} → Ordinal.{0}) : StrictMono (phi R) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero => exact absurd hαβ (not_lt_of_ge zero_le)
  | add_one γ ih =>
    rw [phi_add_one]
    have hle : α ≤ γ := Order.lt_add_one_iff.mp hαβ
    have h1 : phi R α ≤ phi R γ := by
      rcases lt_or_eq_of_le hle with h | rfl
      · exact le_of_lt (ih h)
      · exact le_rfl
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Order.lt_succ _) (le_max_right _ _))
  | limit o ho ih =>
    rw [phi_limit R ho]
    have h1 : α + 1 < o := ho.add_one_lt hαβ
    have h2 : phi R α < phi R (α + 1) := ih (α + 1) h1 (Order.lt_succ α)
    exact lt_of_lt_of_le h2 (Ordinal.le_iSup (fun β : Set.Iio o => phi R β.1) ⟨α + 1, h1⟩)

private lemma phi_mono (R : Ordinal.{0} → Ordinal.{0}) : Monotone (phi R) :=
  (phi_strictMono R).monotone

private lemma phi_isSuccLimit (R : Ordinal.{0} → Ordinal.{0}) {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) : Order.IsSuccLimit (phi R o) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hpos : (0 : Ordinal.{0}) < o := ho.pos
    have hlt : phi R 0 < phi R o := phi_strictMono R hpos
    rw [phi_zero] at hlt
    exact h0.not_lt hlt
  · intro η hη
    have hηlt : η < phi R o := hη.lt
    rw [phi_limit R ho, Ordinal.lt_iSup_iff] at hηlt
    rcases hηlt with ⟨⟨β, hβo⟩, hηβ⟩
    have hβ1 : β + 1 < o := ho.add_one_lt hβo
    have hlt2 : phi R β < phi R (β + 1) := phi_strictMono R (Order.lt_succ β)
    have hle3 : phi R (β + 1) ≤ phi R o := by
      rw [phi_limit R ho]
      exact Ordinal.le_iSup (fun γ : Set.Iio o => phi R γ.1) ⟨β + 1, hβ1⟩
    exact hη.2 hηβ (lt_of_lt_of_le hlt2 hle3)

/-- Master Ramsey ordinal bound `ramseyOrd p k ξ`. -/
noncomputable def ramseyOrd : ℕ → ℕ → Ordinal.{0} → Ordinal.{0}
  | 0, _, ξ => ξ
  | 1, k, ξ => naddMul k ξ
  | p + 2, k, ξ => phi (ramseyOrd (p + 1) k) (naddMul k ξ)

/-! ### Section 5: Chain decomposition and Ramsey theorems on subsets -/

/-- Every nonempty finite chain has a unique minimum element. -/
private lemma chain_exists_min {P : Type} [PartialOrder P] {s : Finset P}
    (hne : s.Nonempty) (hlin : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy => (Finset.mem_singleton.mp hy) ▸ le_rfl⟩
    · have hlint : ∀ u ∈ t, ∀ v ∈ t, u ≤ v ∨ v ≤ u :=
        fun u hu v hv => hlin u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      rcases ih htne hlint with ⟨m, hm, hmle⟩
      rcases hlin a (Finset.mem_insert_self a t) m (Finset.mem_insert_of_mem hm) with h | h
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans h (hmle y hyt)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact h
        · exact hmle y hyt

/-- Vertex-coloring (`p = 1`) pigeonhole theorem for `treeRank`. -/
private lemma vertex_coloring_ramsey {P : Type} [PartialOrder P] {S : Set P} (hWF : IsWF P S)
    {k : ℕ} (hk : 0 < k) (ξ : Ordinal.{0}) (hS : naddMul k ξ ≤ treeRank P S)
    (c : P → Fin k) :
    ∃ i : Fin k, ξ ≤ treeRank P (S ∩ {x : P | c x = i}) := by
  by_contra hall
  push Not at hall
  have hbound : ∀ (m : ℕ) (hm : 0 < m) (A : Fin m → Set P),
      IsWF P (⋃ i : Fin m, A i) →
      (∀ i : Fin m, treeRank P (A i) < ξ) →
      treeRank P (⋃ i : Fin m, A i) < naddMul m ξ := by
    intro m
    induction m with
    | zero => intro hm; exact absurd hm (Nat.lt_irrefl 0)
    | succ m ih =>
      intro _ A hWFA hlt
      cases m with
      | zero =>
        have hEq : (⋃ i : Fin 1, A i) = A 0 := by
          ext x
          simp only [Set.mem_iUnion]
          exact ⟨fun ⟨i, hi⟩ => (Fin.eq_zero i) ▸ hi, fun h => ⟨0, h⟩⟩
        rw [hEq]
        exact hlt 0
      | succ m' =>
        let U₁ : Set P := ⋃ j : Fin (m' + 1), A j.castSucc
        let U₂ : Set P := A (Fin.last (m' + 1))
        have hEq : (⋃ i : Fin (m' + 2), A i) = U₁ ∪ U₂ := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, U₁, U₂]
          constructor
          · rintro ⟨i, hi⟩
            revert hi
            refine Fin.lastCases (fun hi => Or.inr hi) (fun j hi => Or.inl ⟨j, hi⟩) i
          · rintro (⟨j, hj⟩ | hlast)
            · exact ⟨j.castSucc, hj⟩
            · exact ⟨Fin.last _, hlast⟩
        rw [hEq] at hWFA ⊢
        have h1 : treeRank P U₁ < naddMul (m' + 1) ξ :=
          ih (Nat.succ_pos m') (fun j => A j.castSucc)
            (isWF_mono Set.subset_union_left hWFA) (fun j => hlt j.castSucc)
        have h2 : treeRank P U₂ < ξ := hlt (Fin.last _)
        have hle : treeRank P (U₁ ∪ U₂) ≤ nadd (treeRank P U₁) (treeRank P U₂) :=
          treeRank_union_le_nadd hWFA
        exact lt_of_le_of_lt hle (nadd_lt_nadd_of_lt_of_le h1 (le_of_lt h2))
  have hcov : (⋃ i : Fin k, S ∩ {x : P | c x = i}) = S := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hxS, _⟩ => hxS, fun hxS => ⟨c x, hxS, rfl⟩⟩
  have hWFA : IsWF P (⋃ i : Fin k, S ∩ {x : P | c x = i}) := by
    rw [hcov]
    exact hWF
  have hlt := hbound k hk (fun i => S ∩ {x : P | c x = i}) hWFA hall
  rw [hcov] at hlt
  exact not_lt_of_ge hS hlt

/-- Step-down homogenization lemma: assuming the Ramsey property for `p`-chains (`p ≥ 1`),
any coloring of `(p + 1)`-chains on a tree of rank `≥ phi R δ` admits a subset `H` of rank `≥ δ`
on which the color of every `(p + 1)`-chain depends only on its minimum element. -/
private lemma homogenize_step {p k : ℕ} (hk : 0 < k)
    (R : Ordinal.{0} → Ordinal.{0})
    (hIH : ∀ (ξ : Ordinal.{0}) (P : Type) [PartialOrder P] (_ : IsTree P) (S : Set P),
      IsWF P S → R ξ ≤ treeRank P S →
      ∀ f : ChainOfSize P p → Fin k,
        ∃ Q : Set P, Q ⊆ S ∧ ξ ≤ treeRank P Q ∧
          ∃ c : Fin k, ∀ s : ChainOfSize P p, (↑s.1 : Set P) ⊆ Q → f s = c)
    (δ : Ordinal.{0}) :
    ∀ (P : Type) [PartialOrder P] (_ : IsTree P) (S : Set P),
      IsWF P S → phi R δ ≤ treeRank P S →
      ∀ f : ChainOfSize P (p + 1) → Fin k,
        ∃ (H : Set P) (g : P → Fin k), H ⊆ S ∧ δ ≤ treeRank P H ∧
          ∀ (x : P), x ∈ H →
            ∀ (t : ChainOfSize P (p + 1)),
              (↑t.1 : Set P) ⊆ H → x ∈ t.1 → (∀ y ∈ t.1, x ≤ y) → f t = g x := by
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro P _ _ S _ _ _
    exact ⟨∅, fun _ => ⟨0, hk⟩, Set.empty_subset S, zero_le,
      fun _ hx => False.elim hx⟩
  | add_one δ' ih =>
    intro P _ hTree S hWF hS f
    have hRlt : R (phi R δ') < treeRank P S := by
      have h1 : R (phi R δ') + 1 ≤ phi R (δ' + 1) := by
        rw [phi_add_one]
        exact le_max_left _ _
      exact Order.add_one_le_iff.mp (le_trans h1 hS)
    have hne : (treeDeriv P S (R (phi R δ'))).Nonempty := (lt_treeRank_iff hWF).mp hRlt
    rcases hne with ⟨x, hxD⟩
    have hxS : x ∈ S := treeDeriv_subset_self S _ hxD
    have hxRank : R (phi R δ') ≤ treeRank P (S ∩ {y : P | x < y}) :=
      (mem_treeDeriv_iff_le_nodeRank hWF hxS _).mp hxD
    have hWFx : IsWF P (S ∩ {y : P | x < y}) := isWF_mono Set.inter_subset_left hWF
    let fx : ChainOfSize P p → Fin k := fun s =>
      if h : ∀ y ∈ s.1, x < y then
        f ⟨insert x s.1, by
          have hxnot : x ∉ s.1 := fun hx => lt_irrefl x (h x hx)
          refine ⟨by rw [Finset.card_insert_of_notMem hxnot, s.2.1], ?_⟩
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | has <;>
            rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl le_rfl
          · exact Or.inl (le_of_lt (h b hbs))
          · exact Or.inr (le_of_lt (h a has))
          · exact s.2.2 a has b hbs⟩
      else ⟨0, hk⟩
    rcases hIH (phi R δ') P hTree (S ∩ {y : P | x < y}) hWFx hxRank fx with
      ⟨V, hVsub, hVrank, c₀, hc₀⟩
    have hWFV : IsWF P V := isWF_mono hVsub hWFx
    rcases ih P hTree V hWFV hVrank f with ⟨H', g', hH'sub, hH'rank, hg'⟩
    let H : Set P := insert x H'
    let g : P → Fin k := fun z => if z = x then c₀ else g' z
    have hHsub : H ⊆ S := Set.insert_subset hxS (Set.Subset.trans hH'sub (Set.Subset.trans hVsub Set.inter_subset_left))
    have hWFH : IsWF P H := isWF_mono hHsub hWF
    have hH'gt : ∀ y ∈ H', x < y := fun y hy => (hVsub (hH'sub hy)).2
    have hHrank : δ' + 1 ≤ treeRank P H := by
      rw [Order.add_one_le_iff]
      have hsub : H' ⊆ H ∩ {y : P | x < y} := fun y hy => ⟨Or.inr hy, hH'gt y hy⟩
      have h1 : δ' ≤ nodeRank P H x :=
        le_trans hH'rank (treeRank_mono hsub (isWF_mono Set.inter_subset_left hWFH))
      exact lt_of_le_of_lt h1 (nodeRank_lt_treeRank_of_mem hWFH (Or.inl rfl))
    refine ⟨H, g, hHsub, hHrank, ?_⟩
    intro z hzH t htH hzt hzmin
    rcases Set.mem_insert_iff.mp hzH with hzx | hzH'
    · subst hzx
      simp only [g, ↓reduceIte]
      let sFin : Finset P := t.1.erase z
      have hsCard : sFin.card = p := by
        rw [Finset.card_erase_of_mem hzt, t.2.1]
        rfl
      have hsLin : ∀ a ∈ sFin, ∀ b ∈ sFin, a ≤ b ∨ b ≤ a :=
        fun a ha b hb => t.2.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      let s : ChainOfSize P p := ⟨sFin, hsCard, hsLin⟩
      have hsSubV : (↑s.1 : Set P) ⊆ V := by
        intro y hy
        have hyFin : y ∈ t.1.erase z := Finset.mem_coe.mp hy
        have hyne : y ≠ z := Finset.ne_of_mem_erase hyFin
        have hyt : y ∈ t.1 := Finset.mem_of_mem_erase hyFin
        have hyH : y ∈ H := htH (Finset.mem_coe.mpr hyt)
        rcases Set.mem_insert_iff.mp hyH with rfl | hyH'
        · exact absurd rfl hyne
        · exact hH'sub hyH'
      have hsGt : ∀ y ∈ s.1, z < y := fun y hy => (hVsub (hsSubV (Finset.mem_coe.mpr hy))).2
      have hfx : fx s = c₀ := hc₀ s hsSubV
      have hfxDef : fx s = f ⟨insert z s.1, by
          have hxnot : z ∉ s.1 := fun hx => lt_irrefl z (hsGt z hx)
          refine ⟨by rw [Finset.card_insert_of_notMem hxnot, s.2.1], ?_⟩
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | has <;>
            rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl le_rfl
          · exact Or.inl (le_of_lt (hsGt b hbs))
          · exact Or.inr (le_of_lt (hsGt a has))
          · exact s.2.2 a has b hbs⟩ := dif_pos hsGt
      have htEq : t = ⟨insert z s.1, by
          have hxnot : z ∉ s.1 := fun hx => lt_irrefl z (hsGt z hx)
          refine ⟨by rw [Finset.card_insert_of_notMem hxnot, s.2.1], ?_⟩
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | has <;>
            rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl le_rfl
          · exact Or.inl (le_of_lt (hsGt b hbs))
          · exact Or.inr (le_of_lt (hsGt a has))
          · exact s.2.2 a has b hbs⟩ := by
        apply Subtype.ext
        exact (Finset.insert_erase hzt).symm
      rw [htEq, ← hfxDef, hfx]
    · have hzx : z ≠ x := ne_of_gt (hH'gt z hzH')
      simp only [g, hzx, ↓reduceIte]
      have htH' : (↑t.1 : Set P) ⊆ H' := by
        intro y hy
        have hyt : y ∈ t.1 := Finset.mem_coe.mp hy
        have hyH : y ∈ H := htH hy
        rcases Set.mem_insert_iff.mp hyH with hyx | hyH'
        · rw [hyx] at hyt
          exact absurd (le_antisymm (hzmin x hyt) (le_of_lt (hH'gt z hzH'))) hzx
        · exact hyH'
      exact hg' z hzH' t htH' hzt hzmin
  | limit o ho ih =>
    intro P _ hTree S hWF hS f
    let Λ : Ordinal.{0} := phi R o
    have hΛlim : Order.IsSuccLimit Λ := phi_isSuccLimit R ho
    -- Reduce to a subset S₀ ⊆ S of rank ≥ Λ whose elements all have nodeRank < Λ.
    have hRed : ∃ S₀ : Set P, S₀ ⊆ S ∧ Λ ≤ treeRank P S₀ ∧ ∀ z ∈ S₀, nodeRank P S₀ z < Λ := by
      let A : Set P := {x ∈ S | Λ ≤ nodeRank P S x}
      by_cases hAne : A.Nonempty
      · let T : Set S := {a : S | a.1 ∈ A}
        have hTne : T.Nonempty := by
          rcases hAne with ⟨x, hxS, hxΛ⟩
          exact ⟨⟨x, hxS⟩, hxS, hxΛ⟩
        rcases (wf_gt_of_isWF hWF).has_min T hTne with ⟨⟨r₀, hr₀S⟩, hr₀A, hr₀max⟩
        refine ⟨S ∩ {y : P | r₀ < y}, Set.inter_subset_left, hr₀A.2, ?_⟩
        intro z ⟨hzS, hr₀z⟩
        rw [nodeRank_inter_upper S hr₀z]
        by_contra hge
        push Not at hge
        exact hr₀max ⟨z, hzS⟩ ⟨hzS, hge⟩ hr₀z
      · rw [Set.not_nonempty_iff_eq_empty] at hAne
        refine ⟨S, subset_rfl, hS, ?_⟩
        intro z hzS
        by_contra hge
        push Not at hge
        have : z ∈ A := ⟨hzS, hge⟩
        rw [hAne] at this
        exact this
    rcases hRed with ⟨S₀, hS₀sub, hS₀rank, hS₀lt⟩
    have hWFS₀ : IsWF P S₀ := isWF_mono hS₀sub hWF
    -- Minimal elements M of S₀ partition S₀ into pairwise incomparable cones S_c.
    let M : Set P := {c ∈ S₀ | ∀ y ∈ S₀, y ≤ c → y = c}
    let cone (c : P) : Set P := S₀ ∩ {y : P | c ≤ y}
    have hconeRank : ∀ c ∈ M, treeRank P (cone c) < Λ := by
      intro c hcM
      rw [treeRank_closedCone hWFS₀ hcM.1]
      exact hΛlim.add_one_lt (hS₀lt c hcM.1)
    -- For each c ∈ M, pick the largest α < o with phi R α ≤ treeRank P (cone c).
    have hexAlpha : ∀ c : M, ∃ α : Ordinal.{0}, α < o ∧ phi R α ≤ treeRank P (cone c.1) ∧
        ∀ β : Ordinal.{0}, β < o → phi R β ≤ treeRank P (cone c.1) → β ≤ α := by
      intro c
      have hltΛ : treeRank P (cone c.1) < ⨆ β : Set.Iio o, phi R β.1 := by
        rw [← phi_limit R ho]
        exact hconeRank c.1 c.2
      rw [Ordinal.lt_iSup_iff] at hltΛ
      let B : Set Ordinal.{0} := {γ : Ordinal.{0} | treeRank P (cone c.1) < phi R γ}
      have hBne : B.Nonempty := by
        rcases hltΛ with ⟨⟨γ, _⟩, hγ⟩
        exact ⟨γ, hγ⟩
      let γ₀ : Ordinal.{0} := sInf B
      have hγ₀B : γ₀ ∈ B := csInf_mem hBne
      have hγ₀lt : γ₀ < o := by
        rcases hltΛ with ⟨⟨γ, hγo⟩, hγ⟩
        exact lt_of_le_of_lt (csInf_le' hγ) hγo
      have hγ₀ne0 : γ₀ ≠ 0 := by
        intro h0
        have hlt0 : treeRank P (cone c.1) < phi R 0 := h0 ▸ hγ₀B
        rw [phi_zero] at hlt0
        exact not_lt_of_ge zero_le hlt0
      have hγ₀notLim : ¬ Order.IsSuccLimit γ₀ := by
        intro hlim
        have hle : phi R γ₀ ≤ treeRank P (cone c.1) := by
          rw [phi_limit R hlim, Ordinal.iSup_le_iff]
          rintro ⟨β, hβlt⟩
          by_contra hgt
          push Not at hgt
          have hleB : γ₀ ≤ β := csInf_le' (s := B) hgt
          exact not_lt_of_ge hleB hβlt
        exact not_lt_of_ge hle hγ₀B
      -- Hence γ₀ is a successor ordinal α + 1.
      have hsuccAux : ∀ γ : Ordinal.{0}, γ ≠ 0 → ¬ Order.IsSuccLimit γ →
          ∃ α : Ordinal.{0}, γ = α + 1 := by
        intro γ
        induction γ using Ordinal.limitRecOn with
        | zero => intro h; exact absurd rfl h
        | add_one α _ => intro _ _; exact ⟨α, rfl⟩
        | limit l hl _ => intro _ hnl; exact absurd hl hnl
      have hsucc : ∃ α : Ordinal.{0}, γ₀ = α + 1 := hsuccAux γ₀ hγ₀ne0 hγ₀notLim
      rcases hsucc with ⟨α, hαeq⟩
      have hαlt : α < o := lt_trans (hαeq ▸ Order.lt_succ α) hγ₀lt
      have hαle : phi R α ≤ treeRank P (cone c.1) := by
        by_contra hgt
        push Not at hgt
        have : γ₀ ≤ α := csInf_le' hgt
        rw [hαeq] at this
        exact not_lt_of_ge this (Order.lt_succ α)
      refine ⟨α, hαlt, hαle, fun β _ hβ => ?_⟩
      by_contra hgt
      push Not at hgt
      have hγ₀le : γ₀ ≤ β := by
        rw [hαeq]
        exact Order.add_one_le_iff.mpr hgt
      have hlt1 : treeRank P (cone c.1) < phi R γ₀ := hγ₀B
      have hle2 : phi R γ₀ ≤ phi R β := phi_mono R hγ₀le
      exact not_lt_of_ge hβ (lt_of_lt_of_le hlt1 hle2)
    -- Apply the inner IH to each cone c ∈ M at its target α(c) < o.
    let alpha (c : M) : Ordinal.{0} := Classical.choose (hexAlpha c)
    have halpha_spec (c : M) := Classical.choose_spec (hexAlpha c)
    have hconeSol : ∀ c : M,
        ∃ (Hc : Set P) (gc : P → Fin k),
          Hc ⊆ cone c.1 ∧ alpha c ≤ treeRank P Hc ∧
          ∀ x ∈ Hc, ∀ t : ChainOfSize P (p + 1),
            (↑t.1 : Set P) ⊆ Hc → x ∈ t.1 → (∀ y ∈ t.1, x ≤ y) → f t = gc x := by
      intro c
      have hWFc : IsWF P (cone c.1) := isWF_mono Set.inter_subset_left hWFS₀
      exact ih (alpha c) (halpha_spec c).1 P hTree (cone c.1) hWFc (halpha_spec c).2.1 f
    let Hc (c : M) : Set P := Classical.choose (hconeSol c)
    let gc (c : M) : P → Fin k := Classical.choose (Classical.choose_spec (hconeSol c))
    have hHc_spec (c : M) := Classical.choose_spec (Classical.choose_spec (hconeSol c))
    let H : Set P := ⋃ c : M, Hc c
    have hHsub : H ⊆ S := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨c, hxc⟩
      exact hS₀sub ((hHc_spec c).1 hxc).1
    have hWFH : IsWF P H := isWF_mono hHsub hWF
    -- Verify treeRank P H ≥ o by showing every β < o is ≤ alpha c for some c ∈ M.
    have hHrank : o ≤ treeRank P H := by
      by_contra hlt
      push Not at hlt
      have hβo : treeRank P H + 1 < o := ho.add_one_lt hlt
      have hphiLt : phi R (treeRank P H + 1) < Λ := phi_strictMono R hβo
      have hneS₀ : (treeDeriv P S₀ (phi R (treeRank P H + 1))).Nonempty :=
        (lt_treeRank_iff hWFS₀).mp (lt_of_lt_of_le hphiLt hS₀rank)
      rcases hneS₀ with ⟨z, hzD⟩
      have hzS₀ : z ∈ S₀ := treeDeriv_subset_self S₀ _ hzD
      rcases exists_min_le hTree S₀ hzS₀ with ⟨c, hcS₀, hcz, hcmin⟩
      let cM : M := ⟨c, hcS₀, hcmin⟩
      have hphiLeCone : phi R (treeRank P H + 1) ≤ treeRank P (cone c) := by
        have h1 : phi R (treeRank P H + 1) ≤ nodeRank P S₀ z :=
          (mem_treeDeriv_iff_le_nodeRank hWFS₀ hzS₀ _).mp hzD
        have h2 : nodeRank P S₀ z ≤ nodeRank P S₀ c := nodeRank_antitone_pt hWFS₀ hcz
        rw [treeRank_closedCone hWFS₀ hcS₀]
        exact le_trans (le_trans h1 h2) (le_of_lt (Order.lt_succ _))
      have hleAlpha : treeRank P H + 1 ≤ alpha cM :=
        (halpha_spec cM).2.2 (treeRank P H + 1) hβo hphiLeCone
      have hleH : alpha cM ≤ treeRank P H :=
        le_trans (hHc_spec cM).2.1 (treeRank_mono (Set.subset_iUnion Hc cM) hWFH)
      exact not_lt_of_ge (le_trans hleAlpha hleH) (Order.lt_succ _)
    -- Define the global vertex coloring g on H using uniqueness of the cone containing x.
    let g : P → Fin k := fun x =>
      if h : ∃ c : M, x ∈ Hc c then gc (Classical.choose h) x else ⟨0, hk⟩
    refine ⟨H, g, hHsub, hHrank, ?_⟩
    intro x hxH t htH hxt hxmin
    have hxEx : ∃ c : M, x ∈ Hc c := Set.mem_iUnion.mp hxH
    let c₀ : M := Classical.choose hxEx
    have hxc₀ : x ∈ Hc c₀ := Classical.choose_spec hxEx
    have hgEq : g x = gc c₀ x := dif_pos hxEx
    rw [hgEq]
    have htSub : (↑t.1 : Set P) ⊆ Hc c₀ := by
      intro y hy
      have hyt : y ∈ t.1 := Finset.mem_coe.mp hy
      have hyH : y ∈ H := htH hy
      rcases Set.mem_iUnion.mp hyH with ⟨c₁, hyc₁⟩
      have hcEq : c₀ = c₁ := by
        apply Subtype.ext
        exact min_cone_unique hTree S₀ c₀.2.1 c₀.2.2 c₁.2.1 c₁.2.2
          ((hHc_spec c₀).1 hxc₀).2 ((hHc_spec c₁).1 hyc₁).2 (hxmin y hyt)
      exact hcEq ▸ hyc₁
    exact (hHc_spec c₀).2.2 x hxc₀ t htSub hxt hxmin

/-- Master Ramsey theorem for `p`-chains on arbitrary well-founded subsets `S ⊆ P`. -/
private lemma ramsey_subset (p k : ℕ) (hk : 0 < k) :
    ∀ (ξ : Ordinal.{0}) (P : Type) [PartialOrder P] (_ : IsTree P) (S : Set P),
      IsWF P S → ramseyOrd p k ξ ≤ treeRank P S →
      ∀ f : ChainOfSize P p → Fin k,
        ∃ Q : Set P, Q ⊆ S ∧ ξ ≤ treeRank P Q ∧
          ∃ c : Fin k, ∀ s : ChainOfSize P p, (↑s.1 : Set P) ⊆ Q → f s = c := by
  induction p with
  | zero =>
    intro ξ P _ _ S _ hS f
    let s₀ : ChainOfSize P 0 := ⟨∅, rfl, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    refine ⟨S, subset_rfl, hS, f s₀, fun s _ => ?_⟩
    have hsEq : s = s₀ := by
      apply Subtype.ext
      exact Finset.card_eq_zero.mp s.2.1
    rw [hsEq]
  | succ p ih =>
    cases p with
    | zero =>
      -- Base case p = 1: vertex coloring via natural-sum pigeonhole.
      intro ξ P _ _ S hWF hS f
      let vertColor : P → Fin k := fun x =>
        f ⟨{x}, Finset.card_singleton x, fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact Or.inl le_rfl⟩
      rcases vertex_coloring_ramsey hWF hk ξ hS vertColor with ⟨c₀, hc₀⟩
      refine ⟨S ∩ {x : P | vertColor x = c₀}, Set.inter_subset_left, hc₀, c₀, ?_⟩
      intro s hsSub
      rcases Finset.card_eq_one.mp s.2.1 with ⟨x, hxEq⟩
      have hxMem : x ∈ S ∩ {y : P | vertColor y = c₀} :=
        hsSub (Finset.mem_coe.mpr (hxEq ▸ Finset.mem_singleton_self x))
      have hsEq : s = ⟨{x}, Finset.card_singleton x, fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact Or.inl le_rfl⟩ := Subtype.ext hxEq
      rw [hsEq]
      exact hxMem.2
    | succ p' =>
      -- Inductive step p' + 2: homogenize to bottom element, then apply p = 1.
      intro ξ P _ hTree S hWF hS f
      rcases homogenize_step hk (ramseyOrd (p' + 1) k) ih (naddMul k ξ) P hTree S hWF hS f with
        ⟨H, g, hHsub, hHrank, hg⟩
      have hWFH : IsWF P H := isWF_mono hHsub hWF
      rcases vertex_coloring_ramsey hWFH hk ξ hHrank g with ⟨c₀, hc₀⟩
      refine ⟨H ∩ {x : P | g x = c₀}, Set.Subset.trans Set.inter_subset_left hHsub, hc₀, c₀, ?_⟩
      intro t htSub
      have htNe : t.1.Nonempty := Finset.card_pos.mp (by rw [t.2.1]; exact Nat.succ_pos _)
      rcases chain_exists_min htNe t.2.2 with ⟨x, hxt, hxmin⟩
      have hxMem : x ∈ H ∩ {y : P | g y = c₀} := htSub (Finset.mem_coe.mpr hxt)
      have hft : f t = g x :=
        hg x hxMem.1 t (Set.Subset.trans htSub Set.inter_subset_left) hxt hxmin
      rw [hft, hxMem.2]

end OMA.P_mo_331122

theorem OMA.solution : type_of% @OMA.S_mo_331122.main := by
  intro ξ p k hk
  refine ⟨OMA.P_mo_331122.ramseyOrd p k ξ, ?_⟩
  intro P _ hTree hWF hRank f
  rcases OMA.P_mo_331122.ramsey_subset p k hk ξ P hTree Set.univ hWF hRank f with
    ⟨Q, _, hQrank, c, hc⟩
  have hWFQ : OMA.P_mo_331122.IsWF P Q :=
    OMA.P_mo_331122.isWF_mono (Set.subset_univ Q) hWF
  rcases OMA.P_mo_331122.exists_subset_treeRank_eq hWFQ hQrank with
    ⟨Q', hQ'sub, hWFQ', hQ'rank⟩
  exact ⟨Q', hWFQ', hQ'rank, c, fun s hs => hc s (Set.Subset.trans hs hQ'sub)⟩

import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1

/-!
A projective incidence count for perturbations of a regular polygon and its directions.
The strict line-size hypothesis supplies two exceptional points. A missing direction
gives a pencil of ordinary chords, and an added off-axis point gives a pencil of ordinary
lines to directions. Both counts are independent of the choice of affine chart.

Uses the coordinate extensionality lemma of the merged parent reduction
Erdos210.erdos_210.variants.green_tao_odd.R2.H1.R1. Licensed under Apache-2.0.
-/

open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace CyclicPolygon

structure Plane (P L : Type*) where
  on : P → L → Prop
  join : P → P → L
  left : ∀ p q, on p (join p q)
  right : ∀ p q, on q (join p q)
  unique : ∀ {p q a b}, p ≠ q → on p a → on q a → on p b → on q b → a = b

variable {P L : Type*} (G : Plane P L)

private def trace (X : Finset P) (l : L) := X.filter fun p ↦ G.on p l
private def pencil (Q : Finset L) (p : P) := Q.filter (G.on p)

private lemma pencil_inter (Q : Finset L) {w v : P} (hne : w ≠ v) :
    ((pencil G Q w) ∩ (pencil G Q v)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  simp only [pencil, mem_inter, mem_filter] at ha hb
  exact G.unique hne ha.1.2 ha.2.2 hb.1.2 hb.2.2

private lemma remove_incident (Q : Finset L) (B : Finset P) (d : ℕ)
    (h : ∀ p ∈ B, (pencil G Q p).card ≤ d) :
    Q.card ≤ (Q.filter (fun l ↦ ∀ p ∈ B, ¬ G.on p l)).card + B.card * d := by
  let bad := B.biUnion (pencil G Q)
  have hb : bad.card ≤ B.card * d := calc
    _ ≤ ∑ p ∈ B, (pencil G Q p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ B, d := sum_le_sum h
    _ = _ := by simp
  have hs : Q ⊆ Q.filter (fun l ↦ ∀ p ∈ B, ¬ G.on p l) ∪ bad := by
    intro l hl
    by_cases e : ∃ p ∈ B, G.on p l
    · obtain ⟨p,hp,he⟩ := e
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hl,he⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,by simpa using e⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))

private lemma sum_trace_le (Q : Finset L) {w : P} (X : Finset P) (hw : w ∉ X)
    (hq : ∀ l ∈ Q, G.on w l) :
    ∑ l ∈ Q, (trace G X l).card ≤ X.card := by
  have dis : (Q : Set L).PairwiseDisjoint (trace G X) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    have e₁ := mem_filter.mp h₁
    have e₂ := mem_filter.mp h₂
    exact hab (G.unique (show w ≠ z from fun h ↦ hw (h.symm ▸ e₁.1)) (hq a ha) e₁.2 (hq b hb) e₂.2)
  rw [← card_biUnion dis]
  exact card_le_card (by intro z hz; obtain ⟨l,hl,hz⟩ := mem_biUnion.mp hz; exact (mem_filter.mp hz).1)

private lemma sum_trace_eq (w : P) (X : Finset P) (hw : w ∉ X) :
    ∑ l ∈ X.image (G.join w), (trace G X l).card = X.card := by
  apply le_antisymm
  · refine sum_trace_le G _ _ hw ?_
    rintro l hl
    obtain ⟨z, _, rfl⟩ := mem_image.mp hl
    exact G.left _ _
  · have hu : X ⊆ (X.image (G.join w)).biUnion (trace G X) := by
      intro z hz
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hz,mem_filter.mpr ⟨hz,G.right _ _⟩⟩
    exact (card_le_card hu).trans card_biUnion_le

structure Model (G : Plane P L) where
  V : Finset P
  D : Finset P
  axis : L
  T : Finset L
  equalSize : D.card = V.card
  tangentSize : T.card = V.card
  verts : ∀ v ∈ V, ¬ G.on v axis
  dirs : ∀ d ∈ D, G.on d axis
  degree : ∀ p, (T.filter (G.on p)).card ≤ 2
  simple : ∀ l ∈ T, ((V ∪ D).filter fun z ↦ G.on z l).card = 2
  chords : ∀ {l d v}, d ∈ D → v ∈ V → G.on d l → G.on v l → l ∉ T →
    (V.filter fun z ↦ G.on z l).card = 2
  thin : ∀ l, (V.filter fun z ↦ G.on z l).card ≤ 2

variable (M : Model G)

private lemma single_direction {l : L} (hl : l ≠ M.axis) {d : P} (hd : d ∈ M.D)
    (hon : G.on d l) : trace G M.D l = {d} := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,hon'⟩ := mem_filter.mp h
    by_contra! ne
    exact hl (G.unique (show x ≠ d by simpa using ne) hon' hon (M.dirs x hx) (M.dirs d hd))
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨hd,hon⟩

/-- At most two tangents belong to the pencil at a missing direction. The remaining
vertex lines each contain two vertices and become ordinary upon deleting the direction. -/
private lemma missing_direction {w : P} (hw : w ∈ M.D) :
    ∃ Q : Finset L, M.V.card ≤ 2*Q.card + 4 ∧
      ∀ l ∈ Q, G.on w l ∧ l ∉ M.T ∧ (trace G ((M.V ∪ M.D).erase w) l).card = 2 := by
  let A := M.V.image (G.join w)
  let Q := A \ M.T
  have hwV : w ∉ M.V := fun h ↦ M.verts _ h (M.dirs _ hw)
  have allOn (l : L) (hl : l ∈ A) : G.on w l := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hl
    exact G.left _ _
  have hAt : A ∩ M.T ⊆ pencil G M.T w := by
    intro l hl
    exact mem_filter.mpr ⟨(mem_inter.mp hl).2,allOn _ (mem_inter.mp hl).1⟩
  have nAt := (card_le_card hAt).trans (M.degree w)
  have nA : A.card ≤ Q.card + 2 := by
    dsimp [Q]
    have := card_sdiff_add_card_inter A M.T
    omega
  have nv : M.V.card ≤ 2*A.card := calc
    _ = ∑ l ∈ A, (trace G M.V l).card := (sum_trace_eq G w _ hwV).symm
    _ ≤ ∑ _ ∈ A, 2 := sum_le_sum fun l _ ↦ M.thin l
    _ = _ := by simp [Nat.mul_comm]
  refine ⟨Q, by omega, ?_⟩
  intro l hl
  obtain ⟨ha, ht⟩ := mem_sdiff.mp hl
  have hwL := allOn l ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  have hvL := G.right w v
  have neq : G.join w v ≠ M.axis := fun h ↦ M.verts _ hv (h ▸ hvL)
  have hd := single_direction G M neq hw hwL
  have he : trace G ((M.V ∪ M.D).erase w) (G.join w v) = trace G M.V (G.join w v) := by
    ext z
    simp only [trace, mem_filter, mem_erase, mem_union]
    constructor
    · rintro ⟨⟨hn,hv'|hd'⟩,hz⟩
      · exact ⟨hv',hz⟩
      · have mem : z ∈ trace G M.D (G.join w v) := mem_filter.mpr ⟨hd',hz⟩
        exact (hn (mem_singleton.mp (hd ▸ mem))).elim
    · rintro ⟨hz,hon⟩
      exact ⟨⟨fun h ↦ hwV (h ▸ hz),Or.inl hz⟩,hon⟩
  exact ⟨hwL,ht,he ▸ M.chords hw hv hwL hvL ht⟩

/-- In the pencil from an added point to the directions, each occupied nontangent
line uses two vertices. The unoccupied lines become ordinary when the point is added. -/
private lemma extra_point {w : P} (hw : ¬ G.on w M.axis) (hwV : w ∉ M.V) :
    ∃ Q : Finset L, M.V.card ≤ 2*Q.card + 4 ∧
      ∀ l ∈ Q, G.on w l ∧ l ∉ M.T ∧ (trace G (insert w (M.V ∪ M.D)) l).card = 2 := by
  let A := M.D.image (G.join w)
  let good := A.filter fun l ↦ trace G M.V l = ∅
  let bad := A.filter fun l ↦ trace G M.V l ≠ ∅
  have spec {l : L} (hl : l ∈ A) :
      G.on w l ∧ ∃ d ∈ M.D, G.on d l ∧ trace G M.D l = {d} := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hl
    have hwL := G.left w d
    have hdL := G.right w d
    exact ⟨hwL, d, hd, hdL, single_direction G M (fun h ↦ hw (h ▸ hwL)) hd hdL⟩
  have nA : A.card = M.V.card := by
    rw [← M.equalSize]
    apply card_image_of_injOn
    intro d hd e he eq
    have h₁ := G.right w d
    have h₂ := G.right w e
    change G.join w d = G.join w e at eq
    by_contra ne
    have h := G.unique ne h₁ (eq.symm ▸ h₂) (M.dirs _ hd) (M.dirs _ he)
    exact hw (h ▸ G.left w d)
  have nT : (bad ∩ M.T).card ≤ 2 := by
    refine (card_le_card (t := pencil G M.T w) ?_).trans (M.degree w)
    intro l hl
    exact mem_filter.mpr ⟨(mem_inter.mp hl).2,(spec (mem_filter.mp (mem_inter.mp hl).1).1).1⟩
  have sz : 2 * (bad \ M.T).card ≤ M.V.card := calc
    _ = ∑ _ ∈ bad \ M.T, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ l ∈ bad \ M.T, (trace G M.V l).card := by
      apply sum_le_sum
      intro l hl
      have hbad := mem_filter.mp (mem_sdiff.mp hl).1
      obtain ⟨_, d, hd, hdL, _⟩ := spec hbad.1
      obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hbad.2
      exact (M.chords hd (mem_filter.mp hv).1 hdL (mem_filter.mp hv).2 (mem_sdiff.mp hl).2).ge
    _ ≤ M.V.card := sum_trace_le G _ _ hwV (fun l hl ↦ (spec (mem_filter.mp (mem_sdiff.mp hl).1).1).1)
  have split : good.card + bad.card = A.card := card_filter_add_card_filter_not _
  have nb := card_sdiff_add_card_inter bad M.T
  refine ⟨good,by omega,?_⟩
  intro l hl
  obtain ⟨ha,he⟩ := mem_filter.mp hl
  obtain ⟨hon,d,hd,_,hd'⟩ := spec ha
  have tr : trace G (M.V ∪ M.D) l = {d} := by
    change (M.V ∪ M.D).filter _ = {d}
    rw [filter_union]
    change trace G M.V l ∪ trace G M.D l = _
    simp [he,hd']
  have dne : w ≠ d := fun eq ↦ hw (eq.symm ▸ M.dirs d hd)
  refine ⟨hon, fun h ↦ ?_, ?_⟩
  · have h₂ := M.simple l h
    change (trace G (M.V ∪ M.D) l).card = 2 at h₂
    simp [tr] at h₂
  · change ((insert w (M.V ∪ M.D)).filter _).card = 2
    rw [filter_insert]
    change (if G.on w l then insert w (trace G (M.V ∪ M.D) l) else _).card = 2
    simp [hon,tr,dne]


private lemma avoid_changes (X S : Finset P) (l : L) (B : Finset P)
    (cover : (X \ S) ∪ (S \ X) ⊆ B) (clear : ∀ p ∈ B, ¬ G.on p l) :
    trace G S l = trace G X l := by
  ext p
  simp only [trace,mem_filter]
  by_cases hl : G.on p l
  · have hn : p ∉ B := fun h ↦ clear _ h hl
    have hc : p ∉ (X \ S) ∪ (S \ X) := fun h ↦ hn (cover h)
    simp only [mem_union,mem_sdiff] at hc
    tauto
  · simp [hl]

/-- Retain the original tangents and two event pencils. Each further changed point
spoils at most one line in either pencil, and the pencils overlap in at most one line. -/
private lemma perturb (S : Finset P) (K : ℕ)
    (budget : ((M.V ∪ M.D) \ S).card + (S \ (M.V ∪ M.D)).card ≤ K)
    (gap : 2 * (trace G S M.axis).card + 1 < S.card) :
    ∃ O : Finset L, (∀ l ∈ O, (trace G S l).card = 2) ∧ S.card ≤ O.card + 5*K+5 := by
  let X := M.V ∪ M.D
  let B := (X \ S) ∪ (S \ X)
  have bK : B.card ≤ K := (card_union_le _ _).trans budget
  let D₀ := M.D \ S
  let E := (S.filter fun p ↦ ¬ G.on p M.axis) \ M.V
  let W := D₀ ∪ E
  have hD : M.D ∩ S ⊆ trace G S M.axis := fun p hp ↦
    mem_filter.mpr ⟨(mem_inter.mp hp).2,M.dirs _ (mem_inter.mp hp).1⟩
  have hcardD := card_sdiff_add_card_inter M.D S
  have hcardA := card_le_card hD
  have hcardE := card_le_card_sdiff_add_card (s := S.filter fun p ↦ ¬ G.on p M.axis) (t := M.V)
  have hsplit : (trace G S M.axis).card + (S.filter fun p ↦ ¬ G.on p M.axis).card = S.card :=
    card_filter_add_card_filter_not _
  have dis : Disjoint D₀ E := by
    apply disjoint_left.mpr
    intro p hd he
    exact (mem_sdiff.mp hd).2 (mem_filter.mp (mem_sdiff.mp he).1).1
  have nW : W.card = D₀.card + E.card := card_union_of_disjoint dis
  have bal := M.equalSize
  have hW : 1 < W.card := by dsimp [D₀,E] at nW; omega
  let T₀ := M.T.filter fun l ↦ ∀ p ∈ B, ¬ G.on p l
  have nT : M.V.card ≤ T₀.card + 2*K := by
    have h := remove_incident G M.T B 2 (fun p _ ↦ M.degree p)
    rw [M.tangentSize] at h
    dsimp only [T₀]
    omega
  have Tgood (l : L) (hl : l ∈ T₀) : (trace G S l).card = 2 := by
    rw [avoid_changes G X S l B (by rfl) (mem_filter.mp hl).2]
    exact M.simple _ (mem_filter.mp hl).1
  have event (w : P) (hw : w ∈ W) : ∃ Q : Finset L, M.V.card ≤ 2*Q.card + 4 + 2*K ∧
      ∀ l ∈ Q, G.on w l ∧ l ∉ M.T ∧ (trace G S l).card = 2 := by
    have prep : ∃ Y : Finset P, ((Y \ S) ∪ (S \ Y) ⊆ B.erase w) ∧
        ∃ Q : Finset L, M.V.card ≤ 2*Q.card+4 ∧
          ∀ l ∈ Q, G.on w l ∧ l ∉ M.T ∧ (trace G Y l).card = 2 := by
      rcases mem_union.mp hw with hd|he
      · obtain ⟨hD,hm⟩ := mem_sdiff.mp hd
        refine ⟨X.erase w,?_,missing_direction G M hD⟩
        intro z hz
        simp only [B,mem_erase,mem_union,mem_sdiff] at hz ⊢
        by_cases e : z = w <;> grind
      · obtain ⟨hs,hv⟩ := mem_sdiff.mp he
        obtain ⟨hs,hn⟩ := mem_filter.mp hs
        refine ⟨insert w X,?_,extra_point G M hn hv⟩
        intro z hz
        simp only [B,mem_insert,mem_erase,mem_union,mem_sdiff] at hz ⊢
        by_cases e : z = w <;> grind
    obtain ⟨Y,cover,Q,nQ,good⟩ := prep
    let Q' := Q.filter fun l ↦ ∀ p ∈ B.erase w, ¬ G.on p l
    have h := remove_incident G Q (B.erase w) 1 (by
      intro p hp
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha, ap⟩ := mem_filter.mp ha
      obtain ⟨hb, bp⟩ := mem_filter.mp hb
      exact G.unique (mem_erase.mp hp).1 ap (good a ha).1 bp (good b hb).1)
    have eb := card_le_card (erase_subset w B)
    refine ⟨Q',by dsimp only [Q']; omega,?_⟩
    intro l hl
    obtain ⟨hl,clear⟩ := mem_filter.mp hl
    rw [avoid_changes G Y S _ _ cover clear]
    exact good l hl
  obtain ⟨w,hw,v,hv,ne⟩ := one_lt_card.mp hW
  obtain ⟨Q,nQ,gQ⟩ := event w hw
  obtain ⟨R,nR,gR⟩ := event v hv
  have ov : (Q ∩ R).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact G.unique ne (gQ _ (mem_inter.mp ha).1).1 (gR _ (mem_inter.mp ha).2).1
      (gQ _ (mem_inter.mp hb).1).1 (gR _ (mem_inter.mp hb).2).1
  have ds : Disjoint T₀ (Q ∪ R) := by
    apply disjoint_left.mpr
    intro l hl h
    rcases mem_union.mp h with h|h
    · exact (gQ _ h).2.1 (mem_filter.mp hl).1
    · exact (gR _ h).2.1 (mem_filter.mp hl).1
  refine ⟨T₀ ∪ (Q ∪ R), ?_, ?_⟩
  · intro l hl
    rcases mem_union.mp hl with h|h
    · exact Tgood _ h
    · rcases mem_union.mp h with h|h
      · exact (gQ _ h).2.2
      · exact (gR _ h).2.2
  · rw [card_union_of_disjoint ds]
    have := card_union_add_card_inter Q R
    have := card_le_card_sdiff_add_card (s := S) (t := X)
    have := card_union_le M.V M.D
    dsimp [X] at *
    omega

open Projectivization Module Matrix Real
private abbrev Vec := Fin 3 → ℝ
private abbrev Pt := Projectivization ℝ Vec
private abbrev Ln := { l : Submodule ℝ Vec // finrank ℝ l ≤ 2 }
private def spanPair (p q : Pt) : Ln :=
  ⟨Submodule.span ℝ {p.rep,q.rep}, by
    exact (finrank_span_le_card _).trans (by simpa using (Finset.card_le_two (a := p.rep) (b := q.rep)))⟩

private def geom : Plane Pt Ln where
  on p l := p ∈ l.val.projectivization
  join := spanPair
  left p q := by
    change p ∈ (Submodule.span ℝ {p.rep,q.rep}).projectivization
    have h : mk ℝ p.rep p.rep_nonzero ∈ (Submodule.span ℝ {p.rep,q.rep}).projectivization :=
      (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span (by simp))
    simpa only [mk_rep] using h
  right p q := by
    change q ∈ (Submodule.span ℝ {p.rep,q.rep}).projectivization
    have h : mk ℝ q.rep q.rep_nonzero ∈ (Submodule.span ℝ {p.rep,q.rep}).projectivization :=
      (Submodule.mk_mem_projectivization_iff _ _).mpr (Submodule.subset_span (by simp))
    simpa only [mk_rep] using h
  unique := by
    intro p q a b ne pa qa pb qb
    have rank : finrank ℝ (spanPair p q).val = 2 := by
      change finrank ℝ (Submodule.span ℝ {_,_}) = 2
      rw [← Matrix.range_cons_cons_empty p.rep q.rep, finrank_span_eq_card (linearIndependent_pair_iff_ne.mpr ne)]
      simp
    have eq (l : Ln) (hp : p ∈ l.val.projectivization) (hq : q ∈ l.val.projectivization) :
        (spanPair p q).val = l.val := by
      apply Submodule.eq_of_le_of_finrank_le _ (by rw [rank]; exact l.property)
      apply Submodule.span_le.mpr
      rw [← p.mk_rep, Submodule.mk_mem_projectivization_iff] at hp
      rw [← q.mk_rep, Submodule.mk_mem_projectivization_iff] at hq
      exact Set.insert_subset hp (Set.singleton_subset_iff.mpr hq)
    exact Subtype.ext ((eq a pa qa).symm.trans (eq b pb qb))

private def form (a b c : ℝ) : Vec →ₗ[ℝ] ℝ :=
  a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2
private lemma form_apply (a b c : ℝ) (v : Vec) :
    form a b c v = a*v 0 + b*v 1 + c*v 2 := rfl
private def cut (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Ln :=
  ⟨(form a b c).ker, by
    have ne : form a b c ≠ 0 := by
      intro e
      rcases h with ha|hb|hc
      · apply ha; simpa [form_apply] using LinearMap.congr_fun e ![1,0,0]
      · apply hb; simpa [form_apply] using LinearMap.congr_fun e ![0,1,0]
      · apply hc; simpa [form_apply] using LinearMap.congr_fun e ![0,0,1]
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero ne
    have dim : finrank ℝ Vec = 3 := by simp [Vec]
    rw [dim] at h
    omega⟩
private lemma on_cut (a b c : ℝ) (h) (v : Vec) (hv : v ≠ 0) :
    geom.on (mk ℝ v hv) (cut a b c h) ↔ a*v 0 + b*v 1 + c*v 2 = 0 :=
  Submodule.mk_mem_projectivization_iff _ _

private lemma circle_slice {ι : Type*} (F : Finset ι) (x y : ι → ℝ)
    (unit : ∀ i ∈ F, x i ^ 2 + y i ^ 2 = 1)
    (inj : ∀ i ∈ F, ∀ j ∈ F, x i = x j → y i = y j → i = j)
    (a b c : ℝ) (ne : a ≠ 0 ∨ b ≠ 0)
    (lin : ∀ i ∈ F, a*x i + b*y i = c) : F.card ≤ 2 := by
  let t (i : ι) := a*y i-b*x i
  have pos : 0 < a^2+b^2 := by
    rcases ne with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg a,sq_nonneg b]
  have val (i) (hi : i ∈ F) : (t i)^2 = a^2+b^2-c^2 := by
    dsimp [t]
    rw [← lin i hi]
    linear_combination (a^2+b^2)*unit i hi
  let key i := decide (0 ≤ t i)
  have inj' : Set.InjOn key (F : Set ι) := by
    intro i hi j hj he
    have eqsq := (val i hi).trans (val j hj).symm
    have ht : t i = t j := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqsq with e|e
      · exact e
      · change decide (0 ≤ t i) = decide (0 ≤ t j) at he
        by_cases h : 0 ≤ t i
        · have hj' : 0 ≤ t j := by simpa [h] using he.symm
          linarith
        · have hj' : ¬ 0 ≤ t j := by simpa [h] using he.symm
          linarith
    dsimp [t] at ht
    have sub := (lin i hi).trans (lin j hj).symm
    apply inj i hi j hj
    · apply mul_left_cancel₀ pos.ne'
      linear_combination a * sub - b * ht
    · apply mul_left_cancel₀ pos.ne'
      linear_combination b * sub + a * ht
  exact (card_le_card_of_injOn key (t := (univ : Finset Bool)) (fun _ _ ↦ mem_univ _) inj').trans (by decide)

private lemma normal (l : Ln) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ∀ v : Vec, v ∈ l.val → a*v 0+b*v 1+c*v 2 = 0 := by
  have lt : l.val < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by
    have h := l.property
    have d : finrank ℝ Vec = 3 := by simp [Vec]
    omega)
  obtain ⟨f,hf,sub⟩ := l.val.exists_le_ker_of_lt_top lt
  let e₀ : Vec := ![1,0,0]
  let e₁ : Vec := ![0,1,0]
  let e₂ : Vec := ![0,0,1]
  have exp (v : Vec) : f v = f e₀*v 0 + f e₁*v 1 + f e₂*v 2 := by
    have hv : v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
      funext i
      fin_cases i <;> simp [e₀,e₁,e₂]
    calc
      _ = f (v 0 • e₀ + v 1 • e₁ + v 2 • e₂) := congrArg f hv
      _ = _ := by simp [mul_comm]
  refine ⟨f e₀,f e₁,f e₂,?_,fun v hv ↦ (exp v).symm.trans (sub hv)⟩
  by_contra! h
  exact hf (LinearMap.ext fun v ↦ by simp [exp v,h.1,h.2.1,h.2.2])

private def angle {m : ℕ} (i : Fin m) : ℝ := π * i.val / m
private def vx {m : ℕ} (i : Fin m) := cos (2*angle i)
private def vy {m : ℕ} (i : Fin m) := sin (2*angle i)
private def vr {m : ℕ} (i : Fin m) : Vec := ![vx i,vy i,1]
private def dr {m : ℕ} (i : Fin m) : Vec := ![-sin (angle i),cos (angle i),0]
private lemma vne {m} (i : Fin m) : vr i ≠ 0 := by
  intro h
  have := congrFun h 2
  exact one_ne_zero (show (1:ℝ) = 0 from this)
private lemma dne {m} (i : Fin m) : dr i ≠ 0 := by
  intro h
  have ha := congrFun h 0
  have hb := congrFun h 1
  simp [dr] at ha hb
  simpa [ha,hb] using sin_sq_add_cos_sq (angle i)
private def Vp {m} (i : Fin m) := mk ℝ (vr i) (vne i)
private def Dp {m} (i : Fin m) := mk ℝ (dr i) (dne i)
private def axisL := cut 0 0 1 (by norm_num)
private def tangent {m} (i : Fin m) := cut (vx i) (vy i) (-1) (by norm_num)
private lemma vunit {m} (i : Fin m) : (vx i)^2 + (vy i)^2 = 1 :=
  cos_sq_add_sin_sq _
private lemma onAxisD {m} (i : Fin m) : geom.on (Dp i) axisL := by
  apply (on_cut ..).mpr
  simp [dr]
private lemma offAxisV {m} (i : Fin m) : ¬ geom.on (Vp i) axisL := by
  intro h
  have h := (on_cut ..).mp h
  change (0:ℝ)*vx i+0*vy i+1*1=0 at h
  norm_num at h

private lemma angle_range {m} (i : Fin m) : 0 ≤ angle i ∧ angle i < π := by
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  exact ⟨by dsimp [angle]; positivity,(div_lt_iff₀ hm).mpr (mul_lt_mul_of_pos_left hi pi_pos)⟩
private lemma angle_inj {m} {i j : Fin m} (h : angle i = angle j) : i = j := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ pi_ne_zero ((div_left_inj' hm).mp h)
private lemma coord_inj {m} {i j : Fin m} (hx : vx i = vx j) (hy : vy i = vy j) : i = j := by
  have eq : cos (2*angle i-2*angle j) = 1 := by
    rw [cos_sub]
    change vx i * vx j + vy i * vy j = 1
    rw [hx,hy]
    nlinarith only [vunit j]
  obtain ⟨a,b⟩ := angle_range i
  obtain ⟨c,d⟩ := angle_range j
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < 2*angle i-2*angle j)
    (by linarith)).mp eq
  exact angle_inj (by linarith)
private lemma Vinj {m} : Function.Injective (Vp (m:=m)) := by
  intro i j e
  obtain ⟨k,h⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp e
  have hk := congrFun h 2
  simp [vr] at hk
  subst k
  rw [one_smul] at h
  exact coord_inj (congrFun h.symm 0) (congrFun h.symm 1)
private lemma Dinj {m} : Function.Injective (Dp (m:=m)) := by
  intro i j e
  obtain ⟨k,h⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp e
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [dr] at h₀ h₁
  have hs : sin (angle i - angle j) = 0 := by rw [sin_sub, ← h₀, ← h₁]; ring
  obtain ⟨a,b⟩ := angle_range i
  obtain ⟨c,d⟩ := angle_range j
  exact angle_inj (sub_eq_zero.mp ((sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs))

private lemma vslice {m : ℕ} (F : Finset (Fin m)) (a b c : ℝ) (ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (lin : ∀ i ∈ F, a*vx i+b*vy i+c=0) : F.card ≤ 2 := by
  by_cases hn : a ≠ 0 ∨ b ≠ 0
  · exact circle_slice F vx vy (fun i _ ↦ vunit i) (fun _ _ _ _ ↦ coord_inj) a b (-c) hn
      (fun i h ↦ by linarith [lin i h])
  · push Not at hn
    by_contra! big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
    simp [hn.1,hn.2] at ne
    exact ne (by simpa [hn.1,hn.2] using lin i hi)

private lemma vertex_bound (m : ℕ) (l : Ln) :
    (((univ : Finset (Fin m)).image Vp).filter fun p ↦ geom.on p l).card ≤ 2 := by
  rw [filter_image]
  apply card_image_le.trans
  obtain ⟨a,b,c,ne,he⟩ := normal l
  apply vslice _ a b c ne
  intro i hi
  have hon : geom.on (Vp i) l := (mem_filter.mp hi).2
  have hz := he (vr i) ((Submodule.mk_mem_projectivization_iff _ _).mp hon)
  change a*vx i+b*vy i+c*1=0 at hz
  simpa using hz

private lemma tan_bound (m : ℕ) (p : Pt) :
    (((univ : Finset (Fin m)).image tangent).filter (geom.on p)).card ≤ 2 := by
  rw [filter_image]
  apply card_image_le.trans
  induction p using Projectivization.ind with | h v hv =>
    have ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ -v 2 ≠ 0 := by
      by_contra! h
      apply hv
      funext j
      fin_cases j <;> simp_all
    apply vslice _ _ _ _ ne
    intro i hi
    have ht := (on_cut ..).mp (mem_filter.mp hi).2
    change vx i * v 0 + vy i * v 1 + (-1)*v 2 = 0 at ht
    linarith

private lemma tan_iff {m : ℕ} (i j : Fin m) : geom.on (Vp i) (tangent j) ↔ i = j := by
  rw [show geom.on (Vp i) (tangent j) ↔ _ from on_cut ..]
  change vx j*vx i+vy j*vy i+(-1)*1=0 ↔ _
  constructor
  · intro h
    apply coord_inj
    · by_contra hne
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),sq_nonneg (vy i-vy j),vunit i,vunit j,h]
    · by_contra hne
      nlinarith only [sq_nonneg (vx i-vx j),sq_pos_of_ne_zero (sub_ne_zero.mpr hne),vunit i,vunit j,h]
  · rintro rfl
    nlinarith only [vunit i]
private lemma Tinj {m} : Function.Injective (tangent (m:=m)) := by
  intro i j h
  exact (tan_iff _ _).mp (h ▸ (tan_iff i i).mpr rfl)

private lemma nonzeroCS (x : ℝ) : cos x ≠ 0 ∨ sin x ≠ 0 := by
  by_contra! h
  simpa [h.1,h.2] using cos_sq_add_sin_sq x
private def chord {m} (i j : Fin m) : Ln :=
  cut (cos (angle i+angle j)) (sin (angle i+angle j)) (-cos (angle i-angle j))
    ((nonzeroCS _).imp_right Or.inl)
private lemma chord_comm {m} (i j : Fin m) : chord i j = chord j i := by
  simp only [chord,add_comm (angle i) (angle j),cos_sub (angle j) (angle i),cos_sub (angle i) (angle j)]
  simp only [mul_comm]
private lemma onChordV {m} (i j : Fin m) : geom.on (Vp i) (chord i j) := by
  apply (on_cut ..).mpr
  change cos _ * cos _ + sin _ * sin _ + (-cos _)*1 = 0
  rw [← cos_sub]
  rw [show angle i+angle j-2*angle i = -(angle i-angle j) by ring, cos_neg]
  ring
private lemma selfChord {m} (i : Fin m) : chord i i = tangent i := by
  simp [chord,tangent, two_mul, vx,vy]
private lemma onChordD {m} (i j : Fin m) : geom.on (Dp (i+j)) (chord i j) := by
  apply (on_cut ..).mpr
  change cos _ * (-sin (angle (i+j))) + sin _ * cos _ + (-cos _)*0 = 0
  suffices h : sin ((angle i + angle j) - angle (i+j)) = 0 by
    rw [sin_sub] at h
    linarith
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  dsimp [angle]
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · rw [Nat.cast_sub (by omega),Nat.cast_add]
    rw [show π * i.val / m + π*j.val/m - π*(i.val+j.val-m)/m = π by field_simp; ring, sin_pi]
  · rw [Nat.cast_add]
    rw [show π * i.val / m + π*j.val/m - π*(i.val+j.val)/m = 0 by ring, sin_zero]

private lemma onTanD {m} (i : Fin m) : geom.on (Dp (i+i)) (tangent i) := selfChord i ▸ onChordD i i

private lemma diffVD {m} (i j : Fin m) : Vp i ≠ Dp j :=
  fun h ↦ offAxisV i (h.symm ▸ onAxisD j)

private def polygon (m : ℕ) [NeZero m] : Model geom where
  V := univ.image (Vp (m:=m))
  D := univ.image (Dp (m:=m))
  T := univ.image (tangent (m:=m))
  axis := axisL
  equalSize := by simp [card_image_of_injective _ Vinj,card_image_of_injective _ Dinj]
  tangentSize := by simp [card_image_of_injective _ Tinj,card_image_of_injective _ Vinj]
  dirs := by rintro d hd; obtain ⟨j,_,rfl⟩ := mem_image.mp hd; exact onAxisD j
  verts := by rintro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact offAxisV j
  degree := tan_bound m
  thin := vertex_bound m
  simple := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    have hi := (tan_iff i i).mpr rfl
    have hd := onTanD i
    have diff := diffVD i (i+i)
    have axisne : tangent i ≠ axisL := fun h ↦ offAxisV _ (h ▸ hi)
    have f : ((univ.image (Vp (m:=m)) ∪ univ.image (Dp (m:=m))).filter fun p ↦ geom.on p (tangent i))
        = {Vp i,Dp (i+i)} := by
      ext p
      constructor
      · intro h
        obtain ⟨h,hon⟩ := mem_filter.mp h
        rcases mem_union.mp h with hv|hd'
        · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
          simp [(tan_iff _ _).mp hon]
        · obtain ⟨j,_,rfl⟩ := mem_image.mp hd'
          have e : Dp j = Dp (i+i) := by
            by_contra ne
            exact axisne (geom.unique ne hon hd (onAxisD j) (onAxisD _))
          simp [e]
      · simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)),hi⟩
        · exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)),hd⟩
    rw [f,card_pair diff]
  chords := by
    intro l d v hd hv hdL hvL nt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    let k := j-i
    have hk : i+k=j := by dsimp [k]; abel
    have dch : geom.on (Dp j) (chord i k) := hk ▸ onChordD i k
    have eq := geom.unique (diffVD i j) hvL hdL (onChordV i k) dch
    have ne : i ≠ k := by
      intro e
      apply nt
      rw [eq,← e,selfChord]
      exact mem_image_of_mem _ (mem_univ _)
    have hkL : geom.on (Vp k) l := by rw [eq,chord_comm]; exact onChordV _ _
    apply le_antisymm (vertex_bound _ _)
    rw [← card_pair (Vinj.ne ne)]
    apply card_le_card
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hvL⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hkL⟩

private def raw (p : ℝ²) : Vec := ![p 0,p 1,1]
private lemma raw_ne (p : ℝ²) : raw p ≠ 0 := fun h ↦
  one_ne_zero (show (1:ℝ) = 0 from congrFun h 2)
private def pre (e : Vec ≃ₗ[ℝ] Vec) (p : ℝ²) := e.symm (raw p)
private lemma pre_ne (e : Vec ≃ₗ[ℝ] Vec) (p : ℝ²) : pre e p ≠ 0 :=
  fun h ↦ raw_ne p (e.symm.injective (h.trans e.symm.map_zero.symm))
private def liftP (e : Vec ≃ₗ[ℝ] Vec) (p : ℝ²) := mk ℝ (pre e p) (pre_ne e p)
private lemma lift_inj (e : Vec ≃ₗ[ℝ] Vec) : Function.Injective (liftP e) := by
  intro p q h
  obtain ⟨k,hk⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have h : e.symm (k • raw q) = e.symm (raw p) := (e.symm.map_smul k _).trans hk
  have hy := e.symm.injective h
  have k1 : k*1 = (1:ℝ) := congrFun hy 2
  rw [mul_one] at k1
  rw [k1,one_smul] at hy
  exact OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1.coords_ext
    (congrFun hy.symm 0) (congrFun hy.symm 1)

private def affinePair (e : Vec ≃ₗ[ℝ] Vec) (p q : ℝ²) : Ln :=
  ⟨Submodule.span ℝ {pre e p,pre e q},(finrank_span_le_card _).trans (by
    simpa using (Finset.card_le_two (a := pre e p) (b := pre e q)))⟩

private lemma on_pair (e : Vec ≃ₗ[ℝ] Vec) (p q r : ℝ²) :
    geom.on (liftP e r) (affinePair e p q) ↔ r ∈ line[ℝ,p,q] := by
  change mk ℝ (pre e r) _ ∈ (Submodule.span ℝ {pre e p,pre e q}).projectivization ↔ _
  rw [Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair,
    mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨a,b,he⟩
    have v : a • raw p + b • raw q = raw r := e.symm.injective (by
      simpa only [pre,map_add,map_smul] using he)
    have sum : a*1+b*1=(1:ℝ) := congrFun v 2
    have h₀ : a*p 0 + b*q 0 = r 0 := congrFun v 0
    have h₁ : a*p 1 + b*q 1 = r 1 := congrFun v 1
    refine ⟨b,?_⟩
    rw [AffineMap.lineMap_apply_module,show 1-b=a by linarith]
    exact OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1.coords_ext h₀ h₁
  · rintro ⟨b,rfl⟩
    refine ⟨1-b,b,?_⟩
    dsimp [pre]
    rw [← map_smul,← map_smul,← map_add]
    apply congrArg e.symm
    rw [AffineMap.lineMap_apply_module]
    funext i
    fin_cases i
    · rfl
    · rfl
    · change (1-b)*1+b*1=(1:ℝ)
      ring

private lemma line_chart {e : Vec ≃ₗ[ℝ] Vec} {p q : ℝ²} {l : Ln} (ne : p ≠ q)
    (hp : geom.on (liftP e p) l) (hq : geom.on (liftP e q) l) (r : ℝ²) :
    geom.on (liftP e r) l ↔ r ∈ line[ℝ,p,q] := by
  have eq := geom.unique ((lift_inj e).ne ne) hp hq
    ((on_pair e p q p).mpr (left_mem_affineSpan_pair _ _ _))
    ((on_pair e p q q).mpr (right_mem_affineSpan_pair _ _ _))
  rw [eq,on_pair]

private lemma trace_card (e : Vec ≃ₗ[ℝ] Vec) (s : Finset ℝ²) (l : Ln) :
    (trace geom (s.image (liftP e)) l).card = (s.filter fun p ↦ geom.on (liftP e p) l).card := by
  rw [trace,filter_image,card_image_of_injective _ (lift_inj e)]

private lemma no_heavy (e : Vec ≃ₗ[ℝ] Vec) (s : Finset ℝ²) (n : 5 ≤ s.card)
    (gap : ∀ a b : ℝ², 2*(s.filter (· ∈ line[ℝ,a,b])).card+1 < s.card) (l : Ln) :
    2*(trace geom (s.image (liftP e)) l).card+1 < (s.image (liftP e)).card := by
  rw [trace_card,card_image_of_injective _ (lift_inj e)]
  by_cases h : 1 < (s.filter fun p ↦ geom.on (liftP e p) l).card
  · obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp h
    simpa only [line_chart ne (mem_filter.mp hp).2 (mem_filter.mp hq).2] using gap p q
  · omega

private lemma ordinary_chart (e : Vec ≃ₗ[ℝ] Vec) (s : Finset ℝ²) (O : Finset Ln)
    (two : ∀ l ∈ O, (trace geom (s.image (liftP e)) l).card = 2) :
    O.card ≤ (ordinaryLines s).card := by
  have data (l : Ln) (hl : l ∈ O) :
      ∃ A ∈ ordinaryLines s, ∀ z : ℝ², geom.on (liftP e z) l ↔ z ∈ A := by
    have ht := two l hl
    rw [trace_card] at ht
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < _ by omega : 1 < (s.filter fun z ↦ geom.on (liftP e z) l).card)
    have iffline := line_chart ne (mem_filter.mp hp).2 (mem_filter.mp hq).2
    refine ⟨line[ℝ,p,q],mem_ordinaryLines.mpr ⟨⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,ne,rfl⟩,?_⟩,iffline⟩
    simpa only [iffline] using ht
  choose f hmem hon using data
  let toLine (l : Ln) := if hl : l ∈ O then f l hl else ⊥
  apply card_le_card_of_injOn toLine
  · intro l hl
    change l ∈ O at hl
    change toLine l ∈ ordinaryLines s
    simpa only [toLine,dif_pos hl] using hmem l hl
  · intro l hl k hk eq
    change l ∈ O at hl
    change k ∈ O at hk
    have eq : f l hl = f k hk := by simpa only [toLine,dif_pos hl,dif_pos hk] using eq
    have ht := two l hl
    rw [trace_card] at ht
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < _ by omega : 1 < (s.filter fun z ↦ geom.on (liftP e z) l).card)
    have both (p) (hp : geom.on (liftP e p) l) : geom.on (liftP e p) k :=
      (hon k hk p).mpr (eq ▸ (hon l hl p).mp hp)
    exact geom.unique ((lift_inj e).ne ne) (mem_filter.mp hp).2 (mem_filter.mp hq).2
      (both p (mem_filter.mp hp).2) (both q (mem_filter.mp hq).2)

private def anyPt (z : Vec) : Pt := if h : z = 0 then liftP (LinearEquiv.refl ℝ Vec) 0 else mk ℝ z h
private def vNat (m j : ℕ) : Vec :=
  ![cos (2*(π*j/m)),sin (2*(π*j/m)),1]
private def dNat (m j : ℕ) : Vec := ![-sin (π*j/m),cos (π*j/m),0]
private def rawSet (m : ℕ) := (range m).image (vNat m) ∪ (range m).image (dNat m)
private def infPts (e : Vec ≃ₗ[ℝ] Vec) (X : Finset Vec) := X.filter (fun z ↦ e z 2 = 0)
private def project (e : Vec ≃ₗ[ℝ] Vec) (z : Vec) : ℝ² := !₂[e z 0 / e z 2,e z 1 / e z 2]
private def finitePart (e : Vec ≃ₗ[ℝ] Vec) (X : Finset Vec) :=
  (X \ infPts e X).image (project e)

private lemma enum_range {α : Type*} [DecidableEq α] (f : ℕ → α) (m : ℕ) :
    (range m).image f = (univ : Finset (Fin m)).image (fun i ↦ f i.val) := by
  ext z
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,rfl⟩

private lemma model_proj (m : ℕ) [NeZero m] :
    (rawSet m).image anyPt = (polygon m).V ∪ (polygon m).D := by
  rw [rawSet,image_union,enum_range (vNat m) m,enum_range (dNat m) m,image_image,image_image]
  change univ.image (fun i : Fin m ↦ anyPt (vr i)) ∪ univ.image (fun i : Fin m ↦ anyPt (dr i)) =
    univ.image (Vp (m:=m)) ∪ univ.image (Dp (m:=m))
  have hv (i : Fin m) : anyPt (vr i) = Vp i := dif_neg (vne i)
  have hd (i : Fin m) : anyPt (dr i) = Dp i := dif_neg (dne i)
  simp only [hv,hd]

private lemma lift_project (e : Vec ≃ₗ[ℝ] Vec) {z : Vec} (h : e z 2 ≠ 0) :
    liftP e (project e z) = anyPt z := by
  have ne : z ≠ 0 := fun hz ↦ h (by simp [hz])
  rw [anyPt,dif_neg ne]
  apply (mk_eq_mk_iff' ..).mpr
  refine ⟨(e z 2)⁻¹, e.injective ?_⟩
  change e ((e z 2)⁻¹ • z) = e (e.symm (raw (project e z)))
  rw [map_smul,e.apply_symm_apply]
  funext i
  fin_cases i
  · change (e z 2)⁻¹ * e z 0 = e z 0 / e z 2
    ring
  · change (e z 2)⁻¹ * e z 1 = e z 1 / e z 2
    ring
  · change (e z 2)⁻¹ * e z 2 = 1
    exact inv_mul_cancel₀ h

/-- Model points at infinity count against the budget even though they have no
representative in the target affine configuration. -/
private lemma transported (e : Vec ≃ₗ[ℝ] Vec) (X : Finset Vec) (s : Finset ℝ²) (K : ℕ)
    (budget : (s \ finitePart e X).card + (finitePart e X \ s).card + (infPts e X).card ≤ K) :
    (X.image anyPt \ s.image (liftP e)).card +
      (s.image (liftP e) \ X.image anyPt).card ≤ K := by
  let R := finitePart e X
  let I := infPts e X
  have same : R.image (liftP e) = (X \ I).image anyPt := by
    rw [show R = (X \ I).image (project e) from rfl, image_image]
    apply image_congr
    intro z hz
    exact lift_project e (fun h ↦ (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩))
  have sub : R.image (liftP e) ⊆ X.image anyPt := by
    rw [same]
    exact image_subset_image (sdiff_subset)
  have incl : X.image anyPt \ s.image (liftP e) ⊆ (R \ s).image (liftP e) ∪ I.image anyPt := by
    intro p hp
    obtain ⟨hx,hs⟩ := mem_sdiff.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    by_cases hi : z ∈ I
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    · apply mem_union_left
      rw [image_sdiff _ _ (lift_inj e),same]
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mpr ⟨hz,hi⟩),hs⟩
  have incl' : s.image (liftP e) \ X.image anyPt ⊆ (s \ R).image (liftP e) := by
    rw [image_sdiff _ _ (lift_inj e)]
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h ↦ (mem_sdiff.mp hp).2 (sub h)⟩
  have h₁ := (card_le_card incl).trans (card_union_le _ _)
  have h₂ := (card_le_card incl').trans card_image_le
  have h₃ := card_image_le (s := R \ s) (f := liftP e)
  have h₄ := card_image_le (s := I) (f := anyPt)
  change (s \ R).card + (R \ s).card + I.card ≤ K at budget
  omega

end CyclicPolygon

open CyclicPolygon in
theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1.H2 := by
  intro K
  refine ⟨5*K+5,5,?_⟩
  rintro s hn _ ⟨m,hm,g,hg,budget⟩ gap
  let e := LinearEquiv.ofInjectiveEndo g.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hg)
  have : NeZero m := ⟨by omega⟩
  change (s \ finitePart e (rawSet m)).card + (finitePart e (rawSet m) \ s).card +
    (infPts e (rawSet m)).card ≤ K at budget
  have pert := transported e (rawSet m) s K budget
  rw [model_proj] at pert
  obtain ⟨O,two,count⟩ := perturb geom (polygon m) (s.image (liftP e)) K pert
    (no_heavy e s hn gap _)
  rw [card_image_of_injective _ (lift_inj e)] at count
  have h := ordinary_chart e s O two
  omega

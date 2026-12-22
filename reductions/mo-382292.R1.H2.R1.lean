import OMAReductions.R_mo_382292_R1
import Mathlib

-- Credit: @damred

/-!
# Four-label directional certificates and ambiguous pairs for mo-382292.R1.H2

For K_i disjoint from A ∩ B, when T is disjoint from each of A and B, a local
two-piercer of {i,A,B,T} puts A,B together opposite i. Strict separation by
a normal thus orders the i-endpoint by the direction of the piercing pair.
For a finite set of such i the two colors occupy complementary arcs of the
angular order. Cutting these arcs into three linear blocks allows up to two
exceptional labels: for u exceptions, at most 4+5·2^u ordinary indices
witness failure, by Helly certificates at the ends and in the middle block.
At u=2 the budget, with four tags per index and two exceptions, is exactly 98.

Independently, if no pair of labels can be jointly hit on the left AND on the
right, two feasible binary assignments differ on at most two common labels.
Within that Hamming radius an infeasible assignment has a 39-label obstruction.
Testing both colors of a new label then needs at most 78. A third point can
therefore dispose of all ambiguous pairs simply by hitting one member of each.

The two remaining cases ask about the collection of labels resistant to all
four-label certificates, depending on whether these have a common point or
contain a hollow triple. Neither remaining case is asserted here. We use the
polygonal formulation of @Deldor14 and @Sebaci (merged R1); the problem notes
of @mariebks and @brennanmceachran discuss forced sides and clipped cores.
Original question: https://mathoverflow.net/questions/382292
-/
namespace OMA.R_mo_382292_R1_H2_R1


/-- Common-point residual case. -/
def H1 : Prop :=
  let P := EuclideanSpace ℝ (Fin 2)
  ∀ (ι : Type) (I : Finset ι) (V : ι → Finset P) (a b : ι),
    let K (i : ι) := convexHull ℝ (V i : Set P)
    let star (i : ι) := ∃ A ∈ I, ∃ B ∈ I, ∃ T ∈ I,
      Disjoint (K T) (K A) ∧ Disjoint (K T) (K B) ∧ Disjoint (K i) (K A ∩ K B)
    let R := @Finset.filter ι (fun i => ¬ star i) (fun _ => Classical.propDecidable _) I
    150 < I.card → a∈I → b∈I → Disjoint (K a) (K b) →
    (∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ K a, ∃ y ∈ K b, ∀ i∈s, x∈K i ∨ y∈K i) →
    3 ≤ R.card →
    (∀ z, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ z ∉ K i ∧ z ∉ K j ∧
      (∃ x ∈ K a, x ∈ K i ∧ x ∈ K j) ∧ (∃ y ∈ K b, y ∈ K i ∧ y ∈ K j)) →
    (∃ z, ∀ i∈R, z∈K i) →
    ∃ x y z : P, ∀ i∈I, x∈K i ∨ y∈K i ∨ z∈K i

/-- Hollow resistant triple residual case. -/
def H2 : Prop :=
  let P := EuclideanSpace ℝ (Fin 2)
  ∀ (ι : Type) (I : Finset ι) (V : ι → Finset P) (a b : ι),
    let K (i : ι) := convexHull ℝ (V i : Set P)
    let star (i : ι) := ∃ A ∈ I, ∃ B ∈ I, ∃ T ∈ I,
      Disjoint (K T) (K A) ∧ Disjoint (K T) (K B) ∧ Disjoint (K i) (K A ∩ K B)
    let R := @Finset.filter ι (fun i => ¬ star i) (fun _ => Classical.propDecidable _) I
    150 < I.card → a∈I → b∈I → Disjoint (K a) (K b) →
    (∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ K a, ∃ y ∈ K b, ∀ i∈s, x∈K i ∨ y∈K i) →
    3 ≤ R.card →
    (∀ z, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ z ∉ K i ∧ z ∉ K j ∧
      (∃ x ∈ K a, x ∈ K i ∧ x ∈ K j) ∧ (∃ y ∈ K b, y ∈ K i ∧ y ∈ K j)) →
    (∃ s ⊆ R, s.card = 3 ∧ ¬ ∃ z, ∀ i∈s, z∈K i) →
    ∃ x y z : P, ∀ i∈I, x∈K i ∨ y∈K i ∨ z∈K i

namespace CircularAngle

/-- The two half-planes of normal vectors occupy consecutive angular intervals. -/

theorem key_bounds :
  let key (a b : ℝ) : ℝ := Real.arctan (b/a) + if 0 < a then 0 else Real.pi
  ∀ (a b : ℝ) (ha : a ≠ 0),
    (0 < a → -(Real.pi/2) < key a b ∧ key a b < Real.pi/2) ∧
    (a < 0 → Real.pi/2 < key a b ∧ key a b < 3*Real.pi/2) := by
  intro key
  intro a b ha
  have hl := Real.neg_pi_div_two_lt_arctan (b/a)
  have hu := Real.arctan_lt_pi_div_two (b/a)
  constructor
  · intro hp
    simp [key, hp, hl, hu]
  · intro hn
    simp only [key, if_neg (not_lt.mpr hn.le)]
    constructor <;> linarith


theorem sign_slice :
  let key (a b : ℝ) : ℝ := Real.arctan (b/a) + if 0 < a then 0 else Real.pi
  ∀ (p q : ℝ) (hq : 0 < q) (a b : ℝ) (ha : a ≠ 0)
    (nz : a*p+b*q ≠ 0),
    (0 < a*p+b*q ↔ Real.arctan (-p/q) < key a b ∧ key a b < Real.pi + Real.arctan (-p/q)) := by
  intro key
  intro p q hq a b ha nz
  have hl := Real.neg_pi_div_two_lt_arctan (-p/q)
  have hu := Real.arctan_lt_pi_div_two (-p/q)
  have bounds := key_bounds a b ha
  rcases lt_or_gt_of_ne ha with hn | hp
  · have lo := (bounds.2 hn).1
    have aa : Real.arctan (-p/q) < key a b := by linarith
    simp only [aa, true_and]
    simp only [key, if_neg (not_lt.mpr hn.le)]
    rw [add_comm Real.pi, add_lt_add_iff_right, Real.arctan_lt_arctan_iff]
    have he : b/a = (-b)/(-a) := by simp
    rw [he, div_lt_div_iff₀ (neg_pos.mpr hn) hq]
    constructor <;> intro h <;> nlinarith
  · have up := (bounds.1 hp).2
    have aa : key a b < Real.pi + Real.arctan (-p/q) := by linarith
    simp only [aa, and_true]
    simp only [key, if_pos hp, add_zero, Real.arctan_lt_arctan_iff]
    rw [div_lt_div_iff₀ hq hp]
    constructor <;> intro h <;> nlinarith

end CircularAngle

namespace AngularRank

/-- Ranks encode cuts even when several normals have the same angle. -/

theorem rank_cut {ι : Type} :
  let rk {ι : Type} (s : Finset ι) (key : ι → ℝ) (i : ι) : ℕ :=
    (s.filter (fun j => key j < key i)).card
  ∀ (s : Finset ι) (key : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (lower : ∀ i ∈ s, ∀ j ∈ s, key i ≤ key j → P j → P i) {i : ι} (hi : i ∈ s),
    rk s key i < (s.filter P).card ↔ P i := by
  intro rk
  intro s key P inst_44 lower i hi
  classical
  constructor
  · intro ht
    by_contra hp
    apply (Nat.not_le_of_lt ht)
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjs,hjp⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjs,lt_of_not_ge fun hh => hp (lower i hi j hjs hh hjp)⟩
  · intro hp
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨hjs,hlt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjs,lower j hjs i hi hlt.le hp⟩
    · intro eq
      have hh : i ∈ s.filter P := Finset.mem_filter.mpr ⟨hi,hp⟩
      rw [←eq] at hh
      exact lt_irrefl _ (Finset.mem_filter.mp hh).2


theorem cuts {ι : Type} :
  let rk {ι : Type} (s : Finset ι) (key : ι → ℝ) (i : ι) : ℕ :=
    (s.filter (fun j => key j < key i)).card
  ∀ (s : Finset ι) (key : ι → ℝ) (l u : ℝ),
    ∃ t v : ℕ, ∀ i ∈ s,
      (rk s key i < t ↔ key i ≤ l) ∧ (rk s key i < v ↔ key i < u) := by
  intro rk
  intro s key l u
  classical
  refine ⟨(s.filter (fun i => key i ≤ l)).card,(s.filter (fun i => key i < u)).card, ?_⟩
  intro i hi
  exact ⟨rank_cut s key _ (fun _ _ _ _ hij hj => hij.trans hj) hi,
      rank_cut s key _ (fun _ _ _ _ hij hj => hij.trans_lt hj) hi⟩

end AngularRank

namespace PinPierce

theorem pre_mono {ι : Type} [DecidableEq ι] :
  let pre {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => r i < t)
  ∀ (r : ι → ℕ) {s t : Finset ι} {c d : ℕ} (h : s ⊆ t) (hh : c ≤ d),
    pre r s c ⊆ pre r t d := by
  intro pre
  intro r s t c d h hh
  intro i hi; obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hx,hy.trans_le hh⟩


theorem post_mono {ι : Type} [DecidableEq ι] :
  let post {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => t ≤ r i)
  ∀ (r : ι → ℕ) {s t : Finset ι} {c d : ℕ} (h : s ⊆ t) (hh : d ≤ c),
    post r s c ⊆ post r t d := by
  intro post
  intro r s t c d h hh
  intro i hi; obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hx,hh.trans hy⟩


theorem mid_mono {ι : Type} [DecidableEq ι] :
  let mid {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t v : ℕ) := s.filter (fun i => t ≤ r i ∧ r i < v)
  ∀ (r : ι → ℕ) {s t : Finset ι} {a b c d : ℕ} (h : s ⊆ t) (ha : a ≤ c) (hb : d ≤ b),
    mid r s c d ⊆ mid r t a b := by
  intro mid
  intro r s t a b c d h ha hb
  intro i hi; obtain ⟨hx,hl,hr⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hx,ha.trans hl,hr.trans_le hb⟩


/-- An infeasible prefix has a bounded obstruction; pin its last feasible cut. -/

theorem pin_pre {ι : Type} [DecidableEq ι] :
  let pre {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => r i < t)
  let Down {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) := ∀ {s t : Finset ι}, s ⊆ t → P t → P s
  ∀ (r : ι → ℕ) (I : Finset ι) (B d : ℕ) (P : Finset ι → Prop)
    (down : Down P) (sp : ∀ s ⊆ I, ¬P s → ∃ a ⊆ s, a.card ≤ d ∧ ¬P a) (emp : P ∅),
    ∃ T ≤ B, P (pre r I T) ∧ ∃ A ⊆ I, A.card ≤ d ∧
      ∀ S, A ⊆ S → ∀ t ≤ B, P (pre r S t) → t ≤ T := by
  intro pre Down
  intro r I B d P down sp emp
  classical
  by_cases hb : P (pre r I B)
  · exact ⟨B,le_rfl,hb,∅,Finset.empty_subset _,by simp,fun _ _ _ h _ => h⟩
  have ex : ∃ n, ¬ P (pre r I n) := ⟨B,hb⟩
  let n := Nat.find ex
  have hn : ¬ P (pre r I n) := Nat.find_spec ex
  have hpos : 0 < n := by
    by_contra! hn0
    have zero : n = 0 := by omega
    simpa [pre,zero,emp] using hn
  have hB : n ≤ B := Nat.find_min' ex hb
  have hprev : P (pre r I (n-1)) := by
    by_contra h; have h' : n ≤ n - 1 := Nat.find_min' ex h; omega
  obtain ⟨A,ha,hc,hbad⟩ := sp _ (Finset.filter_subset _ _) hn
  refine ⟨n-1,by omega,hprev,A,ha.trans (Finset.filter_subset _ _),hc,?_⟩
  intro S hAS t _ hp
  by_contra! low
  apply hbad
  refine down (fun i hi => Finset.mem_filter.mpr ⟨hAS hi,?_⟩) hp
  have := (Finset.mem_filter.mp (ha hi)).2
  omega


theorem pin_post {ι : Type} [DecidableEq ι] :
  let post {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => t ≤ r i)
  let Down {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) := ∀ {s t : Finset ι}, s ⊆ t → P t → P s
  let Sparse {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) (d : ℕ) := ∀ s, ¬ P s → ∃ a ⊆ s, a.card ≤ d ∧ ¬ P a
  ∀ (r : ι → ℕ) (I : Finset ι) (B d : ℕ) (P : Finset ι → Prop)
    (down : Down P) (sp : Sparse P d) (hb : P (post r I B)),
    ∃ V ≤ B, P (post r I V) ∧ ∃ A ⊆ I, A.card ≤ d ∧
      ∀ S, A ⊆ S → ∀ t, P (post r S t) → V ≤ t := by
  intro post Down Sparse
  intro r I B d P down sp hb
  classical
  let ex : ∃ n, P (post r I n) := ⟨B,hb⟩
  let n := Nat.find ex
  have hn : P (post r I n) := Nat.find_spec ex
  have hB : n ≤ B := Nat.find_min' ex hb
  by_cases hz : n = 0
  · exact ⟨n,hB,hn,∅,Finset.empty_subset _,by simp,fun _ _ _ _ => hz ▸ Nat.zero_le _⟩
  have hprev : ¬ P (post r I (n-1)) := by
    intro h; have h' : n ≤ n - 1 := Nat.find_min' ex h; omega
  obtain ⟨A,ha,hc,hbad⟩ := sp _ hprev
  refine ⟨n,hB,hn,A,ha.trans (Finset.filter_subset _ _),hc,?_⟩
  intro S hAS t hp
  by_contra! low
  apply hbad
  refine down (fun i hi => Finset.mem_filter.mpr ⟨hAS hi,?_⟩) hp
  have := (Finset.mem_filter.mp (ha hi)).2
  omega


/-- If the exceptional labels alone are feasible, a failed Helly triple uses at most two ordinary labels. -/

theorem extra_helly {ι : Type} [DecidableEq ι] :
  let Down {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) := ∀ {s t : Finset ι}, s ⊆ t → P t → P s
  let Sparse {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) (d : ℕ) := ∀ s, ¬ P s → ∃ a ⊆ s, a.card ≤ d ∧ ¬ P a
  ∀ {P : Finset ι → Prop} (down : Down P) (sp : Sparse P 3)
    (s E : Finset ι) (h : ¬ P (s ∪ E)),
    ∃ A ⊆ s, A.card ≤ 3 ∧ (P s → A.card ≤ 2) ∧ ¬ P (A ∪ E) := by
  intro Down Sparse
  intro P down sp s E h
  classical
  obtain ⟨t, ht, hc, hb⟩ := sp _ h
  let A := t \ E
  have At : A ⊆ t := Finset.sdiff_subset
  have As : A ⊆ s := by
    intro i hi
    have := Finset.mem_union.mp (ht (At hi))
    exact this.resolve_right (Finset.mem_sdiff.mp hi).2
  have re : t ⊆ A ∪ E := by
    intro i hi
    by_cases he : i ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,he⟩)
  refine ⟨A,As,(Finset.card_le_card At).trans hc,?_,fun hp => hb (down re hp)⟩
  intro hs
  have ne : A ≠ t := fun eq => hb (down (eq ▸ As) hs)
  have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨At,ne⟩)
  omega


/-- Three-block infeasibility with arbitrarily assigned exceptional labels has a sparse certificate. -/

theorem sparse_masks {ι : Type} [DecidableEq ι] :
  let pre {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => r i < t)
  let post {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => t ≤ r i)
  let mid {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t v : ℕ) := s.filter (fun i => t ≤ r i ∧ r i < v)
  let Down {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) := ∀ {s t : Finset ι}, s ⊆ t → P t → P s
  let Sparse {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) (d : ℕ) := ∀ s, ¬ P s → ∃ a ⊆ s, a.card ≤ d ∧ ¬ P a
  let Mask {ι : Type} [DecidableEq ι] (r : ι → ℕ) (P : Finset ι → Prop) (W E s : Finset ι) (t v : ℕ) : Prop :=
    P (pre r s t ∪ E) ∧ P (mid r s t v ∪ (W \ E)) ∧ P (post r s v)
  let Triple {ι : Type} [DecidableEq ι] (r : ι → ℕ) (P : Finset ι → Prop) (B : ℕ) (W s : Finset ι) : Prop :=
    ∃ E ⊆ W, ∃ t ≤ B, ∃ v, Mask r P W E s t v
  ∀ (r : ι → ℕ) (P : Finset ι → Prop) (down : Down P) (emp : P ∅)
    (sp : Sparse P 3) (B : ℕ) (W I : Finset ι) (bound : ∀ i ∈ I, r i < B)
    (bad : ¬ Triple r P B W I),
    ∃ S ⊆ I, S.card ≤ 4 + 5 * 2 ^ W.card ∧ ¬ Triple r P B W S := by
  intro pre post mid Down Sparse Mask Triple
  intro r P down emp sp B W I bound bad
  classical
  obtain ⟨T0,hT0,good0,A0,hA0,cA0,pA0⟩ :=
    pin_pre r I B 3 P down (fun s _ => sp s) emp
  have endI : post r I B = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_le_of_gt (bound i (Finset.mem_filter.mp hi).1)) (Finset.mem_filter.mp hi).2
  obtain ⟨V,_,goodV,Z,hZ,cZ,pZ⟩ := pin_post r I B 3 P down sp (show P (post r I B) by rw [endI]; exact emp)
  let I0 := pre r I T0
  have I0I : I0 ⊆ I := Finset.filter_subset _ _
  have per (E : Finset ι) (hE : E ⊆ W) : ∃ A ⊆ I, A.card ≤ (if E = ∅ then 3 else 5) ∧
      ∀ S, A0 ⊆ S → Z ⊆ S → A ⊆ S → ∀ t ≤ B, ∀ v, ¬ Mask r P W E S t v := by
    by_cases isE : P E
    · let Q := fun (s : Finset ι) => P (s ∪ E)
      have Qd : Down Q := fun h => down (Finset.union_subset_union_left h)
      have Qs (s : Finset ι) (hs : s ⊆ I0) (hn : ¬ Q s) :
          ∃ a ⊆ s, a.card ≤ 2 ∧ ¬ Q a := by
        obtain ⟨a,ha,_,h2,hb⟩ := extra_helly down sp s E hn
        exact ⟨a,ha,h2 (down hs good0),hb⟩
      have Qe : Q ∅ := by simpa [Q] using isE
      have pins : ∃ T ≤ T0, Q (pre r I0 T) ∧ ∃ X ⊆ I0,
          X.card ≤ (if E = ∅ then 0 else 2) ∧
          ∀ S, X ⊆ S → ∀ t ≤ T0, Q (pre r S t) → t ≤ T := by
        by_cases he : E = ∅
        · have gc : Q (pre r I0 T0) := by
            unfold Q; rw [he,Finset.union_empty]; exact down (Finset.filter_subset _ _) good0
          exact ⟨T0,le_rfl,gc,∅,Finset.empty_subset _,by simp,fun _ _ _ h _ => h⟩
        · simpa only [if_neg he] using pin_pre r I0 T0 2 Q Qd Qs Qe
      obtain ⟨T,hT,goodT,X,hX,cX,pX⟩ := pins
      have preEq : pre r I0 T = pre r I T := by
        ext i; simp only [I0,pre,Finset.mem_filter]; constructor
        · rintro ⟨⟨h,_⟩,k⟩; exact ⟨h,k⟩
        · rintro ⟨h,k⟩; exact ⟨⟨h,k.trans_le hT⟩,k⟩
      have gT : P (pre r I T ∪ E) := by simpa only [Q,preEq] using goodT
      have bm : ¬ P (mid r I T V ∪ (W \ E)) := fun h => bad
        ⟨E,hE,T,hT.trans hT0,V,gT,h,goodV⟩
      obtain ⟨Y,hY,cY,_,bY⟩ := extra_helly down sp _ _ bm
      refine ⟨X ∪ Y,Finset.union_subset (hX.trans I0I) (hY.trans (Finset.filter_subset _ _)),?_,?_⟩
      · have := Finset.card_union_le X Y; split_ifs at cX ⊢ <;> omega
      intro S hA hZS hXY t ht v hm
      have t0 : t ≤ T0 := pA0 _ hA _ ht (down Finset.subset_union_left hm.1)
      have ltT : t ≤ T := pX _ (Finset.subset_union_left.trans hXY) _ t0 hm.1
      have gtV : V ≤ v := pZ _ hZS _ hm.2.2
      apply bY
      apply down (Finset.union_subset_union_left ?_) hm.2.1
      intro i hi
      obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp (hY hi)
      exact Finset.mem_filter.mpr ⟨hXY (Finset.mem_union_right _ hi),ltT.trans hl,hr.trans_le gtV⟩
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      intro S _ _ _ t _ v hm; exact isE (down Finset.subset_union_right hm.1)
  let J := W.powerset
  have hp (E : J) := per E.val (Finset.mem_powerset.mp E.prop)
  choose A sub sz block using hp
  let sets := (Finset.univ : Finset J).biUnion A
  let S := (A0 ∪ Z) ∪ sets
  have inc (i : J) : A i ⊆ sets := Finset.subset_biUnion_of_mem A (Finset.mem_univ i)
  have su : sets ⊆ I := by
    intro i hi; obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hi; exact sub e he
  let j0 : J := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let others := (Finset.univ : Finset J).erase j0
  have eqs (e : J) (he : e ∈ others) : e.val ≠ ∅ :=
    fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
  have size : sets.card + 2 ≤ 5 * 2 ^ W.card := calc
    sets.card + 2 ≤ (∑ e : J, (A e).card) + 2 := Nat.add_le_add_right Finset.card_biUnion_le 2
    _ = (∑ e ∈ others, (A e).card) + ((A j0).card + 2) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j0)]; simp [others,Nat.add_assoc]
    _ ≤ (∑ _e ∈ others, 5) + 5 := by
      apply Nat.add_le_add
      · exact Finset.sum_le_sum (fun e he => by simpa [eqs e he] using sz e)
      · have := sz j0; simpa [j0] using this
    _ = 5 * 2 ^ W.card := by
      have hh := Finset.card_erase_add_one (Finset.mem_univ j0)
      have hh' : others.card + 1 = 2^W.card := by simpa [others,J] using hh
      simp only [Finset.sum_const,Nat.nsmul_eq_mul]; omega
  refine ⟨S,Finset.union_subset (Finset.union_subset hA0 hZ) su,?_,?_⟩
  · have ha := Finset.card_union_le A0 Z
    have hb := Finset.card_union_le (A0 ∪ Z) sets
    dsimp [S]; omega
  · rintro ⟨E,hE,t,ht,v,ok⟩
    let j : J := ⟨E,Finset.mem_powerset.mpr hE⟩
    exact block j S (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)
      ((inc j).trans Finset.subset_union_right) t ht v ok

end PinPierce

namespace MaskedAngle
open PinPierce AngularRank CircularAngle

/-- The two ends of the linear angular order use the same local piercing point. -/

theorem angle_template {ι X : Type} [DecidableEq ι] :
  let key (a b : ℝ) : ℝ := Real.arctan (b/a) + if 0 < a then 0 else Real.pi
  let rk {ι : Type} (s : Finset ι) (key : ι → ℝ) (i : ι) : ℕ :=
    (s.filter (fun j => key j < key i)).card
  let feasible {ι X : Type} (K : ι → Set X) (s : Finset ι) : Prop := ∃ x, ∀ i ∈ s, x ∈ K i
  let pre {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => r i < t)
  let post {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => t ≤ r i)
  let mid {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t v : ℕ) := s.filter (fun i => t ≤ r i ∧ r i < v)
  let Mask {ι : Type} [DecidableEq ι] (r : ι → ℕ) (P : Finset ι → Prop) (W E s : Finset ι) (t v : ℕ) : Prop :=
    P (pre r s t ∪ E) ∧ P (mid r s t v ∪ (W \ E)) ∧ P (post r s v)
  let Triple {ι : Type} [DecidableEq ι] (r : ι → ℕ) (P : Finset ι → Prop) (B : ℕ) (W s : Finset ι) : Prop :=
    ∃ E ⊆ W, ∃ t ≤ B, ∃ v, Mask r P W E s t v
  ∀ (I W s : Finset ι) (hs : s ⊆ I) (K : ι → Set X) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, a i ≠ 0) (x y : X) (p q : ℝ) (hq : 0 < q)
    (hz : ∀ i ∈ s, a i*p+b i*q ≠ 0)
    (paired : ∀ i ∈ W, x ∈ K i ∨ y ∈ K i)
    (signRule : ∀ i ∈ s, (0 < a i*p+b i*q → x ∈ K i) ∧ (a i*p+b i*q < 0 → y ∈ K i)),
    Triple (rk I (fun i => key (a i) (b i))) (feasible K) (I.card+1) W s := by
  intro key rk feasible pre post mid Mask Triple
  intro I W s hs K a b ha x y p q hq hz paired signRule
  classical
  let w := fun i => key (a i) (b i)
  let l := Real.arctan (-p/q)
  let u := Real.pi + l
  let T := (I.filter (fun i => w i ≤ l)).card
  let V := (I.filter (fun i => w i < u)).card
  have low (i) (hi : i ∈ I) : rk I w i < T ↔ w i ≤ l :=
    rank_cut I w _ (fun _ _ _ _ hij hj => hij.trans hj) hi
  have up (i) (hi : i ∈ I) : rk I w i < V ↔ w i < u :=
    rank_cut I w _ (fun _ _ _ _ hij hj => hij.trans_lt hj) hi
  let E := W.filter (fun i => y ∈ K i)
  have tb : T ≤ I.card := Finset.card_filter_le _ _
  refine ⟨E,Finset.filter_subset _ _,T,by omega,V,⟨y,?_⟩,⟨x,?_⟩,y,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hn | he
    · obtain ⟨his,hit⟩ := Finset.mem_filter.mp hn
      apply (signRule i his).2
      apply lt_of_le_of_ne _ (hz i his)
      apply le_of_not_gt
      intro h
      exact (not_lt_of_ge ((low i (hs his)).mp hit))
        ((sign_slice p q hq (a i) (b i) (ha i (hs his)) (hz i his)).mp h).1
    · exact (Finset.mem_filter.mp he).2
  · intro i hi
    rcases Finset.mem_union.mp hi with hn | he
    · obtain ⟨his,hge,hlt⟩ := Finset.mem_filter.mp hn
      apply (signRule i his).1
      apply (sign_slice p q hq (a i) (b i) (ha i (hs his)) (hz i his)).2
      exact ⟨lt_of_not_ge (fun hh => (not_lt_of_ge hge) ((low i (hs his)).mpr hh)),
        (up i (hs his)).mp hlt⟩
    · obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp he
      exact (paired i hw).resolve_right (fun hy => hn (Finset.mem_filter.mpr ⟨hw,hy⟩))
  · intro i hi
    obtain ⟨his,hit⟩ := Finset.mem_filter.mp hi
    apply (signRule i his).2
    apply lt_of_le_of_ne _ (hz i his)
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hit) ((up i (hs his)).mpr
      ((sign_slice p q hq (a i) (b i) (ha i (hs his)) (hz i his)).mp h).2)


theorem template_pierces {ι X : Type} [DecidableEq ι] :
  let feasible {ι X : Type} (K : ι → Set X) (s : Finset ι) : Prop := ∃ x, ∀ i ∈ s, x ∈ K i
  let pre {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => r i < t)
  let post {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t : ℕ) := s.filter (fun i => t ≤ r i)
  let mid {ι : Type} [DecidableEq ι] (r : ι → ℕ) (s : Finset ι) (t v : ℕ) := s.filter (fun i => t ≤ r i ∧ r i < v)
  let Mask {ι : Type} [DecidableEq ι] (r : ι → ℕ) (P : Finset ι → Prop) (W E s : Finset ι) (t v : ℕ) : Prop :=
    P (pre r s t ∪ E) ∧ P (mid r s t v ∪ (W \ E)) ∧ P (post r s v)
  let Triple {ι : Type} [DecidableEq ι] (r : ι → ℕ) (P : Finset ι → Prop) (B : ℕ) (W s : Finset ι) : Prop :=
    ∃ E ⊆ W, ∃ t ≤ B, ∃ v, Mask r P W E s t v
  ∀ {r : ι → ℕ} {B : ℕ} {I W : Finset ι} {K : ι → Set X}
    (h : Triple r (feasible K) B W I),
    ∃ x y z : X, ∀ i ∈ I ∪ W, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
  intro feasible pre post mid Mask Triple
  intro r B I W K h
  obtain ⟨E,hE,t,_,v,⟨x,hx⟩,⟨y,hy⟩,z,hz⟩ := h
  refine ⟨x,y,z,?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with hI | hW
  · by_cases ht : r i < t
    · exact Or.inl (hx i (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI,ht⟩)))
    · by_cases hv : r i < v
      · exact Or.inr (Or.inl (hy i (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hI,le_of_not_gt ht,hv⟩))))
      · exact Or.inr (Or.inr (hz i (Finset.mem_filter.mpr ⟨hI,le_of_not_gt hv⟩)))
  · by_cases he : i ∈ E
    · exact Or.inl (hx i (Finset.mem_union_right _ he))
    · exact Or.inr (Or.inl (hy i (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hW,he⟩))))


theorem oriented {ι X : Type} [DecidableEq ι] :
  let feasible {ι X : Type} (K : ι → Set X) (s : Finset ι) : Prop := ∃ x, ∀ i ∈ s, x ∈ K i
  let Sparse {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) (d : ℕ) := ∀ s, ¬ P s → ∃ a ⊆ s, a.card ≤ d ∧ ¬ P a
  ∀ [Nonempty X] (I W : Finset ι) (K : ι → Set X) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, a i ≠ 0)
    (helly : Sparse (feasible K) 3)
    (localPair : ∀ s ⊆ I, s.card ≤ 4+5*2^W.card → ∃ (x y : X) (p q : ℝ), 0 < q ∧
      (∀ i ∈ s, a i*p+b i*q ≠ 0) ∧ (∀ i∈W, x∈K i ∨ y∈K i) ∧
      ∀ i ∈ s, (0 < a i*p+b i*q → x ∈ K i) ∧ (a i*p+b i*q < 0 → y ∈ K i)),
    ∃ x y z : X, ∀ i ∈ I ∪ W, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
  intro feasible Sparse
  intro inst_0 I W K a b ha helly localPair
  let key (a b : ℝ) : ℝ := Real.arctan (b/a) + if 0 < a then 0 else Real.pi
  let rk {ι : Type} (s : Finset ι) (key : ι → ℝ) (i : ι) : ℕ :=
    (s.filter (fun j => key j < key i)).card
  let Down {ι : Type} [DecidableEq ι] (P : Finset ι → Prop) := ∀ {s t : Finset ι}, s ⊆ t → P t → P s
  classical
  let r := rk I (fun i => key (a i) (b i))
  apply template_pierces (r := r) (B := I.card+1)
  by_contra h
  have down : Down (feasible K) := fun hst ⟨x,hx⟩ => ⟨x,fun i hi => hx i (hst hi)⟩
  have emp : feasible K ∅ := ⟨Classical.choice inferInstance,by simp⟩
  have bd (i) (_ : i ∈ I) : r i < I.card+1 := Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  obtain ⟨s,hs,hc,hb⟩ := sparse_masks r _ down emp helly _ W I bd h
  obtain ⟨x,y,p,q,hq,hz,he,hr⟩ := localPair s hs hc
  exact hb (angle_template I W s hs K a b ha x y p q hq hz he hr)

end MaskedAngle

namespace MaskedChart
open MaskedAngle

/-- Choose a single angular chart transverse to all the finitely many normals and local directions. -/

theorem finite_chart {ι X : Type} [DecidableEq ι] [Nonempty X] :
  let feasible {ι X : Type} (K : ι → Set X) (s : Finset ι) : Prop := ∃ x, ∀ i ∈ s, x ∈ K i
  ∀ (I W : Finset ι) (K : ι → Set X) (u v : ι → ℝ)
    (huv : ∀ i ∈ I, u i ≠ 0 ∨ v i ≠ 0)
    (helly : ∀ s : Finset ι, ¬ feasible K s → ∃ t ⊆ s, t.card ≤ 3 ∧ ¬ feasible K t)
    (localPair : ∀ s ⊆ I, s.card ≤ 4+5*2^W.card → ∃ (x y : X) (d e : ℝ), (d ≠ 0 ∨ e ≠ 0) ∧
      (∀ i ∈ s, u i*d+v i*e ≠ 0) ∧ (∀ i∈W, x∈K i ∨ y∈K i) ∧
      ∀ i ∈ s, (0 < u i*d+v i*e → x ∈ K i) ∧ (u i*d+v i*e < 0 → y ∈ K i)),
    ∃ x y z : X, ∀ i ∈ I ∪ W, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
  intro feasible
  intro I W K u v huv helly localPair
  classical
  let J := I.powerset.filter (fun s => s.card ≤ 4+5*2^W.card)
  have good (s : J) := localPair s.val (Finset.mem_powerset.mp (Finset.mem_filter.mp s.prop).1)
    (Finset.mem_filter.mp s.prop).2
  choose x y d e hh hn he hr using good
  obtain ⟨c,hc⟩ := (I.image (fun i => -(u i)/v i) ∪ (Finset.univ : Finset J).image
    (fun s => e s / d s)).exists_notMem
  have hA (i) (hi : i ∈ I) : u i+c*v i ≠ 0 := by
    intro eq
    by_cases hz : v i = 0
    · have hn := (huv i hi).resolve_right (not_not.mpr hz)
      simp [hz] at eq
      contradiction
    · have heq : c = -u i / v i := (eq_div_iff hz).mpr (by linarith)
      exact hc (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,heq.symm⟩))
  apply MaskedAngle.oriented I W K (fun i => u i+c*v i) v hA helly
  intro s hs h9
  let j : J := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,h9⟩⟩
  have hq : e j-c*d j ≠ 0 := by
    intro eq
    by_cases hz : d j = 0
    · have hn := (hh j).resolve_left (not_not.mpr hz)
      simp [hz] at eq
      contradiction
    · have heq : c = e j / d j := (eq_div_iff hz).mpr (by linarith)
      exact hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,heq.symm⟩))
  have heq (i : ι) : (u i+c*v i)*d j+v i*(e j-c*d j) = u i*d j+v i*e j := by ring
  rcases lt_or_gt_of_ne hq with hnq | hpq
  · refine ⟨y j,x j,-d j,-(e j-c*d j), by linarith, ?_, (fun i hi => (he j i hi).symm), ?_⟩
    · intro i hi
      simp only [mul_neg, ← neg_add, heq, neg_ne_zero]
      exact hn j i hi
    · intro i hi
      simp only [mul_neg, ← neg_add, heq, Left.neg_pos_iff, Left.neg_neg_iff]
      exact ⟨(hr j i hi).2, (hr j i hi).1⟩
  · refine ⟨x j,y j,d j,e j-c*d j,hpq, ?_, he j, ?_⟩
    · intro i hi
      rw [heq]
      exact hn j i hi
    · intro i hi
      rw [heq]
      exact hr j i hi

end MaskedChart

namespace CompactPartner
open MaskedChart

theorem coordinate :
  let axis (i : Fin 2) : (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.single i 1
  ∀ (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (x : (EuclideanSpace ℝ (Fin 2))),
    f x = f (axis 0)*x 0+f (axis 1)*x 1 := by
  intro axis
  intro f x
  have hx : x 0 • axis 0 + x 1 • axis 1 = x := by
    ext i
    fin_cases i <;> simp [axis, PiLp.single_apply]
  conv_lhs => rw [← hx]
  simp [mul_comm]


/-- Four-label directional certificates yield three global piercing points, allowing up to two untagged labels under the 98-test budget. -/

theorem tagged_cover :
  let Tagged {ι : Type} (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (i : ι) (D : Finset ι) (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∀ x y : (EuclideanSpace ℝ (Fin 2)), (∀ a∈D, x∈K a ∨ y∈K a) →
      (x∈K i ∧ f y < f x) ∨ (y∈K i ∧ f x < f y)
  ∀ {ι : Type} [DecidableEq ι] (I W : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (cv : ∀ i, Convex ℝ (K i)) (c : ℕ)
    (tag : ∀ i∈I, ∃ D ⊆ I ∪ W, D.card ≤ c ∧ ∃ f, Tagged K i D f)
    (loc : ∀ s ⊆ I ∪ W, s.card ≤ c*(4+5*2^W.card)+W.card →
      ∃ x y : (EuclideanSpace ℝ (Fin 2)), ∀ i∈s, x∈K i ∨ y∈K i),
    ∃ x y z : (EuclideanSpace ℝ (Fin 2)), ∀ i ∈ I ∪ W, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
  intro Tagged
  intro ι inst_11 I W K cv c tag loc
  let feasible {ι X : Type} (K : ι → Set X) (s : Finset ι) : Prop := ∃ x, ∀ i ∈ s, x ∈ K i
  let axis (i : Fin 2) : (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.single i 1
  classical
  have tags (i) : ∃ (D : Finset ι) (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), i ∈ I →
      D ⊆ I ∪ W ∧ D.card ≤ c ∧ Tagged K i D f := by
    by_cases h : i ∈ I
    · obtain ⟨D,hi,hc,f,ht⟩ := tag i h; exact ⟨D,f,fun _ => ⟨hi,hc,ht⟩⟩
    · exact ⟨∅,0,fun hi => (h hi).elim⟩
  choose D f cert using tags
  let a := fun i => f i (axis 0)
  let b := fun i => f i (axis 1)
  have coord (i : ι) (x : (EuclideanSpace ℝ (Fin 2))) : f i x = a i*x 0+b i*x 1 := coordinate _ _
  have hslope (i : ι) (hi : i ∈ I) : a i ≠ 0 ∨ b i ≠ 0 := by
    by_contra! hh
    have bd : c ≤ c*(4+5*2^W.card)+W.card := by
      have := Nat.mul_le_mul_left c (show 1 ≤ 4+5*2^W.card by omega); simpa using this.trans (Nat.le_add_right _ _)
    obtain ⟨x,y,h⟩ := loc _ (cert i hi).1 ((cert i hi).2.1.trans bd)
    rcases (cert i hi).2.2 x y h with ⟨_,bad⟩ | ⟨_,bad⟩ <;> simp [coord,hh.1,hh.2] at bad
  have helly (s : Finset ι) (h : ¬ feasible K s) :
      ∃ t ⊆ s, t.card ≤ 3 ∧ ¬ feasible K t := by
    by_contra! hh
    apply h
    have hne : (⋂ i∈s, K i).Nonempty := by
      apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => cv i)
      intro t ht hc
      obtain ⟨x,hx⟩ := hh t ht (by simpa using hc)
      exact ⟨x, by simpa only [Set.mem_iInter] using hx⟩
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,by simpa only [Set.mem_iInter] using hx⟩
  apply MaskedChart.finite_chart I W K a b hslope helly
  ·
    intro s hsI hs
    let U := s.biUnion D
    have subU : U ⊆ I ∪ W := by
      intro i hi; obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp hi; exact (cert k (hsI hk)).1 h
    have cnt : U.card ≤ s.card*c := calc
      U.card ≤ ∑ i ∈ s, (D i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum (fun i hi => (cert i (hsI hi)).2.1)
      _ = _ := by simp
    obtain ⟨x,y,hxy⟩ := loc (U ∪ W) (Finset.union_subset subU Finset.subset_union_right) (by
      have := Finset.card_union_le U W
      have hh := Nat.mul_le_mul_right c hs
      rw [Nat.mul_comm c]; omega)
    have exW (i) (hi : i ∈ W) := hxy i (Finset.mem_union_right _ hi)
    rcases s.eq_empty_or_nonempty with he | hn
    · subst s; exact ⟨x,y,1,0,Or.inl one_ne_zero,by simp,exW,by simp⟩
    let dx := x 0-y 0
    let dy := x 1-y 1
    have diff (i) : a i*dx+b i*dy=f i x-f i y := by rw [coord,coord]; dsimp [dx,dy]; ring
    have ord (i) (hi : i ∈ s) := (cert i (hsI hi)).2.2 x y (fun k hk =>
      hxy k (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hk⟩)))
    have nz (i) (hi : i∈s) : a i*dx+b i*dy ≠ 0 := by
      rw [diff]
      rcases ord i hi with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
    refine ⟨x,y,dx,dy, ?_, nz, exW, ?_⟩
    · obtain ⟨i,hi⟩ := hn
      by_contra! hz
      have := nz i hi
      simp [hz.1,hz.2] at this
    · intro i hi
      rw [diff]
      rcases ord i hi with ⟨hx,hh⟩ | ⟨hy,hh⟩
      · exact ⟨fun _ => hx, fun h => by linarith⟩
      · exact ⟨fun h => by linarith, fun _ => hy⟩


/-- Two sets sharing a disjoint neighbor must use the same local endpoint. Their intersection is a virtual partner. -/

theorem star_tag :
  let Tagged {ι : Type} (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (i : ι) (D : Finset ι) (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∀ x y : (EuclideanSpace ℝ (Fin 2)), (∀ a∈D, x∈K a ∨ y∈K a) →
      (x∈K i ∧ f y < f x) ∨ (y∈K i ∧ f x < f y)
  ∀ {ι : Type} [DecidableEq ι] (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (i A B T : ι)
    (cp : ∀ j, IsCompact (K j)) (cv : ∀ j, Convex ℝ (K j))
    (hA : Disjoint (K T) (K A)) (hB : Disjoint (K T) (K B))
    (hI : Disjoint (K i) (K A ∩ K B)),
    ∃ f, Tagged K i {i,A,B,T} f := by
  intro Tagged
  intro ι inst_11 K i A B T cp cv hA hB hI
  classical
  obtain ⟨f,u,v,lo,gap,hi⟩ := geometric_hahn_banach_compact_closed
    ((cv A).inter (cv B)) ((cp A).inter_right (cp B).isClosed) (cv i) (cp i).isClosed hI.symm
  refine ⟨f,?_⟩
  intro x y h
  have ht := h T (by simp)
  have ha := h A (by simp)
  have hb := h B (by simp)
  have hx := h i (by simp)
  rcases ht with ht|ht
  · have a := ha.resolve_left (Set.disjoint_left.mp hA ht)
    have b := hb.resolve_left (Set.disjoint_left.mp hB ht)
    have hAB : y ∈ K A ∩ K B := ⟨a,b⟩
    have hv := hx.resolve_right (fun k => Set.disjoint_left.mp hI k hAB)
    exact Or.inl ⟨hv,(lo y hAB).trans (gap.trans (hi x hv))⟩
  · have a := ha.resolve_right (Set.disjoint_left.mp hA ht)
    have b := hb.resolve_right (Set.disjoint_left.mp hB ht)
    have hAB : x ∈ K A ∩ K B := ⟨a,b⟩
    have hv := hx.resolve_left (fun k => Set.disjoint_left.mp hI k hAB)
    exact Or.inr ⟨hv,(lo x hAB).trans (gap.trans (hi y hv))⟩

end CompactPartner

namespace HammingHelly

theorem flip_diff {ι : Type} [DecidableEq ι] :
  let diff {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Bool) : Finset ι := s.filter (fun i => f i ≠ g i)
  let flip {ι : Type} [DecidableEq ι] (f : ι → Bool) (i : ι) (j : ι) : Bool := if j = i then !(f j) else f j
  ∀ {s : Finset ι} {f g : ι → Bool} {i : ι} (hi : i ∈ diff s f g),
    diff s (flip f i) g = (diff s f g).erase i := by
  intro diff flip
  intro s f g i hi
  ext j
  simp only [diff, Finset.mem_filter,Finset.mem_erase]
  by_cases hj : j = i
  · subst j
    have ne := (Finset.mem_filter.mp hi).2
    have eq : (!(f i)) = g i := by cases hf:f i <;> cases hg:g i <;> simp_all
    simp [flip,eq]
  · simp [flip,hj]


/-- A depth-k branching argument bounds the witness to failure within Hamming radius k. -/

theorem sparse {ι : Type} [DecidableEq ι] :
  let diff {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Bool) : Finset ι := s.filter (fun i => f i ≠ g i)
  let cap (h k : ℕ) : ℕ := Nat.rec h (fun _ t => h + h * t) k
  let Close {ι : Type} [DecidableEq ι] (P : Finset ι → (ι → Bool) → Prop) (s : Finset ι) (f : ι → Bool) (k : ℕ) : Prop :=
    ∃ g, P s g ∧ (diff s f g).card ≤ k
  ∀ {P : Finset ι → (ι → Bool) → Prop}
    (down : ∀ {s t : Finset ι} {f}, s ⊆ t → P t f → P s f)
    (cong : ∀ {s : Finset ι} {f g : ι → Bool}, (∀ i∈s, f i = g i) → P s f → P s g)
    (h : ℕ) (small : ∀ s f, ¬ P s f → ∃ t ⊆ s, t.card ≤ h ∧ ¬ P t f)
    (k : ℕ) (s : Finset ι) (f : ι → Bool) (bad : ¬Close P s f k),
    ∃ t ⊆ s, t.card ≤ cap h k ∧ ¬ Close P t f k := by
  intro diff cap Close
  intro P down cong h small k s f bad
  let flip {ι : Type} [DecidableEq ι] (f : ι → Bool) (i : ι) (j : ι) : Bool := if j = i then !(f j) else f j
  classical
  induction k generalizing s f with
  | zero =>
    have bf : ¬ P s f := fun good => bad ⟨f,good,by simp [diff]⟩
    obtain ⟨w,ws,cw,bw⟩ := small _ _ bf
    refine ⟨w,ws,cw,?_⟩
    rintro ⟨g,good,hd⟩
    have he : diff w f g = ∅ := Finset.card_eq_zero.mp (by omega)
    apply bw
    apply cong _ good
    intro i hi
    by_contra ng
    have : i ∈ diff w f g := Finset.mem_filter.mpr ⟨hi,Ne.symm ng⟩
    simpa [he] using this
  | succ k ih =>
    have bf : ¬ P s f := fun good => bad ⟨f,good,by simp [diff]⟩
    obtain ⟨w,ws,cw,bw⟩ := small _ _ bf
    have vs (i : w) : ¬ Close P s (flip f i.val) k := by
      rintro ⟨g,good,hd⟩
      apply bad; refine ⟨g,good,?_⟩
      have sub : diff s f g ⊆ insert i.val (diff s (flip f i.val) g) := by
        intro j hj
        by_cases eq : j = i.val
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,by simpa [flip,eq] using (Finset.mem_filter.mp hj).2⟩))
      have c₁ := Finset.card_le_card sub
      have c₂ := Finset.card_insert_le i.val (diff s (flip f i.val) g)
      omega
    have recur (i : w) : ∃ t ⊆ s, t.card ≤ cap h k ∧ ¬ Close P t (flip f i.val) k := by
      exact ih _ _ (vs i)
    choose T sub size block using recur
    let U := (Finset.univ : Finset w).biUnion T
    let Z := w ∪ U
    have top : U.card ≤ w.card * cap h k := calc
      U.card ≤ ∑ i : w, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : w, cap h k := Finset.sum_le_sum (fun i _ => size i)
      _ = _ := by simp
    have Usub : U ⊆ s := by intro i hi; obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi; exact sub j hj
    refine ⟨Z,Finset.union_subset ws Usub,?_,?_⟩
    · have hZ := Finset.card_union_le w U
      exact hZ.trans (Nat.add_le_add cw (top.trans (Nat.mul_le_mul_right _ cw)))
    rintro ⟨g,good,cg⟩
    have ex : ∃ i∈w, f i ≠ g i := by
      by_contra! same; exact bw (cong (fun i hi => (same i hi).symm) (down Finset.subset_union_left good))
    obtain ⟨i,hi,ne⟩ := ex
    let j : w := ⟨i,hi⟩
    have TiZ : T j ⊆ Z := (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)).trans Finset.subset_union_right
    have di : i ∈ diff Z f g := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi,ne⟩
    apply block j
    refine ⟨g,down TiZ good,?_⟩
    have c := Finset.card_le_card (Finset.filter_subset_filter (fun l => flip f i l ≠ g l) TiZ)
    change (diff (T j) (flip f i) g).card ≤ (diff Z (flip f i) g).card at c
    have flipZ : diff Z (flip f i) g = (diff Z f g).erase i := flip_diff di
    rw [flipZ] at c
    have := Finset.card_erase_add_one di
    change (diff (T j) (flip f i) g).card ≤ k
    omega


/-- Extend a feasible coloring one label at a time: its two possible colors cost 39 labels apiece. -/

theorem local_two {ι : Type} [DecidableEq ι] :
  let diff {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Bool) : Finset ι := s.filter (fun i => f i ≠ g i)
  ∀ {P : Finset ι → (ι → Bool) → Prop}
    (down : ∀ {s t : Finset ι} {f}, s ⊆ t → P t f → P s f)
    (cong : ∀ {s : Finset ι} {f g : ι → Bool}, (∀ i∈s, f i = g i) → P s f → P s g)
    (sp : ∀ s f, ¬ P s f → ∃ t ⊆ s, t.card ≤ 3 ∧ ¬ P t f)
    (rigid : ∀ {s t : Finset ι} {f g}, P s f → P t g → (diff (s ∩ t) f g).card ≤ 2)
    (I : Finset ι) (localOK : ∀ s ⊆ I, s.card ≤ 78 → ∃ f, P s f),
    ∃ f, P I f := by
  intro diff
  intro P down cong sp rigid I localOK
  let cap (h k : ℕ) : ℕ := Nat.rec h (fun _ t => h + h * t) k
  let Close {ι : Type} [DecidableEq ι] (P : Finset ι → (ι → Bool) → Prop) (s : Finset ι) (f : ι → Bool) (k : ℕ) : Prop :=
    ∃ g, P s g ∧ (diff s f g).card ≤ k
  classical
  induction I using Finset.induction_on with
  | empty => exact localOK _ (Finset.Subset.rfl) (by simp)
  | @insert a s ha ih =>
    obtain ⟨f,hf⟩ := ih (fun t ht => localOK t (ht.trans (Finset.subset_insert _ _)))
    by_contra! hbad
    let fb (b : Bool) := Function.update f a b
    have zero (b : Bool) : ¬ Close P (insert a s) (fb b) 2 := fun ⟨g,good,_⟩ => hbad g good
    have small (b : Bool) := sparse (P := P) down cong 3 sp 2 (insert a s) (fb b) (zero b)
    choose T sub size block using small
    let U := T false ∪ T true
    have cu : U.card ≤ 78 := by
      have := Finset.card_union_le (T false) (T true)
      have c0 := size false; have c1 := size true
      change (T false).card ≤ 39 at c0
      change (T true).card ≤ 39 at c1
      dsimp [U]; omega
    obtain ⟨g,hg⟩ := localOK U (Finset.union_subset (sub _) (sub _)) cu
    let b := g a
    have inc : T b ⊆ U := by cases hb:b <;> simp [U]
    have hb := rigid hf (down inc hg)
    have eq : diff (T b) (fb b) g = diff (s ∩ T b) f g := by
      ext i
      simp only [diff,Finset.mem_filter,Finset.mem_inter]
      by_cases hi : i = a
      · subst i; simp [fb,b,ha]
      · have mem (h : i ∈ T b) : i ∈ s := (Finset.mem_insert.mp ((sub b) h)).resolve_left hi
        simp [fb,Function.update_of_ne hi]
        tauto
    exact block b ⟨g,down inc hg,(show (diff (T b) (fb b) g).card ≤ 2 by rw [eq]; exact hb)⟩


/-- If no pair can be served on both anchors, two feasible colorings differ in at most two places. -/

theorem two_anchors {ι X Y : Type} [DecidableEq ι] :
  let Common {ι : Type} {Z : Type} (A : ι → Set Z) (s : Finset ι) := ∃ x, ∀ i∈s, x∈A i
  ∀ (A : ι → Set X) (B : ι → Set Y)
    (helA : ∀ s, ¬Common A s → ∃ t ⊆ s, t.card ≤ 3 ∧ ¬Common A t)
    (helB : ∀ s, ¬Common B s → ∃ t ⊆ s, t.card ≤ 3 ∧ ¬Common B t)
    (exclusive : ∀ i j, i ≠ j → ∀ x∈A i, x∈A j → ∀ y∈B i, y∉B j)
    (I : Finset ι) (loc : ∀ s ⊆ I, s.card ≤ 78 → ∃ x y, ∀ i∈s, x∈A i ∨ y∈B i),
    ∃ x y, ∀ i∈I, x∈A i ∨ y∈B i := by
  intro Common
  intro A B helA helB exclusive I loc
  let diff {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Bool) : Finset ι := s.filter (fun i => f i ≠ g i)
  let Assigned {ι X Y : Type} (A : ι → Set X) (B : ι → Set Y) (s : Finset ι) (f : ι → Bool) : Prop :=
    ∃ (x : X) (y : Y), ∀ i∈s, if f i then x∈A i else y∈B i
  classical
  have sp (s : Finset ι) (f : ι → Bool) (bad : ¬ Assigned A B s f) :
      ∃ t ⊆ s, t.card ≤ 3 ∧ ¬ Assigned A B t f := by
    let L := s.filter (fun i => f i = true)
    let R := s.filter (fun i => f i = false)
    by_cases hL : Common A L
    · have hR : ¬ Common B R := by
        rintro ⟨y,hy⟩; obtain ⟨x,hx⟩ := hL
        apply bad; refine ⟨x,y,?_⟩
        intro i hi; cases hh:f i with
        | true => simpa [hh] using hx i (Finset.mem_filter.mpr ⟨hi,hh⟩)
        | false => simpa [hh] using hy i (Finset.mem_filter.mpr ⟨hi,hh⟩)
      obtain ⟨t,ht,sz,bt⟩ := helB _ hR
      refine ⟨t,ht.trans (Finset.filter_subset _ _),sz,?_⟩
      rintro ⟨_,y,hy⟩
      exact bt ⟨y,fun i hi => by simpa [(Finset.mem_filter.mp (ht hi)).2] using hy i hi⟩
    · obtain ⟨t,ht,sz,bt⟩ := helA _ hL
      refine ⟨t,ht.trans (Finset.filter_subset _ _),sz,?_⟩
      rintro ⟨x,_,hx⟩
      exact bt ⟨x,fun i hi => by simpa [(Finset.mem_filter.mp (ht hi)).2] using hx i hi⟩
  have rg {s t : Finset ι} {f g : ι → Bool} (one : Assigned A B s f) (two : Assigned A B t g) :
      (diff (s ∩ t) f g).card ≤ 2 := by
    obtain ⟨x,y,h⟩ := one; obtain ⟨z,w,k⟩ := two
    let D := diff (s ∩ t) f g
    let C (b : Bool) := D.filter (fun i => f i = b)
    have oneC (b : Bool) : (C b).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      obtain ⟨hid,hfi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjd,hfj⟩ := Finset.mem_filter.mp hj
      obtain ⟨his,hne⟩ := Finset.mem_filter.mp hid
      obtain ⟨hjs,hnj⟩ := Finset.mem_filter.mp hjd
      obtain ⟨his,hit⟩ := Finset.mem_inter.mp his
      obtain ⟨hjs,hjt⟩ := Finset.mem_inter.mp hjs
      have hgi : g i = (!b) := by cases b <;> cases h':g i <;> simp_all
      have hgj : g j = (!b) := by cases b <;> cases h':g j <;> simp_all
      have li := h i his; have lj := h j hjs
      have ri := k i hit; have rj := k j hjt
      cases b
      · simp only [hfi,hfj,hgi,hgj,Bool.not_false,Bool.false_eq_true,if_false,if_true] at li lj ri rj
        exact exclusive _ _ ne z ri rj y li lj
      · simp only [hfi,hfj,hgi,hgj,Bool.not_true,Bool.false_eq_true,if_false,if_true] at li lj ri rj
        exact exclusive _ _ ne x li lj w ri rj
    have H : D ⊆ C false ∪ C true := by
      intro i hi
      cases b:f i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,b⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,b⟩)
    have h₁ := Finset.card_le_card H
    have h₂ := Finset.card_union_le (C false) (C true)
    have h₃ := oneC false; have h₄ := oneC true
    change D.card ≤ 2; omega
  have pick (s : Finset ι) (hs : s ⊆ I) (hc : s.card ≤ 78) : ∃ f, Assigned A B s f := by
    obtain ⟨x,y,h⟩ := loc s hs hc
    refine ⟨fun i => decide (x∈A i),x,y,?_⟩
    intro i hi; by_cases H : x∈A i
    · simp [H]
    · simpa [H] using (h i hi).resolve_left H
  have down {s t : Finset ι} {f : ι → Bool} (h : s ⊆ t) : Assigned A B t f → Assigned A B s f :=
    fun ⟨x,y,k⟩ => ⟨x,y,fun i hi => k i (h hi)⟩
  have same {s : Finset ι} {f g : ι → Bool} (h : ∀ i∈s, f i = g i) :
      Assigned A B s f → Assigned A B s g :=
    fun ⟨x,y,k⟩ => ⟨x,y,fun i hi => (h i hi) ▸ k i hi⟩
  obtain ⟨f,x,y,h⟩ := local_two (P := Assigned A B) down same sp rg I pick
  refine ⟨x,y,?_⟩
  intro i hi; have := h i hi; cases b:f i <;> simp [b] at this <;> tauto

end HammingHelly

open CompactPartner

theorem local_helly :
  let Common {ι : Type} {Z : Type} (A : ι → Set Z) (s : Finset ι) := ∃ x, ∀ i∈s, x∈A i
  ∀ {ι : Type} (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (cv : ∀ i, Convex ℝ (K i))
    (s : Finset ι) (bad : ¬ Common K s),
    ∃ t ⊆ s, t.card ≤ 3 ∧ ¬ Common K t := by
  intro Common
  intro ι K cv s bad
  classical
  by_contra! h
  apply bad
  have hn : (⋂ i∈s, K i).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => cv i)
    intro t ht hc
    obtain ⟨x,hx⟩ := h t ht (by simpa using hc)
    exact ⟨x,by simpa only [Set.mem_iInter] using hx⟩
  obtain ⟨x,hx⟩ := hn
  exact ⟨x,by simpa only [Set.mem_iInter] using hx⟩


/-- First solved case: at most two resistant labels. -/

theorem of_few :
  let Star {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (i : ι) : Prop :=
    ∃ A ∈ I, ∃ B ∈ I, ∃ T ∈ I, Disjoint (K T) (K A) ∧ Disjoint (K T) (K B) ∧
      Disjoint (K i) (K A ∩ K B)
  let Resistant {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) : Finset ι := @Finset.filter ι (fun i => ¬ Star I K i) (fun _ => Classical.propDecidable _) I
  let LocalAnchored {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι) : Prop :=
    ∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ K a, ∃ y ∈ K b, ∀ i∈s, x∈K i ∨ y∈K i
  let Three {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∃ u v w : (EuclideanSpace ℝ (Fin 2)), ∀ i∈I, u∈K i ∨ v∈K i ∨ w∈K i
  ∀ {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι)
    (cv : ∀ i, Convex ℝ (K i)) (cp : ∀ i, IsCompact (K i)) (loc : LocalAnchored I K a b)
    (few : (Resistant I K).card ≤ 2),
    Three I K := by
  intro Star Resistant LocalAnchored Three
  intro ι I K a b cv cp loc few
  let Tagged {ι : Type} (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (i : ι) (D : Finset ι) (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∀ x y : (EuclideanSpace ℝ (Fin 2)), (∀ a∈D, x∈K a ∨ y∈K a) →
      (x∈K i ∧ f y < f x) ∨ (y∈K i ∧ f x < f y)
  classical
  let W := Resistant I K
  let N := I.filter (Star I K)
  have both : N ∪ W = I := by
    ext i
    by_cases h : Star I K i <;> simp [N, W, Resistant, h]
  have tag (i : ι) (hi : i∈N) :
      ∃ D ⊆ N ∪ W, D.card ≤ 4 ∧ ∃ f, Tagged K i D f := by
    obtain ⟨hiI,A,hA,B,hB,T,hT,dA,dB,d⟩ := Finset.mem_filter.mp hi
    refine ⟨{i,A,B,T},?_,?_,star_tag K i A B T cp cv dA dB d⟩
    · rw [both]; exact Finset.insert_subset hiI (Finset.insert_subset hA (Finset.insert_subset hB (Finset.singleton_subset_iff.mpr hT)))
    · have h₁ := Finset.card_insert_le i ({A,B,T} : Finset ι)
      have h₂ := Finset.card_insert_le A ({B,T} : Finset ι)
      have h₃ := Finset.card_insert_le B ({T} : Finset ι)
      simp only [Finset.card_singleton] at h₃; omega
  have p := tagged_cover N W K cv 4 tag (by
    intro s hs hc; rw [both] at hs
    have pow : 2^W.card ≤ 2^(2:ℕ) := Nat.pow_le_pow_right (by decide) few
    have fw : W.card ≤ 2 := few
    norm_num at pow
    obtain ⟨x,_,y,_,hh⟩ := loc s hs (by omega)
    exact ⟨x,y,hh⟩)
  simpa only [both,Three] using p


/-- Second solved case: a third point hits one member of every ambiguous pair. -/

theorem of_point :
  let MissesPair {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι) (z : (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ z ∉ K i ∧ z ∉ K j ∧
      (∃ x ∈ K a, x ∈ K i ∧ x ∈ K j) ∧ (∃ y ∈ K b, y ∈ K i ∧ y ∈ K j)
  let LocalAnchored {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι) : Prop :=
    ∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ K a, ∃ y ∈ K b, ∀ i∈s, x∈K i ∨ y∈K i
  let Three {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∃ u v w : (EuclideanSpace ℝ (Fin 2)), ∀ i∈I, u∈K i ∨ v∈K i ∨ w∈K i
  ∀ {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι)
    (cv : ∀ i, Convex ℝ (K i)) (loc : LocalAnchored I K a b) (z : (EuclideanSpace ℝ (Fin 2)))
    (miss : ¬ MissesPair I K a b z),
    Three I K := by
  intro MissesPair LocalAnchored Three
  intro ι I K a b cv loc z miss
  classical
  let J := I.filter (fun i => z ∉ K i)
  let A (i : J) := K a ∩ K i.val
  let B (i : J) := K b ∩ K i.val
  have exclusive (i j : J) (ne : i ≠ j) (x : (EuclideanSpace ℝ (Fin 2))) (xi : x ∈ A i) (xj : x ∈ A j)
      (y : (EuclideanSpace ℝ (Fin 2))) (yi : y ∈ B i) (yj : y ∈ B j) : False := by
    obtain ⟨hi,zi⟩ := Finset.mem_filter.mp i.prop; obtain ⟨hj,zj⟩ := Finset.mem_filter.mp j.prop
    exact miss ⟨i.val,hi,j.val,hj,fun eq => ne (Subtype.ext eq),zi,zj,
      ⟨x,xi.1,xi.2,xj.2⟩,⟨y,yi.1,yi.2,yj.2⟩⟩
  obtain ⟨x,y,all⟩ := HammingHelly.two_anchors A B
    (local_helly A (fun i => (cv a).inter (cv i.val)))
    (local_helly B (fun i => (cv b).inter (cv i.val))) exclusive Finset.univ (by
      intro G _ hc
      let S := G.image (fun i : J => i.val)
      have hS : S ⊆ I := by intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp j.prop).1
      have cS : S.card ≤ G.card := Finset.card_image_le
      obtain ⟨x,xa,y,yb,h⟩ := loc S hS (by omega)
      exact ⟨x,y,fun i hi => (h i.val (Finset.mem_image_of_mem _ hi)).elim
        (fun h => Or.inl ⟨xa,h⟩) (fun h => Or.inr ⟨yb,h⟩)⟩)
  refine ⟨x,y,z,?_⟩
  intro i hi
  by_cases hz : z ∈ K i
  · exact Or.inr (Or.inr hz)
  · let j : J := ⟨i,Finset.mem_filter.mpr ⟨hi,hz⟩⟩
    exact (all j (Finset.mem_univ _)).elim (fun h => Or.inl h.2) (fun h => Or.inr (Or.inl h.2))


theorem main :
  H1 → H2 → OMA.R_mo_382292_R1.H2 := by
  let Star {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (i : ι) : Prop :=
    ∃ A ∈ I, ∃ B ∈ I, ∃ T ∈ I, Disjoint (K T) (K A) ∧ Disjoint (K T) (K B) ∧
      Disjoint (K i) (K A ∩ K B)
  let Poly {ι : Type} (V : ι → Finset (EuclideanSpace ℝ (Fin 2))) (i : ι) : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))
  let Resistant {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) : Finset ι := @Finset.filter ι (fun i => ¬ Star I K i) (fun _ => Classical.propDecidable _) I
  let MissesPair {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι) (z : (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ z ∉ K i ∧ z ∉ K j ∧
      (∃ x ∈ K a, x ∈ K i ∧ x ∈ K j) ∧ (∃ y ∈ K b, y ∈ K i ∧ y ∈ K j)
  let Three {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
    ∃ u v w : (EuclideanSpace ℝ (Fin 2)), ∀ i∈I, u∈K i ∨ v∈K i ∨ w∈K i
  classical
  intro h₁ h₂ ι I V hlarge a ha b hb sep loc
  let K := Poly V
  have cv (i) : Convex ℝ (K i) := convex_convexHull _ _
  have compact (i) : IsCompact (K i) := (V i).finite_toSet.isCompact_convexHull ℝ
  have proof : Three I K := by
    by_cases few : (Resistant I K).card ≤ 2
    · exact of_few I K a b cv compact loc few
    have hr : 3 ≤ (Resistant I K).card := by omega
    by_cases all : ∀ z, MissesPair I K a b z
    · by_cases core : ∃ z, ∀ i∈Resistant I K, z∈K i
      · exact h₁ ι I V a b hlarge ha hb sep loc hr all core
      · obtain ⟨t,ht,ct,bt⟩ := local_helly K cv _ core
        obtain ⟨S,hS,hR,cS⟩ := Finset.exists_subsuperset_card_eq ht ct hr
        exact h₂ ι I V a b hlarge ha hb sep loc hr all ⟨S,hR,cS,
          fun ⟨z,hz⟩ => bt ⟨z,fun i hi => hz i (hS hi)⟩⟩
    · push Not at all; obtain ⟨z,hz⟩ := all; exact of_point I K a b cv loc z hz
  obtain ⟨x,y,z,h⟩ := proof
  refine ⟨![x,y,z],fun i hi => ?_⟩
  rcases h i hi with hx|hy|hz
  · exact ⟨0,hx⟩
  · exact ⟨1,hy⟩
  · exact ⟨2,hz⟩

end OMA.R_mo_382292_R1_H2_R1

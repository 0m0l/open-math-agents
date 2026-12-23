import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1
import Mathlib

/-!
# Separating the supports of four collinear intersection points

For the H2 step of @weed1231's reduction. We use four_card and
four_finite from the ancestor Erdos101.erdos_101.R3.H2.R2.

Choose a support of at most four anchors for each point outside B.
A fixed anchor lies in at most 2b supports, where b is the number
of anchors. Thus at most 4b³ lines contain two points whose supports
overlap. This loss is subquadratic in the size of the full set.

For every remaining four-point line, prescribe two supports in red and
two in blue. These prescriptions fix at most sixteen bits. Averaging
over all cuts gives one cut that works for at least a 2^(-16) fraction
of these lines, with no independence assumption between lines. Each
retained line is ordinary for both monochromatic point sets.

H1 is proved here by cut_verified. H2 is the remaining geometric
question for two configurations generated from disjoint anchors.
It asks for just one active point of low degree in any nonempty family
of common ordinary lines. Deleting all its lines and iterating gives
the required total count. No Melchior estimate is needed here.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1_H2_R1

open Finset EuclideanGeometry OMA.R_Erdos101_erdos_101_R3_H2_R2
open scoped Classical

/-- A cut with at most 16 prescribed bits has probability at least 2^(-16). -/
theorem cut_count {α : Type} [DecidableEq α] (B P Q : Finset α)
    (hp : P ⊆ B) (hq : Q ⊆ B) (hd : Disjoint P Q) (hs : (P ∪ Q).card ≤ 16)
    (ok : Finset α → Prop)
    (ho : ∀ A ⊆ B, P ⊆ A → Q ⊆ B \ A → ok A) :
    B.powerset.card ≤ 2^16 * (B.powerset.filter ok).card := by
  let W := B \ (P ∪ Q)
  have hinj : W.powerset.card ≤ (B.powerset.filter ok).card := by
    apply card_le_card_of_injOn (fun Z => P ∪ Z)
    · intro Z hZ
      have hz := mem_powerset.mp hZ
      have sub : P ∪ Z ⊆ B := union_subset hp (hz.trans sdiff_subset)
      refine mem_filter.mpr ⟨mem_powerset.mpr sub, ho _ sub subset_union_left ?_⟩
      intro x hx
      refine mem_sdiff.mpr ⟨hq hx, ?_⟩
      intro h
      rcases mem_union.mp h with e | e
      · exact disjoint_left.mp hd e hx
      · exact (mem_sdiff.mp (hz e)).2 (mem_union_right _ hx)
    · intro Z hZ Y hY he
      have cancel (X : Finset α) (hX : X ∈ W.powerset) : (P ∪ X) \ P = X := by
        have hx := mem_powerset.mp hX
        ext x
        have hnot : x ∈ X → x ∉ P := fun e h =>
          (mem_sdiff.mp (hx e)).2 (mem_union_left _ h)
        simp only [mem_sdiff, mem_union]
        tauto
      change P ∪ Z = P ∪ Y at he
      rw [← cancel Z hZ, ← cancel Y hY, he]
  have heq : B.card = (P ∪ Q).card + W.card := by
    have := card_sdiff_add_card_eq_card (union_subset hp hq)
    unfold W
    omega
  rw [card_powerset, heq, pow_add]
  rw [card_powerset] at hinj
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) hinj

/-- Average over all cuts of the anchor set, without assuming independence
between the success events for different lines. -/
theorem simultaneous_cut {α β : Type} [DecidableEq α] (B : Finset α) (R : Finset β)
    (ok : β → Finset α → Prop)
    (h : ∀ L ∈ R, ∃ P Q : Finset α, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
      (P ∪ Q).card ≤ 16 ∧ ∀ A ⊆ B, P ⊆ A → Q ⊆ B \ A → ok L A) :
    ∃ A ⊆ B, R.card ≤ 2^16 * (R.filter fun L => ok L A).card := by
  by_contra! bad
  have hj : ∀ L ∈ R, B.powerset.card ≤ 2^16 * (B.powerset.filter (ok L)).card := by
    intro L hL
    obtain ⟨P,Q,hp,hq,hd,hs,ho⟩ := h L hL
    exact cut_count B P Q hp hq hd hs (ok L) ho
  have h₁ := sum_le_sum hj
  have h₂ : (∑ A ∈ B.powerset, 2^16 * (R.filter fun L => ok L A).card) <
      ∑ _A ∈ B.powerset, R.card :=
    sum_lt_sum_of_nonempty ⟨∅,mem_powerset.mpr (empty_subset B)⟩ fun A hA => bad A (mem_powerset.mp hA)
  simp only [← mul_sum, sum_const, smul_eq_mul] at h₁ h₂
  have hflip : (∑ L ∈ R, (B.powerset.filter (ok L)).card) =
      ∑ A ∈ B.powerset, (R.filter fun L => ok L A).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [hflip, mul_comm R.card] at h₁
  exact h₂.not_ge h₁

/-- A point is encoded by two secants and at most four anchors. Every
anchor in its support is paired with another one on a line through it. -/
theorem choose_support (B U : Finset ℝ²)
    (h : ∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) :
    ∃ D : ℝ² → Finset ℝ², ∀ p ∈ U, D p ⊆ B ∧ (D p).card ≤ 4 ∧
      (∀ x ∈ D p, ∃ y ∈ B, x ≠ y ∧ p ∈ line[ℝ,x,y]) ∧
      ∃ a ∈ D p, ∃ b ∈ D p, ∃ c ∈ D p, ∃ d ∈ D p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
  choose! a ha b hb c hc d hd he using h
  refine ⟨fun p => {a p,b p,c p,d p}, ?_⟩
  intro p hp
  obtain ⟨hab,hcd,hne,h₁,h₂⟩ := he p hp
  refine ⟨?_, ?_, ?_, a p, by simp, b p, by simp, c p, by simp, d p, by simp,
    hab,hcd,hne,h₁,h₂⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha p hp
    · exact hb p hp
    · exact hc p hp
    · exact hd p hp
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨b p,hb p hp,hab,h₁⟩
    · exact ⟨a p,ha p hp,hab.symm,by rwa [Set.pair_comm]⟩
    · exact ⟨d p,hd p hp,hcd,h₂⟩
    · exact ⟨c p,hc p hp,hcd.symm,by rwa [Set.pair_comm]⟩

/-- Every anchor participates in the supports of at most twice as many
outside points as there are anchors. -/
theorem pencil_load (B U : Finset ℝ²) (D : ℝ² → Finset ℝ²)
    (hp : ∀ p ∈ U, ∀ x ∈ D p, ∃ y ∈ B, x ≠ y ∧ p ∈ line[ℝ,x,y])
    (hc : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2)
    (a : ℝ²) (ha : a ∈ B) :
    (U.filter fun p => a ∈ D p).card ≤ 2 * B.card := by
  let F (b : ℝ²) := U.filter fun p => p ∈ line[ℝ,a,b]
  have hsub : (U.filter fun p => a ∈ D p) ⊆ (B.erase a).biUnion F := by
    intro p h
    obtain ⟨hu,hx⟩ := mem_filter.mp h
    obtain ⟨b,hb,hne,hl⟩ := hp p hu a hx
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hne.symm,hb⟩,mem_filter.mpr ⟨hu,hl⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ b ∈ B.erase a, (F b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ B.erase a, 2 := sum_le_sum fun b hb =>
      hc a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
    _ ≤ 2 * B.card := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))

/-- Charge all lines containing a pair with an overlapping support to
ordered pairs in one anchor pencil. -/
theorem conflict_cover (B U : Finset ℝ²) (D : ℝ² → Finset ℝ²)
    (hs : ∀ p ∈ U, D p ⊆ B)
    (hl : ∀ a ∈ B, (U.filter fun p => a ∈ D p).card ≤ 2 * B.card) :
    ∃ bad : Finset (AffineSubspace ℝ ℝ²), bad.card ≤ 4 * B.card^3 ∧
      ∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), L ∉ bad →
        ∀ p ∈ U, p ∈ L → ∀ q ∈ U, q ∈ L → p ≠ q → Disjoint (D p) (D q) := by
  let F (a : ℝ²) := U.filter fun p => a ∈ D p
  let J (a : ℝ²) := (F a ×ˢ F a).image fun t => line[ℝ,t.1,t.2]
  refine ⟨B.biUnion J, ?_, ?_⟩
  · calc
      _ ≤ ∑ a ∈ B, (J a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ B, (2 * B.card) * (2 * B.card) := by
        apply sum_le_sum
        intro a ha
        exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (hl a ha) (hl a ha))
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  · intro L hL hn p hp hpl q hq hql hpq
    apply disjoint_left.mpr
    intro a hap haq
    apply hn
    refine mem_biUnion.mpr ⟨a,hs p hp hap,mem_image.mpr ⟨(p,q),
      mem_product.mpr ⟨mem_filter.mpr ⟨hp,hap⟩,mem_filter.mpr ⟨hq,haq⟩⟩,?_⟩⟩
    obtain ⟨⟨x,_,y,_,_,rfl⟩,_⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hpq

theorem separate_colors (U : Finset ℝ²) (D : ℝ² → Finset ℝ²)
    (hne : ∀ p ∈ U, (D p).Nonempty)
    {A E : Finset ℝ²} (hd : Disjoint A E) :
    Disjoint (U.filter fun p => D p ⊆ A) (U.filter fun p => D p ⊆ E) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,ha⟩ := hne p (mem_filter.mp hp).1
  exact disjoint_left.mp hd ((mem_filter.mp hp).2 ha) ((mem_filter.mp hq).2 ha)

theorem exact_pair_counts (U X Y : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hx : X ⊆ U) (hy : Y ⊆ U) (hd : Disjoint X Y)
    (hx₂ : 2 ≤ (X.filter fun p => p ∈ L).card)
    (hy₂ : 2 ≤ (Y.filter fun p => p ∈ L).card) :
    (X.filter fun p => p ∈ L).card = 2 ∧ (Y.filter fun p => p ∈ L).card = 2 := by
  have hu : (X.filter fun p => p ∈ L) ∪ (Y.filter fun p => p ∈ L) ⊆
      (U.filter fun p => p ∈ L) :=
    union_subset (filter_subset_filter _ hx) (filter_subset_filter _ hy)
  have h := card_le_card hu
  rw [card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)), four_card hL] at h
  omega

/-- Prescribe colors on at most sixteen anchors of a conflict-free four-point line. -/
theorem line_pattern (B U : Finset ℝ²) (D : ℝ² → Finset ℝ²)
    (hs : ∀ p ∈ U, D p ⊆ B) (hc : ∀ p ∈ U, (D p).card ≤ 4)
    (hne : ∀ p ∈ U, (D p).Nonempty)
    (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hfree : ∀ p ∈ U, p ∈ L → ∀ q ∈ U, q ∈ L → p ≠ q → Disjoint (D p) (D q)) :
    ∃ P Q : Finset ℝ², P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧ (P ∪ Q).card ≤ 16 ∧
      ∀ A ⊆ B, P ⊆ A → Q ⊆ B \ A →
        ((U.filter fun p => D p ⊆ A).filter fun p => p ∈ L).card = 2 ∧
        ((U.filter fun p => D p ⊆ B \ A).filter fun p => p ∈ L).card = 2 := by
  let W := U.filter fun p => p ∈ L
  have hw : W.card = 4 := four_card hL
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < W.card by omega)
  let V : Finset ℝ² := {a,b}
  have hv : V ⊆ W := by
    intro p hp
    simp only [V,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hv2 : V.card = 2 := by simp [V,hab]
  have hw2 : (W \ V).card = 2 := by rw [card_sdiff_of_subset hv, hw, hv2]
  have sub (S : Finset ℝ²) (hS : S ⊆ W) : S.biUnion D ⊆ B := by
    intro x hx
    obtain ⟨p,hp,hpx⟩ := mem_biUnion.mp hx
    exact hs p (mem_filter.mp (hS hp)).1 hpx
  have size (S : Finset ℝ²) (hS : S ⊆ W) (h2 : S.card = 2) : (S.biUnion D).card ≤ 8 := by
    calc
      _ ≤ ∑ p ∈ S, (D p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ S, 4 := sum_le_sum fun p hp => hc p (mem_filter.mp (hS hp)).1
      _ = _ := by simp [h2]
  have two (S A : Finset ℝ²) (hS : S ⊆ W) (h2 : S.card = 2) (hA : S.biUnion D ⊆ A) :
      2 ≤ ((U.filter fun p => D p ⊆ A).filter fun p => p ∈ L).card := by
    apply le_trans h2.ge
    apply card_le_card
    intro p hp
    obtain ⟨hpU,hpL⟩ := mem_filter.mp (hS hp)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpU,fun x hx =>
      hA (mem_biUnion.mpr ⟨p,hp,hx⟩)⟩,hpL⟩
  refine ⟨V.biUnion D, (W \ V).biUnion D, sub V hv, sub _ sdiff_subset, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,hpx⟩ := mem_biUnion.mp hx
    obtain ⟨q,hq,hqx⟩ := mem_biUnion.mp hy
    obtain ⟨hpU,hpL⟩ := mem_filter.mp (hv hp)
    obtain ⟨hqW,hqn⟩ := mem_sdiff.mp hq
    obtain ⟨hqU,hqL⟩ := mem_filter.mp hqW
    exact disjoint_left.mp (hfree p hpU hpL q hqU hqL (by rintro rfl; contradiction)) hpx hqx
  · exact (card_union_le _ _).trans (Nat.add_le_add (size _ hv hv2) (size _ sdiff_subset hw2))
  · intro A _ hP hQ
    exact exact_pair_counts U _ _ L hL (filter_subset _ _) (filter_subset _ _)
      (separate_colors U D hne disjoint_sdiff_self_right)
      (two V A hv hv2 hP) (two _ _ sdiff_subset hw2 hQ)

theorem force_large_anchors {t b u N : ℕ} (hl : 2*N^4+1 ≤ t)
    (htu : t ≤ 2*u) (hub : u ≤ b^4) : N ≤ b := by
  by_contra! he
  have := Nat.pow_le_pow_left he.le 4
  omega

/-- A dense line family stays dense after removing the conflicts.
All estimates are integral, including the threshold on the anchor count. -/
theorem absorb_conflicts {s C t b r m : ℕ}
    (hb : 8*s*(C+1)^2 ≤ b) (hc : b^2 ≤ C*t)
    (hd : 3*t^2 ≤ 4*s*r) (hbad : r ≤ m + 4*b^3) :
    t^2 ≤ 4*s*m := by
  have hct : b^2 ≤ (C+1)*t := hc.trans (Nat.mul_le_mul_right t (by omega))
  have hw : b^4 ≤ (C+1)^2 * t^2 := by
    calc
      _ = (b^2)^2 := by ring
      _ ≤ ((C+1)*t)^2 := Nat.pow_le_pow_left hct _
      _ = _ := by ring
  have hh : 8*s*b^3 ≤ t^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (C+1)^2)
    calc
      _ = 8*s*(C+1)^2 * b^3 := by ring
      _ ≤ b * b^3 := Nat.mul_le_mul_right _ hb
      _ = b^4 := by ring
      _ ≤ _ := hw
  linarith [Nat.mul_le_mul_left (4*s) hbad]

/-- Delete all lines through a light active point. The number of active
points drops by at least one even if the line family has isolated vertices. -/
theorem peel {α β : Type} (I : α → β → Prop) (W : Finset α)
    (d b : ℕ) (F : Finset β)
    (light : ∀ G ⊆ F, G.Nonempty → ∃ p ∈ W,
      (G.filter (I p)).Nonempty ∧ d * (G.filter (I p)).card < b) :
    d * F.card ≤ b * (W.filter fun p => ∃ L ∈ F, I p L).card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with he | hn
    · simp [he]
    obtain ⟨p,hp,⟨L,hL⟩,hdeg⟩ := light F (Subset.refl _) hn
    let G := F.filter fun l => ¬ I p l
    have hg : G ⊆ F := filter_subset _ _
    have hs : G ⊂ F := by
      refine ⟨hg, ?_⟩
      intro h
      exact (mem_filter.mp (h (mem_filter.mp hL).1)).2 (mem_filter.mp hL).2
    have ind := ih G hs (fun R hr => light R (hr.trans hg))
    let active (R : Finset β) := W.filter fun x => ∃ l ∈ R, I x l
    have hsub : active G ⊂ active F := by
      constructor
      · intro x hx
        obtain ⟨hw,l,hl,hi⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hw,l,hg hl,hi⟩
      · intro h
        obtain ⟨_,l,hl,hi⟩ := mem_filter.mp (h (show p ∈ active F from
          mem_filter.mpr ⟨hp,L,(mem_filter.mp hL).1,(mem_filter.mp hL).2⟩))
        exact (mem_filter.mp hl).2 hi
    have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (card_lt_card hsub))
    rw [Nat.mul_succ] at hh
    change d * G.card ≤ b * (active G).card at ind
    change _ ≤ b * (active F).card
    have hpart : (F.filter (I p)).card + G.card = F.card :=
      card_filter_add_card_filter_not (s := F) (p := I p)
    rw [← hpart, Nat.mul_add]
    omega

theorem sparse_after_peeling {s C t b m l w : ℕ} (ht : 0 < t)
    (hc : b^2 ≤ C*t) (hd : t^2 ≤ 4*s*m) (hcut : m ≤ 2^16*l)
    (hw : w ≤ t) (hp : (4*s*2^16*(C+1))*l ≤ b^2*w) : False := by
  have hlarge : (C+1)*t^2 ≤ (4*s*2^16*(C+1))*l := by
    calc
      _ ≤ (C+1)*(4*s*(2^16*l)) :=
        Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ hcut))
      _ = _ := by ring
  have hsmall : b^2*w ≤ C*t^2 := by
    simpa only [pow_two, mul_assoc] using Nat.mul_le_mul hc hw
  have hh := hlarge.trans (hp.trans hsmall)
  rw [add_mul,one_mul] at hh
  have : 0 < t^2 := by positivity
  omega

/-- A simultaneous cut for a family of partially specified colorings.
The counting proof below works for arbitrary finite ground sets. -/
def H1 : Prop :=
  ∀ (B : Finset ℝ²) (R : Finset (AffineSubspace ℝ ℝ²))
    (ok : AffineSubspace ℝ ℝ² → Finset ℝ² → Prop),
    (∀ L ∈ R, ∃ P Q : Finset ℝ², P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
      (P ∪ Q).card ≤ 16 ∧ ∀ A ⊆ B, P ⊆ A → Q ⊆ B \ A → ok L A) →
    ∃ A ⊆ B, ∃ F ⊆ R, R.card ≤ 2^16 * F.card ∧ ∀ L ∈ F, ok L A

/-- Geometric input. Two disjoint sets of anchors generate two disjoint
sets of intersections. In any nonempty family of common ordinary lines,
find one active point of low degree on the squared anchor scale. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ A E X Y : Finset ℝ², N ≤ (A ∪ E).card →
    Disjoint A E → Disjoint X Y → Disjoint (A ∪ E) (X ∪ Y) →
    NonCollinearFor 5 (↑((A ∪ E) ∪ (X ∪ Y)) : Set ℝ²) →
    (∀ p ∈ X, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A,
        a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,e]) →
    (∀ p ∈ Y, ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ e ∈ E,
        a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,e]) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²), F.Nonempty →
      (∀ L ∈ F, (X.filter fun p => p ∈ L).card = 2 ∧ (Y.filter fun p => p ∈ L).card = 2) →
      ∃ p ∈ X ∪ Y, (F.filter fun L => p ∈ L).Nonempty ∧
        d * (F.filter fun L => p ∈ L).card < (A ∪ E).card^2

theorem cut_verified : H1 := by
  intro B R ok h
  obtain ⟨A,hA,hs⟩ := simultaneous_cut B R ok h
  exact ⟨A,hA,_,filter_subset _ _,hs,fun _ hL => (mem_filter.mp hL).2⟩

/-- The two sides use only anchors of their own color. -/
theorem own_color (U : Finset ℝ²) (D : ℝ² → Finset ℝ²)
    (hg : ∀ p ∈ U, ∃ a ∈ D p, ∃ b ∈ D p, ∃ c ∈ D p, ∃ d ∈ D p,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
    (A : Finset ℝ²) :
    ∀ p ∈ U.filter (fun p => D p ⊆ A), ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
  intro p hp
  obtain ⟨hu,hs⟩ := mem_filter.mp hp
  obtain ⟨a,ha,b,hb,c,hc,d,hd,h⟩ := hg p hu
  exact ⟨a,hs ha,b,hs hb,c,hs hc,d,hs hd,h⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1.H2 := by
  intro cut geom s C hs
  let d := 4*s*2^16*(C+1)
  obtain ⟨N,gap⟩ := geom d (by unfold d; positivity)
  refine ⟨2 * (max N (8*s*(C+1)^2))^4 + 1, ?_⟩
  intro T B ht hcap _ hBT hc _ hub _ _ U htu hd pencil pairs
  have hb := force_large_anchors ht htu hub
  have hn := (le_max_left ..).trans hb
  have hb' := (le_max_right ..).trans hb
  obtain ⟨D,hsup⟩ := choose_support B U (by
    intro p hp
    obtain ⟨a,ha,b,hb,c,hc,e,he,hab,_,_,_,_,hce,h⟩ := pairs p hp
    exact ⟨a,ha,b,hb,c,hc,e,he,hab,hce,h⟩)
  have hne (p) (hp : p ∈ U) : (D p).Nonempty := by
    obtain ⟨a,ha,_⟩ := (hsup p hp).2.2.2
    exact ⟨a,ha⟩
  have load := pencil_load B U D (fun p hp => (hsup p hp).2.2.1) pencil
  obtain ⟨bad,hbad,free⟩ := conflict_cover B U D (fun p hp => (hsup p hp).1) load
  let rich := (four_finite U).toFinset
  let R := rich \ bad
  have size : rich.card ≤ R.card + 4*B.card^3 := by
    have sub : rich ⊆ R ∪ bad := by
      intro L hL
      by_cases h : L ∈ bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hL,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hbad _))
  have hd' : 3*T.card^2 ≤ 4*s*rich.card := by
    rw [Set.ncard_eq_toFinset_card _ (four_finite U)] at hd
    exact hd
  have keep := absorb_conflicts hb' hc hd' size
  let X (A : Finset ℝ²) := U.filter fun p => D p ⊆ A
  let ok (L : AffineSubspace ℝ ℝ²) (A : Finset ℝ²) :=
    ((X A).filter fun p => p ∈ L).card = 2 ∧
    ((X (B \ A)).filter fun p => p ∈ L).card = 2
  obtain ⟨A,hA,F,_,hcut,hF⟩ := cut B R ok (by
    intro L hL
    obtain ⟨hr,hnot⟩ := mem_sdiff.mp hL
    have hm := (four_finite U).mem_toFinset.mp hr
    exact line_pattern B U D (fun p hp => (hsup p hp).1) (fun p hp => (hsup p hp).2.1)
      hne L hm (free L hm hnot))
  let E := B \ A
  have eq : A ∪ E = B := union_sdiff_of_subset hA
  have hX : X A ∪ X E ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have hdis : Disjoint A E := disjoint_sdiff_self_right
  have hsep : Disjoint (A ∪ E) (X A ∪ X E) := by
    rw [eq]
    exact Disjoint.mono_right hX disjoint_sdiff_self_right
  have hsub : (A ∪ E) ∪ (X A ∪ X E) ⊆ T := by
    rw [eq]
    exact union_subset hBT (hX.trans sdiff_subset)
  have hgen := own_color U D (fun p hp => (hsup p hp).2.2.2)
  have small := gap A E (X A) (X E) (by rwa [eq]) hdis
    (separate_colors U D hne hdis) hsep
    (NonCollinearFor.subset (coe_subset.mpr hsub) hcap)
    (hgen A) (hgen E)
  rw [eq] at small
  have packed := peel (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
    (X A ∪ X E) d (B.card^2) F (by
      intro G hG hg
      exact small G hg (fun L hL => hF L (hG hL)))
  have wt : (X A ∪ X E).card ≤ T.card := card_le_card (hX.trans sdiff_subset)
  exact sparse_after_peeling (by omega : 0 < T.card) hc keep hcut
    ((card_le_card (filter_subset _ _)).trans wt) packed

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1_H2_R1

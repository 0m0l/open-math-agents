import OMAReductions.R_erdos_132_R3_H2_R1

section WorkPart

open Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
namespace OMA.S_erdos_132

abbrev Pt := EuclideanSpace ℝ (Fin 2)

namespace Rare

/-! The five outstanding propositions for the shortest remaining route
are Rows, Conics, Conjugates, Plots and Translations. The last theorem
remaining uses precisely these five. The alternative route
conditional_limit takes the section estimates N003 through N006 and N008.
All arithmetic up to the final power comparison uses natural numbers.
The imported statement's theorem main is never used. -/

/-! ## Minimum and limit -/

/-- The infimum is attained for every size, including 0. -/
theorem attained (n : ℕ) :
    ∃ A : Finset Pt, A.card = n ∧ (rareDistances A).card = minRareCount n := by
  obtain ⟨A,h⟩ := Infinite.exists_subset_card_eq Pt n
  exact Nat.sInf_mem (s := {k : ℕ | ∃ B : Finset Pt,
      B.card = n ∧ (rareDistances B).card = k}) ⟨_, A, h, rfl⟩

def scale : ℝ := 2^112 * (26/3)^38

def powerBound : Prop := ∀ A : Finset Pt, 5 ≤ A.card →
    (A.card / scale : ℝ) ^ (1/76 : ℝ) < ((rareDistances A).card : ℝ)

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem lower_min (h : powerBound) (n : ℕ) :
    (if 5 ≤ n then ((n : ℝ) / scale) ^ (1/76 : ℝ) else 0) ≤ (minRareCount n : ℝ) := by
  split
  · rename_i hn
    obtain ⟨A,hA,hk⟩ := attained n
    rw [← hk, ← hA]
    exact (h A (by omega)).le
  · positivity

theorem lower_limit :
    Tendsto (fun n : ℕ => ((n : ℝ) / scale) ^ (1/76 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/76)).comp
    (Tendsto.atTop_div_const scale_pos tendsto_natCast_atTop_atTop)

theorem second_of_power (h : powerBound) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ lower_limit
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  simpa only [if_pos hn] using lower_min h n

theorem of_poly (h : ∀ A : Finset Pt, 5 ≤ A.card →
    (A.card : ℝ) < scale * ((rareDistances A).card : ℝ)^76) : powerBound := by
  intro A hA
  have hd := (div_lt_iff₀' scale_pos).mpr (h A hA)
  have hx := Real.rpow_lt_rpow (by exact div_nonneg (by positivity) scale_pos.le) hd
    (by norm_num : (0:ℝ) < 1/76)
  rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ (rareDistances A).card)] at hx
  norm_num at hx
  exact hx

/-! ## N001. Counting and planar geometry -/

def lens (A : Finset Pt) := A.offDiag.image (fun p => dist p.1 p.2)
def edges (A : Finset Pt) (d : ℝ) := A.offDiag.filter fun p => dist p.1 p.2 = d

variable {A B : Finset Pt} {d : ℝ} {x y z : Pt}

theorem mem_lens : d ∈ lens A ↔
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = d := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
    exact ⟨x, ha, y, hb, hne, he⟩
  · rintro ⟨u,hu,v,hv,hne,rfl⟩
    exact mem_image.mpr ⟨(u,v), mem_offDiag.mpr ⟨hu,hv,hne⟩, rfl⟩

theorem mem_edges {p : Pt × Pt} :
    p ∈ edges A d ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 = d := by
  simp [edges, mem_offDiag, and_assoc]

theorem lens_pos (h : d ∈ lens A) : 0 < d := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_lens.mp h
  exact dist_pos.mpr hne

theorem edges_card (A : Finset Pt) (d : ℝ) :
    (edges A d).card = 2 * pairMultiplicity A d := by
  let : LinearOrder Pt := linearOrderOfSTO WellOrderingRel
  let E := edges A d
  let test := fun p : Pt × Pt => p.1 < p.2
  have h : ∀ p ∈ E, p.swap ∈ E := by
    intro p hp
    obtain ⟨ha,hb,hne,he⟩ := mem_edges.mp hp
    exact mem_edges.mpr ⟨hb,ha,hne.symm,(dist_comm _ _).trans he⟩
  have heq : (E.filter test).card = (E.filter fun p => ¬test p).card := by
    refine card_bij' (s := E.filter test) (t := E.filter fun p => ¬test p)
      (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm,ht⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h p hm, not_lt_of_ge (le_of_lt ht)⟩
    · intro p hp
      obtain ⟨hm,ht⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h p hm, lt_of_le_of_ne (le_of_not_gt ht)
        (mem_edges.mp hm).2.2.1.symm⟩
    · intros; rfl
    · intros; rfl
  have hs := card_filter_add_card_filter_not (s := E) test
  change E.card = 2 * (E.card / 2)
  omega

theorem mult_pos : 1 ≤ pairMultiplicity A d ↔ d ∈ lens A := by
  have he := edges_card A d
  have hc : 0 < (edges A d).card ↔ d ∈ lens A := by
    rw [card_pos]
    exact ⟨fun ⟨p,hp⟩ => mem_image.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩,
      fun hd => by
        obtain ⟨p,hp,hpd⟩ := mem_image.mp hd
        exact ⟨p,mem_filter.mpr ⟨hp,hpd⟩⟩⟩
  rw [← hc]
  omega

theorem mem_rare : d ∈ rareDistances A ↔
    d ∈ lens A ∧ pairMultiplicity A d ≤ A.card := by
  rw [rareDistances, mem_filter, mult_pos]
  change (d ∈ lens A ∧ d ∈ lens A ∧ _) ↔ _
  tauto

theorem rare_sub (A : Finset Pt) : rareDistances A ⊆ lens A :=
  fun _ h => (mem_rare.mp h).1

theorem sum_mult (A : Finset Pt) :
    2 * (∑ d ∈ lens A, pairMultiplicity A d) = A.card * A.card - A.card := by
  rw [mul_sum]
  simp_rw [← edges_card]
  rw [← offDiag_card]
  exact (card_eq_sum_card_fiberwise (f := fun p : Pt × Pt => dist p.1 p.2)
    (s := A.offDiag) (t := lens A) (fun p hp => mem_image_of_mem _ hp)).symm

theorem frequent_count (A : Finset Pt) :
    ((lens A).card - (rareDistances A).card) * (A.card + 1) ≤ A.card.choose 2 := by
  let F := lens A \ rareDistances A
  have h : ∑ _d ∈ F, (A.card + 1) ≤ ∑ d ∈ lens A, pairMultiplicity A d := by
    refine le_trans (b := ∑ d ∈ F, pairMultiplicity A d) (sum_le_sum ?_)
      (sum_le_sum_of_subset sdiff_subset)
    intro d hd
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp hd
    exact Nat.lt_of_not_le fun hl => hnot (mem_rare.mpr ⟨hm,hl⟩)
  rw [sum_const, smul_eq_mul, show F.card = _ from card_sdiff_of_subset (rare_sub A)] at h
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  have := sum_mult A
  omega

theorem few_lengths (hA : 0 < A.card) :
    2 * (lens A).card < A.card + 2 * (rareDistances A).card := by
  have h := frequent_count A
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one] at h
  set s := (lens A).card
  set r := (rareDistances A).card
  by_contra! hbad
  have hh : A.card * A.card ≤ 2 * ((s-r) * (A.card+1)) := by
    calc
      _ ≤ (2*(s-r)) * (A.card+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have := Nat.mul_le_mul_left A.card (show 1 ≤ A.card by omega)
  rw [mul_one] at this
  omega

theorem edges_eq_prod (hd : 0 < d) :
    edges A d = (A ×ˢ A).filter (fun p => dist p.1 p.2 = d) := by
  ext p
  rw [mem_edges, mem_filter, mem_product]
  exact ⟨fun ⟨ha,hb,_,he⟩ => ⟨⟨ha,hb⟩,he⟩,
    fun ⟨⟨ha,hb⟩,he⟩ => ⟨ha,hb,dist_pos.mp (he.symm ▸ hd),he⟩⟩

def row (B : Finset Pt) (x : Pt) (d : ℝ) := B.filter (fun y => dist x y = d)

theorem degree_sum (A : Finset Pt) (hd : 0 < d) :
    (∑ x ∈ A, (row A x d).card) = 2 * pairMultiplicity A d := by
  rw [← edges_card, edges_eq_prod hd, card_filter, sum_product]
  simp only [row, card_filter]

/- Dot product and determinant based at x. -/
def dp (x z y : Pt) : ℝ :=
  (z 0 - x 0)*(y 0 - x 0) + (z 1 - x 1)*(y 1 - x 1)
def det (x z y : Pt) : ℝ :=
  (z 0 - x 0)*(y 1 - x 1) - (z 1 - x 1)*(y 0 - x 0)

theorem dsq (x y : Pt) :
    dist x y ^ 2 = (y 0 - x 0)^2 + (y 1 - x 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  ring

theorem dot_dist (x z y : Pt) :
    2 * dp x z y = dist x z ^ 2 + dist x y ^ 2 - dist z y ^ 2 := by
  simp only [dsq,dp]
  ring

theorem dot_same (x y : Pt) : dp x y y = dist x y ^ 2 := by
  rw [dsq]; unfold dp; ring

theorem frame (x b u v : Pt) :
    dist x b ^ 2 * dp x u v = dp x b u * dp x b v + det x b u * det x b v := by
  rw [dsq]; unfold dp det; ring

theorem frame_sq (x b v : Pt) :
    dist x b ^ 2 * dist x v ^ 2 = dp x b v ^ 2 + det x b v ^ 2 := by
  simpa only [dot_same, pow_two] using frame x b v v

theorem same_coord {b u v : Pt} (hb : x ≠ b)
    (hd : dp x b u = dp x b v) (he : det x b u = det x b v) : u = v := by
  have hl := frame x b u v
  rw [hd,he,← sq,← sq,← frame_sq] at hl
  have hr := frame x b u v
  rw [← hd,← he,← sq,← sq,← frame_sq] at hr
  have hn := (sq_pos_of_pos (dist_pos.mpr hb)).ne'
  have h₁ := mul_left_cancel₀ hn hl
  have h₂ := mul_left_cancel₀ hn hr
  apply dist_eq_zero.mp
  nlinarith [dot_dist x u v]

theorem circles (A : Finset Pt) (hxz : x ≠ z) (d e : ℝ) :
    ((row A x d).filter fun y => dist z y = e).card ≤ 2 := by
  let F := (row A x d).filter fun y => dist z y = e
  have hu : ∀ u ∈ F, dist x u = d ∧
      2 * dp x z u = dist x z ^ 2 + d^2 - e^2 := by
    intro u h
    obtain ⟨ha,he⟩ := mem_filter.mp h
    have hd := (mem_filter.mp ha).2
    exact ⟨hd, by rw [dot_dist,hd,he]⟩
  have hsame : ∀ u ∈ F, ∀ v ∈ F, (0 ≤ det x z u ↔ 0 ≤ det x z v) → u = v := by
    intro u ha v hb hs
    obtain ⟨hua,hub⟩ := hu u ha
    obtain ⟨hva,hvb⟩ := hu v hb
    have hd : dp x z u = dp x z v := by linarith
    have h := frame_sq x z u
    rw [hd,hua,← hva,frame_sq] at h
    apply same_coord hxz hd
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel h) with h'|h'
    · exact h'.symm
    · by_cases ht : 0 ≤ det x z u
      · linarith [hs.mp ht]
      · linarith [show ¬0 ≤ det x z v from mt hs.mpr ht]
  have h₁ : (F.filter fun u => 0 ≤ det x z u).card ≤ 1 := by
    apply card_le_one.mpr
    intro u ha v hb
    exact hsame u (mem_filter.mp ha).1 v (mem_filter.mp hb).1
      (iff_of_true (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have h₂ : (F.filter fun u => ¬0 ≤ det x z u).card ≤ 1 := by
    apply card_le_one.mpr
    intro u ha v hb
    exact hsame u (mem_filter.mp ha).1 v (mem_filter.mp hb).1
      (iff_of_false (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have ht := card_filter_add_card_filter_not (s := F) (fun u => 0 ≤ det x z u)
  change F.card ≤ 2
  omega

def slope (x b y : Pt) := det x b y / dp x b y

theorem slope_inj {b u v : Pt} (hu : dist x u = d) (hv : dist x v = d)
    (ha : 0 < dp x b u) (hc : 0 < dp x b v) (he : slope x b u = slope x b v) :
    u = v := by
  have hb : x ≠ b := by
    rintro rfl
    simp [dp] at ha
  have hn : ∀ w, dist x w = d → 0 < dp x b w →
      dist x b ^ 2 * d^2 = (1 + slope x b w ^ 2) * dp x b w ^ 2 := by
    intro w hw hp
    rw [← hw, frame_sq]
    unfold slope
    field_simp
  have h := hn u hu ha
  rw [he,hn v hv hc] at h
  have heq : dp x b u = dp x b v := by
    have hs := mul_left_cancel₀ (by positivity : (1 + slope x b v ^ 2) ≠ 0) h
    nlinarith
  apply same_coord hb heq
  unfold slope at he
  rw [heq] at he
  exact (div_left_inj' hc.ne').mp he

theorem few_below {S : Finset Pt} {f : Pt → ℝ} {k : ℕ}
    (hi : Set.InjOn f ↑S)
    (hh : ∀ y ∈ S, (S.filter fun p => f p < f y).card ≤ k) : S.card ≤ k+1 := by
  by_cases h : S.Nonempty
  · obtain ⟨y,hy,hm⟩ := S.exists_max_image f h
    have hs : S.erase y ⊆ S.filter fun p => f p < f y := by
      intro p hp
      obtain ⟨hn,hp'⟩ := mem_erase.mp hp
      exact mem_filter.mpr ⟨hp', lt_of_le_of_ne (hm p hp') (fun he => hn (hi hp' hy he))⟩
    have hle := (card_le_card hs).trans (hh y hy)
    rw [card_erase_of_mem hy] at hle
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

theorem few_ends {S : Finset Pt} {f : Pt → ℝ} {k : ℕ}
    (hi : Set.InjOn f ↑S)
    (hh : ∀ y ∈ S, (S.filter fun p => f p < f y).card ≤ k ∨
      (S.filter fun p => f y < f p).card ≤ k) : S.card ≤ 2*k+2 := by
  let P := fun y => (S.filter fun p => f p < f y).card ≤ k
  have hl : (S.filter P).card ≤ k+1 := by
    refine few_below (f := f) (hi.mono (by intro p hp; exact (mem_filter.mp hp).1)) ?_
    intro y hy
    refine le_trans (card_le_card ?_) (show (S.filter fun p => f p < f y).card ≤ k
      from (mem_filter.mp hy).2)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hr : (S.filter fun p => ¬ P p).card ≤ k+1 := by
    refine few_below (f := fun p => -f p) ?_ ?_
    · intro p hp q hq he
      exact hi (mem_filter.mp hp).1 (mem_filter.mp hq).1 (neg_injective he)
    intro y hy
    obtain ⟨hm,hn⟩ := mem_filter.mp hy
    refine le_trans (card_le_card ?_) ((hh y hm).resolve_left hn)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,
      neg_lt_neg_iff.mp (mem_filter.mp hp).2⟩
  have := card_filter_add_card_filter_not (s := S) P
  omega

/-- In an open half-plane, the part of a circle fitting a second disk
of the same radius lies on one side of an excluded or tangent point. -/
theorem arc_side {S : Finset Pt} {b : Pt}
    (hy : y ∈ S) (hxz : x ≠ z) (hz : d ≤ dist z y)
    (hs : ∀ p ∈ S, dist x p = d) (hpos : ∀ p ∈ S, 0 < dp x b p) :
    (∀ p ∈ S, slope x b p < slope x b y → d < dist z p) ∨
    (∀ p ∈ S, slope x b y < slope x b p → d < dist z p) := by
  have hd := hs y hy
  have hb : x ≠ b := by
    rintro rfl
    simpa [dp] using hpos y hy
  let c := 2 * dp x b z * d^2 - dist x z ^ 2 * dp x b y
  let a := 2 * det x b z * d^2 - dist x z ^ 2 * det x b y
  have hlin (p : Pt) (hp : p ∈ S) :
      (c + a * slope x b p) * dp x b p =
      dist x b ^ 2 * (2 * dp x z p * d^2 - dist x z ^ 2 * dp x y p) := by
    have hbp := hpos p hp
    unfold slope
    rw [add_mul,mul_assoc a,div_mul_cancel₀ _ hbp.ne']
    unfold c a
    linear_combination -2*d^2 * frame x b z p + dist x z ^ 2 * frame x b y p
  have he : c + a * slope x b y ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (hpos y hy)
    rw [hlin y hy, dot_same, hd]
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    rw [dot_dist,hd]
    have hd0 : 0 ≤ d := hd ▸ dist_nonneg
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have hf : ∀ p ∈ S, slope x b p ≠ slope x b y → c + a * slope x b p ≤ 0 →
      d < dist z p := by
    intro p hp hne hle
    by_contra! hbad
    have hlt : 0 < dist y p := dist_pos.mpr (fun heq => hne (by rw [heq]))
    have hd' := hs p hp
    have hl : 2 * dp x y p < 2 * d^2 := by
      rw [dot_dist, hd, hd']
      nlinarith
    have hr : dist x z ^ 2 ≤ 2 * dp x z p := by
      rw [dot_dist,hd']
      nlinarith [dist_nonneg (x := z) (y := p)]
    have hn := mul_nonpos_of_nonpos_of_nonneg hle (hpos p hp).le
    rw [hlin p hp] at hn
    apply (not_lt_of_ge hn)
    apply mul_pos (sq_pos_of_pos (dist_pos.mpr hb))
    apply sub_pos.mpr
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith : dp x y p < d^2)
      (sq_pos_of_pos (dist_pos.mpr hxz))) (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  rcases le_total 0 a with ha|ha
  · exact Or.inl fun p hp hlt => hf p hp hlt.ne
      ((add_le_add_right (mul_le_mul_of_nonneg_left hlt.le ha) c).trans he)
  · exact Or.inr fun p hp hlt => hf p hp hlt.ne'
      ((add_le_add_right (mul_le_mul_of_nonpos_left hlt.le ha) c).trans he)

/-- One witness selects an open half-plane at the price of at most k
exceptions. Extremes there cost k+1 on each side. -/
theorem pin_bound {S : Finset Pt} {k : ℕ} (hs : ∀ p ∈ S, dist x p = d)
    (hw : ∀ y ∈ S, ∃ z, x ≠ z ∧ d ≤ dist z y ∧
      (S.filter fun p => d < dist z p).card ≤ k) : S.card ≤ 3*k+2 := by
  by_cases hn : S.Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨b,hb,_,hk⟩ := hw y hy
    let T := S.filter fun p => ¬d < dist b p
    have sub : T ⊆ S := filter_subset _ _
    have hc : ∀ p ∈ T, dist x p = d := fun p hp => hs p (sub hp)
    have ht : ∀ p ∈ T, 0 < dp x b p := by
      intro p hp
      have he := dot_dist x b p
      rw [hc p hp] at he
      have hle := le_of_not_gt (mem_filter.mp hp).2
      nlinarith [dist_pos.mpr hb, dist_nonneg (x := b) (y := p)]
    have hT : T.card ≤ 2*k+2 := by
      refine few_ends (f := slope x b)
        (fun u hu v hv he => slope_inj (hc u hu) (hc v hv) (ht u hu) (ht v hv) he) ?_
      intro u hu
      obtain ⟨z,hxz,hz,hl⟩ := hw u (sub hu)
      rcases arc_side hu hxz hz hc ht with h|h
      · left
        exact le_trans (card_le_card (fun p hp => mem_filter.mpr
          ⟨sub (mem_filter.mp hp).1,h p (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩)) hl
      · right
        exact le_trans (card_le_card (fun p hp => mem_filter.mpr
          ⟨sub (mem_filter.mp hp).1,h p (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩)) hl
    have := card_filter_add_card_filter_not (s := S) (fun p => d < dist b p)
    unfold T at hT
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

def inc (A B : Finset Pt) (d : ℝ) := ∑ x ∈ A, (row B x d).card

theorem inc_symm (A B : Finset Pt) (d : ℝ) : inc A B d = inc B A d := by
  simp only [inc,row,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [dist_comm]

theorem inc_split (A B : Finset Pt) (P : Pt → Prop) [DecidablePred P] (d : ℝ) :
    inc (A.filter P) B d + inc (A.filter fun p => ¬P p) B d = inc A B d :=
  sum_filter_add_sum_filter_not A P (fun x => (row B x d).card)

theorem inc_bound {k : ℕ} (h : ∀ x ∈ A, (row B x d).card ≤ k) :
    inc A B d ≤ A.card * k := by
  simpa only [inc, smul_eq_mul] using sum_le_card_nsmul A (fun x => (row B x d).card) k h

theorem drop_cost (A : Finset Pt) (P : Pt → Prop) [DecidablePred P] (hd : 0 < d) :
    pairMultiplicity A d ≤ pairMultiplicity (A.filter P) d +
      inc (A.filter fun p => ¬P p) A d := by
  let B := A.filter P
  let C := A.filter fun p => ¬P p
  have he : inc B A d + inc C A d = inc A A d := inc_split A A P d
  have hf : inc B B d + inc C B d = inc A B d := inc_split A B P d
  rw [inc_symm A B] at hf
  have hi : inc C B d ≤ inc C A d := by
    rw [inc_symm C B,inc_symm C A]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hA : inc A A d = 2 * pairMultiplicity A d := degree_sum A hd
  have hB : inc B B d = 2 * pairMultiplicity B d := degree_sum B hd
  change pairMultiplicity A d ≤ pairMultiplicity B d + inc C A d
  omega

/-- Diameter bound for an arbitrary subset, with the empty case allowed. -/
theorem diameter (hd : 0 < d) (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) :
    pairMultiplicity A d ≤ A.card := by
  let P := fun x => 2 ≤ (row A x d).card
  let B := A.filter P
  let C := A.filter fun x => ¬P x
  have hB : inc B B d ≤ B.card * 2 := by
    apply inc_bound
    intro x _
    change (row B x d).card ≤ 3*0+2
    refine pin_bound (fun p hp => (mem_filter.mp hp).2) ?_
    intro y hy
    have hm := (mem_filter.mp hy).1
    have hrow : 1 < (row A y d).card := (mem_filter.mp hm).2
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hrow
    have hex : ∃ z ∈ row A y d, x ≠ z := by
      by_cases h : x = u
      · exact ⟨v, hv, h ▸ hne⟩
      · exact ⟨u, hu, h⟩
    obtain ⟨z,hz,hxz⟩ := hex
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    refine ⟨z,hxz,by rw [dist_comm,he],?_⟩
    apply Nat.le_zero.mpr
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun p hp => not_lt_of_ge (hh z ha p (mem_filter.mp (mem_filter.mp hp).1).1)
  have hC : inc C A d ≤ C.card * 1 := by
    apply inc_bound
    intro x hx
    have hn : ¬2 ≤ (row A x d).card := (mem_filter.mp hx).2
    omega
  have hD : inc B B d = 2 * pairMultiplicity B d := degree_sum B hd
  have hE : B.card + C.card = A.card := card_filter_add_card_filter_not P
  have hF : pairMultiplicity A d ≤ pairMultiplicity B d + inc C A d := drop_cost A P hd
  omega

theorem rare_diameter (h : d ∈ lens A) (hm : ∀ e ∈ lens A, e ≤ d) :
    d ∈ rareDistances A := by
  have hd := lens_pos h
  refine mem_rare.mpr ⟨h,diameter hd ?_⟩
  intro u hu v hv
  by_cases he : u = v
  · simpa [he] using hd.le
  · exact hm _ (mem_lens.mpr ⟨u,hu,v,hv,he,rfl⟩)

theorem lens_nonempty (ha : 2 ≤ A.card) : (lens A).Nonempty := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ha
  exact ⟨dist x y, mem_lens.mpr ⟨x,hx,y,hy,hne,rfl⟩⟩

theorem rare_pos (ha : 2 ≤ A.card) : 1 ≤ (rareDistances A).card := by
  obtain ⟨d,hd,hm⟩ := (lens A).exists_max_image id (lens_nonempty ha)
  exact card_pos.mpr ⟨d, rare_diameter hd hm⟩

theorem two_lengths (ha : 5 ≤ A.card) : 2 ≤ (lens A).card := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hd : dist x y ∈ lens A := mem_lens.mpr ⟨x,hx,y,hy,hne,rfl⟩
  by_contra! h
  have he := card_le_one.mp (show (lens A).card ≤ 1 by omega)
  have hs : (A.erase x).erase y ⊆
      (row A x (dist x y)).filter fun p => dist y p = dist x y := by
    intro p hp
    obtain ⟨hpy,hp'⟩ := mem_erase.mp hp
    obtain ⟨hpx,hp''⟩ := mem_erase.mp hp'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp'', he _ (mem_lens.mpr
      ⟨x,hx,p,hp'',hpx.symm,rfl⟩) _ hd⟩,
      he _ (mem_lens.mpr ⟨y,hy,p,hp'',hpy.symm,rfl⟩) _ hd⟩
  have hle := (card_le_card hs).trans (circles A hne _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx] at hle
  omega

/-! ## N002. Near-top lengths and a farthest-distance class -/

def higher (A : Finset Pt) (d : ℝ) := (lens A).filter (fun e => d < e)
def capped (A : Finset Pt) (d : ℝ) (x : Pt) := ∀ z ∈ A, dist z x ≤ d
def far (A : Finset Pt) (d : ℝ) :=
  A.filter (fun x => capped A d x ∧ ∃ z ∈ A, dist z x = d)

theorem far_sub (A : Finset Pt) (d : ℝ) : far A d ⊆ A := filter_subset _ _

theorem longer_on_row {S : Finset Pt} (hs : S ⊆ A)
    (hd : ∀ p ∈ S, dist x p = d) (hz : z ∈ A) (hne : x ≠ z) (h0 : 0 < d) :
    (S.filter fun p => d < dist z p).card ≤ (higher A d).card * 2 := by
  let T := S.filter fun p => d < dist z p
  have h : Set.MapsTo (dist z) ↑T ↑(higher A d) := by
    intro p hp
    obtain ⟨ha,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_lens.mpr ⟨z,hz,p,hs ha,
      dist_pos.mp (h0.trans hp'),rfl⟩,hp'⟩
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise h]
  refine le_trans (sum_le_card_nsmul _ _ 2 ?_) (by simp)
  intro e _
  refine le_trans (card_le_card ?_) (circles A hne d e)
  intro p hp
  obtain ⟨ha,hp'⟩ := mem_filter.mp hp
  have hm := (mem_filter.mp ha).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hm,hd p hm⟩,hp'⟩

theorem near_top_edges {r : ℕ} (hs : B ⊆ A) (hd : 0 < d)
    (hr : (higher A d).card ≤ r) :
    pairMultiplicity B d ≤ (6*r+3) * B.card := by
  let P := capped A d
  let U := B.filter P
  let V := B.filter fun x => ¬P x
  have hu : pairMultiplicity U d ≤ U.card := by
    refine diameter hd ?_
    intro x hx y hy
    exact (show capped A d y from (mem_filter.mp hy).2) x (hs (mem_filter.mp hx).1)
  have hv : inc B V d ≤ B.card * (3 * ((higher A d).card * 2) + 2) := by
    apply inc_bound
    intro x _
    have he : ∀ p ∈ row V x d, dist x p = d := fun _ hp => (mem_filter.mp hp).2
    refine pin_bound he ?_
    intro y hy
    obtain ⟨ha,hxy⟩ := mem_filter.mp hy
    have hn : ¬∀ z ∈ A, dist z y ≤ d := (mem_filter.mp ha).2
    push Not at hn
    obtain ⟨z,hz,hl⟩ := hn
    have hne : x ≠ z := by rintro rfl; exact hl.ne hxy.symm
    exact ⟨z,hne,hl.le,longer_on_row
      (fun _ hp => hs (mem_filter.mp (mem_filter.mp hp).1).1) he hz hne hd⟩
  have hdrop : pairMultiplicity B d ≤ pairMultiplicity U d + inc V B d := drop_cost B P hd
  rw [inc_symm] at hdrop
  have hU : U.card ≤ B.card := card_filter_le _ _
  have ht := Nat.mul_le_mul_left B.card hr
  nlinarith

theorem top_edges {r : ℕ} (hs : B ⊆ A) (hd : d ∈ lens A)
    (hr : (higher A d).card ≤ r) :
    pairMultiplicity B d ≤ (8*r+5) * B.card := by
  refine (near_top_edges hs (lens_pos hd) hr).trans ?_
  exact Nat.mul_le_mul_right _ (by omega)

theorem higher_sub {e : ℝ} (he : d ≤ e) : higher A e ⊆ higher A d := by
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he.trans_lt (mem_filter.mp ha).2⟩

theorem longer_total {r : ℕ} (hs : B ⊆ A) (hr : (higher A d).card ≤ r) :
    (∑ e ∈ higher A d, pairMultiplicity B e) ≤ (8*r+5)*(r+1)*B.card := by
  have he : ∀ e ∈ higher A d, pairMultiplicity B e ≤ (8*r+5)*B.card := by
    intro e hm
    exact top_edges hs (mem_filter.mp hm).1
      ((card_le_card (higher_sub (mem_filter.mp hm).2.le)).trans hr)
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [smul_eq_mul, mul_comm (8*r+5) (r+1),mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem all_rare (ha : 0 < A.card) (h : lens A ⊆ rareDistances A) :
    A.card ≤ 2 * (rareDistances A).card + 1 := by
  have hs := sum_le_card_nsmul (lens A) (pairMultiplicity A) A.card
    (fun _ hd => (mem_rare.mp (h hd)).2)
  rw [smul_eq_mul] at hs
  have hle := hs.trans (Nat.mul_le_mul_right A.card (card_le_card h))
  have hm := sum_mult A
  have ht := Nat.mul_le_mul_left A.card (show 1 ≤ A.card by omega)
  rw [mul_one] at ht
  have h1 : 2 * (∑ d ∈ lens A, pairMultiplicity A d) + A.card = A.card * A.card := by omega
  exact le_of_mul_le_mul_right (by nlinarith : A.card * A.card ≤
    (2 * (rareDistances A).card + 1) * A.card) ha

theorem high_frequent (ha : 2 * (rareDistances A).card + 1 < A.card) :
    ∃ d ∈ lens A, A.card < pairMultiplicity A d ∧
      (higher A d).card ≤ (rareDistances A).card := by
  have hf : (lens A \ rareDistances A).Nonempty := by
    by_contra h
    refine (not_le_of_gt ha) (all_rare (by omega) ?_)
    intro a hm
    by_contra hn
    exact h ⟨a,mem_sdiff.mpr ⟨hm,hn⟩⟩
  obtain ⟨d,hd,hm⟩ := (lens A \ rareDistances A).exists_max_image id hf
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hd
  refine ⟨d,hl,lt_of_not_ge (fun he => hn (mem_rare.mpr ⟨hl,he⟩)),card_le_card ?_⟩
  intro e he
  by_contra hb
  obtain ⟨he',hgt⟩ := mem_filter.mp he
  exact hgt.not_ge (hm e (mem_sdiff.mpr ⟨he',hb⟩))

theorem high_cover (hx : x ∈ A) (hy : y ∈ A) (hxy : dist x y = d) (hd : 0 < d) :
    x ∈ (insert d (higher A d)).biUnion (far A) := by
  obtain ⟨z,hz,hm⟩ := A.exists_max_image (fun z => dist z x) ⟨x,hx⟩
  have he : d ≤ dist z x := by simpa only [dist_comm y x,hxy] using hm y hy
  have hl : dist z x ∈ insert d (higher A d) := by
    rcases he.eq_or_lt with he|he
    · exact mem_insert.mpr (.inl he.symm)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_lens.mpr
        ⟨z,hz,x,hx,dist_pos.mp (hd.trans he),rfl⟩,he⟩))
  exact mem_biUnion.mpr ⟨_,hl,mem_filter.mpr ⟨hx,hm,z,hz,rfl⟩⟩

def factor (r : ℕ) := (8*r+5)*(r+1)

/-- The general class bound applies even for r=1. -/
theorem big_class (ha : 2 * (rareDistances A).card + 1 < A.card) :
    ∃ e ∈ lens A, (higher A e).card ≤ (rareDistances A).card ∧
      A.card < factor (rareDistances A).card * (far A e).card := by
  let r := (rareDistances A).card
  obtain ⟨d,hd,hm,hr⟩ := high_frequent ha
  let I := insert d (higher A d)
  let U := I.biUnion (far A)
  have hU : U ⊆ A := by
    intro p hp
    obtain ⟨a,_,hp'⟩ := mem_biUnion.mp hp
    exact far_sub _ _ hp'
  have hc : edges A d ⊆ edges U d := by
    intro p hp
    obtain ⟨hx,hy,hne,he⟩ := mem_edges.mp hp
    exact mem_edges.mpr ⟨high_cover hx hy he (lens_pos hd),
      high_cover hy hx ((dist_comm _ _).trans he) (lens_pos hd),hne,he⟩
  have hle := card_le_card hc
  rw [edges_card,edges_card] at hle
  have he : A.card < pairMultiplicity U d := by omega
  obtain ⟨e,heI,hmax⟩ := I.exists_max_image (fun e => (far A e).card)
    ⟨d,mem_insert_self _ _⟩
  have hi : e ∈ lens A ∧ d ≤ e := by
    rcases mem_insert.mp heI with rfl|ht
    · exact ⟨hd,le_rfl⟩
    · exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.le⟩
  refine ⟨e,hi.1,(card_le_card (higher_sub hi.2)).trans hr,?_⟩
  have hI : I.card ≤ r+1 := (card_insert_le _ _).trans (Nat.add_le_add_right hr 1)
  have hu : U.card ≤ (r+1) * (far A e).card := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ hmax).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hI
  exact (he.trans_le (top_edges hU hd hr)).trans_le
    ((Nat.mul_le_mul_left _ hu).trans_eq (mul_assoc _ _ _).symm)

/-- The disk at a witness supports the class strictly at the chosen point. -/
theorem far_exposed (hx : x ∈ far A d) :
    ∃ z ∈ A, dist z x = d ∧ ∀ y ∈ far A d, y ≠ x → dp z x y < d^2 := by
  obtain ⟨_,_,z,hz,he⟩ := mem_filter.mp hx
  refine ⟨z,hz,he,?_⟩
  intro y hy hne
  have hyz := (mem_filter.mp hy).2.1 z hz
  nlinarith [dot_dist z x y, dist_pos.mpr hne.symm, dist_nonneg (x := z) (y := y)]

theorem diameter_exposed (_hx : x ∈ A) (_hz : z ∈ A) (he : dist z x = d)
    (hm : ∀ p ∈ A, dist z p ≤ d) :
    ∀ y ∈ A, y ≠ x → dp z x y < d^2 := by
  intro y hy hne
  nlinarith [hm y hy, dot_dist z x y, dist_pos.mpr hne.symm,
    dist_nonneg (x := z) (y := y)]

/-! ## Incidence estimates and pinned lists -/

/- A square count for lists. The diagonal costs exactly the sum of
their sizes. This avoids a separate truncation case for many lists. -/
section Energy

variable {ι α : Type} [DecidableEq α]

def mult (I : Finset ι) (L : ι → Finset α) (a : α) :=
  (I.filter fun i => a ∈ L i).card

theorem dbl_count (I : Finset ι) (D : Finset α) (L : ι → Finset α) :
    (∑ a ∈ D, mult I L a) = ∑ i ∈ I, (D ∩ L i).card := by
  simp only [mult,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]

theorem dbl_square (I : Finset ι) (D : Finset α) (L : ι → Finset α)
    (hl : ∀ i ∈ I, L i ⊆ D) :
    (∑ a ∈ D, mult I L a ^ 2) = ∑ i ∈ I, ∑ j ∈ I, (L i ∩ L j).card := by
  calc
    _ = ∑ a ∈ D, ∑ i ∈ I, if a ∈ L i then mult I L a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,pow_two]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun i hi => ?_)
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hl i hi),dbl_count]

theorem square_count (I : Finset ι) (D : Finset α) (L : ι → Finset α)
    (hl : ∀ i ∈ I, L i ⊆ D) :
    (∑ i ∈ I, (L i).card)^2 ≤ D.card * ∑ i ∈ I, ∑ j ∈ I, (L i ∩ L j).card := by
  have hh := sum_mul_sq_le_sq_mul_sq D (fun _ => 1) (mult I L)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,dbl_square I D L hl,
    dbl_count] at hh
  have he : ∑ i ∈ I, (D ∩ L i).card = ∑ i ∈ I, (L i).card :=
    sum_congr rfl (fun i hi => by rw [inter_eq_right.mpr (hl i hi)])
  rwa [he] at hh

theorem list_bound (I : Finset ι) (D : Finset α) (L : ι → Finset α)
    (hl : ∀ i ∈ I, L i ⊆ D) {M : ℕ}
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 64 * D.card * (L i ∩ L j).card ≤ M^2) :
    64 * (∑ i ∈ I, (L i).card)^2 ≤
      64 * D.card * (∑ i ∈ I, (L i).card) + I.card^2 * M^2 := by
  have h := Nat.mul_le_mul_left 64 (square_count I D L hl)
  rw [← mul_assoc, mul_sum] at h
  refine h.trans ?_
  have hc : I.card^2*M^2 = ∑ _i ∈ I, I.card*M^2 := by
    rw [sum_const,smul_eq_mul,pow_two,mul_assoc]
  rw [mul_sum,hc,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,← add_sum_erase _ _ hi,inter_self]
  refine Nat.add_le_add_left ?_ _
  refine (sum_le_card_nsmul _ _ _ (fun j hj =>
    ho i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

end Energy

def radii (A : Finset Pt) (C : Pt) := (A.erase C).image (dist C)
def pins (A : Finset Pt) (C x : Pt) (b : ℝ) :=
  ((row A C b).erase x).image (dist x)

variable {C : Pt} {R : ℝ}

theorem radius_pin (h : R ∈ radii A C) : ∃ x ∈ A, x ≠ C ∧ dist C x = R := by
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1,he⟩

theorem row_total (A : Finset Pt) (C : Pt) :
    A.card ≤ (∑ b ∈ radii A C, (row A C b).card) + 1 := by
  have he : Set.MapsTo (dist C) ↑(A.erase C) ↑(radii A C) :=
    fun p hp => mem_image_of_mem _ hp
  have hs : (A.erase C).card ≤ ∑ b ∈ radii A C, (row A C b).card := by
    rw [card_eq_sum_card_fiberwise he]
    exact sum_le_sum (fun _ _ => card_le_card (filter_subset_filter _ (erase_subset _ _)))
  by_cases h : C ∈ A
  · rw [card_erase_of_mem h] at hs
    omega
  · rw [erase_eq_of_notMem h] at hs
    omega

theorem pin_sub (hx : x ∈ A) (C : Pt) (b : ℝ) : pins A C x b ⊆ lens A := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hne,hp'⟩ := mem_erase.mp hp
  exact mem_lens.mpr ⟨x,hx,p,(mem_filter.mp hp').1,hne.symm,rfl⟩

theorem pin_size (A : Finset Pt) (hx : x ≠ C) (b : ℝ) :
    ((row A C b).erase x).card ≤ 2 * (pins A C x b).card := by
  have h : Set.MapsTo (dist x) ↑((row A C b).erase x) ↑(pins A C x b) :=
    fun p hp => mem_image_of_mem _ hp
  rw [card_eq_sum_card_fiberwise h,mul_comm]
  refine le_trans (sum_le_card_nsmul _ _ 2 ?_) (by simp)
  intro e _
  exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    (circles A hx.symm b e)

theorem internal_size (A : Finset Pt) (hx : x ≠ C) (b : ℝ) :
    (row A C b).card ≤ 2 * (pins A C x b).card + 1 := by
  have h := pin_size A hx b
  by_cases hm : x ∈ row A C b
  · rw [card_erase_of_mem hm] at h
    omega
  · rw [erase_eq_of_notMem hm] at h
    omega

theorem cross_size (A : Finset Pt) (hx : x ≠ C) (h : dist C x ≠ R) :
    (row A C R).card ≤ 2 * (pins A C x R).card := by
  have hm : x ∉ row A C R := fun hx => h (mem_filter.mp hx).2
  simpa only [erase_eq_of_notMem hm] using pin_size A hx R

/-! ## Threshold and geometric hypotheses -/

def den (F : ℕ) := 42*F^4
def huge (A : Finset Pt) : Prop :=
  5 ≤ A.card ∧ (3*2^50) * (factor (rareDistances A).card)^38 ≤ A.card

theorem factor_big {r : ℕ} (hr : 1 ≤ r) : 26 ≤ factor r := by
  unfold factor; nlinarith

theorem factor_small {r : ℕ} (hr : 1 ≤ r) : factor r ≤ 26 * r^2 := by
  unfold factor; nlinarith

theorem huge_factor (h : huge A) : 26 ≤ factor (rareDistances A).card :=
  factor_big (rare_pos (by have := h.1; omega))

theorem factor_r (r : ℕ) : 2*r+3 ≤ factor r := by
  unfold factor; nlinarith

theorem den_size {F n : ℕ} (hf : 26 ≤ F) (hn : (3*2^50) * F^38 ≤ n) :
    (64^3 * 8 * 729 * 16) * (den F)^8 ≤ n := by
  have h : 64^3 * 8 * 729 * 16 * 42^8 ≤ (3*2^50) * F^6 := by
    calc
      _ ≤ (3*2^50) * 26^6 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)
  calc
    _ = 64^3 * 8 * 729 * 16 * 42^8 * F^32 := by unfold den; ring
    _ ≤ (3*2^50) * F^6 * F^32 := Nat.mul_le_mul_right _ h
    _ = (3*2^50) * F^38 := by ring
    _ ≤ _ := hn

theorem den_basic {F n : ℕ} (hf : 26 ≤ F) (hn : (3*2^50) * F^38 ≤ n) :
    4*F*den F ≤ n := by
  have h : F^5 ≤ F^38 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ = 168*F^5 := by unfold den; ring
    _ ≤ (3*2^50) * F^38 := Nat.mul_le_mul (by norm_num) h
    _ ≤ _ := hn

theorem huge_room (ha : huge A) :
    2 * (rareDistances A).card + 1 < A.card := by
  have hf := huge_factor ha
  have h := den_basic hf ha.2
  have hd : 1 ≤ den (factor (rareDistances A).card) := by
    unfold den; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have := Nat.mul_le_mul_left (4 * factor (rareDistances A).card) hd
  rw [mul_one] at this
  have := factor_r (rareDistances A).card
  omega

theorem overlap_num {F n s T k : ℕ}
    (hf : 26 ≤ F) (hn : (3*2^50) * F^38 ≤ n) (hs : 2*s+1 ≤ 2*n)
    (ht : n ≤ den F * T) (htn : T ≤ n)
    (hk : (k-8)^3 * T^2 ≤ 729 * (2*s+1)^4) : 64*s*k ≤ T^2 := by
  have hn0 : 0 < n := by omega
  have ht0 : 0 < T := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ht; omega)
  have hd : 0 < den F := by unfold den; positivity
  have hkc : k^3 * T^2 ≤ 8 * 729 * 16 * n^4 := by
    by_cases h : 16 ≤ k
    · calc
        _ ≤ (2*(k-8))^3 * T^2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = 8 * ((k-8)^3 * T^2) := by ring
        _ ≤ 8 * (729 * (2*s+1)^4) := Nat.mul_le_mul_left _ hk
        _ ≤ 8 * (729 * (2*n)^4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
        _ = _ := by ring
    · exact Nat.mul_le_mul ((Nat.pow_le_pow_left (show k ≤ 16 by omega) 3).trans
        (by norm_num))
        ((Nat.pow_le_pow_left htn 2).trans (Nat.pow_le_pow_right hn0 (by decide)))
  have he : (64*n*k)^3 * ((den F)^8 * T^2) ≤ (T^2)^3 * ((den F)^8 * T^2) := by
    calc
      _ = 64^3 * n^3 * (den F)^8 * (k^3*T^2) := by ring
      _ ≤ 64^3 * n^3 * (den F)^8 * (8*729*16*n^4) := Nat.mul_le_mul_left _ hkc
      _ = (64^3*8*729*16 * (den F)^8) * n^7 := by ring
      _ ≤ n * n^7 := Nat.mul_le_mul_right _ (den_size hf hn)
      _ = n^8 := by ring
      _ ≤ (den F * T)^8 := Nat.pow_le_pow_left ht _
      _ = _ := by ring
  have hc := le_of_mul_le_mul_right he (by positivity)
  refine le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 64
    (show s ≤ n by omega))) ?_
  exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge hc)

theorem final_size (ha : huge A) (ht : A.card ≤ den (factor (rareDistances A).card) *
    (row A C R).card) : 4 * (2*(rareDistances A).card+3) ≤ (row A C R).card := by
  have hf := huge_factor ha
  have h := (den_basic hf ha.2).trans ht
  rw [mul_comm (den _)] at h
  have hd : 0 < den (factor (rareDistances A).card) := by unfold den; positivity
  exact (Nat.mul_le_mul_left 4 (factor_r _)).trans (le_of_mul_le_mul_right h hd)

theorem not_huge_power (h : ∀ A, ¬ huge A) : powerBound := by
  apply of_poly
  intro A ha
  let r := (rareDistances A).card
  have hr : 1 ≤ r := rare_pos (by omega)
  have hh : A.card < (3*2^50) * (factor r)^38 :=
    lt_of_not_ge fun hn => h A ⟨ha,hn⟩
  have hu := hh.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factor_small hr) 38))
  have hc : (A.card : ℝ) < (3*2^50) * (26*(r:ℝ)^2)^38 := by exact_mod_cast hu
  have hnum : (3*2^50 : ℝ) * 26^38 ≤ scale := by unfold scale; norm_num
  apply lt_of_lt_of_le hc
  rw [mul_pow,← mul_assoc,← pow_mul]
  exact mul_le_mul_of_nonneg_right hnum (by positivity)

theorem max_circle (ha : 2 ≤ A.card) :
    ∃ C R, R ∈ radii A C ∧ ∀ z b, 0 < b → (row A z b).card ≤ (row A C R).card := by
  let S := (range (A.card+1)).filter fun t =>
    ∃ z b, b ∈ radii A z ∧ (row A z b).card = t
  have he : ∀ z b, b ∈ radii A z → (row A z b).card ∈ S :=
    fun z b hb => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)),
      z,b,hb,rfl⟩
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp ha
  have hs : S.Nonempty :=
    ⟨_,he u (dist u v) (mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,hv⟩))⟩
  obtain ⟨t,ht,hm⟩ := S.exists_max_image id hs
  obtain ⟨C,R,hr,hc⟩ := (mem_filter.mp ht).2
  refine ⟨C,R,hr,?_⟩
  intro z b hb
  rw [hc]
  by_cases hn : (row A z b).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨ha',hbp⟩ := mem_filter.mp hp
    exact hm _ (he z b (mem_image.mpr ⟨p,mem_erase.mpr
      ⟨(dist_pos.mp (hbp.symm ▸ hb : 0 < dist z p)).symm,ha'⟩,hbp⟩))
  · simp [not_nonempty_iff_eq_empty.mp hn]

structure Scene (A : Finset Pt) (C : Pt) (R d : ℝ) : Prop where
  large : huge A
  radius : R ∈ radii A C
  maximum : ∀ z b, 0 < b → (row A z b).card ≤ (row A C R).card
  level : d ∈ lens A
  high : (higher A d).card ≤ (rareDistances A).card
  size : A.card < factor (rareDistances A).card * (far A d).card

def fac (A : Finset Pt) := factor (rareDistances A).card
def pop (A : Finset Pt) (C : Pt) (R : ℝ) := (row A C R).card

theorem scene_exists (ha : huge A) : ∃ C R d, Scene A C R d := by
  obtain ⟨C,R,hr,hmax⟩ := max_circle (show 2 ≤ A.card by have := ha.1; omega)
  obtain ⟨d,hd,hh,hs⟩ := big_class (huge_room ha)
  exact ⟨C,R,d,ha,hr,hmax,hd,hh,hs⟩

theorem scene_count (h : Scene A C R d) :
    2 * (lens A).card + 1 ≤ 2*A.card := by
  have hr := huge_room h.large
  have hl := few_lengths (A := A) (by omega)
  omega

theorem other_center (A : Finset Pt) (hz : z ≠ C) (b : ℝ) :
    (row A z b).card ≤ 2*(radii A C).card+1 := by
  let D := row A z b
  have he : Set.MapsTo (dist C) ↑(D.erase C) ↑(radii A C) := by
    intro p hp
    obtain ⟨hn,hm⟩ := mem_erase.mp hp
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hn,(mem_filter.mp hm).1⟩)
  have hs : (D.erase C).card ≤ (radii A C).card*2 := by
    rw [card_eq_sum_card_fiberwise he]
    refine le_trans (sum_le_card_nsmul _ _ 2 ?_) (by simp)
    intro e _
    exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
      (circles A hz b e)
  change D.card ≤ _
  by_cases hc : C ∈ D
  · rw [card_erase_of_mem hc] at hs
    omega
  · rw [erase_eq_of_notMem hc] at hs
    omega

/-! ## N003. Rows, discards and rank triples -/

/- N003 to N005. A polygon order is specified by its successor map.
Only the supporting-line property of the sides is needed here. -/
def polygon (H : Finset Pt) (u : Pt → Pt) : Prop :=
  ∀ p ∈ H, u p ∈ H ∧ u p ≠ p ∧
    ∀ q ∈ H, q ≠ p → q ≠ u p → 0 < det p (u p) q

def hits (H : Finset Pt) (u : Pt → Pt) (p q : Pt) :=
  (H ×ˢ H).filter fun v => dist p v.1 = dist q v.2 ∧
    dist (u p) v.1 = dist (u q) v.2 ∧ dist (u (u p)) v.1 = dist (u (u q)) v.2

def matchCount (H : Finset Pt) (u : Pt → Pt) :=
  ∑ p ∈ H, ∑ q ∈ H, (hits H u p q).card

def goodOrder (A : Finset Pt) (d : ℝ) (a : ℕ) (u : Pt → Pt) : Prop :=
  polygon (far A d) u ∧
  a * (far A d).card^3 ≤ 1000 * fac A^3 * matchCount (far A d) u

def firstDen (F : ℕ) := 165 * F^7

def N003 : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    (firstDen (fac A) * pop A C R < A.card → ∃ u, goodOrder A d 92 u) ∧
    (den (fac A) * pop A C R < A.card → ∃ u, goodOrder A d 87 u)

theorem class_size (h : Scene A C R d) :
    (3*2^50) * fac A^37 ≤ (far A d).card := by
  have hf : 26 ≤ fac A := huge_factor h.large
  have hc : (3*2^50) * fac A^38 < fac A * (far A d).card := h.large.2.trans_lt h.size
  apply le_of_mul_le_mul_left _ (by omega : 0 < fac A)
  exact le_trans (by apply le_of_eq; ring) hc.le

theorem class_three (h : Scene A C R d) : 2 < (far A d).card := by
  have hf : 26 ≤ fac A := huge_factor h.large
  have hl := class_size h
  have he : 1 ≤ fac A^37 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/- N003. Ordered discards, via summation over the witness multiplicity
levels. The diagonal has no cost here. -/
def longer (B : Finset Pt) (d : ℝ) := (B ×ˢ B).filter fun p => d < dist p.1 p.2

theorem longer_size (h : Scene A C R d) (hs : B ⊆ A) :
    (longer B d).card ≤ 2 * fac A * B.card := by
  let f := fun p : Pt × Pt => dist p.1 p.2
  have hf : Set.MapsTo f ↑(longer B d) ↑(higher A d) := by
    intro p hp
    obtain ⟨ha,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp ha
    exact mem_filter.mpr ⟨mem_lens.mpr ⟨_,hs hx,_,hs hy,
      dist_pos.mp ((lens_pos h.level).trans he),rfl⟩,he⟩
  rw [card_eq_sum_card_fiberwise hf]
  have hh : 2 * fac A * B.card = 2 * ((8*(rareDistances A).card+5)*
      ((rareDistances A).card+1)*B.card) := mul_assoc _ _ _
  rw [hh]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (longer_total hs h.high))
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [← edges_card,edges_eq_prod (lens_pos (mem_filter.mp he).1)]
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

theorem layers {n T : ℕ} (h : n ≤ T) :
    (∑ k ∈ range T, if k < n then 1 else 0) = n := by
  have hs : (range T).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hk => ⟨hk.trans_le h,hk⟩⟩
  rw [sum_boole,hs,card_range,Nat.cast_id]

def heavy (A : Finset Pt) (w : Pt → ℕ) (k : ℕ) := A.filter fun x => k < w x

theorem layer_sum (A : Finset Pt) (w : Pt → ℕ) (T : ℕ) (hw : ∀ x ∈ A, w x ≤ T) :
    (∑ k ∈ range T, (heavy A w k).card) = ∑ x ∈ A, w x := by
  simp only [heavy,card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun x hx => layers (hw x hx))

theorem weighted_long (h : Scene A C R d) (w : Pt → ℕ) {T : ℕ}
    (hw : ∀ x ∈ A, w x ≤ T) :
    (∑ p ∈ longer A d, w p.1 * w p.2) ≤ T * (2 * fac A) * (∑ x ∈ A, w x) := by
  have hs (k : ℕ) : ((longer A d).filter fun p => k < min (w p.1) (w p.2)) =
      longer (heavy A w k) d := by
    ext p
    simp only [longer,heavy,mem_filter,mem_product,lt_min_iff]
    tauto
  calc
    _ ≤ ∑ p ∈ longer A d, T * ∑ k ∈ range T,
        if k < min (w p.1) (w p.2) then 1 else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [layers (le_trans (min_le_left _ _) (hw _ hx))]
      rcases le_total (w p.1) (w p.2) with hle|hle
      · rw [min_eq_left hle,mul_comm (w p.1)]
        exact Nat.mul_le_mul_right _ (hw _ hy)
      · rw [min_eq_right hle]
        exact Nat.mul_le_mul_right _ (hw _ hx)
    _ = T * ∑ k ∈ range T, (longer (heavy A w k) d).card := by
      rw [← mul_sum,sum_comm]
      simp_rw [← card_filter,hs]
    _ ≤ T * ∑ k ∈ range T, 2 * fac A * (heavy A w k).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => longer_size h (filter_subset _ _))
    _ = _ := by rw [← mul_sum,layer_sum A w T hw,mul_assoc T]

def discards (H : Finset Pt) (a : Pt → Pt) (d : ℝ) :=
  (H ×ˢ H).filter fun p => d < dist (a p.1) (a p.2)

theorem discard_bound (h : Scene A C R d) (a : Pt → Pt)
    (ha : ∀ x ∈ far A d, a x ∈ A ∧ dist (a x) x = d) :
    (discards (far A d) a d).card ≤
      pop A C R * (2 * fac A) * (far A d).card := by
  let H := far A d
  let w := fun z => (H.filter fun x => a x = z).card
  have hw : ∀ z ∈ A, w z ≤ pop A C R := by
    intro z _
    refine (card_le_card ?_).trans (h.maximum z d (lens_pos h.level))
    intro x hx
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨far_sub A d hm,by rw [← he]; exact (ha _ hm).2⟩
  have he : H.card = ∑ z ∈ A, w z :=
    card_eq_sum_card_fiberwise (f := a) (fun x hx => (ha x hx).1)
  let f := fun p : Pt × Pt => (a p.1,a p.2)
  have hm : Set.MapsTo f ↑(discards H a d) ↑(longer A d) := by
    intro p hp
    obtain ⟨hm,hgt⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(ha _ hx).1,(ha _ hy).1⟩,hgt⟩
  change (discards H a d).card ≤ _ * H.card
  rw [he,card_eq_sum_card_fiberwise hm]
  refine le_trans (sum_le_sum ?_) (weighted_long h w hw)
  intro p _
  unfold w
  rw [← card_product]
  apply card_le_card
  intro q hq
  obtain ⟨hq',he'⟩ := mem_filter.mp hq
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hq').1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,congrArg Prod.fst he'⟩,
    mem_filter.mpr ⟨hy,congrArg Prod.snd he'⟩⟩

theorem far_deg (A : Finset Pt) (hd : d ∈ lens A) :
    (edges (far A d) d).card ≤ 2*(far A d).card := by
  rw [edges_card]
  apply Nat.mul_le_mul_left
  apply diameter (lens_pos hd)
  exact fun x hx _ hy => (mem_filter.mp hy).2.1 x (far_sub _ _ hx)

variable {H : Finset Pt}

/- Counting rank triples with integral cutoff L. The first rank and
direction share one label. The two gaps are stored minus one. -/
abbrev Key := ℕ × ℕ × ℕ
def span (v : Key) := v.2.1 + v.2.2 + 2
def wt (L : ℕ) (v : Key) := L - span v

theorem triangular (m : ℕ) :
    2 * (∑ j ∈ range m, (m - (j+1))) + m = m^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,zero_add,Nat.add_sub_cancel]
    nlinarith

theorem triangular_long {m L : ℕ} (h : m ≤ L) :
    2 * (∑ j ∈ range L, (m - (j+1))) + m = m^2 := by
  have he : ∑ j ∈ range m, (m - (j+1)) = ∑ j ∈ range L, (m - (j+1)) := by
    apply sum_subset (range_mono h)
    intro i _ hi
    simp only [mem_range] at hi
    omega
  rw [← he,triangular]

theorem tetra (L : ℕ) :
    6 * (∑ i ∈ range L, ∑ j ∈ range L, (L - (i+j+2))) +
      3*L^2 = L^3 + 2*L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ']
    have hs : (∑ i ∈ range L, ∑ j ∈ range (L+1), (L+1 - (i+1+j+2))) =
        ∑ i ∈ range L, ∑ j ∈ range L, (L - (i+j+2)) := by
      apply sum_congr rfl
      intro i _
      rw [sum_range_succ,Nat.sub_eq_zero_of_le (by omega : L+1 ≤ i+1+L+2),add_zero]
      exact sum_congr rfl fun j _ => by omega
    rw [hs]
    have he : (∑ j ∈ range (L+1), (L+1 - (0+j+2))) =
        ∑ j ∈ range (L+1), (L - (j+1)) :=
      sum_congr rfl fun j _ => by omega
    rw [he]
    have hl := triangular_long (Nat.le_succ L)
    nlinarith

theorem grid_bound (K : Finset Key) (s L : ℕ) (h : ∀ v ∈ K, v.1 < 2*s) :
    3 * (∑ v ∈ K, wt L v) ≤ s * L^3 := by
  let G := range (2*s) ×ˢ (range L ×ˢ range L)
  have hg : ∑ v ∈ K, wt L v ≤ ∑ v ∈ G, wt L v := by
    rw [← sum_filter_of_ne (p := fun v => v ∈ G) (s := K) (f := wt L)]
    · exact sum_le_sum_of_subset (fun _ hv => (mem_filter.mp hv).2)
    · intro v hv hn
      unfold wt span at hn
      exact mem_product.mpr ⟨mem_range.mpr (h v hv),mem_product.mpr
        ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩
  have he : 6 * (∑ i ∈ range L, ∑ j ∈ range L, (L - (i+j+2))) ≤ L^3 := by
    have := tetra L
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) L]
  refine (Nat.mul_le_mul_left _ hg).trans ?_
  unfold G wt span
  simp only [sum_product,sum_const,smul_eq_mul,card_range]
  exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul_left s he)

theorem weighted_cs (K : Finset Key) (f : Key → ℕ) (w : Key → ℕ) (L : ℕ)
    (hw : ∀ v, w v ≤ L) :
    (∑ v ∈ K, w v * f v)^2 ≤ (∑ v ∈ K, w v) * (L * ∑ v ∈ K, f v^2) := by
  let J := K.biUnion fun v => (range (w v)).image fun i => (v,i)
  let g := fun p : Key × ℕ => f p.1
  have hs (k : Key → ℕ) :
      (∑ p ∈ J, k p.1) = ∑ v ∈ K, w v * k v := by
    unfold J
    rw [sum_biUnion]
    · refine sum_congr rfl fun v _ => ?_
      rw [sum_image]
      · simp
      · exact fun _ _ _ _ he => (Prod.mk.inj he).2
    · intro a _ b _ hn
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,he⟩ := mem_image.mp hq
      exact hn (Prod.mk.inj he).1.symm
  have hh := sum_mul_sq_le_sq_mul_sq J (fun _ => 1) g
  simp only [one_mul,one_pow,g] at hh
  rw [hs f,hs (fun _ => 1),hs (fun v => f v^2)] at hh
  simp only [mul_one] at hh
  refine hh.trans (Nat.mul_le_mul_left _ ?_)
  rw [mul_sum]
  exact sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hw v)

def freq (X : Finset (Pt × Pt)) (f : Pt × Pt → Key) (v : Key) :=
  (X.filter fun p => f p = v).card

def compatible (X : Finset (Pt × Pt)) (H : Finset Pt) (u : Pt → Pt)
    (f : Pt × Pt → Key) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, f v = f w → (v.2,w.2) ∈ hits H u v.1 w.1

theorem code_energy {X : Finset (Pt × Pt)} {f : Pt × Pt → Key} {u : Pt → Pt}
    (hs : X ⊆ H ×ˢ H) (hc : compatible X H u f) :
    (∑ v ∈ X.image f, freq X f v ^ 2) ≤ matchCount H u := by
  let E := (X ×ˢ X).filter fun e => f e.1 = f e.2
  have h₁ : Set.MapsTo (fun e : (Pt × Pt) × (Pt × Pt) => f e.1) ↑E ↑(X.image f) :=
    fun e he => mem_image_of_mem _ (mem_product.mp (mem_filter.mp he).1).1
  have h₂ : Set.MapsTo (fun e : (Pt × Pt) × (Pt × Pt) => (e.1.1,e.2.1)) ↑E ↑(H ×ˢ H) :=
    fun e he => by
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp he).1
      exact mem_product.mpr ⟨(mem_product.mp (hs hx)).1,(mem_product.mp (hs hy)).1⟩
  calc
    _ = E.card := by
      rw [card_eq_sum_card_fiberwise h₁]
      refine sum_congr rfl fun v _ => ?_
      unfold freq
      rw [pow_two,← card_product]
      apply congrArg Finset.card
      ext e
      simp only [E,mem_product,mem_filter]
      grind
    _ ≤ ∑ pq ∈ H ×ˢ H, (hits H u pq.1 pq.2).card := by
      rw [card_eq_sum_card_fiberwise h₂]
      apply sum_le_sum
      intro pq _
      apply card_le_card_of_injOn (fun e => (e.1.2,e.2.2))
      · intro e he
        obtain ⟨he',heq⟩ := mem_filter.mp he
        obtain ⟨hm,hf⟩ := mem_filter.mp he'
        obtain ⟨hx,hy⟩ := mem_product.mp hm
        change (e.1.1,e.2.1) = pq at heq
        subst pq
        exact hc _ hx _ hy hf
      · intro e he e' he' heq
        have he₁ : (e.1.1,e.2.1) = pq := (mem_filter.mp he).2
        have he₂ : (e'.1.1,e'.2.1) = pq := (mem_filter.mp he').2
        have h := Prod.mk.inj (he₁.trans he₂.symm)
        exact Prod.ext (Prod.ext h.1 (Prod.mk.inj heq).1) (Prod.ext h.2 (Prod.mk.inj heq).2)
    _ = _ := sum_product _ _ _

theorem rank_ineq {X : Finset (Pt × Pt)} {f : Pt × Pt → Key} {u : Pt → Pt}
    {s : ℕ} (hs : X ⊆ H ×ˢ H) (hc : compatible X H u f)
    (hkey : ∀ v ∈ X, (f v).1 < 2*s) (L : ℕ) :
    3 * (∑ v ∈ X, wt L (f v))^2 ≤ s * L^4 * matchCount H u := by
  let K := X.image f
  have ht : ∀ v ∈ K, v.1 < 2*s := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hkey w hw
  have he : (∑ v ∈ X, wt L (f v)) = ∑ k ∈ K, wt L k * freq X f k := by
    have hh : ∀ v ∈ X, f v ∈ K := fun v hv => mem_image_of_mem _ hv
    rw [← sum_fiberwise_of_maps_to hh]
    apply sum_congr rfl
    intro k _
    have hu : (∑ v ∈ X with f v = k, wt L (f v)) =
        ∑ _v ∈ X with f _v = k, wt L k := by
      exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
    rw [hu,sum_const,smul_eq_mul,mul_comm]
    rfl
  rw [he]
  have hu := weighted_cs K (freq X f) (wt L) L (fun v => Nat.sub_le _ _)
  calc
    _ ≤ 3 * ((∑ v ∈ K, wt L v) * (L * (∑ v ∈ K, freq X f v ^ 2))) :=
      Nat.mul_le_mul_left _ hu
    _ = 3 * (∑ v ∈ K, wt L v) * (L * (∑ v ∈ K, freq X f v ^ 2)) :=
      (mul_assoc _ _ _).symm
    _ ≤ s * L^3 * (L * matchCount H u) :=
      Nat.mul_le_mul (grid_bound K s L ht) (Nat.mul_le_mul_left _ (code_energy hs hc))
    _ = _ := by ring

theorem weight_lower (X : Finset (Pt × Pt)) (f : Pt × Pt → Key) (L : ℕ) :
    L * X.card ≤ (∑ v ∈ X, wt L (f v)) + ∑ v ∈ X, span (f v) := by
  rw [← sum_add_distrib]
  have he : L * X.card = ∑ _v ∈ X, L := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [he]
  exact sum_le_sum fun _ _ => by unfold wt; omega

theorem rank_number {F m s W E : ℕ} (hf : 0 < F) (hm : 0 < m)
    (hs : 2000*s ≤ 1001*F*m) (hw : 1992*F*m^2 ≤ 1000*W)
    (he : 3*W^2 ≤ s*(4*F)^4*E) : 92*m^3 ≤ 1000*F^3*E := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 256*1001*1000*F^2*m)
  calc
    _ = (256*1001*1000*92)*(F^2*m^4) := by ring
    _ ≤ (3*2000*1992^2)*(F^2*m^4) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 3*2000*(1992*F*m^2)^2 := by ring
    _ ≤ 3*2000*(1000*W)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
    _ = 2000 * 1000^2 * (3*W^2) := by ring
    _ ≤ 2000 * 1000^2 * (s*(4*F)^4*E) := Nat.mul_le_mul_left _ he
    _ = (2000*s)*(1000^2*(4*F)^4*E) := by ring
    _ ≤ (1001*F*m)*(1000^2*(4*F)^4*E) := Nat.mul_le_mul_right _ hs
    _ = _ := by ring

theorem rank_lower {F m s W X V : ℕ}
    (hs : 2000*s ≤ 1001*F*m) (hx : 999*m^2 ≤ 1000*X)
    (hv : V ≤ 4*s*m) (hw : 4*F*X ≤ W+V) : 1992*F*m^2 ≤ 1000*W := by
  have ha := Nat.mul_le_mul_left (4*F) hx
  have hb := Nat.mul_le_mul_right (2*m) hs
  nlinarith

theorem rank_s (h : Scene A C R d) :
    2000*(lens A).card ≤ 1001 * fac A * (far A d).card := by
  have h₁ := few_lengths (A := A) (by have := h.large.1; omega)
  have h₂ : 2000 * (rareDistances A).card ≤ A.card := by
    have hf : 26 ≤ fac A := huge_factor h.large
    have hs : 2*(rareDistances A).card+3 ≤ fac A := factor_r _
    have ht : fac A ≤ fac A^38 := Nat.le_self_pow (by decide) _
    have hu : (3*2^50) * fac A^38 ≤ A.card := h.large.2
    omega
  have h₃ : A.card < fac A * (far A d).card := h.size
  rw [mul_assoc]
  omega

theorem rank_occ {X D Z : ℕ} (h : Scene A C R d)
    (ht : den (fac A) * pop A C R < A.card)
    (hd : D ≤ pop A C R * (2 * fac A) * (far A d).card)
    (hz : Z ≤ 2*(far A d).card)
    (hx : (far A d).card^2 ≤ X + 3*(D + Z + (far A d).card) + 4*(far A d).card) :
    999 * (far A d).card^2 ≤ 1000 * X := by
  let F := fac A
  let m := (far A d).card
  let T := pop A C R
  have hf : 26 ≤ F := huge_factor h.large
  have hm : 26000 ≤ m := by
    have h₁ : (3*2^50)*F^37 ≤ m := class_size h
    have h₂ : 1 ≤ F^37 := pow_pos (by omega : 0 < F) 37
    omega
  have hsmall : 12000 * F * T ≤ m := by
    have hc : 12000 ≤ 42*F^2 := le_trans (by norm_num : 12000 ≤ 42*26^2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _))
    apply le_of_mul_le_mul_left _ (by omega : 0 < F)
    calc
      _ = 12000 * (F^2*T) := by ring
      _ ≤ 42*F^2*(F^2*T) := Nat.mul_le_mul_right _ hc
      _ = den F * T := by unfold den; ring
      _ ≤ _ := (ht.trans h.size).le
  change D ≤ T * (2*F) * m at hd
  change Z ≤ 2*m at hz
  change m^2 ≤ X + 3*(D+Z+m)+4*m at hx
  change 999*m^2 ≤ _
  have h₁ := Nat.mul_le_mul_right m hsmall
  have h₂ := Nat.mul_le_mul_right m hm
  nlinarith

/-- Remaining geometric and ordering step of N003. The keys consist
of oriented first rank and two successive positive gaps minus one. -/
def Rows : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
  den (fac A) * pop A C R < A.card →
  ∀ a : Pt → Pt, (∀ x ∈ far A d, a x ∈ A ∧ dist (a x) x = d) →
    ∃ u X f, polygon (far A d) u ∧ X ⊆ far A d ×ˢ far A d ∧
      compatible X (far A d) u f ∧ (∀ v ∈ X, (f v).1 < 2*(lens A).card) ∧
      (far A d).card^2 ≤ X.card +
        3*((discards (far A d) a d).card + (edges (far A d) d).card + (far A d).card) +
        4*(far A d).card ∧
      (∑ v ∈ X, span (f v)) ≤ 4*(lens A).card*(far A d).card

theorem from_rows (rows : Rows) : N003 := by
  intro A C R d h
  have hf : 26 ≤ fac A := huge_factor h.large
  have hmain : den (fac A) * pop A C R < A.card → ∃ u, goodOrder A d 92 u := by
    intro ht
    have hw : ∀ x ∈ far A d, ∃ z ∈ A, dist z x = d :=
      fun x hx => (mem_filter.mp hx).2.2
    choose! a ha using hw
    obtain ⟨u,X,f,hu,hs,hc,hk,hx,hv⟩ := rows A C R d h ht a ha
    have hn := rank_occ h ht (discard_bound h a ha) (far_deg A h.level) hx
    have hl := rank_lower (rank_s h) hn hv (weight_lower X f (4*fac A))
    exact ⟨u,hu,rank_number (by omega) (by have := class_three h; omega)
      (rank_s h) hl (rank_ineq hs hc hk _)⟩
  constructor
  · intro ht
    have hd : den (fac A) ≤ firstDen (fac A) :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    exact hmain ((Nat.mul_le_mul_right _ hd).trans_lt ht)
  · intro ht
    obtain ⟨u,hu,hq⟩ := hmain ht
    exact ⟨u,hu,(Nat.mul_le_mul_right _ (by decide : 87 ≤ 92)).trans hq⟩

/-! ## N004. Rigid maps and the residual equation -/

def overlap (H : Finset Pt) (g : Pt → Pt) := (H.image g) ∩ H

def direct (g : Pt → Pt) : Prop :=
  Isometry g ∧ ∀ x y z, det (g x) (g y) (g z) = det x y z

def mapsTriple (u : Pt → Pt) (p q : Pt) (g : Pt → Pt) : Prop :=
  direct g ∧ g p = q ∧ g (u p) = u q ∧ g (u (u p)) = u (u q)

/-- The non-rigid case includes at most T hits if the residual
is circular. Otherwise the bound uses the conic argument of N004. -/
def N004 : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    ∀ u, polygon (far A d) u → ∀ p ∈ far A d, ∀ q ∈ far A d,
    (∃ g, mapsTriple u p q g) ∨
    1000 * fac A^3 * (hits (far A d) u p q).card ≤
      max (6 * (far A d).card) (1000 * fac A^3 * pop A C R)

theorem direct_unique {u : Pt → Pt} {p q : Pt} {g : Pt → Pt}
    (hd : mapsTriple u p q g) (ht : det q (u q) (u (u q)) ≠ 0)
    {v : Pt × Pt} {H : Finset Pt} (hv : v ∈ hits H u p q) :
    g v.1 = v.2 := by
  obtain ⟨⟨hi,_⟩,hp,hu,huu⟩ := hd
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hv
  have he (x : Pt) : dist (g x) (g v.1) = dist x v.1 := hi.dist_eq _ _
  have hq : dist q (g v.1) = dist q v.2 := by rw [← h₁,← he p,hp]
  have huq : dist (u q) (g v.1) = dist (u q) v.2 := by rw [← h₂,← he (u p),hu]
  have hvq : dist (u (u q)) (g v.1) = dist (u (u q)) v.2 := by
    rw [← h₃,← he (u (u p)),huu]
  have hl : dp q (u q) (g v.1) = dp q (u q) v.2 := by
    linarith [dot_dist q (u q) (g v.1),dot_dist q (u q) v.2,
      congrArg (fun a : ℝ => a^2) hq,congrArg (fun a : ℝ => a^2) huq]
  have hr : dp q (u (u q)) (g v.1) = dp q (u (u q)) v.2 := by
    linarith [dot_dist q (u (u q)) (g v.1),dot_dist q (u (u q)) v.2,
      congrArg (fun a : ℝ => a^2) hq,congrArg (fun a : ℝ => a^2) hvq]
  have hn : q ≠ u q := by
    intro h
    have : det q (u q) (u (u q)) = 0 := by rw [← h]; simp [det]
    exact ht this
  apply same_coord hn hl
  apply mul_left_cancel₀ ht
  have hf := frame q (u q) (u (u q)) (g v.1)
  rw [hl,hr,frame] at hf
  exact (add_left_cancel hf).symm

theorem rigid_count {u : Pt → Pt} {p q : Pt} {g : Pt → Pt} {H : Finset Pt}
    (hd : mapsTriple u p q g) (ht : det q (u q) (u (u q)) ≠ 0) :
    (hits H u p q).card ≤ (overlap H g).card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro v hv
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hv).1
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,hx,direct_unique hd ht hv⟩,hy⟩
  · intro v hv w hw he
    apply Prod.ext _ he
    apply hd.1.1.injective
    exact (direct_unique hd ht hv).trans (he.trans (direct_unique hd ht hw).symm)

theorem nonflat {u : Pt → Pt} {H : Finset Pt} (ho : polygon H u)
    (hh : 2 < H.card) (q : Pt) (hq : q ∈ H) : det q (u q) (u (u q)) ≠ 0 := by
  obtain ⟨hu,hn,hm⟩ := ho q hq
  obtain ⟨hv,hv',hm'⟩ := ho _ hu
  by_cases he : u (u q) = q
  · have h : ¬ H ⊆ {q,u q} := fun hs => hh.not_ge ((card_le_card hs).trans card_le_two)
    obtain ⟨p,hp,hpn⟩ := not_subset.mp h
    simp only [mem_insert,mem_singleton,not_or] at hpn
    have h₁ := hm p hp hpn.1 hpn.2
    rw [he] at hm'
    have h₂ := hm' p hp hpn.2 hpn.1
    unfold det at h₁ h₂
    linarith
  · exact (hm _ hv he hv').ne'

/-- Distinct oriented sides of a strict convex polygon cannot have
the same vector. -/
theorem side_unique {u : Pt → Pt} {H : Finset Pt} (ho : polygon H u)
    {p q : Pt} (hp : p ∈ H) (hq : q ∈ H) (he : u p - p = u q - q) : p = q := by
  have hdet : det p (u p) q = -det q (u q) p := by
    have he₀ := congrArg (fun v : Pt => v 0) he
    have he₁ := congrArg (fun v : Pt => v 1) he
    change u p 0 - p 0 = u q 0 - q 0 at he₀
    change u p 1 - p 1 = u q 1 - q 1 at he₁
    unfold det
    rw [he₀,he₁]; ring
  by_contra hn
  have h₁ : 0 ≤ det p (u p) q := by
    by_cases h : q = u p
    · rw [h]; unfold det; apply le_of_eq; ring
    · exact ((ho p hp).2.2 q hq (Ne.symm hn) h).le
  have h₂ : 0 ≤ det q (u q) p := by
    by_cases h : p = u q
    · rw [h]; unfold det; apply le_of_eq; ring
    · exact ((ho q hq).2.2 p hp hn h).le
  have he₁ : q = u p := by
    by_contra h
    linarith [(ho p hp).2.2 q hq (Ne.symm hn) h]
  have he₂ : p = u q := by
    by_contra h
    linarith [(ho q hq).2.2 p hp hn h]
  rw [← he₁,← he₂] at he
  apply hn
  apply PiLp.ext
  intro i
  have hi := congrArg (fun v : Pt => v i) he
  change q i - p i = p i - q i at hi
  change p i = q i
  linarith

structure Family (H I : Finset Pt) (p : Pt) (g : Pt → Pt → Pt) : Prop where
  sub : I ⊆ H
  base : p ∈ H
  maps : ∀ i ∈ I, direct (g i) ∧ g i p = i
  angles : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ v, g i v - g i p ≠ g j v - g j p

def mass (H I : Finset Pt) (g : Pt → Pt → Pt) := ∑ i ∈ I, (overlap H (g i)).card

theorem average_row {H : Finset Pt} {u : Pt → Pt} {a b : ℕ} (hh : 2 < H.card)
    (hs : a * H.card^3 ≤ b * matchCount H u) :
    ∃ p ∈ H, a * H.card^2 ≤ b * ∑ q ∈ H, (hits H u p q).card := by
  have he : (∑ _p ∈ H, a*H.card^2) ≤ ∑ p ∈ H, b * ∑ q ∈ H, (hits H u p q).card := by
    rw [sum_const, smul_eq_mul,← mul_sum]
    exact le_trans (by apply le_of_eq; ring) hs
  exact exists_le_of_sum_le (card_pos.mp (by omega)) he

theorem many_maps (conics : N004) (h : Scene A C R d) {u : Pt → Pt} {a b : ℕ}
    (hs : goodOrder A d a u) (hb : 6 ≤ b) (_ha : b ≤ a)
    (ht : 1000 * fac A^3 * pop A C R ≤ b * (far A d).card) :
    ∃ I p g, Family (far A d) I p g ∧
      (a-b)*(far A d).card^2 ≤ 1000 * fac A^3 * mass (far A d) I g := by
  let H := far A d
  let W := 1000 * fac A^3
  obtain ⟨p,hp,hrow⟩ := average_row (class_three h) hs.2
  let ok := fun q => ∃ g, mapsTriple u p q g
  let I := H.filter ok
  have hsub : I ⊆ H := filter_subset _ _
  have hf : ∀ q ∈ I, ∃ g, mapsTriple u p q g := fun _ hq => (mem_filter.mp hq).2
  choose! g hg using hf
  refine ⟨I,p,g,⟨hsub,hp,?_,?_⟩,?_⟩
  · exact fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩
  · intro i hi j hj hn
    refine ⟨u p,?_⟩
    rw [(hg i hi).2.2.1,(hg i hi).2.1,(hg j hj).2.2.1,(hg j hj).2.1]
    exact fun he => hn (side_unique hs.1 (hsub hi) (hsub hj) he)
  · have hh : W * (∑ q ∈ H, (hits H u p q).card) ≤
        W * mass H I g + b * H.card^2 := by
      have hx : b * H.card^2 = ∑ _q ∈ H, b * H.card := by
        rw [sum_const,smul_eq_mul]; ring
      unfold mass I
      rw [sum_filter,mul_sum,mul_sum,hx,← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      by_cases he : ok q
      · rw [if_pos he]
        exact le_add_right (Nat.mul_le_mul_left W
          (rigid_count (hg q (mem_filter.mpr ⟨hq,he⟩)) (nonflat hs.1 (class_three h) q hq)))
      · rw [if_neg he,mul_zero,zero_add]
        exact ((conics _ _ _ _ h u hs.1 p hp q hq).resolve_left he).trans
          (max_le (Nat.mul_le_mul_right _ hb) ht)
    have hu : a * H.card^2 ≤ W * mass H I g + b * H.card^2 := hrow.trans hh
    change (a-b)*H.card^2 ≤ W * mass H I g
    rw [Nat.sub_mul]; omega

theorem two_direct {g k : Pt → Pt} (hg : direct g) (hk : direct k)
    (hne : x ≠ y) (hx : g x = k x) (hy : g y = k y) : g = k := by
  funext z
  apply same_coord (hg.1.injective.ne hne)
  · have hg' := dot_dist (g x) (g y) (g z)
    have hk' := dot_dist (k x) (k y) (k z)
    rw [hg.1.dist_eq,hg.1.dist_eq,hg.1.dist_eq] at hg'
    rw [hk.1.dist_eq,hk.1.dist_eq,hk.1.dist_eq,← hx,← hy] at hk'
    linarith
  · rw [hg.2, hx,hy,hk.2]

def groupAt (I : Finset Pt) (g : Pt → Pt → Pt) (x y : Pt) :=
  I.filter fun i => g i x = y

variable {I : Finset Pt} {p : Pt} {g : Pt → Pt → Pt}

theorem group_anchor (hf : Family H I p g) (x y : Pt) :
    (x = p → (groupAt I g x y).card ≤ 1) ∧
    (H ⊆ A → groupAt I g x y ⊆ row A y (dist x p)) := by
  constructor
  · rintro rfl
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi',hei⟩ := mem_filter.mp hi
    obtain ⟨hj',hej⟩ := mem_filter.mp hj
    exact ((hf.maps i hi').2.symm.trans hei).trans (hej.symm.trans (hf.maps j hj').2)
  · intro sub i hi
    obtain ⟨hi',hei⟩ := mem_filter.mp hi
    obtain ⟨⟨hg,_⟩,he⟩ := hf.maps i hi'
    exact mem_filter.mpr ⟨sub (hf.sub hi'), by simpa only [hei,he] using hg.dist_eq x p⟩

theorem group_circle (h : Scene A C R d) (hf : Family (far A d) I p g) (x y : Pt) :
    (groupAt I g x y).card ≤ pop A C R := by
  by_cases hn : x = p
  · obtain ⟨q,hq,_,he⟩ := radius_pin h.radius
    exact ((group_anchor (A := A) hf x y).1 hn).trans
      (card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,he⟩⟩)
  · exact (card_le_card ((group_anchor (A := A) hf x y).2 (far_sub _ _))).trans
      (h.maximum _ _ (dist_pos.mpr hn))

theorem preimage_count (hf : Family H I p g) (hs : H ⊆ A)
    (hx : x ≠ C) (hz : z ≠ y) :
    mult (groupAt I g x y) (fun i => overlap H (g i)) z ≤ 2*(radii A C).card+1 := by
  let J := (groupAt I g x y).filter (fun i => z ∈ overlap H (g i))
  have he : ∀ i ∈ J, ∃ u ∈ H, g i u = z := by
    intro i hi
    exact mem_image.mp (mem_inter.mp (mem_filter.mp hi).2).1
  choose! f hh using he
  have hj : ∀ i ∈ J, i ∈ I ∧ g i x = y :=
    fun _ hi => mem_filter.mp (mem_filter.mp hi).1
  change J.card ≤ _
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (other_center A hx (dist y z))
  · intro i hi
    obtain ⟨hi',hei⟩ := hj i hi
    obtain ⟨hu,he'⟩ := hh i hi
    exact mem_filter.mpr ⟨hs hu, by rw [← hei,← he',(hf.maps i hi').1.1.dist_eq]⟩
  · intro i hi j hj' hij
    obtain ⟨hi',hei⟩ := hj i hi
    obtain ⟨hj'',hej⟩ := hj j hj'
    obtain ⟨hgi,hpi⟩ := hf.maps i hi'
    obtain ⟨hgj,hpj⟩ := hf.maps j hj''
    have hn : x ≠ f i := by
      intro h
      exact hz ((hh i hi).2.symm.trans ((congrArg (g i) h.symm).trans hei))
    have h := two_direct hgi hgj hn (hei.trans hej.symm)
      ((hh i hi).2.trans (by rw [hij,(hh j hj').2]))
    exact hpi.symm.trans ((congrArg (fun k : Pt → Pt => k p) h).trans hpj)

/- N004. Recover a candidate column by solving two linear equations
for its coordinates. The difference of two squared distances is affine.
Hence the remaining squared-distance test is a quadratic equation. -/
def targetDot (p t q v x : Pt) :=
  (dist q v ^ 2 + dist p x ^ 2 - dist t x ^ 2) / 2

def candidate (u : Pt → Pt) (p q x : Pt) : Pt :=
  let r := u q
  let s := u r
  let D := det q r s
  let a := targetDot p (u p) q r x
  let b := targetDot p (u (u p)) q s x
  WithLp.toLp 2 ![q 0 + (a*(s 1-q 1) - b*(r 1-q 1))/D,
                  q 1 + (b*(r 0-q 0) - a*(s 0-q 0))/D]

def testEq (u : Pt → Pt) (p q x : Pt) : Prop :=
  dist q (candidate u p q x)^2 = dist p x^2

theorem solve_dot {q r s : Pt} (hd : det q r s ≠ 0) (a b : ℝ) :
    let D := det q r s
    let y : Pt := WithLp.toLp 2 ![q 0 + (a*(s 1-q 1) - b*(r 1-q 1))/D,
                                  q 1 + (b*(r 0-q 0) - a*(s 0-q 0))/D]
    dp q r y = a ∧ dp q s y = b := by
  dsimp [dp]
  constructor <;> simp only [add_sub_cancel_left,← mul_div_assoc,← add_div] <;>
    apply (div_eq_iff hd).mpr <;> unfold det <;> ring

theorem candidate_eq {u : Pt → Pt} {p q : Pt} (hd : det q (u q) (u (u q)) ≠ 0)
    (x : Pt) (he : testEq u p q x) :
    dist q (candidate u p q x) = dist p x ∧
    dist (u q) (candidate u p q x) = dist (u p) x ∧
    dist (u (u q)) (candidate u p q x) = dist (u (u p)) x := by
  have hh : dp q (u q) (candidate u p q x) = targetDot p (u p) q (u q) x ∧
      dp q (u (u q)) (candidate u p q x) = targetDot p (u (u p)) q (u (u q)) x :=
    solve_dot hd _ _
  unfold testEq at he
  obtain ⟨h₁,h₂⟩ := hh
  unfold targetDot at h₁ h₂
  refine ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp he,
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_,(sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
  · linarith [dot_dist q (u q) (candidate u p q x)]
  · linarith [dot_dist q (u (u q)) (candidate u p q x)]

theorem hit_column {u : Pt → Pt} {p q : Pt} (hd : det q (u q) (u (u q)) ≠ 0)
    {v : Pt × Pt} (hv : v ∈ hits H u p q) : candidate u p q v.1 = v.2 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hv
  have hh : dp q (u q) (candidate u p q v.1) = targetDot p (u p) q (u q) v.1 ∧
      dp q (u (u q)) (candidate u p q v.1) = targetDot p (u (u p)) q (u (u q)) v.1 :=
    solve_dot hd _ _
  obtain ⟨ha,hb⟩ := hh
  unfold targetDot at ha hb
  rw [h₁,h₂,← dot_dist] at ha
  rw [h₁,h₃,← dot_dist] at hb
  have hl : dp q (u q) (candidate u p q v.1) = dp q (u q) v.2 := by linarith
  have hr : dp q (u (u q)) (candidate u p q v.1) = dp q (u (u q)) v.2 := by linarith
  have hn : q ≠ u q := by
    intro h
    have : det q (u q) (u (u q)) = 0 := by rw [← h]; simp [det]
    exact hd this
  apply same_coord hn hl
  apply mul_left_cancel₀ hd
  have hf := frame q (u q) (u (u q)) (candidate u p q v.1)
  rw [hl,hr,frame] at hf
  exact (add_left_cancel hf).symm

theorem hit_bound {u : Pt → Pt} {p q : Pt} (H : Finset Pt)
    (hd : det q (u q) (u (u q)) ≠ 0) :
    (hits H u p q).card ≤ (H.filter (testEq u p q)).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro v hv
    refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hv).1).1,?_⟩
    unfold testEq
    rw [hit_column hd hv,(mem_filter.mp hv).2.1]
  · intro v hv w hw he
    exact Prod.ext he ((hit_column hd hv).symm.trans
      ((congrArg (candidate u p q) he).trans (hit_column hd hw)))

theorem frame_det (x b u v : Pt) : dist x b ^ 2 * det x u v =
    dp x b u * det x b v - det x b u * dp x b v := by
  rw [dsq]; unfold dp det; ring

theorem det_shift (p x y z : Pt) :
    det x y z = det p x y + det p y z + det p z x := by unfold det; ring

theorem direct_of_data {p r : Pt} {f : Pt → Pt} (hp : p ≠ r)
    (h₀ : ∀ x, dist (f p) (f x) = dist p x)
    (h₁ : ∀ x, dp (f p) (f r) (f x) = dp p r x)
    (h₂ : ∀ x, det (f p) (f r) (f x) = det p r x) : direct f := by
  have hn := (sq_pos_of_pos (dist_pos.mpr hp)).ne'
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    have he := frame (f p) (f r) (f x) (f y)
    rw [h₀,h₁,h₁,h₂,h₂,← frame] at he
    have hd := mul_left_cancel₀ hn he
    have hx := dot_dist (f p) (f x) (f y)
    rw [hd,h₀,h₀] at hx
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    linarith [dot_dist p x y]
  · have hdet (x y : Pt) : det (f p) (f x) (f y) = det p x y := by
      have he := frame_det (f p) (f r) (f x) (f y)
      rw [h₀,h₁,h₁,h₂,h₂,← frame_det] at he
      exact mul_left_cancel₀ hn he
    intro x y z
    rw [det_shift (f p),det_shift p x y z,hdet,hdet,hdet]

theorem direct_triple {p r s : Pt} {f : Pt → Pt} (hp : p ≠ r)
    (ha : 0 < det p r s) (hb : 0 < det (f p) (f r) (f s))
    (hd : ∀ x, dist (f p) (f x) = dist p x ∧ dist (f r) (f x) = dist r x ∧
      dist (f s) (f x) = dist s x) : direct f := by
  have h₀ : ∀ x, dist (f p) (f x) = dist p x := fun x => (hd x).1
  have h₁ (x) : dp (f p) (f r) (f x) = dp p r x := by
    have h := dot_dist (f p) (f r) (f x)
    rw [h₀,h₀,(hd x).2.1,← dot_dist] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h
  have h₂ (x) : dp (f p) (f s) (f x) = dp p s x := by
    have h := dot_dist (f p) (f s) (f x)
    rw [h₀,h₀,(hd x).2.2,← dot_dist] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h
  have he : det (f p) (f r) (f s) = det p r s := by
    have h := frame_sq (f p) (f r) (f s)
    rw [h₀,h₀,h₁,frame_sq] at h
    exact (sq_eq_sq₀ hb.le ha.le).mp (add_left_cancel h.symm)
  apply direct_of_data hp h₀ h₁
  intro x
  have h := frame (f p) (f r) (f s) (f x)
  rw [h₀,h₂,h₁,h₁,he,frame] at h
  exact mul_left_cancel₀ ha.ne' (add_left_cancel h.symm)

theorem turn_pos {u : Pt → Pt} (ho : polygon H u) (hh : 2 < H.card)
    (p : Pt) (hp : p ∈ H) : 0 < det p (u p) (u (u p)) := by
  have he : u (u p) ≠ p := by
    intro h
    apply nonflat ho hh p hp
    rw [h]; simp [det]
  have hu := (ho p hp).1
  exact (ho p hp).2.2 _ (ho _ hu).1 he (ho _ hu).2.1

theorem global_map {u : Pt → Pt} (ho : polygon H u) (hh : 2 < H.card)
    {p q : Pt} (hp : p ∈ H) (hq : q ∈ H) (ht : ∀ x, testEq u p q x) :
    mapsTriple u p q (candidate u p q) := by
  have hd := fun x => candidate_eq (nonflat ho hh q hq) x (ht x)
  let f := candidate u p q
  have h₀ : f p = q := (dist_eq_zero.mp ((hd p).1.trans (dist_self _))).symm
  have h₁ : f (u p) = u q := (dist_eq_zero.mp ((hd (u p)).2.1.trans (dist_self _))).symm
  have h₂ : f (u (u p)) = u (u q) :=
    (dist_eq_zero.mp ((hd (u (u p))).2.2.trans (dist_self _))).symm
  refine ⟨?_,h₀,h₁,h₂⟩
  change direct f
  refine direct_triple (ho p hp).2.1.symm (turn_pos ho hh p hp) ?_ ?_
  · rw [h₀,h₁,h₂]
    exact turn_pos ho hh q hq
  · intro x
    rw [h₀,h₁,h₂]
    exact hd x

/-- The nonzero, noncircular residual estimate. -/
def Conics : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    ∀ u, polygon (far A d) u → ∀ p ∈ far A d, ∀ q ∈ far A d,
    (¬∀ x, testEq u p q x) →
    (¬∃ z b, 0 < b ∧ ∀ x, testEq u p q x → dist z x = b) →
    1000 * fac A^3 * ((far A d).filter (testEq u p q)).card ≤ 6 * (far A d).card

theorem from_conics (hc : Conics) : N004 := by
  intro A C R d h u ho p hp q hq
  by_cases he : ∀ x, testEq u p q x
  · exact .inl ⟨_,global_map ho (class_three h) hp hq he⟩
  right
  refine (Nat.mul_le_mul_left _ (hit_bound _ (nonflat ho (class_three h) q hq))).trans ?_
  by_cases ht : ∃ z b, 0 < b ∧ ∀ x, testEq u p q x → dist z x = b
  · obtain ⟨z,b,hb,hz⟩ := ht
    refine le_trans ?_ (le_max_right _ _)
    apply Nat.mul_le_mul_left
    refine le_trans (card_le_card ?_) (h.maximum z b hb)
    intro x hx
    exact mem_filter.mpr ⟨far_sub _ _ (mem_filter.mp hx).1,hz _ (mem_filter.mp hx).2⟩
  · exact le_trans (hc _ _ _ _ h u ho p hp q hq he ht) (le_max_left _ _)

/-! ## N005. Conjugate rotations and the first circle -/

/-- Integral specialization of (6), with the square-root remainder
absorbed using the size hypothesis. -/
def N005 : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    ∀ I p g, Family (far A d) I p g → ∀ W b : ℕ,
    (24*W^4)^2 ≤ (far A d).card →
    (∀ x y, W^2 * (groupAt I g x y).card ≤ b * (far A d).card) →
    3 * (W * mass (far A d) I g)^4 ≤ (4*b^2 + 1) * (far A d).card^8

def weight (A : Finset Pt) := 1000 * fac A^3

theorem scale_large (h : Scene A C R d) :
    (24 * weight A^4)^2 ≤ (far A d).card := by
  have hf : 26 ≤ fac A := huge_factor h.large
  have he : (24 * (1000:ℕ)^4)^2 ≤ (3*2^50) * fac A^13 := by
    exact le_trans (by norm_num : (24 * (1000:ℕ)^4)^2 ≤ (3*2^50) * 26^13)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _))
  calc
    _ = (24 * (1000:ℕ)^4)^2 * fac A^24 := by unfold weight; ring
    _ ≤ (3*2^50) * fac A^13 * fac A^24 := Nat.mul_le_mul_right _ he
    _ = (3*2^50) * fac A^37 := by ring
    _ ≤ _ := class_size h

theorem rotation_test (rotations : N005) (h : Scene A C R d)
    (hf : Family (far A d) I p g) {a b : ℕ}
    (hs : a * (far A d).card^2 ≤ weight A * mass (far A d) I g)
    (hb : ∀ x y, weight A^2 * (groupAt I g x y).card ≤ b * (far A d).card)
    (hnum : 4*b^2+1 < 3*a^4) : False := by
  have hh := rotations _ _ _ _ h I p g hf _ _ (scale_large h) hb
  have hl := (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hs 4)).trans hh
  rw [mul_pow,← pow_mul,← mul_assoc] at hl
  have hx : 0 < (far A d).card := by have := class_three h; omega
  exact (Nat.mul_lt_mul_of_pos_right hnum (by positivity : 0 < (far A d).card^8)).not_ge hl

/- N005, overlap of distinct translates. Combining the two exposing
functionals cancels the translation direction. What remains exposes
one endpoint of an interval in the transverse coordinate. -/
def shifted (H : Finset Pt) (v : Pt) := H.filter fun p => p + v ∈ H

theorem shift_linear (x y v z : Pt) :
    dp x y (z+v) = dp x y z + dp 0 (y-x) v := by
  simp [dp]; ring

theorem shift_identity (n l v p q : Pt) :
    dp 0 l v * dp 0 n (q-p) - dp 0 n v * dp 0 l (q-p) =
    det 0 l n * (det 0 v q - det 0 v p) := by
  simp [dp,det]; ring

theorem strict_support (hp : p ∈ far A d) :
    ∃ n : Pt, ∀ q ∈ far A d, q ≠ p → dp 0 n (q-p) < 0 := by
  obtain ⟨z,_,hz,he⟩ := far_exposed hp
  refine ⟨p-z,?_⟩
  intro q hq hne
  have hs := shift_linear z p (q-p) p
  rw [show p+(q-p)=q by abel,dot_same,hz] at hs
  linarith [he q hq hne]

theorem cross_extreme {v : Pt} (hv : v ≠ 0) (hp : p ∈ shifted (far A d) v) :
    ∃ c : ℝ, ∀ q ∈ shifted (far A d) v, q ≠ p →
      c * (det 0 v q - det 0 v p) < 0 := by
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
  obtain ⟨n,hn⟩ := strict_support h₀
  obtain ⟨l,hl⟩ := strict_support h₁
  have hne : p+v ≠ p := by simpa using hv
  have ha := hn _ h₁ hne
  rw [show p+v-p=v by abel] at ha
  have hb := hl _ h₀ hne.symm
  rw [show p-(p+v) = -v by abel] at hb
  have hb' : 0 < dp 0 l v := by
    rw [show dp 0 l (-v) = -dp 0 l v by simp [dp]; ring] at hb
    linarith
  refine ⟨det 0 l n,?_⟩
  intro q hq hqp
  obtain ⟨hq₀,hq₁⟩ := mem_filter.mp hq
  have hc := hl _ hq₁ (fun he => hqp (add_right_cancel he))
  rw [show q+v-(p+v)=q-p by abel] at hc
  rw [← shift_identity]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hb' (hn _ hq₀ hqp)).trans
    (mul_pos_of_neg_of_neg ha hc))

theorem translate_overlap (A : Finset Pt) (d : ℝ) {v : Pt} (hv : v ≠ 0) :
    (shifted (far A d) v).card ≤ 2 := by
  let S := shifted (far A d) v
  let f := det 0 v
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq he
    obtain ⟨c,hc⟩ := cross_extreme hv hp
    by_contra h
    have hn := hc q hq (Ne.symm h)
    change det 0 v p = det 0 v q at he
    rw [he,sub_self,mul_zero] at hn
    exact lt_irrefl _ hn
  change S.card ≤ 2
  refine few_ends (k := 0) hi ?_
  intro p hp
  obtain ⟨c,hc⟩ := cross_extreme hv hp
  rcases le_total c 0 with hl|hl
  · left
    rw [Nat.le_zero,card_eq_zero,filter_eq_empty_iff]
    intro q hq he
    have hn : q ≠ p := fun h => he.ne (congrArg f h)
    exact (hc q hq hn).not_ge (mul_nonneg_of_nonpos_of_nonpos hl (sub_nonpos.mpr he.le))
  · right
    rw [Nat.le_zero,card_eq_zero,filter_eq_empty_iff]
    intro q hq he
    have hn : q ≠ p := fun h => he.ne' (congrArg f h)
    exact (hc q hq hn).not_ge (mul_nonneg hl (sub_nonneg.mpr he.le))

/- N005. A square count with at most h exceptional copies for each
index, and the incidence bound on the sum of large group sizes. -/
theorem square_except {ι α : Type} [DecidableEq α] (U : Finset ι)
    (D : Finset α) (L : ι → Finset α) (h b : ℕ)
    (hs : ∀ i ∈ U, L i ⊆ D)
    (he : ∀ i ∈ U, (U.filter fun j => b < (L i ∩ L j).card).card ≤ h) :
    (∑ i ∈ U, (L i).card)^2 ≤ D.card * (h * (∑ i ∈ U, (L i).card) + U.card^2*b) := by
  refine (square_count U D L hs).trans (Nat.mul_le_mul_left _ ?_)
  have hu : U.card^2*b = ∑ _i ∈ U, U.card*b := by
    rw [sum_const,smul_eq_mul,pow_two,mul_assoc]
  rw [hu,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  let P := fun j => b < (L i ∩ L j).card
  let f := fun j => (L i ∩ L j).card
  have h₁ : ∑ j ∈ U with P j, f j ≤ h * (L i).card := by
    refine (sum_le_card_nsmul _ _ _ (fun j _ =>
      show f j ≤ (L i).card from card_le_card inter_subset_left)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (he i hi)
  have h₂ : ∑ j ∈ U with ¬P j, f j ≤ U.card*b := by
    refine (sum_le_card_nsmul _ _ b
      (fun j hj => le_of_not_gt (mem_filter.mp hj).2)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  exact (sum_filter_add_sum_filter_not U P f).symm.trans_le (Nat.add_le_add h₁ h₂)

theorem group_intersection (hf : Family H I p g)
    {a b : Pt × Pt} (hne : a ≠ b) :
    (groupAt I g a.1 a.2 ∩ groupAt I g b.1 b.2).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  obtain ⟨hc,hd⟩ := mem_inter.mp hj
  obtain ⟨hi',hia⟩ := mem_filter.mp ha
  obtain ⟨_,hib⟩ := mem_filter.mp hb
  obtain ⟨hj',hja⟩ := mem_filter.mp hc
  obtain ⟨_,hjb⟩ := mem_filter.mp hd
  have hn : a.1 ≠ b.1 := by
    intro h
    exact hne (Prod.ext h (hia.symm.trans ((congrArg (g i) h).trans hib)))
  obtain ⟨hgi,hpi⟩ := hf.maps i hi'
  obtain ⟨hgj,hpj⟩ := hf.maps j hj'
  have he := two_direct hgi hgj hn (hia.trans hja.symm) (hib.trans hjb.symm)
  exact hpi.symm.trans ((congrArg (fun k : Pt → Pt => k p) he).trans hpj)

theorem large_groups (hf : Family H I p g) (U : Finset (Pt × Pt))
    (hu : ∀ a ∈ U, 4*H.card ≤ (groupAt I g a.1 a.2).card^2) :
    3 * (∑ a ∈ U, (groupAt I g a.1 a.2).card) ≤ 4 * H.card := by
  let L := fun a : Pt × Pt => groupAt I g a.1 a.2
  let J := ∑ a ∈ U, (L a).card
  have he : ∀ i ∈ U, (U.filter fun j => 1 < (L i ∩ L j).card).card ≤ 1 := by
    intro i _
    have hs : (U.filter fun j => 1 < (L i ∩ L j).card) ⊆ {i} := by
      intro j hj
      apply mem_singleton.mpr
      by_contra hn
      exact (mem_filter.mp hj).2.not_ge (group_intersection hf (Ne.symm hn))
    simpa using card_le_card hs
  have hs : J^2 ≤ H.card * (J + U.card^2) := by
    have h := square_except U I L 1 1 (fun _ _ => filter_subset _ _) he
    rw [one_mul,mul_one] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_le_card hf.sub))
  change 3*J ≤ 4*H.card
  by_cases hn : U.Nonempty
  · obtain ⟨a,ha,hm⟩ := U.exists_min_image (fun a => (L a).card) hn
    have hl : U.card*(L a).card ≤ J := by
      simpa only [sum_const,smul_eq_mul] using sum_le_sum hm
    have hh : U.card^2*(4*H.card) ≤ J^2 := by
      refine (Nat.mul_le_mul_left _ (hu a ha)).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hl _
    by_cases hj : 0 < J
    · apply le_of_mul_le_mul_right _ hj
      nlinarith only [hh,hs]
    · omega
  · unfold J
    simp [not_nonempty_iff_eq_empty.mp hn]

/- N005. The two incidence squares, before estimating contributions
from conjugate rotations. -/
def domain (H : Finset Pt) (g : Pt → Pt) := H.filter fun x => g x ∈ H
def images (H : Finset Pt) (g : Pt → Pt → Pt) (k i : Pt) :=
  (domain H (g i) ∩ domain H (g k)).image (g i)
def energy (H I : Finset Pt) (g : Pt → Pt → Pt) :=
  ∑ k ∈ I, ∑ i ∈ I, ∑ j ∈ I, (images H g k i ∩ images H g k j).card

theorem image_domain (H : Finset Pt) (g : Pt → Pt) :
    (domain H g).image g = overlap H g := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  · intro hy
    obtain ⟨ha,hb⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hb⟩)

theorem first_square (hf : Family H I p g) :
    mass H I g ^ 2 ≤ H.card * ∑ k ∈ I, ∑ i ∈ I, (images H g k i).card := by
  have hm : mass H I g = ∑ i ∈ I, (domain H (g i)).card := by
    refine sum_congr rfl fun i hi => ?_
    rw [← image_domain,card_image_of_injective _ (hf.maps i hi).1.1.injective]
  rw [hm]
  have h := square_count I H (fun i => domain H (g i)) (fun _ _ => filter_subset _ _)
  refine h.trans_eq ?_
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
  rw [images,card_image_of_injective _ (hf.maps i hi).1.1.injective,inter_comm]

theorem second_square (hf : Family H I p g) :
    mass H I g ^ 4 ≤ H.card^4 * energy H I g := by
  let f := fun k => ∑ i ∈ I, (images H g k i).card
  have hs : ∀ k ∈ I, f k ^ 2 ≤
      H.card * ∑ i ∈ I, ∑ j ∈ I, (images H g k i ∩ images H g k j).card := by
    intro k _
    refine square_count I H (images H g k) ?_
    intro i _ y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (mem_inter.mp hx).1).2
  have hu : ∑ k ∈ I, f k ^ 2 ≤ H.card * energy H I g := by
    rw [energy,mul_sum]
    exact sum_le_sum hs
  have hh := sum_mul_sq_le_sq_mul_sq I (fun _ => 1) f
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hh
  have hlow : mass H I g ^ 2 ≤ H.card * ∑ k ∈ I, f k := first_square hf
  calc
    _ = (mass H I g ^ 2)^2 := by ring
    _ ≤ (H.card * ∑ k ∈ I, f k)^2 := Nat.pow_le_pow_left hlow _
    _ = H.card^2 * (∑ k ∈ I, f k)^2 := mul_pow _ _ _
    _ ≤ H.card^2 * (H.card * (H.card * energy H I g)) :=
      Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul (card_le_card hf.sub) hu))
    _ = _ := by ring

def Conjugates : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    ∀ I p g, Family (far A d) I p g → ∀ W b : ℕ,
    (24*W^4)^2 ≤ (far A d).card →
    (∀ x y, W^2 * (groupAt I g x y).card ≤ b * (far A d).card) →
    3 * W^4 * energy (far A d) I g ≤ (4*b^2 + 1) * (far A d).card^4

theorem from_conjugates (hc : Conjugates) : N005 := by
  intro A C R d h I p g hf W b hw hb
  let H := far A d
  have he := hc _ _ _ _ h I p g hf W b hw hb
  calc
    _ = 3*W^4 * mass H I g ^ 4 := by unfold H; ring
    _ ≤ 3*W^4 * (H.card^4 * energy H I g) := Nat.mul_le_mul_left _ (second_square hf)
    _ = H.card^4 * (3*W^4 * energy H I g) := by ring
    _ ≤ H.card^4 * ((4*b^2 + 1) * H.card^4) := Nat.mul_le_mul_left _ he
    _ = _ := by unfold H; ring

theorem first_circle (orders : N003) (conics : N004) (rotations : N005)
    (h : Scene A C R d) : A.card ≤ firstDen (fac A) * pop A C R := by
  by_contra! hh
  obtain ⟨u,hu⟩ := (orders _ _ _ _ h).1 hh
  have hfr : 26 ≤ fac A := huge_factor h.large
  have hfp : 0 < fac A := by omega
  have he : 165 * fac A^6 * pop A C R ≤ (far A d).card := by
    apply le_of_mul_le_mul_left _ hfp
    calc
      _ = firstDen (fac A) * pop A C R := by unfold firstDen; ring
      _ ≤ _ := (hh.trans h.size).le
  have ht : 1000 * fac A^3 * pop A C R ≤ 6 * (far A d).card := by
    have hu' : 1000 ≤ 6 * 165 * fac A^3 :=
      le_trans (by norm_num : 1000 ≤ 6 * 165 * 26^3)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfr _))
    calc
      _ ≤ 6 * 165 * fac A^3 * fac A^3 * pop A C R :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu')
      _ = 6 * (165 * fac A^6 * pop A C R) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ he
  obtain ⟨I,p,g,hf,hm⟩ := many_maps conics h hu (by decide : 6 ≤ 6) (by decide) ht
  refine rotation_test (b := 6100) rotations h hf hm ?_ (by norm_num)
  intro x y
  calc
    _ ≤ weight A^2 * pop A C R := Nat.mul_le_mul_left _ (group_circle h hf x y)
    _ = 1000000 * (fac A^6 * pop A C R) := by unfold weight; ring
    _ ≤ 6100 * (165 * fac A^6 * pop A C R) := by
      rw [mul_assoc 165,← mul_assoc 6100]
      exact Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ _ := Nat.mul_le_mul_left _ he

/-! ## N006 and N007. Radius counts and circle improvement -/

/-- The first estimate in (7), without division. -/
def N006 : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    A.card ≤ firstDen (fac A) * pop A C R →
    (radii A C).card * pop A C R^4 ≤ 10 * A.card^4

theorem radius_count (plots : N006) (h : Scene A C R d)
    (ht : A.card ≤ firstDen (fac A) * pop A C R) :
    (radii A C).card ≤ 10 * 165^4 * fac A^28 := by
  have hm := (plots _ _ _ _ h ht).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 4))
  have hp : 0 < pop A C R := by
    obtain ⟨q,hq,_,he⟩ := radius_pin h.radius
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,he⟩⟩
  exact le_of_mul_le_mul_right (hm.trans_eq (by unfold firstDen; ring))
    (pow_pos hp 4)

theorem Family.restrict (hf : Family H I p g) {J : Finset Pt} (hs : J ⊆ I) :
    Family H J p g :=
  ⟨hs.trans hf.sub,hf.base,fun i hi => hf.maps i (hs hi),
    fun i hi j hj => hf.angles i (hs hi) j (hs hj)⟩

theorem mass_bound (H I : Finset Pt) (g : Pt → Pt → Pt) :
    mass H I g ≤ I.card * H.card := by
  unfold mass
  refine (sum_le_card_nsmul _ _ H.card (fun _ _ => card_le_card inter_subset_right)).trans ?_
  rw [smul_eq_mul]

theorem mass_split (H I : Finset Pt) (g : Pt → Pt → Pt)
    (P : Pt → Prop) [DecidablePred P] :
    mass H (I.filter P) g + mass H (I.filter fun i => ¬P i) g = mass H I g :=
  sum_filter_add_sum_filter_not _ _ _

theorem group_mass (hf : Family H I p g) (hs : H ⊆ A) (hx : x ≠ C) (y : Pt) :
    mass H (groupAt I g x y) g ≤ (2 * (radii A C).card + 2)*H.card := by
  let J := groupAt I g x y
  let L := fun i => overlap H (g i)
  have he : mass H J g = ∑ z ∈ H, mult J L z := by
    rw [dbl_count]
    exact sum_congr rfl (fun i _ => by
      rw [inter_eq_right.mpr (show L i ⊆ H from inter_subset_right)])
  have hj : J ⊆ I := filter_subset _ _
  have hl : (∑ z ∈ H, mult J L z) ≤
      ∑ z ∈ H, (2*(radii A C).card + 1 + if z = y then H.card else 0) := by
    apply sum_le_sum
    intro z _
    by_cases hz : z = y
    · rw [if_pos hz]
      exact le_add_left ((card_filter_le J _).trans (card_le_card (hj.trans hf.sub)))
    · rw [if_neg hz,add_zero]
      exact preimage_count hf hs hx hz
  refine he.trans_le (hl.trans ?_)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq']
  split <;> nlinarith

theorem small_group (h : Scene A C R d) (hf : Family (far A d) I p g)
    (hc : ∀ i ∈ I, g i C ≠ C)
    (ho : ∀ i ∈ I, 10*(far A d).card ≤ weight A * (overlap (far A d) (g i)).card)
    (x y : Pt) :
    10 * (groupAt I g x y).card ≤ weight A * (2*(radii A C).card+2) := by
  let J := groupAt I g x y
  let H := far A d
  have hj : J ⊆ I := filter_subset _ _
  by_cases he : y = C
  · subst y
    by_cases hx : x = C
    · have hem : J = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro i hi
        rw [hx]
        exact hc i hi
      change 10 * J.card ≤ _
      simp [hem]
    · have h₁ : 10*J.card*H.card ≤ weight A * mass H J g := by
        have heq : 10*J.card*H.card = ∑ _i ∈ J, 10*H.card := by
          rw [sum_const,smul_eq_mul]; ring
        rw [heq,mass,mul_sum]
        exact sum_le_sum fun i hi => ho i (hj hi)
      have h₂ := h₁.trans (Nat.mul_le_mul_left _ (group_mass hf (far_sub A d) hx C))
      have hp : 0 < H.card := by have := class_three h; unfold H; omega
      rw [← mul_assoc (weight A)] at h₂
      exact le_of_mul_le_mul_right h₂ hp
  · have hl : J.card ≤ 2*(radii A C).card+2 := by
      by_cases hx : x = p
      · exact ((group_anchor (A := A) hf x y).1 hx).trans (by omega)
      · exact ((card_le_card ((group_anchor hf x y).2 (far_sub A d))).trans
          (other_center A he _)).trans (by omega)
    have hf' : 26 ≤ fac A := huge_factor h.large
    have hw : 10 ≤ weight A := by
      have hv : 1 ≤ fac A^3 := pow_pos (by omega : 0 < fac A) 3
      unfold weight
      omega
    exact Nat.mul_le_mul hw hl

theorem improved_num (h : Scene A C R d)
    (hr : (radii A C).card ≤ 10 * 165^4 * fac A^28)
    {k : ℕ} (hk : 10*k ≤ weight A * (2*(radii A C).card+2)) :
    weight A^2 * k ≤ 500*(far A d).card := by
  have hf : 26 ≤ fac A := huge_factor h.large
  have ht : 2*(radii A C).card+2 ≤ (20*165^4+2)*fac A^28 := by
    have h1 : 1 ≤ fac A^28 := pow_pos (by omega : 0 < fac A) 28
    omega
  apply le_of_mul_le_mul_left _ (by decide : 0 < 10)
  calc
    _ = weight A^2 * (10*k) := by ring
    _ ≤ weight A^2 * (weight A * ((20*165^4+2)*fac A^28)) :=
      Nat.mul_le_mul_left _ (hk.trans (Nat.mul_le_mul_left _ ht))
    _ = (1000^3*(20*165^4+2)) * fac A^37 := by unfold weight; ring
    _ ≤ (10*500*(3*2^50)) * fac A^37 := Nat.mul_le_mul_right _ (by norm_num)
    _ = 10*(500*((3*2^50)*fac A^37)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (class_size h))

theorem restrict_mass (h : Scene A C R d) (hf : Family (far A d) I p g)
    (hm : 63*(far A d).card^2 ≤ weight A * mass (far A d) I g)
    (ht : weight A * pop A C R ≤ 24*(far A d).card) :
    ∃ J, Family (far A d) J p g ∧ 29*(far A d).card^2 ≤ weight A * mass (far A d) J g ∧
      (∀ i ∈ J, g i C ≠ C) ∧
      (∀ i ∈ J, 10*(far A d).card ≤ weight A * (overlap (far A d) (g i)).card) := by
  let H := far A d
  let W := weight A
  let M := H.card
  let P := fun i => g i C = C
  let U := I.filter (fun i => ¬P i)
  let Q := fun i => 10*M ≤ W * (overlap H (g i)).card
  let J := U.filter Q
  have hu : U ⊆ I := filter_subset _ _
  have hj : J ⊆ U := filter_subset _ _
  refine ⟨J,hf.restrict (hj.trans hu),?_,fun i hi => (mem_filter.mp (hj hi)).2,
    fun i hi => (mem_filter.mp hi).2⟩
  have ha : W * mass H (I.filter P) g ≤ 24*M^2 := by
    have h₁ : (I.filter P).card ≤ pop A C R := group_circle h hf C C
    calc
      _ ≤ W * ((I.filter P).card * M) := Nat.mul_le_mul_left _ (mass_bound _ _ _)
      _ = W * (I.filter P).card * M := (mul_assoc _ _ _).symm
      _ ≤ 24*M*M := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ h₁).trans ht)
      _ = _ := by ring
  have hb : W * mass H (U.filter fun i => ¬Q i) g ≤ 10*M^2 := by
    unfold mass
    rw [mul_sum]
    have he := (card_filter_le U (fun i => ¬Q i)).trans (card_le_card (hu.trans hf.sub))
    refine (sum_le_card_nsmul _ _ (10*M)
      (fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le)).trans ?_
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ he).trans_eq (by unfold M H; ring)
  have he : W * mass H (I.filter P) g + W * mass H U g = W * mass H I g := by
    rw [← mul_add]; exact congrArg (W * ·) (mass_split H I g P)
  have he' : W * mass H J g + W * mass H (U.filter fun i => ¬Q i) g = W * mass H U g := by
    rw [← mul_add]; exact congrArg (W * ·) (mass_split H U g Q)
  change 63*M^2 ≤ W * mass H I g at hm
  change 29*M^2 ≤ W * mass H J g
  omega

theorem improve (orders : N003) (conics : N004) (rotations : N005)
    (h : Scene A C R d) (hr : (radii A C).card ≤ 10 * 165^4 * fac A^28) :
    A.card ≤ den (fac A) * pop A C R := by
  by_contra! hh
  obtain ⟨u,hu⟩ := (orders _ _ _ _ h).2 hh
  have hfr : 26 ≤ fac A := huge_factor h.large
  have ht : weight A * pop A C R ≤ 24 * (far A d).card := by
    have he : 42 * fac A^3 * pop A C R ≤ (far A d).card := by
      apply le_of_mul_le_mul_left _ (by omega : 0 < fac A)
      calc
        _ = den (fac A) * pop A C R := by unfold den; ring
        _ ≤ _ := (hh.trans h.size).le
    unfold weight
    rw [mul_assoc 1000]
    rw [mul_assoc 42] at he
    omega
  obtain ⟨I,p,g,hf,hm⟩ := many_maps conics h hu (by decide : 6 ≤ 24) (by decide) ht
  obtain ⟨J,hj,hq,hc,ho⟩ := restrict_mass h hf hm ht
  exact rotation_test (b := 500) rotations h hj hq
    (fun x y => improved_num h hr (small_group h hj hc ho x y)) (by norm_num)

theorem N007 (orders : N003) (conics : N004) (rotations : N005) (plots : N006)
    (h : Scene A C R d) : A.card ≤ den (fac A) * pop A C R :=
  improve orders conics rotations h (radius_count plots h (first_circle orders conics rotations h))

/-! ## N008 and N009. List intersections and final contradiction -/

theorem many_lists {n r s t M L c : ℕ}
    (ht : 2 ≤ t) (hm : 4 * (2*r+3) ≤ M)
    (hs : 2*s < n + 2*r) (hc : c ≤ 2*t-1)
    (hl : n + (t-1)*M ≤ 2*L + 1 + t)
    (he : 64*L^2 ≤ 64*s*L + c^2*M^2) : False := by
  have hb : 4 * (2*r+1+t) ≤ (t-1)*M := by
    have hh := Nat.mul_le_mul_left (t-1) hm
    have hr := Nat.mul_le_mul_right r (show 1 ≤ t-1 by omega)
    rw [one_mul] at hr
    have hn : t = (t-1)+1 := by omega
    nlinarith
  have h₁ : c*M + 8*s < 8*L := by
    have := Nat.mul_le_mul_right M (show c ≤ 3*(t-1) by omega)
    rw [mul_assoc] at this
    omega
  have h₂ : (c*M)^2 < (8*L-8*s)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  rw [mul_pow] at h₂
  have heq : 8*L-8*s+8*s = 8*L := by omega
  have hh := congrArg (fun x : ℕ => x^2) heq
  have hs' := Nat.mul_le_mul_right s (show s ≤ L by omega)
  have hmul := congrArg (fun x : ℕ => x*s) heq
  nlinarith

theorem one_circle (hr : R ∈ radii A C) (ht : (radii A C).card ≤ 1) :
    A.card ≤ 2 * (rareDistances A).card + 4 := by
  have hall : ∀ x ∈ A, x ≠ C → dist C x = R := fun p hp h =>
    card_le_one.mp ht _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,hp⟩)) _ hr
  have he : row A C R = A.erase C := by
    obtain ⟨x,_,hn,hx⟩ := radius_pin hr
    have hpos : 0 < R := hx ▸ dist_pos.mpr hn.symm
    ext p
    rw [row,mem_filter,mem_erase]
    exact ⟨fun ⟨hp,h⟩ => ⟨(dist_pos.mp (h.symm ▸ hpos)).symm,hp⟩,
      fun ⟨hn,hp⟩ => ⟨hp,hall p hp hn⟩⟩
  have hs : lens A ⊆ insert R (rareDistances A) := by
    intro d hd
    by_cases h : d = R
    · exact mem_insert.mpr (.inl h)
    have hdeg : inc A A d ≤ A.card * 2 := by
      apply inc_bound
      intro p hp
      by_cases hn : p = C
      · subst p
        have hz : row A C d = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro y hy hy'
          have hne := dist_pos.mp (hy'.symm ▸ lens_pos hd : 0 < dist C y)
          exact h (hy'.symm.trans (hall y hy hne.symm))
        simp [hz]
      · refine le_trans (card_le_card ?_) (circles A (Ne.symm hn) R d)
        intro y hy
        obtain ⟨ha,hb⟩ := mem_filter.mp hy
        have hyc : y ≠ C := by
          rintro rfl
          exact h (hb.symm.trans ((dist_comm _ _).trans (hall p hp hn)))
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hall y ha hyc⟩,hb⟩
    have hh : inc A A d = 2 * pairMultiplicity A d := degree_sum A (lens_pos hd)
    exact mem_insert.mpr (.inr (mem_rare.mpr ⟨hd,by omega⟩))
  have hl := (card_le_card hs).trans (card_insert_le _ _)
  obtain ⟨x,hx,hn,_⟩ := radius_pin hr
  have hh := internal_size A hn R
  rw [he] at hh
  have hu := card_le_card (pin_sub hx C R)
  by_cases hc : C ∈ A
  · rw [card_erase_of_mem hc] at hh
    omega
  · rw [erase_eq_of_notMem hc] at hh
    omega

def pairs (D : Finset ℝ) (R : ℝ) :=
  D.image (fun a => (a,a)) ∪ (D.erase R).image (fun a => (a,R))

theorem pair_type {D : Finset ℝ} {i : ℝ × ℝ} (hr : R ∈ D) (hi : i ∈ pairs D R) :
    i.1 ∈ D ∧ i.2 ∈ D ∧ (i.1 = i.2 ∨ i.2 = R) := by
  rcases mem_union.mp hi with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨ha,ha,.inl rfl⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨(mem_erase.mp ha).2,hr,.inr rfl⟩

theorem pair_diff {D : Finset ℝ} {i j : ℝ × ℝ} (hr : R ∈ D)
    (hi : i ∈ pairs D R) (hj : j ∈ pairs D R) (hne : i ≠ j) :
    i ≠ j.swap := by
  intro hs
  subst i
  apply hne
  have hu := (pair_type hr hi).2.2
  have hv := (pair_type hr hj).2.2
  simp only [Prod.fst_swap,Prod.snd_swap] at hu
  apply Prod.ext
  · simp only [Prod.fst_swap]; rcases hu with h|h <;> rcases hv with h'|h' <;> grind
  · simp only [Prod.snd_swap]; rcases hu with h|h <;> rcases hv with h'|h' <;> grind

theorem pair_sum {D : Finset ℝ} (R : ℝ) (f : ℝ × ℝ → ℕ) :
    ∑ i ∈ pairs D R, f i = (∑ a ∈ D, f (a,a)) + ∑ a ∈ D.erase R, f (a,R) := by
  have hd : Disjoint (D.image fun a => (a,a)) ((D.erase R).image fun a => (a,R)) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,he⟩ := mem_image.mp hq
    exact (mem_erase.mp hb).1 ((Prod.mk.inj he).1.trans (Prod.mk.inj he).2.symm)
  rw [pairs,sum_union hd,sum_image,sum_image] <;>
    exact fun _ _ _ _ he => (Prod.mk.inj he).1

def apart (A : Finset Pt) (C : Pt) (M : ℕ) : Prop :=
  ∀ x ∈ A, x ≠ C → ∀ y ∈ A, y ≠ C → ∀ b ∈ radii A C, ∀ e ∈ radii A C,
    (dist C x,b) ≠ (dist C y,e) → (dist C x,b) ≠ (e,dist C y) →
    64 * (lens A).card * (pins A C x b ∩ pins A C y e).card ≤ M^2

theorem last_step (ha : 0 < A.card) (hr : R ∈ radii A C)
    (hm : 4 * (2 * (rareDistances A).card + 3) ≤ (row A C R).card)
    (ho : apart A C (row A C R).card) : False := by
  let D := radii A C
  let I := pairs D R
  let M := (row A C R).card
  have ht : 2 ≤ D.card := by
    by_contra! h
    have hu := one_circle hr (show D.card ≤ 1 by omega)
    have hv : (row A C R).card ≤ A.card := card_filter_le _ _
    omega
  have hp : ∀ a ∈ D, ∃ x ∈ A, x ≠ C ∧ dist C x = a := fun _ ha => radius_pin ha
  choose! f hf using hp
  let L := fun i : ℝ × ℝ => pins A C (f i.1) i.2
  have hl : ∀ i ∈ I, L i ⊆ lens A :=
    fun i hi => pin_sub (hf _ (pair_type hr hi).1).1 _ _
  have he : 64 * (∑ i ∈ I, (L i).card)^2 ≤
      64 * (lens A).card * (∑ i ∈ I, (L i).card) + I.card^2 * M^2 := by
    refine list_bound _ _ _ hl ?_
    intro i hi j hj hne
    obtain ⟨hia,hib,_⟩ := pair_type hr hi
    obtain ⟨hja,hjb,_⟩ := pair_type hr hj
    obtain ⟨hfi,hci,hei⟩ := hf i.1 hia
    obtain ⟨hfj,hcj,hej⟩ := hf j.1 hja
    refine ho _ hfi hci _ hfj hcj _ hib _ hjb ?_ ?_
    · rw [hei,hej]; exact hne
    · rw [hei,hej]; exact pair_diff hr hi hj hne
  have hc : I.card ≤ 2*D.card-1 := by
    have eq := pair_sum (D := D) R (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (show R ∈ D from hr)] at eq
    unfold I
    omega
  refine many_lists ht hm (few_lengths ha) hc ?_ he
  have hd : (∑ a ∈ D, (row A C a).card) ≤
      2 * (∑ a ∈ D, (L (a,a)).card) + D.card := by
    have hh := sum_le_sum (s := D)
      (fun a ha => internal_size A (hf a ha).2.1 a)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at hh
    exact hh
  have hx : (D.card-1) * M ≤ 2 * ∑ a ∈ D.erase R, (L (a,R)).card := by
    have hh : (∑ _a ∈ D.erase R, M) ≤ ∑ a ∈ D.erase R, 2 * (L (a,R)).card := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      obtain ⟨_,hc',he'⟩ := hf a ha'
      exact cross_size (x := f a) A hc' (ne_of_eq_of_ne he' hne)
    rw [sum_const,smul_eq_mul,card_erase_of_mem (show R ∈ D from hr),← mul_sum] at hh
    exact hh
  have hs : A.card ≤ (∑ b ∈ D, (row A C b).card) + 1 := row_total A C
  unfold I
  rw [pair_sum]
  change A.card + (D.card-1)*M ≤ _
  omega

/-- The cubed form of (10), in the regime of the improved circle. -/
def N008 : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    A.card ≤ den (fac A) * pop A C R →
    ∀ x ∈ A, x ≠ C → ∀ y ∈ A, y ≠ C → ∀ b ∈ radii A C, ∀ e ∈ radii A C,
    (dist C x,b) ≠ (dist C y,e) → (dist C x,b) ≠ (e,dist C y) →
    ((pins A C x b ∩ pins A C y e).card - 8)^3 * (pop A C R)^2 ≤
      729 * (2 * (lens A).card + 1)^4

theorem N009 (intersections : N008) (h : Scene A C R d)
    (ht : A.card ≤ den (fac A) * pop A C R) : False := by
  have hn := h.large.1
  refine last_step (by omega) h.radius (final_size h.large ht) ?_
  intro x hx hx' y hy hy' b hb e he hne hswap
  exact overlap_num (huge_factor h.large) h.large.2 (scene_count h) ht
    (card_filter_le _ _) (intersections _ _ _ _ h ht x hx hx' y hy hy' b hb e he hne hswap)

theorem from_middle (orders : N003) (conics : N004) (rotations : N005)
    (plots : N006) (intersections : N008) : powerBound := by
  apply not_huge_power
  intro A ha
  obtain ⟨C,R,d,h⟩ := scene_exists ha
  exact N009 intersections h (N007 orders conics rotations plots h)

theorem conditional_limit (orders : N003) (conics : N004) (rotations : N005)
    (plots : N006) (intersections : N008) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  second_of_power (from_middle orders conics rotations plots intersections)

/-! ## Integral grid estimates for N006 and N008 -/

/- A common finite grid estimate for N006 and N008. Each entry of S
is one step. The key records the starting position with the vertical
direction, followed by its two positive increments minus one. -/
def Coding (n lost budget boxes cap : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (f : ℕ → Key), n ≤ S.card + lost ∧
    (∑ i ∈ S, span (f i)) ≤ budget ∧
    (∀ i ∈ S, (f i).1 < 2*boxes) ∧
    ∀ v, (S.filter fun i => f i = v).card ≤ cap

theorem code_count {n lost budget boxes cap : ℕ} (h : Coding n lost budget boxes cap)
    (L : ℕ) : 3 * L * n ≤ 3*(L*lost+budget) + boxes*cap*L^3 := by
  obtain ⟨S,f,hn,hb,hf,hc⟩ := h
  let K := S.image f
  have ht : ∀ v ∈ K, v.1 < 2*boxes := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hf i hi
  have he : (∑ i ∈ S, wt L (f i)) ≤ cap * ∑ k ∈ K, wt L k := by
    have hh : ∀ i ∈ S, f i ∈ K := fun _ hi => mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to hh,mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hu : (∑ i ∈ S with f i = k, wt L (f i)) =
        ∑ i ∈ S with f i = k, wt L k :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [hu,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hc k)
  have h₁ : L * S.card ≤ (∑ i ∈ S, wt L (f i)) + ∑ i ∈ S, span (f i) := by
    rw [← sum_add_distrib]
    have hl : L * S.card = ∑ _i ∈ S, L := by rw [sum_const,smul_eq_mul,mul_comm]
    rw [hl]
    exact sum_le_sum fun _ _ => by unfold wt; omega
  have h₂ := Nat.mul_le_mul_left cap (grid_bound K boxes L ht)
  have h₃ := Nat.mul_le_mul_left L hn
  nlinarith

def gridN (A : Finset Pt) := 2*(lens A).card+1

def Plots : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    A.card ≤ firstDen (fac A) * pop A C R →
    Coding ((radii A C).card * pop A C R^2) (2*(radii A C).card * pop A C R)
      (2 * gridN A * (radii A C).card * pop A C R) (gridN A * ((lens A).card+1)) 2

def Translations : Prop := ∀ (A : Finset Pt) (C : Pt) (R d : ℝ), Scene A C R d →
    A.card ≤ den (fac A) * pop A C R →
    ∀ x ∈ A, x ≠ C → ∀ y ∈ A, y ≠ C → ∀ b ∈ radii A C, ∀ e ∈ radii A C,
    (dist C x,b) ≠ (dist C y,e) → (dist C x,b) ≠ (e,dist C y) →
    Coding ((pins A C x b ∩ pins A C y e).card * pop A C R^2) (8*pop A C R^2)
      (8*gridN A*pop A C R^2) (gridN A^2) 4

theorem plotted_num {n D T t s : ℕ} (hn : 0 < n) (hD : 1000*D ≤ n)
    (hs : 2000*(s+1) ≤ 1001*n) (ht : n ≤ D*T)
    (hc : Coding (t*T^2) (2*t*T) (2*(2*s+1)*t*T) ((2*s+1)*(s+1)) 2) :
    t ≤ 10*D^4 := by
  have he := code_count hc (3*D)
  have hb : 3*(3*D*(2*t*T) + 2*(2*s+1)*t*T) ≤ 607*n*t*T/100 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    have hh : 100*(18*D+6*(2*s+1)) ≤ 607*n := by omega
    exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul_right T (Nat.mul_le_mul_right t hh))
  have hx : 100*((2*s+1)*(s+1)*2*(3*D)^3) ≤ 2800*n*n*D^3 := by
    have h₁ : 1000*(2*s+1) ≤ 1001*n := by omega
    have hh := Nat.mul_le_mul_right (D^3) (Nat.mul_le_mul h₁ hs)
    nlinarith only [hh,Nat.zero_le (n^2*D^3)]
  have h₁ : 9*n*t*T ≤ 3*(3*D)*(t*T^2) := by
    calc
      _ = n * (9*t*T) := by ring
      _ ≤ D*T*(9*t*T) := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  have h₂ : 293*n*t*T ≤ 2800*n*n*D^3 := by
    nlinarith [Nat.div_mul_le_self (607*n*t*T) 100]
  have hd : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
  have h₃ := Nat.mul_le_mul_left (293*t) (Nat.mul_le_mul_left n ht)
  have h₄ := Nat.mul_le_mul_right D h₂
  apply le_of_mul_le_mul_left _ (show 0 < 293*n^2 by positivity)
  nlinarith only [h₃,h₄, Nat.zero_le (n^2*D^4)]

theorem plot_radii (plots : Plots) (h : Scene A C R d)
    (ht : A.card ≤ firstDen (fac A) * pop A C R) :
    (radii A C).card ≤ 10 * 165^4 * fac A^28 := by
  have hn := h.large.1
  have hd : 1000*firstDen (fac A) ≤ A.card := by
    have he : fac A^7 ≤ fac A^38 :=
      Nat.pow_le_pow_right (by have : 26 ≤ fac A := huge_factor h.large; omega) (by decide)
    rw [firstDen,← mul_assoc]
    exact (Nat.mul_le_mul (by norm_num) he).trans h.large.2
  have hs : 2000*((lens A).card+1) ≤ 1001*A.card := by
    have hf : 2*(rareDistances A).card + 3 ≤ fac A := factor_r _
    have hlu : (3*2^50)*fac A^38 ≤ A.card := h.large.2
    have he : fac A ≤ fac A^38 := Nat.le_self_pow (by decide) _
    have hh := few_lengths (A := A) (by omega)
    omega
  exact (plotted_num (by omega) hd hs ht (plots _ _ _ _ h ht)).trans_eq
    (by unfold firstDen; ring)

theorem translated_num {n s D T k : ℕ} (hn : 0 < n) (hs : 2*s+1 ≤ 2*n)
    (hd : 6000000000*D^8 ≤ n) (ht : n ≤ D*T)
    (hc : Coding (k*T^2) (8*T^2) (8*(2*s+1)*T^2) ((2*s+1)^2) 4) :
    64*s*k ≤ T^2 := by
  have he := code_count hc (2048*D^2)
  have hd0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
  have ht0 : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
  have h₁ : 2048*D^2 ≤ n :=
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hd0 (by decide))).trans hd
  have h₂ : (2*s+1)^2*4*(2048*D^2)^3 ≤ 24*n*T^2 := by
    calc
      _ ≤ (2*(D*T))^2 * 4 * (2048*D^2)^3 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hs.trans (Nat.mul_le_mul_left _ ht)) _))
      _ = (16*2048^3)*D^8*T^2 := by ring
      _ ≤ (24*6000000000)*D^8*T^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := by rw [mul_assoc 24]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  have h₃ : 64*k*D^2 ≤ n := by
    have h₄ := Nat.mul_le_mul_right (T^2) h₁
    have h₅ := Nat.mul_le_mul_right (T^2) hs
    apply le_of_mul_le_mul_right _ (pow_pos ht0 2)
    nlinarith only [he,h₂,h₄,h₅]
  apply le_of_mul_le_mul_right _ (pow_pos hd0 2)
  have h₆ := Nat.mul_le_mul (show s ≤ n by omega) h₃
  nlinarith only [h₆,Nat.pow_le_pow_left ht 2]

theorem translated_apart (tr : Translations) (h : Scene A C R d)
    (ht : A.card ≤ den (fac A) * pop A C R) : apart A C (pop A C R) := by
  intro x hx hx' y hy hy' b hb e he hne hswap
  have hn := h.large.1
  have hf : 26 ≤ fac A := huge_factor h.large
  have hd : 6000000000*den (fac A)^8 ≤ A.card := by
    have hv : 6000000000 * 42^8 ≤ (3*2^50) * fac A^6 :=
      le_trans (by norm_num : 6000000000*42^8 ≤ (3*2^50)*26^6)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _))
    calc
      _ = 6000000000 * 42^8 * fac A^32 := by unfold den; ring
      _ ≤ (3*2^50)*fac A^6 * fac A^32 := Nat.mul_le_mul_right _ hv
      _ = (3*2^50)*fac A^38 := by ring
      _ ≤ _ := h.large.2
  exact translated_num (by omega) (scene_count h) hd ht
    (tr _ _ _ _ h ht x hx hx' y hy hy' b hb e he hne hswap)

theorem from_codes (rows : Rows) (conics : N004) (rotations : N005)
    (plots : Plots) (tr : Translations) : powerBound := by
  apply not_huge_power
  intro A ha
  obtain ⟨C,R,d,h⟩ := scene_exists ha
  have orders := from_rows rows
  have hr := plot_radii plots h (first_circle orders conics rotations h)
  have ht := improve orders conics rotations h hr
  have hn := ha.1
  exact last_step (by omega) h.radius (final_size ha ht) (translated_apart tr h ht)

theorem via_codes (rows : Rows) (conics : N004) (rotations : N005)
    (plots : Plots) (tr : Translations) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  second_of_power (from_codes rows conics rotations plots tr)

/-! ## Reduction to the five remaining propositions -/

theorem conditional_power (rows : Rows) (conics : Conics) (rot : Conjugates)
    (plots : Plots) (tr : Translations) : powerBound :=
  from_codes rows (from_conics conics) (from_conjugates rot) plots tr

theorem remaining (rows : Rows) (conics : Conics) (rot : Conjugates)
    (plots : Plots) (tr : Translations) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  second_of_power (conditional_power rows conics rot plots tr)

end Rare
end OMA.S_erdos_132
end
end WorkPart

section Close_N003

/-! N003. Oriented rows, with both chains in one increasing order. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace OMA.S_erdos_132.Outstanding
open Rare

namespace RowProof
variable {A H : Finset Pt} {p b x y v : Pt} {d : ℝ} {u a : Pt → Pt}

lemma flipDet (p x y : Pt) : det p x y = -det p y x := by
  unfold det
  ring

lemma cycDet (p x y : Pt) : det p x y = det x y p := by
  unfold det
  ring

lemma disk_pos (hb : dist b p = d) (hx : dist b x ≤ d) (hn : x ≠ p) :
    0 < dp p b x := by
  have he := dot_dist p b x
  rw [dist_comm p b, hb] at he
  nlinarith [dist_pos.mpr hn.symm, dist_nonneg (x := b) (y := x)]

/-- If p, x, y are aligned, the support at x puts y behind x
in the positive projection at p. -/
lemma flat_lt {c : Pt} (hx : 0 < dp p b x)
    (hp : 0 < dp x c p) (hy : 0 < dp x c y) (he : det p x y = 0) :
    dp p b y < dp p b x := by
  have hid : dp x c p * (dp p b x - dp p b y) =
      dp p b x * dp x c y + det p x y *
      ((c 0 - x 0)*(b 1 - p 1) - (c 1 - x 1)*(b 0 - p 0)) := by
    unfold dp det
    ring
  rw [he, zero_mul, add_zero] at hid
  exact sub_pos.mp (pos_of_mul_pos_right (hid.symm ▸ mul_pos hx hy) hp.le)

lemma noncol {c e : Pt} (hx : 0 < dp p b x) (hy : 0 < dp p b y)
    (hxp : 0 < dp x c p) (hxy : 0 < dp x c y)
    (hyp : 0 < dp y e p) (hyx : 0 < dp y e x) : det p x y ≠ 0 := by
  intro he
  exact (flat_lt hx hxp hxy he).not_ge
    (flat_lt hy hyp hyx (by rw [flipDet, he, neg_zero])).le

lemma slope_iff (hb : p ≠ b) (hx : 0 < dp p b x) (hy : 0 < dp p b y) :
    slope p b x < slope p b y ↔ 0 < det p x y := by
  unfold Rare.slope
  rw [← mul_pos_iff_of_pos_left (sq_pos_of_pos (dist_pos.mpr hb)), frame_det,
    sub_pos, div_lt_div_iff₀ hx hy, mul_comm (dp p b x)]

def Witness (A : Finset Pt) (d : ℝ) (a : Pt → Pt) : Prop :=
  ∀ x ∈ far A d, a x ∈ A ∧ dist (a x) x = d

lemma cap (hx : x ∈ far A d) (hb : b ∈ A) : dist b x ≤ d :=
  (mem_filter.mp hx).2.1 b hb

lemma proj (ha : Witness A d a) (hp : p ∈ far A d)
    (hx : x ∈ far A d) (hn : x ≠ p) : 0 < dp p (a p) x :=
  disk_pos (ha p hp).2 (cap hx (ha p hp).1) hn

lemma sep (ha : Witness A d a) (hd : 0 < d) (hp : p ∈ far A d) : p ≠ a p :=
  (dist_pos.mp (show 0 < dist (a p) p by rw [(ha _ hp).2]; exact hd)).symm

lemma has_polygon (ha : Witness A d a) (hd : 0 < d) (hm : 2 < (far A d).card) :
    ∃ u, polygon (far A d) u := by
  have hs : ∀ p ∈ far A d, ∃ x ∈ far A d, x ≠ p ∧
      ∀ y ∈ far A d, y ≠ p → y ≠ x → 0 < det p x y := by
    intro p hp
    have hn : ((far A d).erase p).Nonempty := by
      rw [← card_pos, card_erase_of_mem hp]
      omega
    obtain ⟨x,hx,hmin⟩ := exists_min_image _ (slope p (a p)) hn
    obtain ⟨hxp,hx'⟩ := mem_erase.mp hx
    refine ⟨x,hx',hxp,?_⟩
    intro y hy hyp hyx
    have h₁ := proj ha hp hx' hxp
    have h₂ := proj ha hp hy hyp
    have hn' := noncol h₁ h₂ (proj ha hx' hp hxp.symm) (proj ha hx' hy hyx)
      (proj ha hy hp hyp.symm) (proj ha hy hx' hyx.symm)
    apply lt_of_le_of_ne _ hn'.symm
    by_contra! h
    have hrev : 0 < det p y x := by rw [flipDet]; exact neg_pos.mpr h
    exact ((slope_iff (sep ha hd hp) h₂ h₁).mpr hrev).not_ge
      (hmin y (mem_erase.mpr ⟨hyp,hy⟩))
  choose! u hu using hs
  exact ⟨u,hu⟩

lemma poly_inj (ho : polygon H u) : Set.InjOn u ↑H := by
  intro x hx y hy he
  by_contra hn
  have h₁ := (ho x hx).2.2 y hy (Ne.symm hn) (by rw [he]; exact (ho y hy).2.1.symm)
  have h₂ := (ho y hy).2.2 x hx hn (by rw [← he]; exact (ho x hx).2.1.symm)
  rw [he, cycDet x, flipDet (u y), cycDet (u y) x y, cycDet x y] at h₁
  linarith

/- Projection into the intersection of the two radius-d disks. -/
lemma rect_sq (p b x y : Pt) :
    dist p b ^ 2 * dist x y ^ 2 =
    (dp p b x - dp p b y)^2 + (det p b x - det p b y)^2 := by
  simp only [dsq,dp,det]
  ring

lemma in_lens (hb : dist b p = d) (hx : dist p x ≤ d) (hy : dist b x ≤ d) :
    (dp p b x)^2 + (det p b x)^2 ≤ (d^2)^2 ∧
    (d^2 - dp p b x)^2 + (det p b x)^2 ≤ (d^2)^2 := by
  have he : dist p b = d := (dist_comm _ _).trans hb
  have h₁ := frame_sq p b x
  have h₂ := rect_sq p b b x
  rw [he] at h₁
  rw [dot_same,he,show det p b b = 0 by unfold det; ring,zero_sub,neg_sq] at h₂
  rw [← h₁,← h₂, sq (d^2)]
  exact ⟨mul_le_mul_of_nonneg_left (by nlinarith [dist_nonneg (x := p) (y := x)])
    (sq_nonneg _),mul_le_mul_of_nonneg_left
    (by nlinarith [dist_nonneg (x := b) (y := x)]) (sq_nonneg _)⟩

lemma height_lt {D X Y S T : ℝ} (hD : 0 ≤ D)
    (hx : X^2 + S^2 ≤ D^2 ∧ (D-X)^2 + S^2 ≤ D^2)
    (hy : Y^2 + T^2 ≤ D^2 ∧ (D-Y)^2 + T^2 ≤ D^2)
    (ht : T ≠ 0) (he : (X-Y)^2 + (S-T)^2 = D^2) : S^2 < (S-T)^2 := by
  have hi : 0 < Y := by
    by_contra! h
    nlinarith [hy.2, sq_pos_of_ne_zero ht, mul_nonpos_of_nonneg_of_nonpos hD h]
  have hj : Y < D := by nlinarith [hy.1, sq_pos_of_ne_zero ht]
  rcases le_total X Y with h|h
  · nlinarith [hx.2, mul_pos (sub_pos.mpr hj) (show 0 < D-X+(Y-X) by linarith)]
  · nlinarith [hx.1, mul_pos hi (show 0 < X+(X-Y) by linarith)]

lemma across (hb : dist b p = d) (hx : dist p x ≤ d) (hy : dist b x ≤ d)
    (hv : dist p v ≤ d) (hw : dist b v ≤ d) (he : dist v x = d) :
    det p b x * det p b v ≤ 0 := by
  have h₁ := in_lens hb hx hy
  have h₂ := in_lens hb hv hw
  have hh := rect_sq p b v x
  rw [dist_comm p b,hb,he,← sq] at hh
  by_contra! h
  have ht := height_lt (sq_nonneg d) h₂ h₁ (left_ne_zero_of_mul h.ne') hh.symm
  have hu := height_lt (sq_nonneg d) h₁ h₂ (right_ne_zero_of_mul h.ne')
    (by rw [sub_sq_comm (dp p b x), sub_sq_comm (det p b x)]; exact hh.symm)
  rcases mul_pos_iff.mp h with ⟨hm,hn⟩|⟨hm,hn⟩
  · rcases le_total (det p b x) (det p b v) with hle|hle
    · nlinarith [mul_le_mul_of_nonneg_left hle hm.le]
    · nlinarith [mul_le_mul_of_nonneg_left hle hn.le]
  · rcases le_total (det p b x) (det p b v) with hle|hle
    · nlinarith [mul_le_mul_of_nonpos_left hle hn.le]
    · nlinarith [mul_le_mul_of_nonpos_left hle hm.le]

/-- Compare two distances by projecting the witness v successively
onto py and px. The second projection covers negative dot products. -/
lemma projection_cmp {X Y D E M : ℝ} (hy : 0 < Y) (hM : 0 < M)
    (hd : 2*D ≤ Y) (he : X-Y ≤ 2*(E-D)) (hm : 2*M ≤ X+Y)
    (h₁ : Y*E < D*M) (h₂ : E*M < X*D) : X < Y := by
  by_contra! h
  rcases le_total 0 D with hp|hp
  · linarith only [h₁, mul_le_mul_of_nonneg_left he hy.le,
      mul_le_mul_of_nonneg_left hm hp, mul_le_mul_of_nonneg_right
        (show D ≤ Y by linarith) (sub_nonneg.mpr h)]
  · have hl : D ≤ E := by linarith
    have hk : M ≤ X := by linarith
    linarith only [h₂, mul_le_mul_of_nonneg_right hl hM.le,
      mul_le_mul_of_nonpos_left hk hp]

lemma radial_lt (hx : dist v x ≤ d) (hy : dist v y = d) (hp : dist v p ≤ d)
    (hn : y ≠ p) (hm : 0 < dp p y x)
    (h₁ : 0 < det p x y * det p y v)
    (h₂ : 0 < det p x y * det p x v) : dist p x < dist p y := by
  have hg : 2 * dp p y v ≤ dist p y ^ 2 := by
    rw [dot_dist,dist_comm y v,dist_comm p v,hy]
    nlinarith [dist_nonneg (x := v) (y := p)]
  have hi : dist p x ^ 2 - dist p y ^ 2 ≤ 2*(dp p x v - dp p y v) := by
    rw [mul_sub,dot_dist,dot_dist,dist_comm x v,dist_comm y v,hy]
    nlinarith [dist_nonneg (x := v) (y := x)]
  have hj : 2 * dp p y x ≤ dist p x ^ 2 + dist p y ^ 2 := by
    rw [dot_dist]
    linarith [sq_nonneg (dist y x)]
  have hf := frame p y v x
  have hk := frame p x v y
  rw [flipDet p y x,show dp p v x = dp p x v by unfold dp; ring] at hf
  rw [show dp p v y = dp p y v by unfold dp; ring,
    show dp p x y = dp p y x by unfold dp; ring] at hk
  have ht := projection_cmp (sq_pos_of_pos (dist_pos.mpr hn.symm)) hm hg hi hj
    (by linarith only [h₁,hf]) (by linarith only [h₂,hk])
  nlinarith [dist_nonneg (x := p) (y := x),dist_nonneg (x := p) (y := y)]

def Ok (a : Pt → Pt) (d : ℝ) (x p : Pt) : Prop :=
  x ≠ p ∧ dist x p ≠ d ∧ ¬d < dist (a x) (a p)

lemma off_axis (ha : Witness A d a) (hd : 0 < d)
    (hp : p ∈ far A d) (hx : x ∈ far A d) (ho : Ok a d x p) :
    det p (a p) x ≠ 0 := by
  have hn := sep ha hd hp
  have he : x ≠ a p := fun h => ho.2.1 (by rw [h,(ha p hp).2])
  have hb := (ha p hp).2
  have hv := (ha x hx).2
  have hb' : dist p (a p) = d := (dist_comm _ _).trans hb
  apply noncol (b := a p) (c := p) (e := a x)
  · rw [dot_same,hb']
    positivity
  · exact proj ha hp hx ho.1
  · rw [dot_same,hb]
    positivity
  · exact disk_pos hb' (cap hx (far_sub _ _ hp)) he
  · exact proj ha hx hp ho.1.symm
  · exact disk_pos hv (le_of_not_gt ho.2.2) he.symm

lemma turn_sep (hb : p ≠ b) (hx : 0 < dp p b x) (hv : 0 < dp p b v)
    (hs : det p b x < 0) (ht : 0 ≤ det p b v) : 0 < det p x v := by
  apply (slope_iff hb hx hv).mp
  exact (div_neg_of_neg_of_pos hs hx).trans_le (div_nonneg ht hv.le)

lemma turn_sep_rev (hb : p ≠ b) (hx : 0 < dp p b x) (hv : 0 < dp p b v)
    (hs : 0 < det p b x) (ht : det p b v ≤ 0) : det p x v < 0 := by
  rw [flipDet p x v, neg_neg_iff_pos]
  exact (slope_iff hb hv hx).mp
    ((div_nonpos_of_nonpos_of_nonneg ht hv.le).trans_lt (div_pos hs hx))

lemma chain_cmp (ha : Witness A d a) (hd : 0 < d)
    (hp : p ∈ far A d) (hx : x ∈ far A d) (hy : y ∈ far A d)
    (ox : Ok a d x p) (oy : Ok a d y p)
    (ht : (det p (a p) x < 0 ∧ det p (a p) y < 0 ∧ 0 < det p x y) ∨
      (0 < det p (a p) x ∧ 0 < det p (a p) y ∧ det p x y < 0)) :
    dist x p < dist y p := by
  have hb := (ha p hp).2
  have hv := (ha y hy).2
  have hne : a y ≠ p := by
    intro he
    exact oy.2.1 ((dist_comm _ _).trans (by rw [← he]; exact hv))
  have h₁ := proj ha hp hx ox.1
  have h₂ := proj ha hp hy oy.1
  have h₃ := disk_pos hb (show dist (a p) (a y) ≤ d by
    rw [dist_comm]; exact le_of_not_gt oy.2.2) hne
  have h₀ := sep ha hd hp
  have hcross := across hb (cap hy (far_sub _ _ hp)) (cap hy (ha p hp).1)
    (show dist p (a y) ≤ d by rw [dist_comm]; exact cap hp (ha y hy).1)
    (show dist (a p) (a y) ≤ d by rw [dist_comm]; exact le_of_not_gt oy.2.2) hv
  have hdot : 0 < dp p y x := by
    apply pos_of_mul_pos_right _ (sq_nonneg (dist p (a p)))
    rw [frame]
    apply add_pos (mul_pos h₂ h₁)
    rcases ht with ⟨h,k,_⟩|⟨h,k,_⟩
    · exact mul_pos_of_neg_of_neg k h
    · exact mul_pos k h
  rw [dist_comm x p,dist_comm y p]
  suffices hh : 0 < det p x y * det p y (a y) ∧ 0 < det p x y * det p x (a y) from
    radial_lt (cap hx (ha y hy).1) hv (cap hp (ha y hy).1) oy.1 hdot hh.1 hh.2
  rcases ht with ⟨h,k,t⟩|⟨h,k,t⟩
  · have hz : 0 ≤ det p (a p) (a y) := by
      by_contra! hh
      exact hcross.not_gt (mul_pos_of_neg_of_neg k hh)
    exact ⟨mul_pos t (turn_sep h₀ h₂ h₃ k hz),mul_pos t (turn_sep h₀ h₁ h₃ h hz)⟩
  · have hz : det p (a p) (a y) ≤ 0 := by
      by_contra! hh
      exact hcross.not_gt (mul_pos k hh)
    exact ⟨mul_pos_of_neg_of_neg t (turn_sep_rev h₀ h₂ h₃ k hz),
      mul_pos_of_neg_of_neg t (turn_sep_rev h₀ h₁ h₃ h hz)⟩

/- Zero-based ranks of lengths. A reversed copy follows the
forward copy. A triple may straddle the join. -/
def idx (L : Finset ℝ) (r : ℝ) := (L.filter fun t => t < r).card

lemma idx_lt {L : Finset ℝ} {r : ℝ} (hr : r ∈ L) : idx L r < L.card :=
  card_lt_card (filter_ssubset.mpr ⟨r,hr,lt_irrefl _⟩)

lemma idx_strict {L : Finset ℝ} {r t : ℝ} (hr : r ∈ L) (ht : r < t) :
    idx L r < idx L t := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,h'.trans ht⟩
  · intro hs
    exact lt_irrefl r (mem_filter.mp (hs (mem_filter.mpr ⟨hr,ht⟩))).2

lemma idx_eq {L : Finset ℝ} {r t : ℝ} (hr : r ∈ L) (ht : t ∈ L)
    (he : idx L r = idx L t) : r = t := by
  rcases lt_trichotomy r t with h|h|h
  · exact ((idx_strict hr h).ne he).elim
  · exact h
  · exact ((idx_strict ht h).ne he.symm).elim

def label (L : Finset ℝ) (a : Pt → Pt) (x p : Pt) : ℕ :=
  if det p (a p) x < 0 then idx L (dist x p)
  else 2*L.card - 1 - idx L (dist x p)

lemma label_lt {L : Finset ℝ} (a : Pt → Pt) (h : dist x p ∈ L) :
    label L a x p < 2*L.card := by
  have := idx_lt h
  unfold label
  split <;> omega

lemma label_eq {L : Finset ℝ} {z : Pt} (hx : dist x p ∈ L) (hy : dist y z ∈ L)
    (he : label L a x p = label L a y z) : dist x p = dist y z := by
  have h₁ := idx_lt hx
  have h₂ := idx_lt hy
  apply idx_eq hx hy
  unfold label at he
  split_ifs at he <;> omega

lemma in_list (hp : p ∈ far A d) (hx : x ∈ far A d) (ho : Ok a d x p) :
    dist x p ∈ lens A :=
  mem_lens.mpr ⟨x,far_sub _ _ hx,p,far_sub _ _ hp,ho.1,rfl⟩

lemma increasing (ha : Witness A d a) (hd : 0 < d)
    (hp : p ∈ far A d) (hx : x ∈ far A d) (hy : y ∈ far A d)
    (ox : Ok a d x p) (oy : Ok a d y p) (ht : 0 < det p x y) :
    label (lens A) a x p < label (lens A) a y p := by
  have h₁ := in_list hp hx ox
  have h₂ := in_list hp hy oy
  have h₃ := idx_lt h₁
  have h₄ := idx_lt h₂
  unfold label
  split_ifs with h k k
  · exact idx_strict h₁ (chain_cmp ha hd hp hx hy ox oy (.inl ⟨h,k,ht⟩))
  · omega
  · have hg := lt_of_le_of_ne (le_of_not_gt h) (off_axis ha hd hp hx ox).symm
    exact (ht.not_ge (turn_sep_rev (sep ha hd hp) (proj ha hp hx ox.1)
      (proj ha hp hy oy.1) hg k.le).le).elim
  · have hg := lt_of_le_of_ne (le_of_not_gt h) (off_axis ha hd hp hx ox).symm
    have hi := lt_of_le_of_ne (le_of_not_gt k) (off_axis ha hd hp hy oy).symm
    have hrev : det p y x < 0 := by rw [flipDet]; exact neg_neg_of_pos ht
    have hl := idx_strict h₂ (chain_cmp ha hd hp hy hx oy ox (.inr ⟨hi,hg,hrev⟩))
    omega

lemma rise (ha : Witness A d a) (hd : 0 < d)
    (hp : p ∈ far A d) (hx : x ∈ far A d) (hy : y ∈ far A d)
    (ox : Ok a d x p) (oy : Ok a d y p)
    (ht : Rare.slope p (a p) x ≤ Rare.slope p (a p) y) :
    label (lens A) a x p ≤ label (lens A) a y p := by
  by_cases he : x = y
  · rw [he]
  have h₁ := proj ha hp hx ox.1
  have h₂ := proj ha hp hy oy.1
  have hn := noncol h₁ h₂ (proj ha hx hp ox.1.symm) (proj ha hx hy (Ne.symm he))
    (proj ha hy hp oy.1.symm) (proj ha hy hx he)
  apply le_of_lt
  apply increasing ha hd hp hx hy ox oy
  apply lt_of_le_of_ne _ hn.symm
  by_contra! h
  have hrev : 0 < det p y x := by rw [flipDet]; exact neg_pos.mpr h
  exact ((slope_iff (sep ha hd hp) h₂ h₁).mpr hrev).not_ge ht

lemma advance (ho : polygon H u) (hp : p ∈ H) (hx : x ∈ H)
    (hn : x ≠ p) (hn' : u x ≠ p) : 0 < det p x (u x) := by
  rw [cycDet]
  exact (ho x hx).2.2 p hp hn.symm hn'.symm

/- Fill holes with the running maximum. Put the pin itself at the end,
so the only possibly decreasing step is the step out of the pin. -/
def past (H : Finset Pt) (a : Pt → Pt) (d : ℝ) (x p : Pt) :=
  H.filter fun y => Ok a d y p ∧ Rare.slope p (a p) y ≤ Rare.slope p (a p) x

def value (A : Finset Pt) (a : Pt → Pt) (d : ℝ) (x p : Pt) : ℕ :=
  if x = p then 2*(lens A).card
  else (past (far A d) a d x p).sup (fun y => label (lens A) a y p)

lemma value_eq (ha : Witness A d a) (hd : 0 < d)
    (hp : p ∈ far A d) (hx : x ∈ far A d) (ox : Ok a d x p) :
    value A a d x p = label (lens A) a x p := by
  rw [value,if_neg ox.1]
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    obtain ⟨hy',oy,ht⟩ := mem_filter.mp hy
    exact rise ha hd hp hy' hx oy ox ht
  · exact Finset.le_sup (f := fun y => label (lens A) a y p)
      (show x ∈ past (far A d) a d x p from mem_filter.mpr ⟨hx,ox,le_rfl⟩)

lemma value_bound (hp : p ∈ far A d) (x : Pt) :
    value A a d x p ≤ 2*(lens A).card := by
  unfold value
  split
  · exact le_rfl
  apply Finset.sup_le
  intro y hy
  obtain ⟨hy',oy,_⟩ := mem_filter.mp hy
  exact (label_lt a (in_list hp hy' oy)).le

lemma value_step (ha : Witness A d a) (hd : 0 < d) (ho : polygon (far A d) u)
    (hp : p ∈ far A d) (hx : x ∈ far A d) :
    value A a d x p ≤ value A a d (u x) p + (if x = p then 2*(lens A).card else 0) := by
  by_cases he : x = p
  · rw [if_pos he]
    exact (value_bound hp x).trans (Nat.le_add_left _ _)
  rw [if_neg he,add_zero]
  by_cases hh : u x = p
  · rw [hh]
    exact (value_bound hp x).trans_eq (by simp [value])
  have ht := (slope_iff (sep ha hd hp) (proj ha hp hx he)
    (proj ha hp (ho _ hx).1 hh)).mpr (advance ho hp hx he hh)
  rw [value,if_neg he,value,if_neg hh]
  apply Finset.sup_le
  intro y hy
  obtain ⟨hy',oy,hle⟩ := mem_filter.mp hy
  exact Finset.le_sup (f := fun z => label (lens A) a z p)
    (show y ∈ past (far A d) a d (u x) p from mem_filter.mpr ⟨hy',oy,hle.trans ht.le⟩)

/- Finite summation over starts (x,p), with p the pin. -/
abbrev Pair := Pt × Pt

def tick (u : Pt → Pt) (v : Pair) : Pair := (u v.1,v.2)

lemma tick_mem (ho : polygon H u) {v : Pair} (hv : v ∈ H ×ˢ H) :
    tick u v ∈ H ×ˢ H :=
  mem_product.mpr ⟨(ho _ (mem_product.mp hv).1).1,(mem_product.mp hv).2⟩

lemma sum_tick (ho : polygon H u) (g : Pair → ℕ) :
    (∑ v ∈ H ×ˢ H, g (tick u v)) = ∑ v ∈ H ×ˢ H, g v := by
  have hi : Set.InjOn (tick u) ↑(H ×ˢ H) := by
    intro v hv w hw he
    exact Prod.ext (poly_inj ho (mem_product.mp hv).1 (mem_product.mp hw).1
      (congrArg Prod.fst he)) (show (tick u v).2 = (tick u w).2 from congrArg Prod.snd he)
  have hs : (H ×ˢ H).image (tick u) ⊆ H ×ˢ H := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact tick_mem ho hv
  rw [← sum_image hi,eq_of_subset_of_card_le hs (card_image_of_injOn hi).ge]

lemma sum_diag (H : Finset Pt) (n : ℕ) :
    (∑ v ∈ H ×ˢ H, if v.1 = v.2 then n else 0) = n * H.card := by
  rw [sum_product]
  calc
    _ = ∑ _x ∈ H, n := by
      apply sum_congr rfl
      intro x hx
      exact (sum_ite_eq H x (fun _ => n)).trans (if_pos hx)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

def valid (a : Pt → Pt) (d : ℝ) (v : Pair) := Ok a d v.1 v.2

def keep (u a : Pt → Pt) (d : ℝ) (v : Pair) :=
  valid a d v ∧ valid a d (tick u v) ∧ valid a d (tick u (tick u v))

def occ (H : Finset Pt) (u a : Pt → Pt) (d : ℝ) :=
  (H ×ˢ H).filter (keep u a d)

def cost (a : Pt → Pt) (d : ℝ) (v : Pair) : ℕ := if valid a d v then 0 else 1

lemma cost_total (H : Finset Pt) (a : Pt → Pt) (hd : 0 < d) :
    (∑ v ∈ H ×ˢ H, cost a d v) ≤ (discards H a d).card + (edges H d).card + H.card := by
  rw [discards,edges_eq_prod hd,card_filter,card_filter]
  have ht := sum_diag H 1
  rw [one_mul] at ht
  calc
    _ ≤ ∑ v ∈ H ×ˢ H, ((if d < dist (a v.1) (a v.2) then 1 else 0) +
        (if dist v.1 v.2 = d then 1 else 0) + (if v.1 = v.2 then 1 else 0)) := by
      apply sum_le_sum
      intro v _
      unfold cost valid Ok
      split_ifs <;> first | omega | tauto
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,ht]

lemma lost (u a : Pt → Pt) (d : ℝ) (v : Pair) :
    1 ≤ (if keep u a d v then 1 else 0) + cost a d v +
      cost a d (tick u v) + cost a d (tick u (tick u v)) := by
  unfold cost keep
  split_ifs <;> first | omega | tauto

lemma many (ho : polygon H u) (a : Pt → Pt) (hd : 0 < d) :
    H.card^2 ≤ (occ H u a d).card +
      3*((discards H a d).card + (edges H d).card + H.card) + 4*H.card := by
  have h := sum_le_sum (s := H ×ˢ H) (fun v _ => lost u a d v)
  rw [sum_const,smul_eq_mul,mul_one,card_product,← sq,
    sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,
    sum_tick ho (fun v => cost a d (tick u v)),sum_tick ho (cost a d)] at h
  refine h.trans ?_
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  rw [add_assoc,add_assoc]
  apply Nat.add_le_add_left
  have ht := cost_total H a hd
  omega

/- Encode the two strictly positive gaps minus one. -/
def code (i j k : ℕ) : Key := (i, j - i - 1, k - j - 1)

lemma code_eq {i j k l m n : ℕ} (h₁ : i < j) (h₂ : j < k)
    (h₃ : l < m) (h₄ : m < n) (he : code i j k = code l m n) :
    i = l ∧ j = m ∧ k = n := by
  simp only [code,Prod.mk.injEq] at he
  omega

lemma span_code {i j k : ℕ} (h₁ : i < j) (h₂ : j < k) :
    span (code i j k) + i = k := by
  simp only [span,code]
  omega

def V (A : Finset Pt) (a : Pt → Pt) (d : ℝ) (v : Pair) := value A a d v.1 v.2

def keyOf (A : Finset Pt) (u a : Pt → Pt) (d : ℝ) (v : Pair) :=
  code (V A a d v) (V A a d (tick u v)) (V A a d (tick u (tick u v)))

variable {r t : Pair}

lemma V_lt (ha : Witness A d a) (hd : 0 < d) (ho : polygon (far A d) u)
    (hr : r ∈ far A d ×ˢ far A d) (h₁ : valid a d r) (h₂ : valid a d (tick u r)) :
    V A a d r < V A a d (tick u r) := by
  obtain ⟨hx,hp⟩ := mem_product.mp hr
  change Ok a d r.1 r.2 at h₁
  change Ok a d (u r.1) r.2 at h₂
  have hy := (ho _ hx).1
  change value A a d r.1 r.2 < value A a d (u r.1) r.2
  rw [value_eq ha hd hp hx h₁,value_eq ha hd hp hy h₂]
  exact increasing ha hd hp hx hy h₁ h₂ (advance ho hp hx h₁.1 h₂.1)

lemma steps (ha : Witness A d a) (hd : 0 < d) (ho : polygon (far A d) u)
    (hr : r ∈ far A d ×ˢ far A d) (hk : keep u a d r) :
    V A a d r < V A a d (tick u r) ∧ V A a d (tick u r) < V A a d (tick u (tick u r)) :=
  ⟨V_lt ha hd ho hr hk.1 hk.2.1,V_lt ha hd ho (tick_mem ho hr) hk.2.1 hk.2.2⟩

lemma V_eq (ha : Witness A d a) (hd : 0 < d)
    (hr : r ∈ far A d ×ˢ far A d) (ht : t ∈ far A d ×ˢ far A d)
    (h₁ : valid a d r) (h₂ : valid a d t) (he : V A a d r = V A a d t) :
    dist r.1 r.2 = dist t.1 t.2 := by
  obtain ⟨hx,hp⟩ := mem_product.mp hr
  obtain ⟨hy,hq⟩ := mem_product.mp ht
  unfold V at he
  rw [value_eq ha hd hp hx h₁,value_eq ha hd hq hy h₂] at he
  exact label_eq (in_list hp hx h₁) (in_list hq hy h₂) he

lemma hit_of_ticks (hr : r ∈ H ×ˢ H) (ht : t ∈ H ×ˢ H)
    (h₁ : dist r.1 r.2 = dist t.1 t.2)
    (h₂ : dist (tick u r).1 (tick u r).2 = dist (tick u t).1 (tick u t).2)
    (h₃ : dist (tick u (tick u r)).1 (tick u (tick u r)).2 =
      dist (tick u (tick u t)).1 (tick u (tick u t)).2) :
    (r.2,t.2) ∈ hits H u r.1 t.1 := by
  simp only [tick] at h₂ h₃
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hr).2,(mem_product.mp ht).2⟩,
    h₁,h₂,h₃⟩

lemma fits (ha : Witness A d a) (hd : 0 < d) (ho : polygon (far A d) u) :
    compatible (occ (far A d) u a d) (far A d) u (keyOf A u a d) := by
  intro r hr t ht he
  obtain ⟨hr',kr⟩ := mem_filter.mp hr
  obtain ⟨ht',kt⟩ := mem_filter.mp ht
  have ir := steps ha hd ho hr' kr
  have it := steps ha hd ho ht' kt
  unfold keyOf at he
  have h := code_eq ir.1 ir.2 it.1 it.2 he
  have hr₃ := tick_mem ho hr'
  have ht₃ := tick_mem ho ht'
  exact hit_of_ticks hr' ht' (V_eq ha hd hr' ht' kr.1 kt.1 h.1)
    (V_eq ha hd hr₃ ht₃ kr.2.1 kt.2.1 h.2.1)
    (V_eq ha hd (tick_mem ho hr₃) (tick_mem ho ht₃) kr.2.2 kt.2.2 h.2.2)

lemma first_lt (ha : Witness A d a) (hd : 0 < d)
    (hr : r ∈ occ (far A d) u a d) : (keyOf A u a d r).1 < 2*(lens A).card := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hr
  obtain ⟨hx,hp⟩ := mem_product.mp hm
  change value A a d r.1 r.2 < _
  rw [value_eq ha hd hp hx hk.1]
  exact label_lt a (in_list hp hx hk.1)

def pay (n : ℕ) (v : Pair) : ℕ := if v.1 = v.2 then n else 0

lemma local_span (ha : Witness A d a) (hd : 0 < d) (ho : polygon (far A d) u)
    (hr : r ∈ far A d ×ˢ far A d) :
    (if keep u a d r then span (keyOf A u a d r) else 0) + V A a d r ≤
      V A a d (tick u (tick u r)) + pay (2*(lens A).card) r +
        pay (2*(lens A).card) (tick u r) := by
  split
  · rename_i hk
    obtain ⟨h₁,h₂⟩ := steps ha hd ho hr hk
    unfold keyOf
    rw [span_code h₁ h₂]
    omega
  · have hs (t : Pair) (ht : t ∈ far A d ×ˢ far A d) :
        V A a d t ≤ V A a d (tick u t) + pay (2*(lens A).card) t :=
      value_step ha hd ho (mem_product.mp ht).2 (mem_product.mp ht).1
    have h₁ := hs r hr
    have h₂ := hs (tick u r) (tick_mem ho hr)
    omega

lemma total_span (ha : Witness A d a) (hd : 0 < d) (ho : polygon (far A d) u) :
    (∑ v ∈ occ (far A d) u a d, span (keyOf A u a d v)) ≤
      4*(lens A).card*(far A d).card := by
  have h := sum_le_sum (s := far A d ×ˢ far A d) (fun _ hv => local_span ha hd ho hv)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_tick ho (fun v => V A a d (tick u v)),sum_tick ho (V A a d),
    sum_tick ho (pay (2*(lens A).card))] at h
  have ht : (∑ v ∈ far A d ×ˢ far A d, pay (2*(lens A).card) v) =
      2*(lens A).card*(far A d).card := sum_diag _ _
  rw [ht] at h
  rw [occ,sum_filter]
  apply le_of_add_le_add_right (a := ∑ v ∈ far A d ×ˢ far A d, V A a d v)
  exact h.trans_eq (by ring)

end RowProof

open RowProof

theorem N003_rows : Rows := by
  intro A C R d h _ a ha
  have hd := lens_pos h.level
  obtain ⟨u,ho⟩ := has_polygon ha hd (class_three h)
  exact ⟨u,occ (far A d) u a d,keyOf A u a d,ho,filter_subset _ _,
    fits ha hd ho,fun _ hv => first_lt ha hd hv,many ho a hd,total_span ha hd ho⟩


end OMA.S_erdos_132.Outstanding
end
end Close_N003

section Close_N004

/-!
# The noncircular residual estimate

The column test in Work gives a quadratic in the source point.
We bound the occupancy of any nonzero noncircular quadratic on the far set.
Take a chain of points with all forward chords making acute angles.
Encode short triples of ranks with a bit recording the anchor orientation.
If two distinct starts share five codes, the matched affine map is a
translation on the plane. The translate intersection bound rules this out.
The last part compares the resulting upper bound with a square count.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace OMA.S_erdos_132.Outstanding
open Rare

namespace ConicProof

set_option maxHeartbeats 1600000 in
abbrev Quad := Fin 6 → ℝ

set_option maxHeartbeats 1600000 in
def ev (f : Quad) (x : Pt) : ℝ :=
  f 0 * x 0 ^ 2 + 2 * f 1 * x 0 * x 1 + f 2 * x 1 ^ 2 +
  f 3 * x 0 + f 4 * x 1 + f 5

set_option maxHeartbeats 1600000 in
def sample (x : Fin 5 → Pt) : Quad →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun f i := ev f (x i)
  map_add' f g := by ext i; simp [ev]; ring
  map_smul' k f := by ext i; simp [ev]; ring

set_option maxHeartbeats 1600000 in
theorem line_pair (a b c d : Pt) :
    ∃ f : Quad, ∀ p, ev f p = det a b p * det c d p := by
  let r := a 1 - b 1
  let s := b 0 - a 0
  let t := a 0 * b 1 - b 0 * a 1
  let u := c 1 - d 1
  let v := d 0 - c 0
  let w := c 0 * d 1 - d 0 * c 1
  refine ⟨![r*u,(r*v+s*u)/2,s*v,r*w+t*u,s*w+t*v,t*w],fun p => ?_⟩
  dsimp [ev,det,r,s,t,u,v,w]
  ring

set_option maxHeartbeats 1600000 in
def Regular (x : Fin 5 → Pt) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det (x i) (x j) (x k) ≠ 0

set_option maxHeartbeats 1600000 in
/-- Products of two lines separate the five evaluation functionals. -/
theorem sample_onto {x : Fin 5 → Pt} (hx : Regular x) :
    Function.Surjective (sample x) := by
  have split : ∀ i : Fin 5, ∃ j k l m : Fin 5, j ≠ k ∧ k ≠ i ∧ j ≠ i ∧
      l ≠ m ∧ m ≠ i ∧ l ≠ i ∧ ∀ t, t ≠ i → t = j ∨ t = k ∨ t = l ∨ t = m := by
    decide
  have sep (i : Fin 5) : ∃ f : Quad, ev f (x i) ≠ 0 ∧ ∀ t, t ≠ i → ev f (x t) = 0 := by
    obtain ⟨j,k,l,m,h₁,h₂,h₃,h₄,h₅,h₆,h⟩ := split i
    obtain ⟨f,hf⟩ := line_pair (x j) (x k) (x l) (x m)
    refine ⟨f,by rw [hf]; exact mul_ne_zero (hx _ _ _ h₁ h₂ h₃) (hx _ _ _ h₄ h₅ h₆),?_⟩
    intro t ht
    rw [hf]
    rcases h t ht with rfl|rfl|rfl|rfl <;> unfold det <;> ring
  choose f h using sep
  intro y
  refine ⟨∑ i, (y i / ev (f i) (x i)) • f i, ?_⟩
  ext t
  rw [map_sum,Finset.sum_apply,sum_eq_single t]
  · simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ (h t).1
  · intro i _ hi
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change _ * ev (f i) (x t) = 0
    rw [(h i).2 t (Ne.symm hi),mul_zero]
  · simp

set_option maxHeartbeats 1600000 in
theorem unique_quad {x : Fin 5 → Pt} (hx : Regular x) {f g : Quad}
    (hn : f ≠ 0) (hf : ∀ i, ev f (x i) = 0) (hg : ∀ i, ev g (x i) = 0) :
    ∃ k : ℝ, g = k • f := by
  have hr := (sample x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (sample_onto hx),finrank_top] at hr
  simp only [Quad,Module.finrank_pi,Fintype.card_fin] at hr
  let v : LinearMap.ker (sample x) := ⟨f,LinearMap.mem_ker.mpr (funext hf)⟩
  let w : LinearMap.ker (sample x) := ⟨g,LinearMap.mem_ker.mpr (funext hg)⟩
  have hn' : v ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have h1 : Module.finrank ℝ (LinearMap.ker (sample x)) = 1 := by
    change 5 + Module.finrank ℝ (LinearMap.ker (sample x)) = 6 at hr
    exact Nat.add_left_cancel (show 5 + _ = 5 + 1 from hr)
  have hm : w ∈ Submodule.span ℝ {v} := by
    rw [(finrank_eq_one_iff_of_nonzero v hn').mp h1]
    exact Submodule.mem_top
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨k,congrArg Subtype.val hk.symm⟩

set_option maxHeartbeats 1600000 in
structure Aff where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

set_option maxHeartbeats 1600000 in
def Aff.atPt (m : Aff) (x : Pt) : Pt :=
  WithLp.toLp 2 ![m.a*x 0 + m.b*x 1 + m.e, m.c*x 0 + m.d*x 1 + m.f]

set_option maxHeartbeats 1600000 in
theorem target_aff (p r q s : Pt) :
    ∃ a b c : ℝ, ∀ x, targetDot p r q s x = a*x 0 + b*x 1 + c := by
  refine ⟨r 0-p 0,r 1-p 1,(dist q s^2+p 0^2+p 1^2-r 0^2-r 1^2)/2,fun x => ?_⟩
  unfold targetDot
  rw [dsq p x,dsq r x]
  ring

set_option maxHeartbeats 1600000 in
theorem candidate_aff (u : Pt → Pt) (p q : Pt) :
    ∃ m : Aff, ∀ x, candidate u p q x = m.atPt x := by
  obtain ⟨a,b,c,h⟩ := target_aff p (u p) q (u q)
  obtain ⟨a',b',c',h'⟩ := target_aff p (u (u p)) q (u (u q))
  let D := det q (u q) (u (u q))
  let r := fun i => u q i - q i
  let s := fun i => u (u q) i - q i
  refine ⟨⟨(a*s 1-a'*r 1)/D,(b*s 1-b'*r 1)/D,(a'*r 0-a*s 0)/D,
    (b'*r 0-b*s 0)/D,q 0+(c*s 1-c'*r 1)/D,q 1+(c'*r 0-c*s 0)/D⟩,fun x => ?_⟩
  dsimp only [candidate]
  rw [h,h']
  apply PiLp.ext
  intro i
  fin_cases i <;> dsimp [Aff.atPt,r,s,D] <;> ring

set_option maxHeartbeats 1600000 in
def pull (m : Aff) (g : Quad) : Quad :=
  ![g 0*m.a^2 + 2*g 1*m.a*m.c + g 2*m.c^2,
    g 0*m.a*m.b + g 1*(m.a*m.d+m.b*m.c) + g 2*m.c*m.d,
    g 0*m.b^2 + 2*g 1*m.b*m.d + g 2*m.d^2,
    2*g 0*m.a*m.e + 2*g 1*(m.a*m.f+m.e*m.c) + 2*g 2*m.c*m.f + g 3*m.a + g 4*m.c,
    2*g 0*m.b*m.e + 2*g 1*(m.b*m.f+m.e*m.d) + 2*g 2*m.d*m.f + g 3*m.b + g 4*m.d,
    g 0*m.e^2 + 2*g 1*m.e*m.f + g 2*m.f^2 + g 3*m.e + g 4*m.f + g 5]

set_option maxHeartbeats 1600000 in
theorem ev_pull (m : Aff) (g : Quad) (x : Pt) :
    ev (pull m g) x = ev g (m.atPt x) := by
  dsimp [ev,pull,Aff.atPt]
  ring

set_option maxHeartbeats 1600000 in
def sqDist (p : Pt) : Quad := ![1,0,1,-2*p 0,-2*p 1,p 0^2+p 1^2]

set_option maxHeartbeats 1600000 in
theorem ev_sqDist (p x : Pt) : ev (sqDist p) x = dist p x ^ 2 := by
  rw [dsq]; dsimp [ev,sqDist]; ring

set_option maxHeartbeats 1600000 in
theorem residual (u : Pt → Pt) (p q : Pt) :
    ∃ g : Quad, ∀ x, ev g x = 0 ↔ testEq u p q x := by
  obtain ⟨m,hm⟩ := candidate_aff u p q
  refine ⟨pull m (sqDist q) - sqDist p,fun x => ?_⟩
  have hs (f g : Quad) : ev (f-g) x = ev f x - ev g x := by simp [ev]; ring
  rw [hs,ev_pull,ev_sqDist,ev_sqDist,sub_eq_zero]
  unfold testEq
  rw [hm]

set_option maxHeartbeats 1600000 in
theorem ev_scale (k : ℝ) (g : Quad) (x : Pt) : ev (k • g) x = k * ev g x := by
  simp [ev]; ring

set_option maxHeartbeats 1600000 in
theorem nonround {g : Quad} {x : Fin 5 → Pt} (hx : Regular x)
    (hg : ∀ i, ev g (x i) = 0) (hn : g ≠ 0)
    (hc : ¬ ∃ z b, 0 < b ∧ ∀ y, ev g y = 0 → dist z y = b)
    (he : g 0 = g 2) (hb : g 1 = 0) : False := by
  by_cases ha : g 0 = 0
  · have hl (i : Fin 5) : g 3 * x i 0 + g 4 * x i 1 + g 5 = 0 := by
      simpa [ev,← he,ha,hb] using hg i
    have hd := hx 0 1 2 (by decide) (by decide) (by decide)
    have hu : g 3 = 0 := by
      apply mul_left_cancel₀ hd
      unfold det
      linear_combination (x 2 1 - x 0 1) * hl 1 - (x 1 1 - x 0 1) * hl 2 +
        (x 1 1 - x 2 1) * hl 0
    have hv : g 4 = 0 := by
      apply mul_left_cancel₀ hd
      unfold det
      linear_combination (x 1 0 - x 0 0) * hl 2 - (x 2 0 - x 0 0) * hl 1 +
        (x 2 0 - x 1 0) * hl 0
    have hw : g 5 = 0 := by simpa [hu,hv] using hl 0
    apply hn
    ext i
    fin_cases i <;> simp [← he,ha,hb,hu,hv,hw]
  · let z : Pt := WithLp.toLp 2 ![-g 3/(2*g 0),-g 4/(2*g 0)]
    have hz (y : Pt) (hy : ev g y = 0) : dist z y = dist z (x 0) := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      apply mul_left_cancel₀ ha
      rw [dsq,dsq]
      have h₀ := hg 0
      unfold ev at hy h₀
      rw [← he,hb] at hy h₀
      dsimp [z]
      field_simp
      linear_combination 4 * g 0 * hy - 4 * g 0 * h₀
    have hp : 0 < dist z (x 0) := by
      by_contra! h
      have h₀ := dist_eq_zero.mp (le_antisymm h dist_nonneg)
      have h₁ := dist_eq_zero.mp ((hz (x 1) (hg 1)).trans (dist_eq_zero.mpr h₀))
      apply hx 0 1 2 (by decide) (by decide) (by decide)
      rw [← h₀,← h₁]; simp [det]
    exact hc ⟨z,dist z (x 0),hp,hz⟩

set_option maxHeartbeats 1600000 in
theorem direct_coeff (m : Aff) (hd : direct m.atPt) :
    m.a^2 + m.c^2 = 1 ∧ m.d = m.a ∧ m.b = -m.c := by
  let x : Pt := WithLp.toLp 2 ![1,0]
  let y : Pt := WithLp.toLp 2 ![0,1]
  have h : m.a^2 + m.c^2 = 1 := by
    have he := congrArg (fun t : ℝ => t^2) (hd.1.dist_eq (0 : Pt) x)
    change dist (m.atPt 0) (m.atPt x)^2 = dist (0:Pt) x^2 at he
    rw [dsq,dsq] at he
    simpa [Aff.atPt,x] using he
  have he : m.a*m.d - m.c*m.b = 1 := by
    simpa [det,Aff.atPt,x,y] using hd.2 0 x y
  have hp : m.a*m.b + m.c*m.d = 0 := by
    have ht := dot_dist (m.atPt 0) (m.atPt x) (m.atPt y)
    rw [hd.1.dist_eq,hd.1.dist_eq,hd.1.dist_eq,← dot_dist] at ht
    have ht' := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ht
    simpa [dp,Aff.atPt,x,y] using ht'
  refine ⟨h,?_,?_⟩
  · linear_combination m.a * he + m.c * hp - m.d * h
  · linear_combination m.a * hp - m.c * he - m.b * h

set_option maxHeartbeats 1600000 in
/-- A rotation preserving the conic scales its equation. Eliminating that
scale from the two traceless coefficients forces the product of sine and
cosine to vanish. The acute angle condition gives a positive cosine. -/
theorem rotation_trivial {m : Aff} {g : Quad} {k : ℝ}
    (hm : direct m.atPt) (hp : 0 < m.a)
    (hr : g 0 = g 2 → g 1 = 0 → False) (hh : pull m g = k • g) :
    ∀ x, m.atPt x = x + m.atPt 0 := by
  obtain ⟨hu,hd,hb⟩ := direct_coeff m hm
  have h₀ := congrFun hh 0
  have h₁ := congrFun hh 1
  have h₂ := congrFun hh 2
  dsimp [pull] at h₀ h₁ h₂
  rw [hd,hb] at h₁ h₂
  have hq : (g 0 - g 2)^2 + (2*g 1)^2 ≠ 0 := by
    intro h
    exact hr (by nlinarith [sq_nonneg (2*g 1)]) (by nlinarith [sq_nonneg (g 0 - g 2)])
  have hc : m.c = 0 := by
    apply mul_left_cancel₀ hp.ne'
    apply mul_left_cancel₀ hq
    linear_combination g 1 * h₀ - (g 0 - g 2) * h₁ - g 1 * h₂
  have ha : m.a = 1 := by nlinarith
  intro x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Aff.atPt,hd,hb,hc,ha]

set_option maxHeartbeats 1600000 in
theorem anchored_direct {p q : Pt} {u : Pt → Pt}
    (hp : det p (u p) (u (u p)) ≠ 0) (hq : det q (u q) (u (u q)) ≠ 0)
    (hs : 0 < det p (u p) (u (u p)) ↔ 0 < det q (u q) (u (u q)))
    (h₀ : testEq u p q p) (h₁ : testEq u p q (u p)) (h₂ : testEq u p q (u (u p))) :
    mapsTriple u p q (candidate u p q) := by
  let g := candidate u p q
  have d₀ := candidate_eq hq p h₀
  have d₁ := candidate_eq hq _ h₁
  have d₂ := candidate_eq hq _ h₂
  have e₀ : g p = q := (dist_eq_zero.mp (d₀.1.trans (dist_self _))).symm
  have e₁ : g (u p) = u q := (dist_eq_zero.mp (d₁.2.1.trans (dist_self _))).symm
  have e₂ : g (u (u p)) = u (u q) := (dist_eq_zero.mp (d₂.2.2.trans (dist_self _))).symm
  have t₁ : dist q (u q) = dist p (u p) := by rw [← e₁]; exact d₁.1
  have t₂ : dist q (u (u q)) = dist p (u (u p)) := by rw [← e₂]; exact d₂.1
  have t₃ : dist (u q) (u (u q)) = dist (u p) (u (u p)) := by rw [← e₂]; exact d₂.2.1
  have hdp : dp q (u q) (u (u q)) = dp p (u p) (u (u p)) := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [dot_dist,dot_dist,t₁,t₂,t₃]
  have hd : det q (u q) (u (u q)) = det p (u p) (u (u p)) := by
    have h := frame_sq q (u q) (u (u q))
    rw [t₁,t₂,hdp,frame_sq] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel h) with he|he
    · exact he.symm
    · by_cases ha : 0 < det p (u p) (u (u p))
      · linarith [hs.mp ha]
      · have := mt hs.mpr ha
        linarith
  have hdot (x : Pt) : dp q (u q) (g x) = dp p (u p) x ∧
      dp q (u (u q)) (g x) = dp p (u (u p)) x := by
    have hh : dp q (u q) (g x) = targetDot p (u p) q (u q) x ∧
        dp q (u (u q)) (g x) = targetDot p (u (u p)) q (u (u q)) x :=
      solve_dot hq _ _
    unfold targetDot at hh
    rw [t₁,t₂,← dot_dist,← dot_dist] at hh
    constructor <;> linarith
  have hdet (x : Pt) : det q (u q) (g x) = det p (u p) x := by
    have h := frame q (u q) (u (u q)) (g x)
    rw [t₁,hdp,hd,(hdot x).1,(hdot x).2,frame] at h
    exact mul_left_cancel₀ hp (add_left_cancel h.symm)
  have hne : p ≠ u p := by
    intro h; apply hp; rw [← h]; simp [det]
  refine ⟨?_,e₀,e₁,e₂⟩
  change direct g
  apply direct_of_data hne
  · intro x
    rw [e₀]
    have h := frame_sq q (u q) (g x)
    rw [t₁,(hdot x).1,hdet,← frame_sq] at h
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      (mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hne)).ne' h)
  · intro x; rw [e₀,e₁]; exact (hdot x).1
  · intro x; rw [e₀,e₁]; exact hdet x

set_option maxHeartbeats 1600000 in
/-- The anchors themselves are on the conic. Evaluating the matched
residual at them forces congruence without a conic classification. -/
theorem five_matches {A : Finset Pt} {d : ℝ} {u : Pt → Pt} {p q : Pt}
    {g : Quad} {x : Fin 5 → Pt}
    (hn : g ≠ 0) (hc : ¬ ∃ z b, 0 < b ∧ ∀ y, ev g y = 0 → dist z y = b)
    (hp : det p (u p) (u (u p)) ≠ 0) (hq : det q (u q) (u (u q)) ≠ 0)
    (hs : 0 < det p (u p) (u (u p)) ↔ 0 < det q (u q) (u (u q)))
    (ha : 0 < dp 0 (u p-p) (u q-q))
    (h₀ : ev g p = 0) (h₁ : ev g (u p) = 0) (h₂ : ev g (u (u p)) = 0)
    (hx : Regular x) (hi : Function.Injective x)
    (hf : ∀ i, x i ∈ far A d ∧ ev g (x i) = 0)
    (hy : ∀ i, testEq u p q (x i) ∧ candidate u p q (x i) ∈ far A d ∧
      ev g (candidate u p q (x i)) = 0) : p = q := by
  have hz := fun i => (hf i).2
  obtain ⟨r,hr⟩ := residual u p q
  obtain ⟨l,hl⟩ := unique_quad hx hn hz (fun i => (hr _).mpr (hy i).1)
  have ht (y : Pt) (h : ev g y = 0) : testEq u p q y := by
    apply (hr _).mp
    rw [hl,ev_scale,h,mul_zero]
  obtain ⟨hd,he,he',_⟩ := anchored_direct hp hq hs (ht _ h₀) (ht _ h₁) (ht _ h₂)
  obtain ⟨m,hm⟩ := candidate_aff u p q
  rw [funext hm] at hd he he'
  obtain ⟨k,hk⟩ := unique_quad (g := pull m g) hx hn hz (fun i => by
    rw [ev_pull,← hm]; exact (hy i).2.2)
  have hm' : 0 < m.a := by
    obtain ⟨_,hD,hB⟩ := direct_coeff m hd
    rw [← he',← he] at ha
    have hv : dp 0 (u p-p) (m.atPt (u p)-m.atPt p) = m.a*dist p (u p)^2 := by
      simp [dp,Aff.atPt,dsq,hD,hB]; ring
    rw [hv] at ha
    exact pos_of_mul_pos_left ha (sq_nonneg _)
  have htr := rotation_trivial hd hm' (nonround hx hz hn hc) hk
  by_cases h : m.atPt 0 = 0
  · rw [htr,h,add_zero] at he
    exact he
  · have hl' : (univ : Finset (Fin 5)).card ≤ (shifted (far A d) (m.atPt 0)).card := by
      apply card_le_card_of_injOn x _ hi.injOn
      intro i _
      refine mem_filter.mpr ⟨(hf i).1,?_⟩
      rw [← htr,← hm]
      exact (hy i).2.1
    have := hl'.trans (translate_overlap A d h)
    simp at this

set_option maxHeartbeats 1600000 in
theorem half_sign (S : Finset Pt) (f : Pt → ℝ) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ∃ a : ℝ, a^2 = 1 ∧ ∀ p ∈ T, 0 ≤ a * f p := by
  have h := card_filter_add_card_filter_not (s := S) (fun p => 0 ≤ f p)
  by_cases hc : S.card ≤ 2*(S.filter fun p => 0 ≤ f p).card
  · refine ⟨_,filter_subset _ _,hc,1,by norm_num,fun p hp => ?_⟩
    rw [one_mul]
    exact (mem_filter.mp hp).2
  · refine ⟨S.filter fun p => ¬ 0 ≤ f p,filter_subset _ _,by omega,
      -1,by norm_num,fun p hp => ?_⟩
    rw [neg_one_mul]; exact neg_nonneg.mpr (not_le.mp (mem_filter.mp hp).2).le

set_option maxHeartbeats 1600000 in
def Forward (a b : ℝ) (p q : Pt) : Prop :=
  a * p 0 < a * q 0 ∧ b * q 1 < b * p 1

set_option maxHeartbeats 1600000 in
/-- Keep strict supporting normals in a single closed quadrant.
The supporting inequalities force opposite orders on the signed axes. -/
theorem quadrant {A S : Finset Pt} {d : ℝ} (hs : S ⊆ far A d) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧ ∃ a b : ℝ, a^2 = 1 ∧ b^2 = 1 ∧
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Forward a b p q ∨ Forward a b q p := by
  have hh (p) (hp : p ∈ S) := strict_support (hs hp)
  choose! N hN using hh
  obtain ⟨U,hu,hc,a,ha,h₁⟩ := half_sign S (fun p => N p 0)
  obtain ⟨T,ht,hc',b,hb,h₂⟩ := half_sign U (fun p => N p 1)
  have hsub := Subset.trans ht hu
  have bad (p) (hp : p ∈ T) (q) (hq : q ∈ T) (hn : p ≠ q)
      (hx : a*p 0 ≤ a*q 0) (hy : b*p 1 ≤ b*q 1) : False := by
    have e := hN p (hsub hp) q (hs (hsub hq)) (Ne.symm hn)
    simp [dp] at e
    have f := mul_nonneg (h₁ _ (ht hp)) (sub_nonneg.mpr hx)
    have g := mul_nonneg (h₂ _ hp) (sub_nonneg.mpr hy)
    have r : 0 ≤ N p 0 * (q 0-p 0) := by
      calc
        0 ≤ _ := f
        _ = _ := by linear_combination (N p 0 * (q 0-p 0)) * ha
    have s : 0 ≤ N p 1 * (q 1-p 1) := by
      calc
        0 ≤ _ := g
        _ = _ := by linear_combination (N p 1 * (q 1-p 1)) * hb
    exact e.not_ge (add_nonneg r s)
  refine ⟨T,hsub,by omega,a,b,ha,hb,?_⟩
  intro p hp q hq hn
  rcases le_total (a*p 0) (a*q 0) with h|h
  · have e := lt_of_not_ge (bad p hp q hq hn h)
    exact .inl ⟨lt_of_not_ge (fun h' => bad q hq p hp hn.symm h' e.le),e⟩
  · have e := lt_of_not_ge (bad q hq p hp hn.symm h)
    exact .inr ⟨lt_of_not_ge (fun h' => bad p hp q hq hn h' e.le),e⟩

set_option maxHeartbeats 1600000 in
theorem forward_dot {a b : ℝ} (ha : a^2 = 1) (hb : b^2 = 1)
    {p q r s : Pt} (h : Forward a b p q) (k : Forward a b r s) :
    0 < dp 0 (q-p) (s-r) := by
  simp [dp]
  have h₁ := mul_pos (sub_pos.mpr h.1) (sub_pos.mpr k.1)
  have h₂ := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr k.2)
  calc
    0 < _ := add_pos h₁ h₂
    _ = _ := by
      linear_combination ((q 0-p 0)*(s 0-r 0))*ha + ((q 1-p 1)*(s 1-r 1))*hb

set_option maxHeartbeats 1600000 in
theorem no_line {A : Finset Pt} {d : ℝ} {p q r : Pt}
    (hp : p ∈ far A d) (hq : q ∈ far A d) (hr : r ∈ far A d)
    (h₁ : p ≠ q) (h₂ : q ≠ r) (h₃ : p ≠ r) : det p q r ≠ 0 := by
  have pos (x y z : Pt) (hx : x ∈ far A d) (hy : y ∈ far A d) (hz : z ∈ far A d)
      (hxy : x ≠ y) (hxz : x ≠ z) (he : det x y z = 0) : 0 < dp x y z := by
    obtain ⟨n,hn⟩ := strict_support hx
    have hf := frame x y (x+n) z
    rw [he,mul_zero,add_zero,show dp x (x+n) z = dp 0 n (z-x) by simp [dp],
      show dp x y (x+n) = dp 0 n (y-x) by simp [dp,mul_comm]] at hf
    by_contra! h
    exact (mul_neg_of_pos_of_neg (sq_pos_of_pos (dist_pos.mpr hxy))
      (hn z hz hxz.symm)).not_ge (hf.symm ▸
        mul_nonneg_of_nonpos_of_nonpos (hn y hy hxy.symm).le h)
  intro he
  have ha := pos p q r hp hq hr h₁ h₃ he
  have hb := pos q p r hq hp hr h₁.symm h₂ (by unfold det at *; linarith)
  have hc := pos r p q hr hp hq h₃.symm h₂.symm (by unfold det at *; linarith)
  have h : dp p q r < dist p q ^ 2 := by rw [dsq]; unfold dp at *; linarith
  have h' : dp p q r < dist p r ^ 2 := by rw [dsq]; unfold dp at *; linarith
  have hsq := frame_sq p q r
  rw [he,zero_pow (by decide : 2 ≠ 0),add_zero,pow_two (dp _ _ _)] at hsq
  exact (mul_lt_mul h h'.le ha (ha.trans h).le).ne hsq.symm

set_option maxHeartbeats 1600000 in
/-- Increasing coordinates after a possible sign change in each axis. -/
structure Chain (A : Finset Pt) (d : ℝ) (g : Quad) (l : ℕ) where
  z : ℕ → Pt
  mem : ∀ i, i < l → z i ∈ far A d ∧ ev g (z i) = 0
  ne : ∀ i j, i < l → j < l → i ≠ j → z i ≠ z j
  acute : ∀ i j k m, i < j → j < l → k < m → m < l →
    0 < dp 0 (z j-z i) (z m-z k)

set_option maxHeartbeats 1600000 in
theorem get_chain {A S : Finset Pt} {d : ℝ} {g : Quad}
    (hs : S ⊆ far A d) (hg : ∀ p ∈ S, ev g p = 0) :
    ∃ l, S.card ≤ 4*l ∧ Nonempty (Chain A d g l) := by
  obtain ⟨T,ht,hc,a,b,ha,hb,hf⟩ := quadrant hs
  let f := fun p : Pt => a * p 0
  let V := T.image f
  have hi : Set.InjOn f ↑T := by
    intro p hp q hq he
    by_contra hn
    rcases hf p hp q hq hn with h|h
    · exact h.1.ne he
    · exact h.1.ne he.symm
  have hv : V.card = T.card := card_image_of_injOn hi
  let e := V.orderEmbOfFin hv
  have h (i : Fin T.card) : ∃ p ∈ T, f p = e i :=
    mem_image.mp (V.orderEmbOfFin_mem hv i)
  choose y hy hy' using h
  let z := fun i : ℕ => if h : i < T.card then y ⟨i,h⟩ else 0
  have hz (i) (hi : i < T.card) : z i ∈ T ∧ f (z i) = e ⟨i,hi⟩ := by
    simp only [z,dif_pos hi]
    exact ⟨hy _,hy' _⟩
  have hne (i j) (hi : i < T.card) (hj : j < T.card) (hne : i ≠ j) : z i ≠ z j := by
    intro he
    have hu := (hz i hi).2
    rw [he,(hz j hj).2] at hu
    exact hne (congrArg Fin.val (e.injective hu.symm))
  have fw (i j) (hij : i < j) (hj : j < T.card) : Forward a b (z i) (z j) := by
    have hi := hij.trans hj
    have hlt : f (z i) < f (z j) := by
      rw [(hz i hi).2,(hz j hj).2]
      exact e.strictMono (show (⟨i,hi⟩ : Fin T.card) < ⟨j,hj⟩ from hij)
    exact (hf _ (hz i hi).1 _ (hz j hj).1 (hne _ _ hi hj hij.ne)).resolve_right
      (fun h => hlt.not_ge h.1.le)
  refine ⟨T.card,hc,⟨z,?_,hne,?_⟩⟩
  · intro i hi
    have hm := ht (hz i hi).1
    exact ⟨hs hm,hg _ hm⟩
  · intro i j k m hij hj hkm hm
    exact forward_dot ha hb (fw i j hij hj) (fw k m hkm hm)

variable {A : Finset Pt} {d : ℝ} {g : Quad} {l t : ℕ}

set_option maxHeartbeats 1600000 in
theorem Chain.nonflat (w : Chain A d g l) {i j k : ℕ}
    (hi : i < l) (hj : j < l) (hk : k < l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    det (w.z i) (w.z j) (w.z k) ≠ 0 :=
  no_line (w.mem i hi).1 (w.mem j hj).1 (w.mem k hk).1
    (w.ne _ _ hi hj hij) (w.ne _ _ hj hk hjk) (w.ne _ _ hi hk hik)

set_option maxHeartbeats 1600000 in
theorem Chain.succ_map (w : Chain A d g l) :
    ∃ u : Pt → Pt, ∀ i, i < l → u (w.z i) = w.z (i+1) := by
  let f := fun i : Fin l => w.z i
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact of_not_not fun h' => w.ne _ _ i.isLt j.isLt h' h
  by_cases hl : 0 < l
  · let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
    refine ⟨fun p => w.z ((Function.invFun f p).val+1),fun i h => ?_⟩
    change w.z ((Function.invFun f (f ⟨i,h⟩)).val+1) = _
    rw [Function.leftInverse_invFun hi]
  · exact ⟨id,fun i h => False.elim (by omega)⟩

set_option maxHeartbeats 1600000 in
theorem Chain.outward (w : Chain A d g l) {i j k : ℕ}
    (h : i < j) (h' : j < k) (hk : k < l) :
    dist (w.z i) (w.z j) < dist (w.z i) (w.z k) ∧
    dist (w.z j) (w.z k) < dist (w.z i) (w.z k) := by
  have he := w.acute i j j k h (h'.trans hk) h' hk
  have hh : dist (w.z i) (w.z j)^2 + dist (w.z j) (w.z k)^2 <
      dist (w.z i) (w.z k)^2 := by
    simp [dp] at he
    rw [dsq,dsq,dsq]
    linarith
  have h₀ := dist_nonneg (x := w.z i) (y := w.z k)
  constructor <;> nlinarith [sq_nonneg (dist (w.z i) (w.z j)),sq_nonneg (dist (w.z j) (w.z k))]

/- Ranks and codes for columns 0,...,t-1 and anchors starting at t,...,2t-1. -/
set_option maxHeartbeats 1600000 in
def rk (D : Finset ℝ) (x : ℝ) := (D.filter fun y => y < x).card

set_option maxHeartbeats 1600000 in
theorem rk_lt {D : Finset ℝ} {x : ℝ} (hx : x ∈ D) : rk D x < D.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact (lt_irrefl _) (mem_filter.mp (h hx)).2

set_option maxHeartbeats 1600000 in
theorem rk_mono {D : Finset ℝ} {x y : ℝ} (hx : x ∈ D) (h : x < y) :
    rk D x < rk D y := by
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_trans (mem_filter.mp ha).2 h⟩
  · intro he
    exact (lt_irrefl _) (mem_filter.mp (he (mem_filter.mpr ⟨hx,h⟩))).2

set_option maxHeartbeats 1600000 in
theorem rk_inj {D : Finset ℝ} {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (h : rk D x = rk D y) : x = y := by
  rcases lt_trichotomy x y with hl|he|hl
  · exact ((rk_mono hx hl).ne h).elim
  · exact he
  · exact ((rk_mono hy hl).ne h.symm).elim

namespace Chain
variable (w : Chain A d g l)

set_option maxHeartbeats 1600000 in
def anchor (t i : ℕ) := w.z (t+i)

set_option maxHeartbeats 1600000 in
def rank (t i j : ℕ) := rk (lens A) (dist (w.anchor t i) (w.z j))

set_option maxHeartbeats 1600000 in
theorem length_mem (h : 2*t+2 ≤ l) {i j : ℕ} (hi : i ≤ t+1) (hj : j < t) :
    dist (w.anchor t i) (w.z j) ∈ lens A := by
  have ha := (w.mem (t+i) (by omega)).1
  have hb := (w.mem j (by omega)).1
  exact mem_lens.mpr ⟨_,far_sub _ _ ha,_,far_sub _ _ hb,
    w.ne _ _ (by omega) (by omega) (by omega),rfl⟩

set_option maxHeartbeats 1600000 in
theorem rank_step (h : 2*t+2 ≤ l) {i j : ℕ} (hi : i ≤ t) (hj : j < t) :
    w.rank t i j < w.rank t (i+1) j := by
  apply rk_mono (w.length_mem h (by omega) hj)
  rw [dist_comm,dist_comm _ (w.z j)]
  exact (w.outward (i := j) (j := t+i) (k := t+(i+1))
    (by omega) (by omega) (by omega)).1

set_option maxHeartbeats 1600000 in
theorem rank_col (h : 2*t+2 ≤ l) {i j k : ℕ} (hi : i < t) (hj : j < k) (hk : k < t) :
    w.rank t i k < w.rank t i j := by
  apply rk_mono (w.length_mem h (by omega) hk)
  rw [dist_comm,dist_comm _ (w.z j)]
  exact (w.outward (k := t+i) hj (by omega) (by omega)).2

set_option maxHeartbeats 1600000 in
abbrev Label := Bool × ℕ × ℕ × ℕ

set_option maxHeartbeats 1600000 in
def box (s L : ℕ) : Finset Label := univ ×ˢ range s ×ˢ range L ×ˢ range L

set_option maxHeartbeats 1600000 in
def turn (t i : ℕ) := det (w.anchor t i) (w.anchor t (i+1)) (w.anchor t (i+2))

set_option maxHeartbeats 1600000 in
def label (t i j : ℕ) : Label :=
  (decide (0 < w.turn t i), w.rank t i j, w.rank t (i+1) j - w.rank t i j,
    w.rank t (i+2) j - w.rank t i j)

set_option maxHeartbeats 1600000 in
def short (t L i : ℕ) := (range t).filter fun j =>
  w.rank t (i+2) j < w.rank t i j + L

set_option maxHeartbeats 1600000 in
def labels (t L i : ℕ) := (w.short t L i).image (w.label t i)

set_option maxHeartbeats 1600000 in
theorem label_inj (h : 2*t+2 ≤ l) {i j k : ℕ} (hi : i < t) (hj : j < t) (hk : k < t)
    (he : w.label t i j = w.label t i k) : j = k := by
  have hr : w.rank t i j = w.rank t i k := congrArg (fun v : Label => v.2.1) he
  rcases lt_trichotomy j k with hl|hl|hl
  · exact ((w.rank_col h hi hl hk).ne hr.symm).elim
  · exact hl
  · exact ((w.rank_col h hi hl hj).ne hr).elim

set_option maxHeartbeats 1600000 in
theorem size_labels (h : 2*t+2 ≤ l) {i : ℕ} (hi : i < t) (L : ℕ) :
    (w.labels t L i).card = (w.short t L i).card := by
  apply card_image_of_injOn
  intro j hj k hk he
  exact w.label_inj h hi (mem_range.mp (mem_filter.mp hj).1)
    (mem_range.mp (mem_filter.mp hk).1) he

set_option maxHeartbeats 1600000 in
theorem labels_sub (h : 2*t+2 ≤ l) {i : ℕ} (hi : i < t) (L : ℕ) :
    w.labels t L i ⊆ box (lens A).card L := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  have hj := mem_range.mp hj
  have hr := w.rank_step h (i := i+1) (by omega) hj
  rw [Nat.add_assoc] at hr
  change w.rank t (i+1) j < w.rank t (i+2) j at hr
  have hr' := w.rank_step h (i := i) (by omega) hj
  have ht : w.rank t i j < (lens A).card := rk_lt (w.length_mem h (by omega) hj)
  simp only [label,box,mem_product,mem_univ,mem_range]
  exact ⟨trivial,ht,by omega,by omega⟩

set_option maxHeartbeats 1600000 in
theorem label_eq (h : 2*t+2 ≤ l) {i j k m : ℕ} (hi : i < t) (hj : j < t)
    (hk : k < t) (hm : m < t) (he : w.label t i j = w.label t k m) :
    (0 < w.turn t i ↔ 0 < w.turn t k) ∧
    dist (w.anchor t i) (w.z j) = dist (w.anchor t k) (w.z m) ∧
    dist (w.anchor t (i+1)) (w.z j) = dist (w.anchor t (k+1)) (w.z m) ∧
    dist (w.anchor t (i+2)) (w.z j) = dist (w.anchor t (k+2)) (w.z m) := by
  simp only [label,Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨hs,h₀,h₁,h₂⟩ := he
  have h₃ := w.rank_step h (i := i) hi.le hj
  have h₄ := w.rank_step h (i := k) hk.le hm
  have h₅ := w.rank_step h (i := i+1) hi hj
  have h₆ := w.rank_step h (i := k+1) hk hm
  change w.rank t (i+1) j < w.rank t (i+2) j at h₅
  change w.rank t (k+1) m < w.rank t (k+2) m at h₆
  have ha : w.rank t (i+1) j = w.rank t (k+1) m := by omega
  have hb : w.rank t (i+2) j = w.rank t (k+2) m := by omega
  refine ⟨hs,?_,?_,?_⟩
  · exact rk_inj (w.length_mem h (by omega) hj) (w.length_mem h (by omega) hm) h₀
  · exact rk_inj (w.length_mem h (by omega) hj) (w.length_mem h (by omega) hm) ha
  · exact rk_inj (w.length_mem h (by omega) hj) (w.length_mem h (by omega) hm) hb

set_option maxHeartbeats 1600000 in
/-- Five shared codes would supply five distinct source columns and
five target columns, all on the same conic. -/
theorem small_inter (h : 2*t+2 ≤ l)
    (hn : g ≠ 0) (hc : ¬ ∃ z b, 0 < b ∧ ∀ y, ev g y = 0 → dist z y = b)
    {i k : ℕ} (hi : i < t) (hk : k < t) (hne : i ≠ k) (L : ℕ) :
    (w.labels t L i ∩ w.labels t L k).card ≤ 4 := by
  by_contra! hbig
  let V := w.labels t L i ∩ w.labels t L k
  have hf : Fintype.card (Fin 5) ≤ Fintype.card V := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hbig
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hf
  have pair (a : Fin 5) : ∃ j m, j < t ∧ m < t ∧
      w.label t i j = (v a).val ∧ w.label t k m = (v a).val := by
    obtain ⟨hl,hr⟩ := mem_inter.mp (v a).property
    obtain ⟨j,hj,he⟩ := mem_image.mp hl
    obtain ⟨m,hm,he'⟩ := mem_image.mp hr
    exact ⟨j,m,mem_range.mp (mem_filter.mp hj).1,mem_range.mp (mem_filter.mp hm).1,he,he'⟩
  choose j m hh using pair
  have hj (a) := (hh a).1
  have hm (a) := (hh a).2.1
  have hin : Function.Injective j := by
    intro a b he
    apply v.injective
    apply Subtype.ext
    rw [← (hh a).2.2.1,← (hh b).2.2.1,he]
  have eqs (a) := w.label_eq h hi (hj a) hk (hm a)
    ((hh a).2.2.1.trans (hh a).2.2.2.symm)
  obtain ⟨u,hu⟩ := w.succ_map
  have hu' (n) (hn : n ≤ t) : u (w.anchor t n) = w.anchor t (n+1) := by
    unfold anchor
    rw [hu _ (by omega),Nat.add_assoc]
  have hu₂ (n) (hn : n < t) : u (u (w.anchor t n)) = w.anchor t (n+2) := by
    rw [hu' _ hn.le,hu' _ hn]
  have turn_eq (n) (hn : n < t) : det (w.anchor t n) (u (w.anchor t n))
      (u (u (w.anchor t n))) = w.turn t n := by
    rw [hu₂ _ hn,hu' _ hn.le]; rfl
  have nf (n) (hn : n < t) : det (w.anchor t n) (u (w.anchor t n))
      (u (u (w.anchor t n))) ≠ 0 := by
    rw [turn_eq _ hn]
    unfold turn anchor
    apply w.nonflat <;> omega
  have ha : 0 < dp 0 (u (w.anchor t i)-w.anchor t i) (u (w.anchor t k)-w.anchor t k) := by
    rw [hu' _ hi.le,hu' _ hk.le]
    unfold anchor
    apply w.acute <;> omega
  have hs : 0 < det (w.anchor t i) (u (w.anchor t i)) (u (u (w.anchor t i))) ↔
      0 < det (w.anchor t k) (u (w.anchor t k)) (u (u (w.anchor t k))) := by
    rw [turn_eq _ hi,turn_eq _ hk]
    exact (eqs 0).1
  have hgi (n) (hn : n ≤ t+1) : ev g (w.anchor t n) = 0 :=
    (w.mem (t+n) (by omega)).2
  have hx (a) : j a < l := (hj a).trans_le (by omega)
  apply w.ne (t+i) (t+k) (by omega) (by omega) (by omega)
  apply five_matches (A := A) (d := d) (x := fun a => w.z (j a)) hn hc
    (nf _ hi) (nf _ hk) hs ha (hgi i (by omega))
  · rw [hu' i hi.le]; exact hgi _ (by omega)
  · rw [hu₂ i hi]; exact hgi _ (by omega)
  · intro a b c hab hbc hac
    exact w.nonflat (hx a) (hx b) (hx c) (hin.ne hab) (hin.ne hbc) (hin.ne hac)
  · intro a b he
    exact of_not_not fun h' => w.ne _ _ (hx a) (hx b) (hin.ne h') he
  · intro a; exact w.mem _ (hx a)
  · intro a
    have hma := w.mem (m a) ((hm a).trans_le (by omega))
    have hit : (w.z (j a),w.z (m a)) ∈ hits (far A d) u (w.anchor t i) (w.anchor t k) := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨(w.mem _ (hx a)).1,hma.1⟩,?_⟩
      rw [hu₂ _ hi,hu₂ _ hk,hu' _ hi.le,hu' _ hk.le]
      exact (eqs a).2
    have hy : candidate u (w.anchor t i) (w.anchor t k) (w.z (j a)) = w.z (m a) :=
      hit_column (u := u) (p := w.anchor t i) (q := w.anchor t k) (H := far A d)
        (v := (w.z (j a),w.z (m a))) (nf k hk) hit
    unfold testEq
    rw [hy,(eqs a).2.1]
    exact ⟨rfl,hma⟩

set_option maxHeartbeats 1600000 in
theorem telescope (f : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ range t, f (i+2)) + f 0 + f 1 =
      (∑ i ∈ range t, f i) + f t + f (t+1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega

set_option maxHeartbeats 1600000 in
/-- For each column, summing the rank spans leaves two boundary terms.
Every omitted code consumes at least L units of span. -/
theorem many_codes (h : 2*t+2 ≤ l) (L : ℕ) :
    L * t^2 ≤ L * (∑ i ∈ range t, (w.labels t L i).card) + 2*(lens A).card*t := by
  have hrow (i) (hi : i ∈ range t) :
      (∑ j ∈ range t, (L + w.rank t i j)) ≤
        L * (w.labels t L i).card + ∑ j ∈ range t, w.rank t (i+2) j := by
    rw [w.size_labels h (mem_range.mp hi)]
    have hcost : L * (w.short t L i).card = ∑ j ∈ range t,
        if w.rank t (i+2) j < w.rank t i j + L then L else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      rfl
    rw [hcost,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have h₀ := w.rank_step h (i := i) (mem_range.mp hi).le (mem_range.mp hj)
    have h₁ := w.rank_step h (i := i+1) (mem_range.mp hi) (mem_range.mp hj)
    change w.rank t (i+1) j < w.rank t (i+2) j at h₁
    split <;> omega
  let f := fun i => ∑ j ∈ range t, w.rank t i j
  have hf (i) (hi : i ≤ t+1) : f i ≤ t * (lens A).card := by
    refine (sum_le_card_nsmul _ _ (lens A).card ?_).trans (by simp)
    intro j hj
    exact (rk_lt (w.length_mem h hi (mem_range.mp hj))).le
  have hh := sum_le_sum hrow
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_range,← mul_sum] at hh
  have he := telescope f t
  change t*(t*L) + (∑ i ∈ range t, f i) ≤
    L * (∑ i ∈ range t, (w.labels t L i).card) + (∑ i ∈ range t, f (i+2)) at hh
  have he₀ := hf t (by omega)
  have he₁ := hf (t+1) le_rfl
  nlinarith only [hh,he,he₀,he₁,Nat.zero_le (f 0),Nat.zero_le (f 1)]

set_option maxHeartbeats 1600000 in
theorem code_square (h : 2*t+2 ≤ l)
    (hn : g ≠ 0) (hc : ¬ ∃ z b, 0 < b ∧ ∀ y, ev g y = 0 → dist z y = b)
    (L : ℕ) :
    (∑ i ∈ range t, (w.labels t L i).card)^2 ≤ 2*(lens A).card*L^2 * (5*t^2) := by
  refine (square_count (range t) (box (lens A).card L) (w.labels t L)
    (fun _ hi => w.labels_sub h (mem_range.mp hi) L)).trans ?_
  have hb : (box (lens A).card L).card = 2*(lens A).card*L^2 := by
    simp [box,card_product,pow_two,mul_assoc]
  rw [hb]
  apply Nat.mul_le_mul_left
  have hu (i) (hi : i ∈ range t) :
      (∑ k ∈ range t, (w.labels t L i ∩ w.labels t L k).card) ≤ 5*t := by
    rw [← add_sum_erase _ _ hi,inter_self,w.size_labels h (mem_range.mp hi)]
    have hr : (w.short t L i).card ≤ t := (card_filter_le _ _).trans_eq (card_range _)
    have hs : (∑ k ∈ (range t).erase i, (w.labels t L i ∩ w.labels t L k).card) ≤ t*4 := by
      refine (sum_le_card_nsmul _ _ 4 ?_).trans ?_
      · intro k hk
        exact w.small_inter h hn hc (mem_range.mp hi) (mem_range.mp (mem_erase.mp hk).2)
          (mem_erase.mp hk).1.symm L
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq (card_range _))
    omega
  refine (sum_le_card_nsmul _ _ _ hu).trans ?_
  rw [smul_eq_mul,card_range]
  exact le_of_eq (by ring)

end Chain

set_option maxHeartbeats 1600000 in
theorem bound_t {B s t M : ℕ} (hb : 0 < B) (ht : 0 < t) (hs : s ≤ B*t)
    (hm : 4*B*t^2 ≤ 4*B*M + 2*s*t)
    (he : M^2 ≤ 2*s*(4*B)^2 * (5*t^2)) : t ≤ 640*B^3 := by
  have h : t^2 ≤ 2*M := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*B)
    nlinarith only [hm,Nat.mul_le_mul_right (2*t) hs]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^3)
  calc
    _ = (t^2)^2 := by ring
    _ ≤ (2*M)^2 := Nat.pow_le_pow_left h 2
    _ = 4*M^2 := by ring
    _ ≤ 4*(2*s*(4*B)^2 * (5*t^2)) := Nat.mul_le_mul_left _ he
    _ ≤ 4*(2*(B*t)*(4*B)^2 * (5*t^2)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem room {F n : ℕ} (hf : 26 ≤ F) (hn : (3*2^50)*F^38 ≤ n) :
    640 * (4000*F^4)^4 < n := by
  have hh : 640 * 4000^4 < (3*2^50)*F^22 :=
    lt_of_lt_of_le (by norm_num : 640 * 4000^4 < (3*2^50)*26^22)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _))
  calc
    _ = 640 * 4000^4 * F^16 := by ring
    _ < (3*2^50)*F^22 * F^16 := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ = (3*2^50)*F^38 := by ring
    _ ≤ _ := hn

set_option maxHeartbeats 1600000 in
theorem get_block {F n m r l : ℕ} (hf : 26 ≤ F) (hn : (3*2^50)*F^38 ≤ n)
    (hm : n < F*m) (hr : 6*m < 1000*F^3*r) (hl : r ≤ 4*l) :
    ∃ t : ℕ, 0 < t ∧ 2*t+2 ≤ l ∧ n ≤ 4000*F^4*t := by
  have h₁ : 6*n < 4000*F^4*l := by
    calc
      _ < 6*(F*m) := Nat.mul_lt_mul_of_pos_left hm (by decide)
      _ = F*(6*m) := by ring
      _ ≤ F*(1000*F^3*(4*l)) :=
        Nat.mul_le_mul_left _ (hr.le.trans (Nat.mul_le_mul_left _ hl))
      _ = _ := by ring
  have h₂ : 4000*F^4 < n := by
    apply lt_of_le_of_lt _ (room hf hn)
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (by omega)
  have h₃ : 6 < l := by
    by_contra! e
    have := Nat.mul_le_mul_left (4000*F^4) e
    omega
  let t := (l-2)/2
  have ht : l ≤ 6*t := by unfold t; omega
  refine ⟨t,by unfold t; omega,by unfold t; omega,?_⟩
  apply le_of_mul_le_mul_left _ (by decide : 0 < (6:ℕ))
  exact h₁.le.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
/-- This estimate needs no polygon hypothesis on the initial residual. -/
theorem conic_bound {C : Pt} {R : ℝ} (sc : Scene A C R d)
    (hn : g ≠ 0) (hc : ¬ ∃ z b, 0 < b ∧ ∀ y, ev g y = 0 → dist z y = b)
    {S : Finset Pt} (hs : S ⊆ far A d) (hg : ∀ p ∈ S, ev g p = 0) :
    1000 * fac A^3 * S.card ≤ 6 * (far A d).card := by
  by_contra! hr
  obtain ⟨l,hl,⟨w⟩⟩ := get_chain hs hg
  have hf : 26 ≤ fac A := huge_factor sc.large
  obtain ⟨t,ht,h,ht'⟩ := get_block hf sc.large.2 sc.size hr hl
  let B := 4000 * fac A^4
  have hs' : (lens A).card ≤ B*t :=
    le_trans (by have := scene_count sc; omega : (lens A).card ≤ A.card) ht'
  have hb : 0 < B := by unfold B; positivity
  have hu := bound_t hb ht hs' (w.many_codes h (4*B)) (w.code_square h hn hc (4*B))
  apply (room hf sc.large.2).not_ge
  calc
    _ ≤ B*t := ht'
    _ ≤ B*(640*B^3) := Nat.mul_le_mul_left _ hu
    _ = 640*B^4 := by ring

end ConicProof

open ConicProof

set_option maxHeartbeats 1600000 in
theorem N004_conics : Conics := by
  intro A C R d sc u _ p _ q _ hn hc
  obtain ⟨g,hg⟩ := residual u p q
  have hne : g ≠ 0 := by
    intro h
    apply hn
    intro x
    apply (hg x).mp
    simp [h,ev]
  have hnc : ¬ ∃ z b, 0 < b ∧ ∀ y, ev g y = 0 → dist z y = b := by
    rintro ⟨z,b,hb,hz⟩
    exact hc ⟨z,b,hb,fun x hx => hz x ((hg x).mpr hx)⟩
  exact conic_bound sc hne hnc (filter_subset _ _) (fun x hx => (hg x).mpr (mem_filter.mp hx).2)


end OMA.S_erdos_132.Outstanding
end
end Close_N004

section Close_N005

open Finset
open scoped Classical BigOperators
noncomputable section
namespace OMA.S_erdos_132
open Rare

namespace RotationCount

def z (x : Pt) : ℂ := ⟨x 0,x 1⟩

theorem zinj : Function.Injective z := by
  intro x y h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem zadd (x y : Pt) : z (x+y) = z x + z y := rfl
theorem zsub (x y : Pt) : z (x-y) = z x - z y := rfl
theorem zsurj (w : ℂ) : ∃ x, z x = w :=
  ⟨WithLp.toLp 2 ![w.re, w.im],rfl⟩

def e : Pt := WithLp.toLp 2 ![1, 0]
def coef (f : Pt → Pt) := z (f e) - z (f 0)

theorem complex_dot (p q r : Pt) :
    star (z q - z p) * (z r - z p) = (⟨dp p q r, det p q r⟩ : ℂ) := by
  apply Complex.ext <;> simp [z,dp,det] <;> ring

theorem component {f : Pt → Pt} (hf : direct f) (x : Pt) :
    star (coef f) * (z (f x) - z (f 0)) = z x := by
  have hd : dp (f 0) (f e) (f x) = dp 0 e x := by
    have h := dot_dist (f 0) (f e) (f x)
    rw [hf.1.dist_eq,hf.1.dist_eq,hf.1.dist_eq,← dot_dist] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h
  rw [coef,complex_dot,hd,hf.2]
  apply Complex.ext <;> simp [dp,det,e,z]

theorem coef_unit {f : Pt → Pt} (hf : direct f) : star (coef f) * coef f = 1 :=
  component hf e

theorem coef_ne {f : Pt → Pt} (hf : direct f) : coef f ≠ 0 := by
  intro he
  have h := coef_unit hf
  rw [he,mul_zero] at h
  exact zero_ne_one h

theorem affine {f : Pt → Pt} (hf : direct f) (x : Pt) :
    z (f x) = coef f * z x + z (f 0) := by
  have h := congrArg (fun t => coef f * t) (component hf x)
  change coef f * (star (coef f) * (z (f x) - z (f 0))) = _ at h
  rw [← mul_assoc,mul_comm (coef f) (star _),coef_unit hf,one_mul] at h
  exact sub_eq_iff_eq_add.mp h

theorem diff {f : Pt → Pt} (hf : direct f) (x y : Pt) :
    z (f x) - z (f y) = coef f * (z x - z y) := by
  rw [affine hf x,affine hf y]
  ring

variable {A H I : Finset Pt} {d : ℝ} {p i j k : Pt} {g : Pt → Pt → Pt}

theorem distinct (hf : Family H I p g) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    coef (g i) ≠ coef (g j) := by
  intro he
  obtain ⟨x,hx⟩ := hf.angles _ hi _ hj hij
  apply hx
  apply zinj
  rw [zsub,zsub,diff (hf.maps i hi).1,diff (hf.maps j hj).1,he]

theorem center (hf : Family H I p g) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    ∃ o, g i o = g j o := by
  have hn := sub_ne_zero.mpr (distinct hf hi hj hij)
  obtain ⟨o,ho⟩ := zsurj ((z (g j 0) - z (g i 0))/(coef (g i) - coef (g j)))
  have h := (eq_div_iff hn).mp ho
  refine ⟨o,zinj ?_⟩
  rw [affine (hf.maps i hi).1 o,affine (hf.maps j hj).1 o]
  linear_combination h

/- A copy records source points in H whose rotation also belongs to H.
   This lets us apply the translate bound directly in the original plane. -/
def copySet (H : Finset Pt) (r : ℂ) (c : Pt) :=
  H.filter fun u => ∃ v ∈ H, z v = r*z u + (1-r)*z c

theorem copy_inter {r : ℂ} (hr : r ≠ 0) (hn : r ≠ 1) {a b : Pt} (hab : a ≠ b)
    (A : Finset Pt) (d : ℝ) :
    (copySet (far A d) r a ∩ copySet (far A d) r b).card ≤ 2 := by
  let H := far A d
  let S := copySet H r a ∩ copySet H r b
  obtain ⟨t,ht⟩ := zsurj ((1-r)*(z b-z a))
  have ht0 : t ≠ 0 := by
    intro he
    have h := mul_ne_zero (sub_ne_zero.mpr hn.symm) (sub_ne_zero.mpr (zinj.ne hab.symm))
    exact h (ht.symm.trans (by rw [he]; rfl))
  have hv : ∀ u ∈ S, ∃ v ∈ H, z v = r*z u + (1-r)*z a :=
    fun _ hu => (mem_filter.mp (mem_inter.mp hu).1).2
  choose! f hh using hv
  change S.card ≤ _
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (translate_overlap A d ht0)
  · intro u hu
    obtain ⟨v,hv',he⟩ := (mem_filter.mp (mem_inter.mp hu).2).2
    have heq : f u + t = v := by
      apply zinj
      rw [zadd,(hh u hu).2,ht,he]
      ring
    exact mem_filter.mpr ⟨(hh u hu).1,heq.symm ▸ hv'⟩
  · intro u hu w hw he
    have h := (hh u hu).2.symm.trans ((congrArg z he).trans (hh w hw).2)
    exact zinj (mul_left_cancel₀ hr (add_right_cancel h))

theorem conjugate {o x y : Pt} (hi : direct (g i)) (hj : direct (g j))
    (hk : direct (g k)) (ho : g i o = g j o) (he : g i x = g j y) :
    z (g k y) = (coef (g i)/coef (g j))*z (g k x) +
      (1-coef (g i)/coef (g j))*z (g k o) := by
  have h : z y - z o = (coef (g i)/coef (g j)) * (z x - z o) := by
    rw [div_mul_eq_mul_div,eq_div_iff (coef_ne hj),mul_comm,← diff hi,← diff hj,he,ho]
  have h' : z (g k y) - z (g k o) =
      (coef (g i)/coef (g j)) * (z (g k x) - z (g k o)) := by
    rw [diff hk,diff hk,h]
    ring
  linear_combination h'

theorem to_copy (hf : Family H I p g) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    {o : Pt} (ho : g i o = g j o) :
    (images H g k i ∩ images H g k j).card ≤
      (copySet H (coef (g i)/coef (g j)) (g k o)).card := by
  let S := images H g k i ∩ images H g k j
  have hx : ∀ u ∈ S, ∃ x ∈ domain H (g i) ∩ domain H (g k), g i x = u :=
    fun _ hu => mem_image.mp (mem_inter.mp hu).1
  choose! f hh using hx
  change S.card ≤ _
  apply card_le_card_of_injOn (fun u => g k (f u))
  · intro u hu
    obtain ⟨y,hy,he⟩ := mem_image.mp (mem_inter.mp hu).2
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp (hh u hu).1).2).2,
      g k y, (mem_filter.mp (mem_inter.mp hy).2).2,
      conjugate (hf.maps i hi).1 (hf.maps j hj).1 (hf.maps k hk).1 ho
        ((hh u hu).2.trans he.symm)⟩
  · intro u hu w hw he
    exact (hh u hu).2.symm.trans ((congrArg (g i)
      ((hf.maps k hk).1.1.injective he)).trans (hh w hw).2)

/- Count the exceptional copies by the largest group at a given center. -/

def peak (I : Finset Pt) (g : Pt → Pt → Pt) (o : Pt) : ℕ :=
  I.sup fun l => (groupAt I g o (g l o)).card

def contribution (H I : Finset Pt) (g : Pt → Pt → Pt) (a : Pt × Pt) : ℕ :=
  ∑ k ∈ I, (images H g k a.1 ∩ images H g k a.2).card

theorem scaled_square {m t h v : ℕ} (ht : t^2 ≤ m)
    (hv : v^2 ≤ m * (h*v + m^2*2)) :
    t*v ≤ t*h*m + 2*m^2 := by
  by_contra! hbad
  have ha : 2*m^2 < t*v := by omega
  have hb := Nat.mul_lt_mul_of_pos_left hbad (by omega : 0 < t*v)
  have hc := Nat.mul_le_mul_left (t^2) hv
  have hd := Nat.mul_le_mul_right (m^3) ht
  have he := Nat.mul_le_mul_left (2*m^2) ha.le
  nlinarith only [hb,hc,hd,he]

theorem pair_bound (hf : Family (far A d) I p g)
    {t : ℕ} (ht : t^2 ≤ (far A d).card) {a : Pt × Pt} (ha : a ∈ I.offDiag)
    {o : Pt} (ho : g a.1 o = g a.2 o) :
    t * contribution (far A d) I g a ≤
      t * peak I g o * (far A d).card + 2*(far A d).card^2 := by
  let H := far A d
  obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp ha
  let r := coef (g a.1) / coef (g a.2)
  have hr : r ≠ 0 := div_ne_zero (coef_ne (hf.maps _ hi).1) (coef_ne (hf.maps _ hj).1)
  have hn : r ≠ 1 := by
    intro he
    exact distinct hf hi hj hij ((div_eq_one_iff_eq (coef_ne (hf.maps _ hj).1)).mp he)
  let L := fun k => copySet H r (g k o)
  have he : ∀ k ∈ I, (I.filter fun l => 2 < (L k ∩ L l).card).card ≤ peak I g o := by
    intro k hk
    have hsub : (I.filter fun l => 2 < (L k ∩ L l).card) ⊆ groupAt I g o (g k o) := by
      intro l hl
      obtain ⟨hl',hbig⟩ := mem_filter.mp hl
      refine mem_filter.mpr ⟨hl',?_⟩
      by_contra hne
      exact hbig.not_ge (copy_inter hr hn (Ne.symm hne) A d)
    exact (card_le_card hsub).trans (le_sup (f := fun l => (groupAt I g o (g l o)).card) hk)
  have hs := square_except I H L (peak I g o) 2 (fun _ _ => filter_subset _ _) he
  have hv : contribution H I g a ≤ ∑ k ∈ I, (L k).card :=
    sum_le_sum fun _ hk => to_copy hf hi hj hk ho
  refine (Nat.mul_le_mul_left t hv).trans (scaled_square ht (hs.trans ?_))
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (card_le_card hf.sub) 2)) _)

theorem off_le (hf : Family H I p g) : I.offDiag.card ≤ H.card^2 := by
  rw [offDiag_card,pow_two]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (card_le_card hf.sub) (card_le_card hf.sub))

theorem diagonal (hf : Family H I p g) :
    (∑ a ∈ I.diag, contribution H I g a) ≤ H.card^3 := by
  have hi := card_le_card hf.sub
  have hc (a : Pt × Pt) (_ha : a ∈ I.diag) : contribution H I g a ≤ H.card^2 := by
    unfold contribution
    refine le_trans (sum_le_card_nsmul _ _ H.card ?_) ?_
    · intro k _
      apply card_le_card
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
      exact (mem_filter.mp (mem_inter.mp hx).1).2
    · rw [smul_eq_mul,pow_two]
      exact Nat.mul_le_mul_right _ hi
  refine (sum_le_card_nsmul _ _ _ hc).trans ?_
  rw [smul_eq_mul,diag_card,pow_succ _ 2,mul_comm]
  exact Nat.mul_le_mul_left _ hi

theorem energy_split (hf : Family H I p g) :
    energy H I g ≤ H.card^3 + ∑ a ∈ I.offDiag, contribution H I g a := by
  have he : energy H I g = ∑ a ∈ I ×ˢ I, contribution H I g a := by
    rw [sum_product]
    unfold energy contribution
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,← diag_union_offDiag,sum_union (disjoint_diag_offDiag I)]
  exact Nat.add_le_add_right (diagonal hf) _

/- Encode the chosen center of a pair by c. Index all large groups by
   (source center, target center), so each group is counted just once. -/
abbrev Pair := Pt × Pt

def deg (I : Finset Pt) (g : Pt → Pt → Pt) (u : Pair) :=
  (groupAt I g u.1 u.2).card

def tag (g : Pt → Pt → Pt) (c : Pair → Pt) (a : Pair) : Pair :=
  (c a, g a.1 (c a))

def groups (H I : Finset Pt) (g : Pt → Pt → Pt) (c : Pair → Pt) : Finset Pair :=
  ((I.offDiag ×ˢ I).image fun v => (c v.1, g v.2 (c v.1))).filter fun u =>
    4 * H.card ≤ deg I g u ^ 2

variable {c : Pair → Pt} {a u : Pair} {t W b : ℕ}

theorem total_groups (hf : Family H I p g) (c : Pair → Pt) :
    3 * (∑ u ∈ groups H I g c, deg I g u) ≤ 4 * H.card :=
  large_groups hf _ (fun _ hu => (mem_filter.mp hu).2)

theorem missing_small (ht : t^2 ≤ H.card) (ha : a ∈ I.offDiag) (hk : k ∈ I)
    (h : (c a, g k (c a)) ∉ groups H I g c) :
    t * deg I g (c a, g k (c a)) ≤ 2 * H.card := by
  have hs : deg I g (c a, g k (c a)) ^ 2 < 4 * H.card := by
    by_contra! hbig
    exact h (mem_filter.mpr ⟨mem_image.mpr ⟨(a,k),mem_product.mpr ⟨ha,hk⟩,rfl⟩,hbig⟩)
  have hh := Nat.mul_le_mul ht hs.le
  rw [← mul_pow] at hh
  nlinarith only [hh]

theorem peak_realized (ha : a ∈ I.offDiag) (o : Pt) (g : Pt → Pt → Pt) :
    ∃ k ∈ I, peak I g o = deg I g (o, g k o) := by
  obtain ⟨k,hk,hmax⟩ := I.exists_max_image (fun k => (groupAt I g o (g k o)).card)
    ⟨a.1,(mem_offDiag.mp ha).1⟩
  exact ⟨k,hk,le_antisymm (Finset.sup_le hmax)
    (le_sup (f := fun k => (groupAt I g o (g k o)).card) hk)⟩

theorem peak_cost (ht : t^2 ≤ H.card) (ha : a ∈ I.offDiag) (g : Pt → Pt → Pt)
    (c : Pair → Pt) :
    t * peak I g (c a) ≤ 2 * H.card +
      ∑ u ∈ groups H I g c, if c a = u.1 then t * deg I g u else 0 := by
  obtain ⟨k,hk,he⟩ := peak_realized ha (c a) g
  rw [he]
  by_cases hu : (c a, g k (c a)) ∈ groups H I g c
  · refine le_add_left ?_
    have hl := single_le_sum (f := fun u : Pair => if c a = u.1 then t * deg I g u else 0)
      (fun _ _ => Nat.zero_le _) hu
    simpa only [if_true] using hl
  · exact le_add_right (missing_small ht ha hk hu)

/- Pairs with a small group tag. At any given center, fix the
   first index. All possible second indices lie in one small group. -/
def smallPairs (H I : Finset Pt) (g : Pt → Pt → Pt) (c : Pair → Pt) :=
  I.offDiag.filter fun a => tag g c a ∉ groups H I g c

theorem small_center (hf : Family H I p g) (ht : t^2 ≤ H.card)
    (hc : ∀ a ∈ I.offDiag, g a.1 (c a) = g a.2 (c a)) (o : Pt) :
    t * ((smallPairs H I g c).filter fun a => c a = o).card ≤ 2*H.card^2 := by
  let S := (smallPairs H I g c).filter fun a => c a = o
  have hp : Set.MapsTo (fun a : Pair => a.1) ↑S ↑I := by
    intro a ha
    change a ∈ S at ha
    exact (mem_offDiag.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  change t * S.card ≤ _
  rw [card_eq_sum_card_fiberwise hp,mul_sum]
  refine le_trans (sum_le_card_nsmul _ _ (2*H.card) ?_) ?_
  · intro i hi
    let D := S.filter fun a => a.1 = i
    change t * D.card ≤ _
    by_cases hd : D.Nonempty
    · obtain ⟨a,ha⟩ := hd
      obtain ⟨has,hai⟩ := mem_filter.mp ha
      obtain ⟨ha',hao⟩ := mem_filter.mp has
      obtain ⟨had,han⟩ := mem_filter.mp ha'
      have hs := missing_small ht had (mem_offDiag.mp had).1
        (show (c a,g a.1 (c a)) ∉ groups H I g c from han)
      rw [hai,hao] at hs
      refine le_trans (Nat.mul_le_mul_left _ ?_) hs
      change D.card ≤ (groupAt I g o (g i o)).card
      apply card_le_card_of_injOn Prod.snd
      · intro b hb
        obtain ⟨hbs,hbi⟩ := mem_filter.mp hb
        obtain ⟨hb',hbo⟩ := mem_filter.mp hbs
        have hbd := (mem_filter.mp hb').1
        refine mem_filter.mpr ⟨(mem_offDiag.mp hbd).2.1,?_⟩
        have he := (hc b hbd).symm
        rwa [hbi,hbo] at he
      · intro b hb v hv he
        exact Prod.ext ((mem_filter.mp hb).2.trans (mem_filter.mp hv).2.symm) he
    · simp [not_nonempty_iff_eq_empty.mp hd]
  · rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_card hf.sub)).trans_eq (by ring)

theorem small_total (hf : Family H I p g) (ht : t^2 ≤ H.card)
    (hc : ∀ a ∈ I.offDiag, g a.1 (c a) = g a.2 (c a)) :
    (∑ a ∈ smallPairs H I g c, t * peak I g (c a)) ≤
      2 * H.card^3 + 2 * H.card^2 * (∑ u ∈ groups H I g c, deg I g u) := by
  let S := smallPairs H I g c
  let U := groups H I g c
  calc
    _ ≤ ∑ a ∈ S, (2 * H.card + ∑ u ∈ U, if c a = u.1 then t * deg I g u else 0) :=
      sum_le_sum fun _ ha => peak_cost ht (mem_filter.mp ha).1 g c
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm]
      apply Nat.add_le_add
      · have hs : S.card ≤ H.card^2 := (card_filter_le _ _).trans (off_le hf)
        exact (Nat.mul_le_mul_right _ hs).trans_eq (by ring)
      · rw [mul_sum]
        apply sum_le_sum
        intro u _
        rw [← sum_filter,sum_const,smul_eq_mul]
        calc
          _ = (t * (S.filter fun a => c a = u.1).card) * deg I g u := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (small_center hf ht hc u.1)

/- Pairs in large groups. A group of size d accounts for at most d²
   ordered pairs. The hypotheses bound both d and the peak. -/
def largePairs (H I : Finset Pt) (g : Pt → Pt → Pt) (c : Pair → Pt) :=
  I.offDiag.filter fun a => tag g c a ∈ groups H I g c

theorem tag_count (hc : ∀ a ∈ I.offDiag, g a.1 (c a) = g a.2 (c a)) (H : Finset Pt)
    (u : Pair) :
    ((largePairs H I g c).filter fun a => tag g c a = u).card ≤ deg I g u ^ 2 := by
  unfold deg
  rw [pow_two,← card_product]
  apply card_le_card
  intro a ha
  obtain ⟨ha',he⟩ := mem_filter.mp ha
  have had := (mem_filter.mp ha').1
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp had
  rw [← he]
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,mem_filter.mpr ⟨hj,(hc a had).symm⟩⟩

theorem peak_bound (hb : ∀ x y, W^2 * (groupAt I g x y).card ≤ b * H.card)
    (a : Pair) (ha : a ∈ I.offDiag) (o : Pt) :
    W^2 * peak I g o ≤ b * H.card := by
  obtain ⟨k,_,he⟩ := peak_realized ha o g
  rw [he]
  exact hb o (g k o)

theorem large_total (hc : ∀ a ∈ I.offDiag, g a.1 (c a) = g a.2 (c a))
    (hb : ∀ x y, W^2 * (groupAt I g x y).card ≤ b * H.card) :
    (∑ a ∈ largePairs H I g c, 24*W^4 * peak I g (c a)) ≤
      24 * b^2 * H.card^2 * (∑ u ∈ groups H I g c, deg I g u) := by
  let S := largePairs H I g c
  let U := groups H I g c
  have hs : ∀ a ∈ S, tag g c a ∈ U := fun _ ha => (mem_filter.mp ha).2
  rw [← sum_fiberwise_of_maps_to hs,mul_sum]
  apply sum_le_sum
  intro u _
  let D := S.filter fun a => tag g c a = u
  change (∑ a ∈ D, 24*W^4 * peak I g (c a)) ≤ _
  by_cases hd : D.Nonempty
  · obtain ⟨a,ha⟩ := hd
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).1
    have he : (∑ a ∈ D, 24*W^4 * peak I g (c a)) = ∑ _ ∈ D, 24*W^4 * peak I g u.1 := by
      refine sum_congr rfl fun v hv => ?_
      have he' : c v = u.1 := congrArg Prod.fst (mem_filter.mp hv).2
      rw [he']
    rw [he,sum_const,smul_eq_mul]
    calc
      _ ≤ deg I g u ^ 2 * (24*W^4 * peak I g u.1) :=
        Nat.mul_le_mul_right _ (tag_count hc H u)
      _ = 24 * ((W^2 * deg I g u) * (W^2 * peak I g u.1)) * deg I g u := by ring
      _ ≤ 24 * ((b * H.card) * (b * H.card)) * deg I g u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (hb u.1 u.2) (peak_bound hb a ha' u.1)))
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp hd]

theorem weighted_total (hf : Family H I p g) (ht : (24*W^4)^2 ≤ H.card)
    (hc : ∀ a ∈ I.offDiag, g a.1 (c a) = g a.2 (c a))
    (hb : ∀ x y, W^2 * (groupAt I g x y).card ≤ b * H.card) :
    3 * (∑ a ∈ I.offDiag, 24*W^4 * peak I g (c a)) ≤ (96*b^2 + 14)*H.card^3 := by
  let J := ∑ u ∈ groups H I g c, deg I g u
  have hj : 3*J ≤ 4*H.card := total_groups hf c
  rw [← sum_filter_add_sum_filter_not I.offDiag (fun a => tag g c a ∈ groups H I g c)]
  calc
    _ ≤ 3 * (24*b^2*H.card^2*J + (2*H.card^3 + 2*H.card^2*J)) :=
      Nat.mul_le_mul_left 3 (Nat.add_le_add (large_total hc hb) (small_total hf ht hc))
    _ = (24*b^2+2)*H.card^2*(3*J) + 6*H.card^3 := by ring
    _ ≤ (24*b^2+2)*H.card^2*(4*H.card) + 6*H.card^3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _
    _ = _ := by ring

/- Combine the bounds before cancelling the factor 24. No division by
   the scale or any of the cardinalities is needed. -/
theorem scaled_energy (hf : Family (far A d) I p g)
    (ht : t^2 ≤ (far A d).card)
    (hc : ∀ a ∈ I.offDiag, g a.1 (c a) = g a.2 (c a)) :
    t * energy (far A d) I g ≤
      (∑ a ∈ I.offDiag, t * peak I g (c a)) * (far A d).card + 3*(far A d).card^4 := by
  let H := far A d
  have ht' : t ≤ H.card := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans ht
  calc
    _ ≤ t * (H.card^3 + ∑ a ∈ I.offDiag, contribution H I g a) :=
      Nat.mul_le_mul_left _ (energy_split hf)
    _ ≤ H.card * H.card^3 +
        ∑ a ∈ I.offDiag, (t * peak I g (c a) * H.card + 2*H.card^2) := by
      rw [mul_add,mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ht')
        (sum_le_sum fun a ha => pair_bound hf ht ha (hc a ha))
    _ ≤ H.card * H.card^3 +
        ((∑ a ∈ I.offDiag, t * peak I g (c a)) * H.card + H.card^2 * (2*H.card^2)) := by
      rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul]
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (off_le hf)) _) _
    _ = _ := by unfold H; ring

theorem energy_bound (hf : Family (far A d) I p g)
    (ht : (24*W^4)^2 ≤ (far A d).card)
    (hb : ∀ x y, W^2 * (groupAt I g x y).card ≤ b * (far A d).card) :
    3 * W^4 * energy (far A d) I g ≤ (4*b^2+1)*(far A d).card^4 := by
  have he : ∀ a ∈ I.offDiag, ∃ o, g a.1 o = g a.2 o := by
    intro a ha
    obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp ha
    exact center hf hi hj hij
  choose! c hc using he
  let m := (far A d).card
  let K := ∑ a ∈ I.offDiag, 24*W^4 * peak I g (c a)
  have hw : 3*K ≤ (96*b^2+14)*m^3 := weighted_total hf ht hc hb
  apply le_of_mul_le_mul_left _ (by decide : 0 < (24:ℕ))
  calc
    _ = 3 * (24*W^4 * energy (far A d) I g) := by ring
    _ ≤ 3 * (K*m + 3*m^4) := Nat.mul_le_mul_left 3 (scaled_energy hf ht hc)
    _ = 3*K*m + 9*m^4 := by ring
    _ ≤ (96*b^2+14)*m^3*m + 9*m^4 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _
    _ = (96*b^2+23)*m^4 := by ring
    _ ≤ (96*b^2+24)*m^4 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold m; ring

end RotationCount

namespace Outstanding

theorem N005_conjugates : Conjugates := by
  intro A C R d _ I p g hf W b ht hb
  exact RotationCount.energy_bound hf ht hb

end Outstanding
end OMA.S_erdos_132

end
end Close_N005

section Close_N006

open Finset
open scoped Classical Real BigOperators
noncomputable section
namespace OMA.S_erdos_132
open Rare
namespace PlotProof

/-! A scaled rotation puts each anchor on the same axis. -/

def rot (c v x : Pt) : Pt := WithLp.toLp 2 ![dp c v x, det c v x]

theorem rot_dist (c v x y : Pt) :
    dist (rot c v x) (rot c v y) = dist c v * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)).mp
  simp only [mul_pow,dsq]
  dsimp [rot,dp,det]
  ring

theorem rot_norm (c v x : Pt) : dist 0 (rot c v x) = dist c v * dist c x := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)).mp
  rw [mul_pow,frame_sq,dsq]
  simp [rot]

variable {c v w x y z : Pt} {A : Finset Pt} {R : ℝ}

theorem rot_inj (h : c ≠ v) : Function.Injective (rot c v) := by
  intro p q hp
  exact same_coord h (congrArg (fun u : Pt => u 0) hp)
    (congrArg (fun u : Pt => u 1) hp)

theorem rot_left (h : c ≠ x) (he : rot c v x = rot c w x) : v = w := by
  have hd : dp c v x = dp c w x := congrArg (fun u : Pt => u 0) he
  have ht : det c v x = det c w x := congrArg (fun u : Pt => u 1) he
  apply same_coord h
  · unfold dp at *
    linarith only [hd]
  · unfold det at *
    linarith only [ht]

def grid (B : Finset Pt) (c : Pt) :=
  (B ×ˢ B).image fun u => rot c u.1 u.2

def lengths (A : Finset Pt) (R : ℝ) := (lens A).image (fun d => R * d)

def pole (R : ℝ) : Pt := WithLp.toLp 2 ![R^2,0]

theorem rot_pole (h : dist c v = R) : rot c v v = pole R := by
  have hd : det c v v = 0 := by unfold det; ring
  unfold rot pole
  rw [dot_same,h,hd]

theorem grid_norm (hx : x ∈ grid (row A c R) c) : dist 0 x = R * R := by
  obtain ⟨⟨u,p⟩,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hp⟩ := mem_product.mp hm
  change dist 0 (rot c u p) = _
  rw [rot_norm,(mem_filter.mp hu).2,(mem_filter.mp hp).2]

theorem grid_size (A : Finset Pt) (c : Pt) (hR : 0 < R) :
    (grid (row A c R) c).card ≤ gridN A := by
  let X := grid (row A c R) c
  have hn : (0 : Pt) ≠ pole R := by
    intro he
    have hp : (0 : ℝ) = R^2 := congrArg (fun u : Pt => u 0) he
    exact (sq_pos_of_pos hR).ne hp
  have hm : Set.MapsTo (dist (pole R)) ↑(X.erase (pole R)) ↑(lengths A R) := by
    intro p hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    obtain ⟨⟨u,q⟩,huq,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hq⟩ := mem_product.mp huq
    obtain ⟨hu',hd⟩ := mem_filter.mp hu
    have hne' : u ≠ q := by
      rintro rfl
      exact hne (rot_pole hd)
    refine mem_image.mpr ⟨dist u q,mem_lens.mpr
      ⟨u,hu',q,(mem_filter.mp hq).1,hne',rfl⟩,?_⟩
    change R * dist u q = dist (pole R) (rot c u q)
    rw [← rot_pole hd,rot_dist,hd]
  have hc : (X.erase (pole R)).card ≤ (lengths A R).card * 2 := by
    rw [card_eq_sum_card_fiberwise hm]
    refine le_trans (sum_le_card_nsmul _ _ 2 ?_) (by simp)
    intro b _
    refine le_trans (card_le_card ?_) (circles X hn (R*R) b)
    intro p hp
    obtain ⟨ha,he⟩ := mem_filter.mp hp
    have hx := (mem_erase.mp ha).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,grid_norm hx⟩,he⟩
  have hl : (lengths A R).card ≤ (lens A).card := card_image_le
  change X.card ≤ 2 * (lens A).card + 1
  by_cases h : pole R ∈ X
  · rw [card_erase_of_mem h] at hc
    omega
  · rw [erase_eq_of_notMem h] at hc
    omega

/-! The parameter measured counterclockwise from z is in [0,2π).
The point opposite z goes on the first semicircle. -/

def asC (p : Pt) : ℂ := ⟨p 0,p 1⟩
def ang (p : Pt) := (asC p).arg
def phase (z p : Pt) :=
  if ang p < ang z then ang p - ang z + 2 * π else ang p - ang z

theorem norm_asC (p : Pt) : ‖asC p‖ = dist 0 p := by
  apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw [Complex.sq_norm,Complex.normSq_apply,dsq]
  simp [asC,pow_two]

theorem polar_cos (p : Pt) : dist 0 p * Real.cos (ang p) = p 0 := by
  rw [← norm_asC]
  exact Complex.norm_mul_cos_arg (asC p)

theorem polar_sin (p : Pt) : dist 0 p * Real.sin (ang p) = p 1 := by
  rw [← norm_asC]
  exact Complex.norm_mul_sin_arg (asC p)

theorem ang_inj (h : dist 0 x = dist 0 y) (he : ang x = ang y) : x = y := by
  ext i
  fin_cases i
  · exact (polar_cos x).symm.trans (by rw [h,he,polar_cos]; rfl)
  · exact (polar_sin x).symm.trans (by rw [h,he,polar_sin]; rfl)

theorem ang_bounds (p : Pt) : -π < ang p ∧ ang p ≤ π :=
  ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

theorem phase_bounds (z x : Pt) : 0 ≤ phase z x ∧ phase z x < 2 * π := by
  obtain ⟨h₁,h₂⟩ := ang_bounds x
  obtain ⟨h₃,h₄⟩ := ang_bounds z
  unfold phase
  split <;> constructor <;> linarith

theorem phase_inj (h : dist 0 x = dist 0 y) (he : phase z x = phase z y) : x = y := by
  apply ang_inj h
  obtain ⟨h₁,h₂⟩ := ang_bounds x
  obtain ⟨h₃,h₄⟩ := ang_bounds y
  unfold phase at he
  split_ifs at he <;> linarith

theorem phase_dot (z p : Pt) :
    dp 0 z p = dist 0 z * dist 0 p * Real.cos (phase z p) := by
  have hc : Real.cos (phase z p) = Real.cos (ang p - ang z) := by
    unfold phase
    split
    · exact Real.cos_add_two_pi _
    · rfl
  rw [hc,Real.cos_sub]
  calc
    _ = (dist 0 z * Real.cos (ang z)) * (dist 0 p * Real.cos (ang p)) +
        (dist 0 z * Real.sin (ang z)) * (dist 0 p * Real.sin (ang p)) := by
          rw [polar_cos,polar_cos,polar_sin,polar_sin]
          simp [dp]
    _ = _ := by ring

theorem longer_at (hz : 0 < dist 0 z) (hx : 0 < dist 0 x)
    (he : dist 0 x = dist 0 y) (hc : Real.cos (phase z y) < Real.cos (phase z x)) :
    dist z x < dist z y := by
  have h := mul_lt_mul_of_pos_left hc (mul_pos hz hx)
  rw [← phase_dot,he,← phase_dot] at h
  have hd := dot_dist 0 z x
  rw [he] at hd
  nlinarith only [h,hd,dot_dist 0 z y,dist_nonneg (x := z) (y := x),dist_nonneg (x := z) (y := y)]

theorem rising (hz : 0 < dist 0 z) (hx : 0 < dist 0 x)
    (he : dist 0 x = dist 0 y) (h : phase z x < phase z y) (hy : phase z y ≤ π) :
    dist z x < dist z y := by
  exact longer_at hz hx he (Real.strictAntiOn_cos
    ⟨(phase_bounds z x).1,h.le.trans hy⟩ ⟨(phase_bounds z y).1,hy⟩ h)

theorem falling (hz : 0 < dist 0 z) (hy : 0 < dist 0 y)
    (he : dist 0 y = dist 0 x) (h : phase z x < phase z y) (hx : π < phase z x) :
    dist z y < dist z x := by
  apply longer_at hz hy he
  rw [← Real.cos_two_pi_sub (phase z x),← Real.cos_two_pi_sub (phase z y)]
  have hx' := (phase_bounds z x).2
  have hy' := (phase_bounds z y).2
  apply Real.strictAntiOn_cos
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

/-! Successive pairs of a strictly ordered finite set. Any potential
whose differences pay the costs gives a telescoping bound. -/

abbrev Edge := Pt × Pt

theorem chain (a : Pt → ℝ) (P : Pt → ℕ) (cost : Edge → ℕ)
    (S : Finset Pt) (ha : Set.InjOn a ↑S)
    (hc : ∀ x ∈ S, ∀ y ∈ S, a x < a y → P x + cost (x,y) ≤ P y) :
    ∃ E : Finset Edge, S.card ≤ E.card + 1 ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ a e.1 < a e.2) ∧
      ∀ l u : ℕ, l ≤ u → (∀ x ∈ S, l ≤ P x ∧ P x ≤ u) →
        l + ∑ e ∈ E, cost e ≤ u := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : 1 < S.card
    · obtain ⟨x,hx,hmin⟩ := S.exists_min_image a (card_pos.mp (by omega))
      let T := S.erase x
      have ht : T ⊆ S := erase_subset _ _
      have hct : T.card = S.card - 1 := card_erase_of_mem hx
      obtain ⟨y,hy,hmin'⟩ := T.exists_min_image a (card_pos.mp (by omega))
      have hxy := lt_of_le_of_ne (hmin y (ht hy))
        (fun h => (mem_erase.mp hy).1 (ha hx (ht hy) h).symm)
      obtain ⟨E,he,hm,hs⟩ := ih T (erase_ssubset hx) (ha.mono ht)
        (fun p hp q hq => hc p (ht hp) q (ht hq))
      have hf : (x,y) ∉ E := fun h => (mem_erase.mp (hm _ h).1).1 rfl
      refine ⟨insert (x,y) E,?_,?_,?_⟩
      · rw [card_insert_of_notMem hf]
        omega
      · intro e h
        rcases mem_insert.mp h with rfl|h
        · exact ⟨hx,ht hy,hxy⟩
        · obtain ⟨h₁,h₂,h₃⟩ := hm e h
          exact ⟨ht h₁,ht h₂,h₃⟩
      · intro l u _ hb
        have hh := hs (P y) u (hb y (ht hy)).2 (by
          intro p hp
          refine ⟨?_,(hb p (ht hp)).2⟩
          rcases (hmin' p hp).eq_or_lt with h|h
          · exact le_of_eq (congrArg P (ha (ht hy) (ht hp) h))
          · exact le_trans (Nat.le_add_right _ _) (hc y (ht hy) p (ht hp) h))
        rw [sum_insert hf,← Nat.add_assoc]
        exact (Nat.add_le_add_right ((Nat.add_le_add_right (hb x hx).1 _).trans
          (hc x hx y (ht hy) hxy)) _).trans hh
    · refine ⟨∅,by simp; omega,by simp,?_⟩
      intro l u hlu _
      simpa using hlu

/-! Ranks in the two finite grids. Horizontal positions use a
common cut for storage and the pin's cut for summing increments. -/

def idx (D : Finset ℝ) (r : ℝ) := (D.filter fun t => t < r).card

variable {r s : ℝ} {D : Finset ℝ} {X : Finset Pt} {N : ℕ}

theorem idx_mono (D : Finset ℝ) (h : r ≤ s) : idx D r ≤ idx D s := by
  apply card_le_card
  intro t ht
  obtain ⟨hm,hl⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hm,hl.trans_le h⟩

theorem idx_lt (hr : r ∈ D) (h : r < s) : idx D r < idx D s := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨hm,hl⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hm,hl.trans h⟩
  · intro hs
    exact (lt_irrefl r) (mem_filter.mp (hs (mem_filter.mpr ⟨hr,h⟩))).2

theorem idx_bound (hr : r ∈ D) : idx D r < D.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun hs => ?_⟩
  exact (lt_irrefl r) (mem_filter.mp (hs hr)).2

theorem idx_inj (hr : r ∈ D) (hs : s ∈ D) (he : idx D r = idx D s) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · exact False.elim ((idx_lt hr h).ne he)
  · exact h
  · exact False.elim ((idx_lt hs h).ne he.symm)

def col (X : Finset Pt) (p : Pt) := idx (X.image ang) (ang p)
def liftCol (N : ℕ) (X : Finset Pt) (z p : Pt) :=
  if ang p < ang z then col X p + N else col X p

theorem col_lt (hN : X.card ≤ N) (hx : x ∈ X) : col X x < N :=
  (idx_bound (mem_image_of_mem ang hx)).trans_le (card_image_le.trans hN)

theorem col_inj (hx : x ∈ X) (hy : y ∈ X) (hn : dist 0 x = dist 0 y)
    (he : col X x = col X y) : x = y :=
  ang_inj hn (idx_inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)

theorem lift_bound (hN : X.card ≤ N) (hx : x ∈ X) (z : Pt) :
    col X z ≤ liftCol N X z x ∧ liftCol N X z x ≤ col X z + N := by
  have h := col_lt hN hx
  have h' : col X z ≤ N :=
    (card_filter_le _ _).trans (card_image_le.trans hN)
  unfold liftCol
  split
  · rename_i hlt
    have : col X x < col X z := idx_lt (mem_image_of_mem ang hx) hlt
    omega
  · rename_i hge
    have : col X z ≤ col X x := idx_mono _ (le_of_not_gt hge)
    omega

theorem lift_lt (hN : X.card ≤ N) (hx : x ∈ X) (hy : y ∈ X)
    (h : phase z x < phase z y) : liftCol N X z x < liftCol N X z y := by
  have h₁ := col_lt hN hx
  have h₂ := col_lt hN hy
  have hh (hl : ang x < ang y) : col X x < col X y := idx_lt (mem_image_of_mem ang hx) hl
  obtain ⟨hx',hx''⟩ := ang_bounds x
  obtain ⟨hy',hy''⟩ := ang_bounds y
  unfold phase at h
  unfold liftCol
  split_ifs at h ⊢
  · exact Nat.add_lt_add_right (hh (by linarith)) _
  · exfalso
    linarith
  · omega
  · exact hh (by linarith)

theorem lift_mod (hN : X.card ≤ N) (hx : x ∈ X) (z : Pt) :
    liftCol N X z x % N = col X x := by
  unfold liftCol
  split <;> simp [Nat.add_mod_right,Nat.mod_eq_of_lt (col_lt hN hx)]

/-! Store the starting cell and vertical direction in the first
coordinate. The other two coordinates store positive gaps minus one. -/

def pack (N i j a k : ℕ) : Key :=
  (2 * (i + N*j) + if j < k then 0 else 1, a-1, (k-j + (j-k))-1)

theorem pack_lt {i j a k m : ℕ} (hi : i < N) (hj : j ≤ m) :
    (pack N i j a k).1 < 2 * (N * (m+1)) := by
  have := Nat.mul_le_mul_left N hj
  simp only [pack,mul_add,mul_one]
  split <;> omega

theorem pack_span {i j a k : ℕ} (ha : 0 < a) (hj : j ≠ k) :
    span (pack N i j a k) = a + (k-j + (j-k)) := by
  simp only [span,pack]
  omega

theorem unpack {i j a k i' j' a' k' : ℕ}
    (hi : i < N) (hi' : i' < N)
    (ha : 0 < a) (ha' : 0 < a') (hj : j ≠ k) (hj' : j' ≠ k')
    (he : pack N i j a k = pack N i' j' a' k') :
    i = i' ∧ j = j' ∧ a = a' ∧ k = k' := by
  simp only [pack,Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  have hb : i + N*j = i' + N*j' := by split_ifs at h₁ <;> omega
  have hi₀ := congrArg (fun u => u % N) hb
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi'] at hi₀
  have hj₀ : j = j' := by
    rw [hi₀] at hb
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < N) (Nat.add_left_cancel hb)
  split_ifs at h₁ <;> omega

def height (D : Finset ℝ) (z p : Pt) := idx D (dist z p)

def code (N : ℕ) (X : Finset Pt) (D : Finset ℝ) (z : Pt) (e : Edge) :=
  pack N (col X e.1) (height D z e.1)
    (liftCol N X z e.2 - liftCol N X z e.1) (height D z e.2)

structure Valid (N : ℕ) (X : Finset Pt) (D : Finset ℝ) (z : Pt) (e : Edge) : Prop where
  start : e.1 ∈ X
  stop : e.2 ∈ X
  left : dist z e.1 ∈ D
  right : dist z e.2 ∈ D
  step : liftCol N X z e.1 < liftCol N X z e.2
  change : height D z e.1 ≠ height D z e.2

theorem decode {u : Pt} {e f : Edge} (hN : X.card ≤ N)
    (hX : ∀ p ∈ X, dist 0 p = R)
    (he : Valid N X D z e) (hf : Valid N X D u f)
    (h : code N X D z e = code N X D u f) :
    e = f ∧ dist z e.1 = dist u f.1 ∧ dist z e.2 = dist u f.2 := by
  obtain ⟨hc,h₁,ha,h₂⟩ := unpack (col_lt hN he.start) (col_lt hN hf.start)
    (Nat.sub_pos_of_lt he.step) (Nat.sub_pos_of_lt hf.step) he.change hf.change h
  have hs := col_inj he.start hf.start ((hX _ he.start).trans (hX _ hf.start).symm) hc
  have hmod (v : Pt) (g : Edge) (hg : Valid N X D v g) :
      col X g.2 = (col X g.1 + (liftCol N X v g.2 - liftCol N X v g.1)) % N := by
    rw [← lift_mod hN hg.start v, Nat.mod_add_mod, Nat.add_sub_of_le hg.step.le,
      lift_mod hN hg.stop v]
  have hc' : col X e.2 = col X f.2 := by rw [hmod z e he,hmod u f hf,hc,ha]
  have ht := col_inj he.stop hf.stop ((hX _ he.stop).trans (hX _ hf.stop).symm) hc'
  exact ⟨Prod.ext hs ht, idx_inj he.left hf.left h₁, idx_inj he.right hf.right h₂⟩

/-! Within each plot keep the successive pairs on each of its
two semicircles. Their horizontal ranges are disjoint up to a
common endpoint. Each vertical range costs at most m. -/

theorem one_plot {m : ℕ} (hN : X.card ≤ N) (hm : D.card ≤ m+1)
    (hX : ∀ p ∈ X, dist 0 p = R) (hR : 0 < R) (hz : 0 < dist 0 z)
    (S : Finset Pt) (hS : S ⊆ X) (hD : ∀ p ∈ S, dist z p ∈ D) :
    ∃ E : Finset Edge, S.card ≤ E.card + 2 ∧
      (∀ e ∈ E, Valid N X D z e) ∧ (∑ e ∈ E, span (code N X D z e)) ≤ N + 2*m := by
  let a := phase z
  let H := liftCol N X z
  let Y := height D z
  let F := fun e => span (code N X D z e)
  let U := S.filter fun p => a p ≤ π
  let V := S.filter fun p => ¬a p ≤ π
  have hu : U ⊆ S := filter_subset _ _
  have hv : V ⊆ S := filter_subset _ _
  have hx : ∀ p ∈ S, dist 0 p = R := fun p hp => hX p (hS hp)
  have hi : Set.InjOn a ↑S := fun p hp q hq =>
    phase_inj ((hx p hp).trans (hx q hq).symm)
  have hy (p) (hp : p ∈ S) : Y p ≤ m := Nat.le_of_lt_succ
    ((idx_bound (hD p hp)).trans_le hm)
  have hr (p) (hp : p ∈ U) (q) (hq : q ∈ U) (ha : a p < a q) : Y p < Y q := by
    apply idx_lt (hD p (hu hp))
    exact rising hz (hR.trans_eq (hx p (hu hp)).symm)
      ((hx p (hu hp)).trans (hx q (hu hq)).symm) ha (mem_filter.mp hq).2
  have hf (p) (hp : p ∈ V) (q) (hq : q ∈ V) (ha : a p < a q) : Y q < Y p := by
    apply idx_lt (hD q (hv hq))
    exact falling hz (hR.trans_eq (hx q (hv hq)).symm)
      ((hx q (hv hq)).trans (hx p (hv hp)).symm) ha (lt_of_not_ge (mem_filter.mp hp).2)
  have hl (p) (hp : p ∈ S) (q) (hq : q ∈ S) (ha : a p < a q) : H p < H q :=
    lift_lt hN (hS hp) (hS hq) ha
  have hs (p q : Pt) (hh : H p < H q) (hn : Y p ≠ Y q) :
      F (p,q) = (H q-H p) + (Y q-Y p + (Y p-Y q)) :=
    pack_span (Nat.sub_pos_of_lt hh) hn
  obtain ⟨E,he,he',hes⟩ := chain a (fun p => H p + Y p) F U (hi.mono hu) (by
    intro p hp q hq ha
    have h₁ := hl p (hu hp) q (hu hq) ha
    have h₂ := hr p hp q hq ha
    rw [hs p q h₁ h₂.ne]
    omega)
  obtain ⟨G,hg,hg',hgs⟩ := chain a (fun p => H p + (m - Y p)) F V (hi.mono hv) (by
    intro p hp q hq ha
    have h₁ := hl p (hv hp) q (hv hq) ha
    have h₂ := hf p hp q hq ha
    have h₃ := hy p (hv hp)
    rw [hs p q h₁ h₂.ne']
    omega)
  have hd : Disjoint E G := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    exact (mem_filter.mp (hg' e h₂).1).2 (mem_filter.mp (he' e h₁).1).2
  refine ⟨E ∪ G,?_,?_,?_⟩
  · rw [card_union_of_disjoint hd]
    have : U.card + V.card = S.card := card_filter_add_card_filter_not (s := S)
      (fun p => a p ≤ π)
    omega
  · intro e h
    rcases mem_union.mp h with h|h
    · obtain ⟨h₁,h₂,h₃⟩ := he' e h
      exact ⟨hS (hu h₁),hS (hu h₂),hD _ (hu h₁),hD _ (hu h₂),
        hl _ (hu h₁) _ (hu h₂) h₃,(hr _ h₁ _ h₂ h₃).ne⟩
    · obtain ⟨h₁,h₂,h₃⟩ := hg' e h
      exact ⟨hS (hv h₁),hS (hv h₂),hD _ (hv h₁),hD _ (hv h₂),
        hl _ (hv h₁) _ (hv h₂) h₃,(hf _ h₁ _ h₂ h₃).ne'⟩
  · let L := col X z
    have hb (p) (hp : p ∈ S) : L ≤ H p ∧ H p ≤ L + N := lift_bound hN (hS hp) z
    have hmid : ∃ b, L ≤ b ∧ b ≤ L+N ∧
        (∀ p ∈ U, H p ≤ b) ∧ (∀ q ∈ V, b ≤ H q) := by
      by_cases ht : U.Nonempty
      · obtain ⟨p,hp,hmax⟩ := U.exists_max_image H ht
        refine ⟨H p,(hb p (hu hp)).1,(hb p (hu hp)).2,hmax,?_⟩
        intro q hq
        exact (hl p (hu hp) q (hv hq)
          ((mem_filter.mp hp).2.trans_lt (lt_of_not_ge (mem_filter.mp hq).2))).le
      · exact ⟨L,le_rfl,Nat.le_add_right _ _,fun p hp => (ht ⟨p,hp⟩).elim,
          fun q hq => (hb q (hv hq)).1⟩
    obtain ⟨b,h₁,h₂,h₃,h₄⟩ := hmid
    have he₀ := hes L (b+m) (by omega) (fun p hp =>
      ⟨le_trans (hb p (hu hp)).1 (Nat.le_add_right _ _),Nat.add_le_add (h₃ p hp) (hy p (hu hp))⟩)
    have hg₀ := hgs b (L+N+m) (by omega) (fun p hp =>
      ⟨le_trans (h₄ p hp) (Nat.le_add_right _ _),Nat.add_le_add (hb p (hv hp)).2 (Nat.sub_le _ _)⟩)
    change (∑ e ∈ E ∪ G, F e) ≤ _
    rw [sum_union hd]
    omega

/-! Relabel the actual occurrences with natural numbers. -/

theorem transfer {α : Type} [Inhabited α] {n lost budget boxes cap : ℕ}
    (S : Finset α) (f : α → Key) (hn : n ≤ S.card + lost)
    (hb : (∑ i ∈ S, span (f i)) ≤ budget)
    (hf : ∀ i ∈ S, (f i).1 < 2*boxes)
    (hc : ∀ v, (S.filter fun i => f i = v).card ≤ cap) :
    Coding n lost budget boxes cap := by
  let g : ℕ → α := fun i =>
    if hi : i < S.card then (S.equivFin.symm ⟨i,hi⟩).val else default
  have hg (i) (hi : i ∈ range S.card) :
      g i = (S.equivFin.symm ⟨i,mem_range.mp hi⟩).val := dif_pos (mem_range.mp hi)
  have hmem (i) (hi : i ∈ range S.card) : g i ∈ S := by
    rw [hg _ hi]
    exact Subtype.property _
  have hinj : Set.InjOn g ↑(range S.card) := by
    intro i hi j hj he
    rw [hg i hi,hg j hj] at he
    exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))
  have he : (range S.card).image g = S := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hmem i hi
    · rw [card_image_of_injOn hinj,card_range]
  refine ⟨range S.card,fun i => f (g i),by rwa [card_range],?_,
    fun i hi => hf _ (hmem i hi),?_⟩
  · have hu := sum_image (f := fun a => span (f a)) hinj
    rw [he] at hu
    exact hu.ge.trans hb
  · intro v
    refine le_trans (card_le_card_of_injOn g ?_ ?_) (hc v)
    · intro i hi
      obtain ⟨hm,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hmem i hm,h⟩
    · intro i hi j hj
      exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1

/-! Equal keys give two fixed circle constraints on the pin. -/

abbrev Occ := Σ _ : Pt, Edge

def label (N : ℕ) (X : Finset Pt) (D : Finset ℝ) (i : Occ) :=
  code N X D i.1 i.2

theorem fiber (hN : X.card ≤ N) (hX : ∀ p ∈ X, dist 0 p = R)
    (S : Finset Occ) (hv : ∀ i ∈ S, Valid N X D i.1 i.2) (k : Key) :
    (S.filter fun i => label N X D i = k).card ≤ 2 := by
  let B := S.filter fun i => label N X D i = k
  change B.card ≤ 2
  by_cases h : B.Nonempty
  · obtain ⟨i,hi⟩ := h
    have hu (j : Occ) (hj : j ∈ B) (l : Occ) (hl : l ∈ B) :
        j.2 = l.2 ∧ dist j.1 j.2.1 = dist l.1 l.2.1 ∧ dist j.1 j.2.2 = dist l.1 l.2.2 :=
      decode hN hX (hv _ (mem_filter.mp hj).1) (hv _ (mem_filter.mp hl).1)
        ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    have hn : i.2.1 ≠ i.2.2 := by
      have ht := (hv _ (mem_filter.mp hi).1).step
      intro he
      rw [he] at ht
      exact (lt_irrefl _) ht
    let f : Occ → Pt := fun j => j.1
    refine le_trans (card_le_card_of_injOn f ?_ ?_) (circles (B.image f) hn
      (dist i.1 i.2.1) (dist i.1 i.2.2))
    · intro j hj
      obtain ⟨he,hl,hr⟩ := hu j hj i hi
      rw [he] at hl hr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem f hj,
        (dist_comm _ _).trans hl⟩,(dist_comm _ _).trans hr⟩
    · intro j hj l hl he
      exact Sigma.ext he (heq_of_eq (hu j hj l hl).1)
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem combine {m T : ℕ} (hN : X.card ≤ N) (hm : D.card ≤ m+1)
    (hX : ∀ p ∈ X, dist 0 p = R) (hmN : 2*m ≤ N)
    (Z : Finset Pt) (E : Pt → Finset Edge)
    (he : ∀ z ∈ Z, T ≤ (E z).card + 2 ∧
      (∀ e ∈ E z, Valid N X D z e) ∧ (∑ e ∈ E z, span (code N X D z e)) ≤ N + 2*m) :
    Coding (Z.card*T) (2*Z.card) (2*N*Z.card) (N*(m+1)) 2 := by
  let S : Finset Occ := Z.sigma (α := fun _ => Edge) E
  have hv (i : Occ) (hi : i ∈ S) : Valid N X D i.1 i.2 := by
    obtain ⟨hz,hg⟩ := mem_sigma.mp hi
    exact (he _ hz).2.1 _ hg
  refine transfer S (label N X D) ?_ ?_ ?_ (fiber hN hX S hv)
  · have h := sum_le_sum (s := Z) (f := fun _ => T) (g := fun z => (E z).card + 2)
      (fun z hz => (he z hz).1)
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm Z.card 2] at h
    unfold S
    rw [card_sigma]
    exact h
  · unfold S
    rw [sum_sigma]
    refine le_trans (sum_le_card_nsmul _ _ (2*N) ?_) (by rw [smul_eq_mul,mul_comm])
    intro z hz
    exact (he z hz).2.2.trans (by omega)
  · intro i hi
    have h := hv i hi
    exact pack_lt (col_lt hN h.start) (Nat.le_of_lt_succ ((idx_bound h.left).trans_le hm))

/-! One pin per positive radius and one anchor per circle point. -/

def levels (A : Finset Pt) (R : ℝ) := insert 0 (lengths A R)

theorem levels_card (A : Finset Pt) (R : ℝ) :
    (levels A R).card ≤ (lens A).card + 1 := by
  refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ _)
  exact card_image_le

theorem make_plot (hR : 0 < R) (hv : v ∈ row A c R) (hx : x ∈ A) (hn : x ≠ c) :
    ∃ E : Finset Edge, pop A c R ≤ E.card + 2 ∧
      (∀ e ∈ E, Valid (gridN A) (grid (row A c R) c) (levels A R) (rot c v x) e) ∧
      (∑ e ∈ E, span (code (gridN A) (grid (row A c R) c) (levels A R)
        (rot c v x) e)) ≤ gridN A + 2*(lens A).card := by
  let S := (row A c R).image (rot c v)
  have hd : dist c v = R := (mem_filter.mp hv).2
  have hcv : c ≠ v := dist_pos.mp (hd.trans_gt hR)
  have hc : S.card = pop A c R := card_image_of_injOn (rot_inj hcv).injOn
  rw [← hc]
  refine one_plot (grid_size A c hR) (levels_card A R) (fun _ hp => grid_norm hp)
    (mul_pos hR hR) ?_ S ?_ ?_
  · rw [rot_norm,hd]
    exact mul_pos hR (dist_pos.mpr hn.symm)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(v,q),mem_product.mpr ⟨hv,hq⟩,rfl⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [rot_dist,hd]
    by_cases he : x = q
    · simp [he,levels]
    · exact mem_insert_of_mem (mem_image.mpr ⟨dist x q,
        mem_lens.mpr ⟨x,hx,q,(mem_filter.mp hq).1,he,rfl⟩,rfl⟩)

theorem all_plots (hR : 0 < R) (A : Finset Pt) (c : Pt) :
    Coding ((radii A c).card * pop A c R^2) (2*(radii A c).card * pop A c R)
      (2 * gridN A * (radii A c).card * pop A c R) (gridN A * ((lens A).card+1)) 2 := by
  have hp : ∀ b ∈ radii A c, ∃ x ∈ A, x ≠ c ∧ dist c x = b := fun _ hb => radius_pin hb
  choose! f hf using hp
  let I := radii A c ×ˢ row A c R
  let g := fun i : ℝ × Pt => rot c i.2 (f i.1)
  let Z := I.image g
  have hnorm (i : ℝ × Pt) (hi : i ∈ I) : dist 0 (g i) = R * i.1 := by
    obtain ⟨hb,hv⟩ := mem_product.mp hi
    unfold g
    rw [rot_norm,(mem_filter.mp hv).2,(hf _ hb).2.2]
  have hinj : Set.InjOn g ↑I := by
    intro i hi j hj he
    have h : i.1 = j.1 := by
      apply mul_left_cancel₀ hR.ne'
      rw [← hnorm i hi,← hnorm j hj,he]
    have hn := (hf _ (mem_product.mp hi).1).2.1
    apply Prod.ext h
    apply rot_left hn.symm
    unfold g at he
    rw [← h] at he
    exact he
  have hcard : Z.card = (radii A c).card * pop A c R := by
    unfold Z
    rw [card_image_of_injOn hinj,card_product]
    rfl
  have hplots : ∀ z ∈ Z, ∃ E : Finset Edge, pop A c R ≤ E.card + 2 ∧
      (∀ e ∈ E, Valid (gridN A) (grid (row A c R) c) (levels A R) z e) ∧
      (∑ e ∈ E, span (code (gridN A) (grid (row A c R) c) (levels A R) z e)) ≤
        gridN A + 2*(lens A).card := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hv⟩ := mem_product.mp hi
    exact make_plot hR hv (hf _ hb).1 (hf _ hb).2.1
  choose! E he using hplots
  have h := combine (grid_size A c hR) (levels_card A R) (fun _ h => grid_norm h)
    (by unfold gridN; omega) Z E he
  rw [hcard, mul_assoc (radii A c).card,← sq,← mul_assoc 2,← mul_assoc (2*gridN A)] at h
  exact h

end PlotProof

namespace Outstanding

theorem N006_plots : Plots := by
  intro A C R d h _
  obtain ⟨x,_,hn,hd⟩ := radius_pin h.radius
  exact PlotProof.all_plots ((dist_pos.mpr hn.symm).trans_eq hd) A C


end Outstanding
end OMA.S_erdos_132
end
end Close_N006

section Close_N008

open Finset Real
open scoped Classical BigOperators
noncomputable section

namespace OMA.S_erdos_132.Outstanding
open Rare

/-! For each common length take a realizing point for each pin. After
reflection into [0,π], the angles increase with length. The tag records
the two reflections. Edges go to the next length with the same tag.
Their translated phase pairs and grid arc counts form the keys. -/

namespace TranslatedArcs

/- The two unsigned angles along an edge increase together. Fix their
increments u and v. We eliminate both sines from the cosine laws at
the two ends, leaving a polynomial in the initial first cosine. -/
section Eliminate
open Polynomial

def lin (a b : ℝ) : ℝ[X] := C a * X + C b

def res (n m b s t D E : ℝ) : ℝ[X] :=
  let L := lin D E
  let P := C (t^2) * (C (m^2) - lin n b ^ 2) - L^2 -
    C ((n*s)^2) * (1 - X^2)
  P^2 - C (4*(n*s)^2) * L^2 * (1 - X^2)

theorem lin_deg (a b : ℝ) : (lin a b).natDegree ≤ 1 := by
  unfold lin
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
  all_goals simp

theorem res_deg (n m b s t D E : ℝ) : (res n m b s t D E).natDegree ≤ 4 := by
  have h₁ (a e : ℝ) : (lin a e ^ 2).natDegree ≤ 2 :=
    natDegree_pow_le.trans (by have := lin_deg a e; omega)
  have h₂ : (1 - (X : ℝ[X]) ^ 2).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    simp
  have h₃ (a : ℝ) (P : ℝ[X]) (h : P.natDegree ≤ 2) :
      (C a * P).natDegree ≤ 2 := natDegree_mul_le.trans (by simpa)
  have h₄ : (C (t^2) * (C (m^2) - lin n b ^ 2) - lin D E ^ 2 -
      C ((n*s)^2) * (1 - X^2)).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_sub_le _ _).trans (max_le (h₃ _ _ ?_) (h₁ D E))) (h₃ _ _ h₂)
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (h₁ n b))
  unfold res
  dsimp only
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h₄))
    (natDegree_mul_le.trans (Nat.add_le_add (h₃ _ _ (h₁ D E)) h₂))

theorem res_eval (n m b s t D E z : ℝ) :
    (res n m b s t D E).eval z =
      (t^2 * (m^2 - (n*z+b)^2) - (D*z+E)^2 - (n*s)^2 * (1-z^2))^2 -
        4*(n*s)^2 * (D*z+E)^2 * (1-z^2) := by
  simp [res, lin]

def quartic (n m b u v : ℝ) : ℝ[X] :=
  res n m b (sin u) (sin v) (n*(cos v - cos u)) (b*(cos v-1))

theorem root_of_step {n m b u v x y : ℝ}
    (h : m*cos y = n*cos x+b) (h' : m*cos (y+v) = n*cos (x+u)+b) :
    (quartic n m b u v).IsRoot (cos x) := by
  let D := n*(cos v - cos u)
  let E := b*(cos v-1)
  let U := n*sin u
  have hw : sin v * (m*sin y) = D*cos x + E + U*sin x := by
    rw [cos_add, cos_add] at h'
    unfold D E U
    linear_combination cos v * h - h'
  have hs : 1 - cos x ^ 2 = sin x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  have ht : m^2 - (n*cos x+b)^2 = (m*sin y)^2 := by
    rw [← h]
    linear_combination -m^2 * sin_sq_add_cos_sq y
  unfold IsRoot quartic
  rw [res_eval, hs, ht, ← mul_pow, hw]
  change ((D*cos x+E+U*sin x)^2 - (D*cos x+E)^2 - U^2*sin x^2)^2 -
    4*U^2*(D*cos x+E)^2*sin x^2 = 0
  ring

/- For z outside [-1,1] the two terms in the eliminant have the
same weak sign after subtraction. Two such tests force D = E = 0
if the polynomial vanishes identically. -/
theorem res_test {n m b s t D E : ℝ} (h : res n m b s t D E = 0)
    (hu : n*s ≠ 0) (z : ℝ) (hz : 1 < z^2) : D*z+E = 0 := by
  have he := res_eval n m b s t D E z
  rw [h, eval_zero] at he
  by_contra hn
  have hp : 4*(n*s)^2 * (D*z+E)^2 * (1-z^2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact (sub_pos.mpr (hp.trans_le (sq_nonneg _))).ne he

theorem quartic_ne {n m b u v : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hu : 0 < u) (hu' : u < π) (hv : 0 < v) (hv' : v < π)
    (hne : n = m → b = 0 → False) : quartic n m b u v ≠ 0 := by
  intro h
  unfold quartic at h
  have hs := sin_pos_of_pos_of_lt_pi hu hu'
  have hw := res_test h (by positivity) 2 (by norm_num)
  have hz := res_test h (by positivity) 3 (by norm_num)
  have hd : n * (cos v - cos u) = 0 := by linarith
  have he : b * (cos v - 1) = 0 := by linarith
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hn.ne')
  have hv1 : cos v < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hv'.le hv
  have hb := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hv1.ne)
  have ht : sin v ^ 2 = sin u ^ 2 := by
    have h₁ := sin_sq_add_cos_sq v
    rw [hc] at h₁
    linarith [sin_sq_add_cos_sq u]
  have heval := res_eval n m b (sin u) (sin v) (n*(cos v - cos u)) (b*(cos v-1)) 0
  rw [h,eval_zero,hd,he,ht,hb] at heval
  simp only [mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] at heval
  have hr : sin u ^ 2 * (m^2-n^2) = 0 := by
    have hh := sq_eq_zero_iff.mp heval.symm
    linarith
  have hh := (mul_eq_zero.mp hr).resolve_left (by positivity)
  apply hne _ hb
  nlinarith
end Eliminate


abbrev Dir := ℝ × ℝ
def phase (a : ℝ) : Dir := (cos a, sin a)

theorem phase_shift {a b : ℝ} (h : phase a = phase b) (c : ℝ) :
    phase (a+c) = phase (b+c) := by
  obtain ⟨hc,hs⟩ := Prod.mk.inj h
  simp only [phase, cos_add, sin_add, hc, hs]

theorem phase_neg {a b : ℝ} (h : phase a = phase b) : phase (-a) = phase (-b) := by
  obtain ⟨hc,hs⟩ := Prod.mk.inj h
  simp only [phase, cos_neg, sin_neg, hc, hs]

theorem phase_cancel {a b c : ℝ} (h : phase (a-b) = phase (a-c)) :
    phase b = phase c := by
  have hh := phase_neg (phase_shift h (-a))
  rwa [show -(a-b + -a) = b by ring, show -(a-c + -a) = c by ring] at hh

theorem phase_lt {a b : ℝ} (hlt : a < b) (hs : b < a + π) : phase a ≠ phase b := by
  intro h
  have hh := congrArg Prod.snd (phase_shift h (-a))
  change sin (a + -a) = sin (b + -a) at hh
  rw [add_neg_cancel, sin_zero] at hh
  exact (sin_pos_of_pos_of_lt_pi (by linarith : 0 < b + -a) (by linarith)).ne hh

def turn (d : Bool) (x : ℝ) := if d then -x else x

theorem bearing_exists {c s : ℝ} (h : c^2+s^2=1) :
    ∃ a : ℝ, -π ≤ a ∧ a < π ∧ cos a = c ∧ sin a = s := by
  have hc : cos (arccos c) = c :=
    cos_arccos (by nlinarith [sq_nonneg s]) (by nlinarith [sq_nonneg s])
  have hs : sin (arccos c) = |s| := by
    rw [sin_arccos, show 1-c^2=s^2 by linarith, Real.sqrt_sq_eq_abs]
  have h₁ := arccos_nonneg c
  have h₂ := arccos_le_pi c
  by_cases hp : 0 < s
  · rw [abs_of_pos hp] at hs
    refine ⟨_,by linarith [pi_pos],h₂.lt_of_ne ?_,hc,hs⟩
    intro he
    rw [he,sin_pi] at hs
    exact hp.ne hs
  · rw [abs_of_nonpos (le_of_not_gt hp)] at hs
    exact ⟨-arccos c,by linarith,by linarith [pi_pos],by rw [cos_neg,hc],
      by rw [sin_neg,hs,neg_neg]⟩


structure Bearing (o x : Pt) where
  f : Pt → ℝ
  lower : ∀ p, -π ≤ f p
  upper : ∀ p, f p < π
  dot : ∀ p, dp o x p = dist o x * dist o p * cos (f p)
  area : ∀ p, det o x p = dist o x * dist o p * sin (f p)

variable {A : Finset Pt} {o x : Pt} {a b R : ℝ}

theorem make_bearing (hx : x ≠ o) : Nonempty (Bearing o x) := by
  have he (p : Pt) : ∃ z : ℝ, -π ≤ z ∧ z < π ∧
      dp o x p = dist o x * dist o p * cos z ∧
      det o x p = dist o x * dist o p * sin z := by
    by_cases hp : p = o
    · subst p
      exact ⟨0, by linarith [pi_pos], pi_pos, by simp [dp], by simp [det]⟩
    have hn : dist o x * dist o p ≠ 0 :=
      mul_ne_zero (dist_ne_zero.mpr hx.symm) (dist_ne_zero.mpr (Ne.symm hp))
    have h : (dp o x p / (dist o x * dist o p))^2 +
        (det o x p / (dist o x * dist o p))^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← frame_sq, ← mul_pow, div_self (pow_ne_zero _ hn)]
    obtain ⟨z,hz,hu,hc,hs⟩ := bearing_exists h
    exact ⟨z,hz,hu,by rw [hc,mul_div_cancel₀ _ hn],by rw [hs,mul_div_cancel₀ _ hn]⟩
  choose f hl hu hc hs using he
  exact ⟨⟨f,hl,hu,hc,hs⟩⟩

theorem Bearing.diff (F : Bearing o x) (hx : x ≠ o) (p q : Pt) :
    dp o p q = dist o p * dist o q * cos (F.f p - F.f q) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (dist_ne_zero.mpr hx.symm))
  rw [frame, F.dot, F.dot, F.area, F.area, cos_sub]
  ring

theorem Bearing.inj (F : Bearing o x) (hx : x ≠ o) {p q : Pt}
    (he : dist o p = dist o q) (h : phase (F.f p) = phase (F.f q)) : p = q := by
  obtain ⟨hc,hs⟩ := Prod.mk.inj h
  exact same_coord hx.symm (by rw [F.dot,F.dot,he,hc]) (by rw [F.area,F.area,he,hs])

/- Each nonzero length gives at most two phases. The diagonal contributes
only (1,0). Both reflections are included in this same grid. -/
def cosine (b R l : ℝ) := (b^2+R^2-l^2)/(2*b*R)
def two (z : ℝ) (d : Bool) : Dir := (z, turn d (Real.sqrt (1-z^2)))
def grid (A : Finset Pt) (b R : ℝ) : Finset Dir :=
  insert (1,0) (((lens A) ×ˢ (univ : Finset Bool)).image
    (fun p => two (cosine b R p.1) p.2))

theorem grid_card (A : Finset Pt) (b R : ℝ) : (grid A b R).card ≤ gridN A := by
  unfold grid gridN
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
  rw [card_product, card_univ, Fintype.card_bool, mul_comm]

theorem in_grid {z : ℝ} (hb : 0 < b) (hr : 0 < R)
    {p q : Pt} (hp : p ∈ row A o b) (hq : q ∈ row A o R)
    (hc : dp o p q = b*R*cos z) : phase z ∈ grid A b R := by
  obtain ⟨hp',hb'⟩ := mem_filter.mp hp
  obtain ⟨hq',hr'⟩ := mem_filter.mp hq
  apply mem_insert.mpr
  by_cases he : p = q
  · left
    subst q
    have hR : b = R := hb'.symm.trans hr'
    subst R
    rw [dot_same,hb',sq] at hc
    have hz : cos z = 1 := mul_left_cancel₀ (by positivity : b*b ≠ 0)
      (by rw [mul_one]; exact hc.symm)
    have hs : sin z = 0 := by nlinarith [sin_sq_add_cos_sq z]
    exact Prod.ext hz hs
  · right
    have hl : dist p q ∈ lens A := mem_lens.mpr ⟨p,hp',q,hq',he,rfl⟩
    have hz : cosine b R (dist p q) = cos z := by
      unfold cosine
      apply (div_eq_iff (by positivity : 2*b*R ≠ 0)).mpr
      rw [← hb',← hr'] at hc ⊢
      rw [← dot_dist, hc]
      ring
    have hs : Real.sqrt (1 - cos z ^ 2) = |sin z| := by
      rw [show 1 - cos z ^ 2 = sin z ^ 2 by linarith [sin_sq_add_cos_sq z],
        Real.sqrt_sq_eq_abs]
    rcases le_total 0 (sin z) with h|h
    · exact mem_image.mpr ⟨(dist p q,false),mem_product.mpr ⟨hl,mem_univ _⟩,
        by simp [two,hz,turn,hs,abs_of_nonneg h,phase]⟩
    · exact mem_image.mpr ⟨(dist p q,true),mem_product.mpr ⟨hl,mem_univ _⟩,
        by simp [two,hz,turn,hs,abs_of_nonpos h,phase]⟩

def side (z : ℝ) : Bool := decide (z < 0)

theorem projected (z t : ℝ) : |z| - turn (side z) t = turn (side z) (z-t) := by
  by_cases h : z < 0
  · simp [side,turn,h,abs_of_neg h]; ring
  · simp [side,turn,h,abs_of_nonneg (le_of_not_gt h)]

theorem unturn {d : Bool} {a b c : ℝ}
    (h : phase (a-turn d b) = phase (a-turn d c)) : phase b = phase c := by
  have he := phase_cancel h
  cases d
  · exact he
  · simpa [turn] using phase_neg he

theorem short {x y : ℝ} (h : side x = side y) (hy : y < π)
    (hy' : -π ≤ y) : |y| < |x| + π := by
  by_cases h₁ : x < 0
  · rw [abs_of_neg h₁]
    have hh : |y| ≤ π := abs_le.mpr ⟨hy',hy.le⟩
    linarith
  · have h₂ : 0 ≤ y := by
      by_contra! hn
      simp [side,h₁,hn] at h
    rw [abs_of_nonneg h₂]
    linarith [abs_nonneg x]


/- Reflect each side of the pin separately, with the translating point
reflected at the same time. Hence both arguments increase with length. -/
structure Track (K : Finset ℝ) (T : Finset Pt) (N : ℕ) (a b : ℝ) where
  ang : ℝ → ℝ
  tag : ℝ → Bool
  shift : ℝ → Pt → ℝ
  G : Finset Dir
  small : G.card ≤ N
  law : ∀ i ∈ K, 2*(a*b)*cos (ang i) = a^2+b^2-i^2
  inc : ∀ i ∈ K, ∀ j ∈ K, i < j → ang i < ang j
  width : ∀ i ∈ K, ∀ j ∈ K, tag i = tag j → ang j < ang i + π
  fixed : ∀ i j, tag i = tag j → shift i = shift j
  lands : ∀ i ∈ K, ∀ p ∈ T, phase (ang i - shift i p) ∈ G
  uniq : ∀ i, ∀ p ∈ T, ∀ q ∈ T,
    phase (ang i - shift i p) = phase (ang i - shift i q) → p = q


variable {K : Finset ℝ} {T : Finset Pt} {N : ℕ} {c e : ℝ}

theorem make_track (hx : x ∈ A) (hxo : x ≠ o) (hb : 0 < b) (hr : 0 < R)
    (hK : K ⊆ pins A o x b) :
    Nonempty (Track K (row A o R) (gridN A) (dist o x) b) := by
  obtain ⟨F⟩ := make_bearing hxo
  have hpos := dist_pos.mpr hxo.symm
  have hs : ∀ i ∈ K, ∃ p ∈ row A o b, dist x p = i := by
    intro i hi
    obtain ⟨p,hp,h⟩ := mem_image.mp (hK hi)
    exact ⟨p,(mem_erase.mp hp).2,h⟩
  choose! P hp hd using hs
  let f := fun i => F.f (P i)
  have hl : ∀ i ∈ K, 2*(dist o x*b)*cos |f i| = dist o x^2+b^2-i^2 := by
    intro i hi
    have hw := dot_dist o x (P i)
    rw [F.dot,(mem_filter.mp (hp i hi)).2,hd i hi] at hw
    unfold f
    rw [cos_abs, mul_assoc]
    exact hw
  refine ⟨⟨fun i => |f i|, fun i => side (f i), fun i p => turn (side (f i)) (F.f p),
    grid A b R,grid_card A b R,hl,?_,?_,?_,?_,?_⟩⟩
  · intro i hi j hj hij
    have hi0 := lens_pos (pin_sub hx o b (hK hi))
    have hc : cos |f j| < cos |f i| := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(dist o x*b))
      rw [hl j hj,hl i hi]
      nlinarith
    have hiπ : |f i| ≤ π := abs_le.mpr ⟨F.lower _,(F.upper _).le⟩
    rcases lt_trichotomy |f i| |f j| with h|h|h
    · exact h
    · rw [h] at hc; exact (lt_irrefl _ hc).elim
    · exact (not_lt.mpr hc.le (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hiπ h)).elim
  · intro i _ j _ h
    exact short h (F.upper _) (F.lower _)
  · intro i j h
    rw [h]
  · intro i hi p hp'
    rw [projected]
    refine in_grid hb hr (hp i hi) hp' ?_
    rw [F.diff hxo,(mem_filter.mp (hp i hi)).2,(mem_filter.mp hp').2]
    simp only [turn, f]
    split
    · rw [cos_neg]
    · rfl
  · intro i p hp' q hq h
    exact F.inj hxo ((mem_filter.mp hp').2.trans (mem_filter.mp hq).2.symm) (unturn h)


/- The arc is open at the start, closed at the end. Its cardinality
encodes the increment when the start phase is known. -/
def arc (G : Finset Dir) (z u : ℝ) : Finset Dir :=
  G.filter fun w => ∃ r, 0 < r ∧ r ≤ u ∧ phase (z+r) = w

theorem arc_strict {G : Finset Dir} {z w u v : ℝ} (h : phase z = phase w)
    (hv : 0 < v) (hv' : v < π) (he : phase (w+v) ∈ G) (hlt : u < v) :
    (arc G z u).card < (arc G w v).card := by
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨hp',r,hr,hr',he'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp',r,hr,hr'.trans hlt.le,(phase_shift h r).symm.trans he'⟩
  · intro hsub
    have hh : phase (w+v) ∈ arc G w v := mem_filter.mpr ⟨he,v,hv,le_rfl,rfl⟩
    obtain ⟨_,r,hr,hr',he'⟩ := mem_filter.mp (hsub hh)
    exact phase_lt (by linarith : w+r < w+v) (by linarith) ((phase_shift h r).symm.trans he')

abbrev Tag := Bool × Bool

structure Steps (K : Finset ℝ) (g : ℝ → Tag) where
  I : Finset ℝ
  next : ℝ → ℝ
  many : K.card ≤ I.card + 4
  sub : I ⊆ K
  dest : ∀ i ∈ I, next i ∈ K
  same : ∀ i ∈ I, g i = g (next i)
  lt : ∀ i ∈ I, i < next i
  gap : ∀ i ∈ I, ∀ j ∈ K, g i = g j → i < j → next i ≤ j

theorem make_steps (K : Finset ℝ) (g : ℝ → Tag) : Nonempty (Steps K g) := by
  let I := K.filter fun i => ∃ j ∈ K, g i = g j ∧ i < j
  have h : ∀ i ∈ I, ∃ k ∈ K, g i = g k ∧ i < k ∧
      ∀ j ∈ K, g i = g j → i < j → k ≤ j := by
    intro i hi
    obtain ⟨j,hj,he,hl⟩ := (mem_filter.mp hi).2
    let J := K.filter fun j => g i = g j ∧ i < j
    obtain ⟨k,hk,hm⟩ := J.exists_min_image id ⟨j,mem_filter.mpr ⟨hj,he,hl⟩⟩
    obtain ⟨hk',he',hl'⟩ := mem_filter.mp hk
    exact ⟨k,hk',he',hl',fun j hj h₁ h₂ => hm j (mem_filter.mpr ⟨hj,h₁,h₂⟩)⟩
  choose! f hf he hl hm using h
  have hs : I ⊆ K := filter_subset _ _
  refine ⟨⟨I,f,?_,hs,hf,he,hl,hm⟩⟩
  have hh : (K \ I).card ≤ (univ : Finset Tag).card := by
    apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact le_antisymm (le_of_not_gt fun h => hj' (mem_filter.mpr ⟨hj,i,hi,hij.symm,h⟩))
      (le_of_not_gt fun h => hi' (mem_filter.mpr ⟨hi,j,hj,hij,h⟩))
  rw [card_sdiff_of_subset hs] at hh
  have hc : (univ : Finset Tag).card = 4 := by simp [Tag]
  omega


variable {g : ℝ → Tag}
namespace Track

variable (U : Track K T N a b) (S : Steps K g)
  (hU : ∀ i j, g i = g j → U.tag i = U.tag j)

def base (i : ℝ) (p : Pt) := U.ang i - U.shift i p
def jump (i : ℝ) := U.ang (S.next i) - U.ang i
def path (i : ℝ) (p : Pt) := arc U.G (U.base i p) (U.jump S i)

theorem positive {i : ℝ} (hi : i ∈ S.I) : 0 < U.jump S i :=
  sub_pos.mpr (U.inc _ (S.sub hi) _ (S.dest i hi) (S.lt i hi))

include hU

theorem narrow {i : ℝ} (hi : i ∈ S.I) : U.jump S i < π := by
  have hw := U.width _ (S.sub hi) _ (S.dest i hi) (hU _ _ (S.same _ hi))
  unfold jump
  linarith

theorem endpoint {i : ℝ} (hi : i ∈ S.I) {p : Pt} (hp : p ∈ T) :
    phase (U.base i p + U.jump S i) ∈ U.G := by
  unfold base jump
  rw [U.fixed _ _ (hU _ _ (S.same _ hi)),
    show U.ang i - U.shift (S.next i) p + (U.ang (S.next i) - U.ang i) =
      U.ang (S.next i) - U.shift (S.next i) p by ring]
  exact U.lands _ (S.dest i hi) p hp

theorem cost_pos {i : ℝ} (hi : i ∈ S.I) {p : Pt} (hp : p ∈ T) :
    0 < (U.path S i p).card :=
  card_pos.mpr ⟨_,mem_filter.mpr ⟨U.endpoint S hU hi hp,_,U.positive S hi,le_rfl,rfl⟩⟩

theorem recover {i j : ℝ} (hi : i ∈ S.I) (hj : j ∈ S.I)
    {p q : Pt} (hp : p ∈ T) (hq : q ∈ T)
    (hb : phase (U.base i p) = phase (U.base j q))
    (hc : (U.path S i p).card = (U.path S j q).card) : U.jump S i = U.jump S j := by
  rcases lt_trichotomy (U.jump S i) (U.jump S j) with h|h|h
  · exact False.elim ((arc_strict hb (U.positive S hj) (U.narrow S hU hj)
      (U.endpoint S hU hj hq) h).ne hc)
  · exact h
  · exact False.elim ((arc_strict hb.symm (U.positive S hi) (U.narrow S hU hi)
      (U.endpoint S hU hi hp) h).ne hc.symm)

theorem apart_paths {i j : ℝ} (hi : i ∈ S.I) (hj : j ∈ S.I)
    (he : g i = g j) (h : i < j) (p : Pt) : Disjoint (U.path S i p) (U.path S j p) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨_,r,hr,hr',he₁⟩ := mem_filter.mp hz
  obtain ⟨_,s,hs,hs',he₂⟩ := mem_filter.mp hz'
  have h₁ : U.ang (S.next i) ≤ U.ang j := by
    rcases (S.gap i hi j (S.sub hj) he h).eq_or_lt with hh|hh
    · exact le_of_eq (congrArg U.ang hh)
    · exact (U.inc _ (S.dest i hi) _ (S.sub hj) hh).le
  have h₂ := U.width _ (S.sub hi) _ (S.dest j hj) (hU _ _ (he.trans (S.same _ hj)))
  have h₃ := U.fixed _ _ (hU _ _ he)
  unfold jump at hr' hs'
  unfold base at he₁ he₂
  rw [h₃] at he₁
  apply phase_lt _ _ (he₁.trans he₂.symm) <;> linarith

theorem budget (p : Pt) : (∑ i ∈ S.I, (U.path S i p).card) ≤ 4*N := by
  rw [← sum_fiberwise S.I g]
  refine (sum_le_card_nsmul _ _ N ?_).trans (by simp [Tag])
  intro d _
  let J := S.I.filter (fun i => g i = d)
  let F := fun i => U.path S i p
  have hd : (↑J : Set ℝ).PairwiseDisjoint F := by
    intro i hi j hj hne
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    rcases lt_or_gt_of_ne hne with h|h
    · exact U.apart_paths S hU hi hj (hi'.trans hj'.symm) h p
    · exact (U.apart_paths S hU hj hi (hj'.trans hi'.symm) h p).symm
  change (∑ i ∈ J, (F i).card) ≤ N
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans U.small
  intro z hz
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp h).1

end Track


/- Transport a finite collection of labelled steps to the natural number
indices of Rare.Coding. Use a second numbering for the two initial phases. -/
section Index
variable {α : Type*}

def idx (H : Finset α) (i : α) : ℕ :=
  if h : i ∈ H then (H.equivFin ⟨i,h⟩).val else 0

theorem idx_lt {H : Finset α} {i : α} (hi : i ∈ H) : idx H i < H.card := by
  rw [idx,dif_pos hi]
  exact Fin.isLt _

theorem idx_inj (H : Finset α) : Set.InjOn (idx H) ↑H := by
  intro i hi j hj h
  change i ∈ H at hi
  change j ∈ H at hj
  rw [idx,dif_pos hi,idx,dif_pos hj] at h
  exact congrArg Subtype.val (H.equivFin.injective (Fin.ext h))

theorem code_of {n lost budget boxes cap : ℕ} (H : Finset α) (f : α → Key)
    (hn : n ≤ H.card + lost) (hb : (∑ i ∈ H, span (f i)) ≤ budget)
    (hf : ∀ i ∈ H, (f i).1 < 2*boxes)
    (hc : ∀ v, (H.filter fun i => f i = v).card ≤ cap) :
    Coding n lost budget boxes cap := by
  let k := fun j : ℕ => if h : j < H.card then f (H.equivFin.symm ⟨j,h⟩).val else (0,0,0)
  have he : ∀ i ∈ H, k (idx H i) = f i := by
    intro i hi
    unfold k
    rw [dif_pos (idx_lt hi)]
    have hx : (⟨idx H i,idx_lt hi⟩ : Fin H.card) = H.equivFin ⟨i,hi⟩ :=
      Fin.ext (dif_pos hi)
    rw [hx,Equiv.symm_apply_apply]
  refine ⟨H.image (idx H), k, ?_, ?_, ?_, ?_⟩
  · rwa [card_image_iff.mpr (idx_inj H)]
  · rw [sum_image (idx_inj H)]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hb
    intro i hi
    rw [he i hi]
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [he _ hi]
    exact hf _ hi
  · intro v
    refine le_trans (card_le_card ?_) (card_image_le.trans (hc v) :
      ((H.filter fun i => f i = v).image (idx H)).card ≤ cap)
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,(he i hi).symm.trans h⟩)
end Index


abbrev Event := (Pt × Pt) × ℝ

def bucket (U : Track K T N a b) (V : Track K T N c e) (i : ℝ) : Tag :=
  (U.tag i, V.tag i)

section Keys
variable (U : Track K T N a b) (V : Track K T N c e)
  (S : Steps K (bucket U V))

theorem fst_tag (i j : ℝ) (h : bucket U V i = bucket U V j) : U.tag i = U.tag j :=
  congrArg Prod.fst h
theorem snd_tag (i j : ℝ) (h : bucket U V i = bucket U V j) : V.tag i = V.tag j :=
  congrArg Prod.snd h

def events := (T ×ˢ T) ×ˢ S.I
def start (z : Event) : Dir × Dir :=
  (phase (U.base z.2 z.1.1),phase (V.base z.2 z.1.2))

def key (z : Event) : Key :=
  (idx (U.G ×ˢ V.G) (start U V z), (U.path S z.2 z.1.1).card - 1,
    (V.path S z.2 z.1.2).card - 1)

theorem start_mem {z : Event} (hz : z ∈ events U V S) : start U V z ∈ U.G ×ˢ V.G := by
  obtain ⟨hpq,hi⟩ := mem_product.mp hz
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  exact mem_product.mpr ⟨U.lands _ (S.sub hi) _ hp, V.lands _ (S.sub hi) _ hq⟩

theorem key_range (z : Event) (hz : z ∈ events U V S) : (key U V S z).1 < 2*N^2 := by
  apply lt_of_lt_of_le (idx_lt (start_mem U V S hz))
  rw [card_product,sq]
  exact (Nat.mul_le_mul U.small V.small).trans (by omega)

theorem key_cost :
    (∑ z ∈ events U V S, span (key U V S z)) ≤ 8*N*T.card^2 := by
  unfold events
  rw [sum_product]
  refine (sum_le_card_nsmul _ _ (8*N) ?_).trans ?_
  · rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    change p ∈ T at hp
    change q ∈ T at hq
    have hx := U.budget S (fst_tag U V) p
    have hy := V.budget S (snd_tag U V) q
    calc
      _ = ∑ i ∈ S.I, ((U.path S i p).card + (V.path S i q).card) := by
        refine sum_congr rfl fun i hi => ?_
        have h₁ := U.cost_pos S (fst_tag U V) hi hp
        have h₂ := V.cost_pos S (snd_tag U V) hi hq
        simp only [key, span]
        omega
      _ ≤ _ := by rw [sum_add_distrib]; omega
  · rw [smul_eq_mul,card_product]
    exact le_of_eq (by ring)

theorem key_recovers {z w : Event} (hz : z ∈ events U V S) (hw : w ∈ events U V S)
    (h : key U V S z = key U V S w) :
    start U V z = start U V w ∧
    U.jump S z.2 = U.jump S w.2 ∧ V.jump S z.2 = V.jump S w.2 := by
  obtain ⟨hk,hc⟩ := Prod.mk.inj h
  have he := idx_inj _ (start_mem U V S hz) (start_mem U V S hw) hk
  obtain ⟨hpq,hi⟩ := mem_product.mp hz
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hvw,hj⟩ := mem_product.mp hw
  obtain ⟨hv,hw'⟩ := mem_product.mp hvw
  obtain ⟨hx,hy⟩ := Prod.mk.inj hc
  refine ⟨he,U.recover S (fst_tag U V) hi hj hp hv (congrArg Prod.fst he) ?_,
    V.recover S (snd_tag U V) hi hj hq hw' (congrArg Prod.snd he) ?_⟩
  · have h₁ := U.cost_pos S (fst_tag U V) hi hp
    have h₂ := U.cost_pos S (fst_tag U V) hj hv
    omega
  · have h₁ := V.cost_pos S (snd_tag U V) hi hq
    have h₂ := V.cost_pos S (snd_tag U V) hj hw'
    omega


theorem unique_event (hk : ∀ i ∈ K, 0 < i)
    {z w : Event} (hz : z ∈ events U V S) (hw : w ∈ events U V S)
    (hs : start U V z = start U V w)
    (hc : cos (U.ang z.2) = cos (U.ang w.2)) : z = w := by
  rcases z with ⟨⟨p,q⟩,i⟩
  rcases w with ⟨⟨r,s⟩,j⟩
  obtain ⟨hpq,hi⟩ := mem_product.mp hz
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hrs,hj⟩ := mem_product.mp hw
  obtain ⟨hr,hs'⟩ := mem_product.mp hrs
  change i ∈ S.I at hi
  change j ∈ S.I at hj
  change cos (U.ang i) = cos (U.ang j) at hc
  have hh := U.law i (S.sub hi)
  rw [hc,U.law j (S.sub hj)] at hh
  have he : i = j := by nlinarith [hk i (S.sub hi), hk j (S.sub hj)]
  subst j
  have h₁ : p = r := U.uniq i p hp r hr (congrArg Prod.fst hs)
  have h₂ : q = s := V.uniq i q hq s hs' (congrArg Prod.snd hs)
  rw [h₁,h₂]

theorem related {i : ℝ} (hi : i ∈ K) :
    2*(c*e)*cos (V.ang i) = 2*(a*b)*cos (U.ang i) + (c^2+e^2-(a^2+b^2)) := by
  rw [U.law _ hi,V.law _ hi]
  ring

theorem different (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h₁ : (a,b) ≠ (c,e)) (h₂ : (a,b) ≠ (e,c))
    (hp : 2*(a*b) = 2*(c*e)) (hs : c^2+e^2-(a^2+b^2) = 0) : False := by
  have hsum : a+b = c+e := by nlinarith
  have hf : (a-c)*(a-e) = 0 := by
    linear_combination a * hsum - hp / 2
  rcases mul_eq_zero.mp hf with h|h
  · exact h₁ (Prod.ext (by linarith) (by linarith))
  · exact h₂ (Prod.ext (by linarith) (by linarith))


theorem key_fiber (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h₁ : (a,b) ≠ (c,e)) (h₂ : (a,b) ≠ (e,c))
    (hk : ∀ i ∈ K, 0 < i) (k : Key) :
    ((events U V S).filter fun z => key U V S z = k).card ≤ 4 := by
  let F := (events U V S).filter fun z => key U V S z = k
  by_cases hF : F.Nonempty
  · obtain ⟨w,hw⟩ := hF
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hj := (mem_product.mp hw).2
    let P := quartic (2*(a*b)) (2*(c*e)) (c^2+e^2-(a^2+b^2)) (U.jump S w.2) (V.jump S w.2)
    have hne : P ≠ 0 := quartic_ne (by positivity) (by positivity)
      (U.positive S hj) (U.narrow S (fst_tag U V) hj)
      (V.positive S hj) (V.narrow S (snd_tag U V) hj) (different ha hb hc he h₁ h₂)
    have hd : P.natDegree ≤ 4 := res_deg ..
    refine le_trans (card_le_card_of_injOn (fun z : Event => cos (U.ang z.2)) ?_ ?_)
      (P.roots.toFinset_card_le.trans ((Polynomial.card_roots' P).trans hd))
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      have hi := (mem_product.mp hz).2
      obtain ⟨_,hu,hv⟩ := key_recovers U V S hz hw (hz'.trans hw'.symm)
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hne).mpr
      unfold P
      rw [← hu,← hv]
      apply root_of_step (related U V (S.sub hi))
      unfold Track.jump
      rw [add_sub_cancel, add_sub_cancel]
      exact related U V (S.dest _ hi)
    · intro z hz z' hz' heq
      obtain ⟨hz,hz₁⟩ := mem_filter.mp hz
      obtain ⟨hz',hz₂⟩ := mem_filter.mp hz'
      exact unique_event U V S hk hz hz'
        (key_recovers U V S hz hz' (hz₁.trans hz₂.symm)).1 heq
  · change F.card ≤ 4
    simp [not_nonempty_iff_eq_empty.mp hF]

include U V in
theorem assemble (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h₁ : (a,b) ≠ (c,e)) (h₂ : (a,b) ≠ (e,c)) (hk : ∀ i ∈ K, 0 < i) :
    Coding (K.card*T.card^2) (8*T.card^2) (8*N*T.card^2) (N^2) 4 := by
  obtain ⟨D⟩ := make_steps K (bucket U V)
  refine code_of (events U V D) (key U V D) ?_ (key_cost U V D) (key_range U V D)
    (key_fiber U V D ha hb hc he h₁ h₂ hk)
  unfold events
  rw [card_product,card_product]
  have hh := Nat.mul_le_mul_right (T.card^2) D.many
  nlinarith only [hh,Nat.zero_le (T.card^2)]
end Keys

theorem rad_pos (h : a ∈ radii A o) : 0 < a := by
  obtain ⟨x,_,hx,rfl⟩ := radius_pin h
  exact dist_pos.mpr hx.symm

end TranslatedArcs
open TranslatedArcs

/-- Independent translations for two distinct unordered radius pairs.
Only the membership of R among the radii is needed from the scene. -/
theorem N008_translations : Translations := by
  intro A C R d h _ x hx hx' y hy hy' b hb e he hne hswap
  let K := pins A C x b ∩ pins A C y e
  have h₁ : K ⊆ pins A C x b := inter_subset_left
  have h₂ : K ⊆ pins A C y e := inter_subset_right
  obtain ⟨U⟩ := make_track hx hx' (rad_pos hb) (rad_pos h.radius) h₁
  obtain ⟨V⟩ := make_track hy hy' (rad_pos he) (rad_pos h.radius) h₂
  exact assemble U V (dist_pos.mpr hx'.symm) (rad_pos hb)
    (dist_pos.mpr hy'.symm) (rad_pos he) hne hswap
    (fun _ hi => lens_pos (pin_sub hx C b (h₁ hi)))

end OMA.S_erdos_132.Outstanding
end
end Close_N008


/-! The five inputs are proved above. -/

namespace OMA.S_erdos_132
open Filter Rare


open Outstanding

theorem second_conjunct :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  remaining N003_rows N004_conics N005_conjugates N006_plots N008_translations

end OMA.S_erdos_132

namespace OMA.S_erdos_132.Rare
open Filter

theorem uniform_of_power (h : powerBound) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Pt, A.card = n → M ≤ (rareDistances A).card := by
  filter_upwards [eventually_ge_atTop (5 : ℕ), tendsto_atTop.1 lower_limit (M : ℝ)] with n hn hM
  intro A hA
  subst n
  have hle : (M : ℝ) ≤ ((rareDistances A).card : ℝ) := le_trans hM (h A hn).le
  exact_mod_cast hle

theorem h2_of_power (h : powerBound) : OMA.R_erdos_132_R3_H2_R1.H2 := by
  unfold OMA.R_erdos_132_R3_H2_R1.H2
  intro M
  filter_upwards [uniform_of_power h M] with n hu
  intro A _ _ hA _ _ _ _
  exact hu A hA

end OMA.S_erdos_132.Rare

theorem OMA.solution : OMA.R_erdos_132_R3_H2_R1.H2 := OMA.S_erdos_132.Rare.h2_of_power (OMA.S_erdos_132.Rare.conditional_power OMA.S_erdos_132.Outstanding.N003_rows OMA.S_erdos_132.Outstanding.N004_conics OMA.S_erdos_132.Outstanding.N005_conjugates OMA.S_erdos_132.Outstanding.N006_plots OMA.S_erdos_132.Outstanding.N008_translations)

import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1
-- Credit: @SeokhunEom
-- uses note #136651
-- uses note #2739203
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/19543
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/303124

/-
# A four-point block has either two or four clean extensions at one point

The two-face bound was reported by @aliuyar1234. The split by @jfsagasti
asks for this exact local step. We give a proof using directed chord angles.
For a chord xy let D(x,y) be the unit complex number with twice its argument.
Two triangles xyb, xyc of equal radius give D(x,b)D(x,c) = D(y,b)D(y,c).
This transfers an equality between two edges to the opposite vertex of the
block. A second equality either gives three triangles on a chord or makes
a four-cycle whose alternating center sums force a parallelogram.
-/

namespace Block827
open Erdos827 Erdos827Fan Finset
open EuclideanGeometry
open scoped ComplexConjugate Classical

noncomputable section

abbrev point : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def axis (a b : ℝ²) : ℂ :=
  if a = b then 1 else (point a - point b) / conj (point a - point b)

lemma axis_ne (a b : ℝ²) : axis a b ≠ 0 := by
  unfold axis
  split
  · exact one_ne_zero
  · rename_i h
    have hn := sub_ne_zero.mpr (point.injective.ne h)
    exact div_ne_zero hn (by
      intro e
      exact hn ((starRingEnd ℂ).injective (e.trans (map_zero _).symm)))

lemma chord_axis {a x p : ℝ²} (hne : a ≠ x) (h : dist a p = dist x p) :
    axis a x * conj (point x - point p) = -(point a - point p) := by
  have hu : ‖point a - point p‖ = ‖point x - point p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, point.dist_map, point.dist_map, h]
  have E : (point a - point p) * conj (point a - point p) =
      (point x - point p) * conj (point x - point p) := by
    rw [Complex.mul_conj', Complex.mul_conj', hu]
  have hn := sub_ne_zero.mpr (point.injective.ne hne)
  have hc : conj (point a - point x) ≠ 0 := by
      intro e
      exact hn ((starRingEnd ℂ).injective (e.trans (map_zero _).symm))
  rw [axis, if_neg hne, div_mul_eq_mul_div, div_eq_iff hc]
  simp only [map_sub] at E ⊢
  linear_combination E

def view (a b x : ℝ²) : ℂ := axis a x / axis b x

lemma view_center {a b x p : ℝ²} (hax : a ≠ x) (hbx : b ≠ x)
    (ha : dist a p = dist x p) (hb : dist b p = dist x p) :
    view a b x * (point b - point p) = point a - point p := by
  have h := chord_axis hax ha
  have k := chord_axis hbx hb
  apply neg_injective
  rw [view, ← mul_neg, ← k, ← h,
    ← mul_assoc, div_mul_cancel₀ _ (axis_ne b x)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78c0c6f031822772c74a12d85a36606286c39114/reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.lean#L88-L107 (via LTS Wiki)
lemma four_mem_ne_centers {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {p q x y o₁ o₂ : ℝ²} (c : ℝ)
    (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    (h1 : ∀ z ∈ ({p, x, y} : Finset ℝ²), dist z o₁ = c)
    (h2 : ∀ z ∈ ({q, x, y} : Finset ℝ²), dist z o₂ = c) : o₁ ≠ o₂ := by
  intro e
  subst e
  apply hNF (↑({p, q, x, y} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc4]
  · refine ⟨o₁, c, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)

variable {X : Finset ℝ²} {a b c d : ℝ²}

/-- Two equal radii give mutually inverse signed views of their common chord. -/
lemma view_inverse (gn : NoFourConcyclic (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hcd : c ≠ d) {r : ℝ} (h₁ : OnCircleOfRadius {c,a,b} r)
    (h₂ : OnCircleOfRadius {d,a,b} r) :
    view a b c * view a b d = 1 := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hn : ({c,d,a,b} : Finset ℝ²).card = 4 := by
    simp [hcd, hca, hcb, hda, hdb, hab]
  have hpq := four_mem_ne_centers gn r hc hd ha hb hn hp hq
  have hap := hp a (by simp)
  have hbp := hp b (by simp)
  have hcp := hp c (by simp)
  have haq := hq a (by simp)
  have hbq := hq b (by simp)
  have hdq := hq d (by simp)
  have hs : point a + point b = point p + point q := by
    rw [← map_add, ← map_add, chord_sum hab hpq hap haq hbp hbq]
  have hc' := view_center hca.symm hcb.symm (hap.trans hcp.symm) (hbp.trans hcp.symm)
  have hd' := view_center hda.symm hdb.symm (haq.trans hdq.symm) (hbq.trans hdq.symm)
  have hnq : point b - point q ≠ 0 := sub_ne_zero.mpr (point.injective.ne (by
    rintro rfl
    exact hab (dist_eq_zero.mp (haq.trans (hbq.symm.trans (dist_self _))))))
  apply mul_right_cancel₀ hnq
  rw [mul_assoc, hd', one_mul]
  linear_combination view a b c * hs - hc' - hs

def rest (X : Finset ℝ²) (a b : ℝ²) := (X.erase a).erase b

lemma mem_rest {x : ℝ²} : x ∈ rest X a b ↔ x ≠ b ∧ x ≠ a ∧ x ∈ X := by
  simp only [rest, mem_erase]

lemma axis_norm (a b : ℝ²) : ‖axis a b‖ = 1 := by
  by_cases h : a = b
  · simp [axis, h]
  have hn := sub_ne_zero.mpr (point.injective.ne h)
  rw [axis, if_neg h, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hn)]

lemma view_norm (a b x : ℝ²) : ‖view a b x‖ = 1 := by
  rw [view, norm_div, axis_norm, axis_norm, div_one]

private theorem exists_radius (gp : InGeneralPosition (X : Set ℝ²))
    {T : Finset ℝ²} (ht : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨f, hf, -⟩ := radius_coloring X gp
  exact ⟨f T, (hf T ht h3 _).mp rfl⟩

lemma view_center_ne (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hc : c ∈ rest X a b) :
    ∃ p : ℝ², OnCircleOfRadius {c,a,b} (dist b p) ∧
        view a b c * (point b - point p) = point a - point p ∧ view a b c ≠ 1 := by
  obtain ⟨hcb,hca,hc'⟩ := mem_rest.mp hc
  obtain ⟨r,p,hp⟩ := exists_radius gp (T := {c,a,b})
    (by simp [insert_subset_iff,hc',ha,hb]) (by simp [hca,hcb,hab])
  have hap := hp a (by simp)
  have hbp := hp b (by simp)
  have hcp := hp c (by simp)
  have v := view_center hca.symm hcb.symm (hap.trans hcp.symm) (hbp.trans hcp.symm)
  refine ⟨p, ⟨p, fun x hx => (hp x hx).trans hbp.symm⟩, v, ?_⟩
  intro e
  rw [e,one_mul] at v
  exact hab (point.injective (sub_left_inj.mp v.symm))

lemma view_radius {p a b c : ℝ²} (h : view a b c * (point b - point p) = point a - point p) :
    ‖view a b c - 1‖ * dist b p = dist a b := by
  rw [← point.dist_map b p, ← point.dist_map a b, dist_eq_norm, dist_eq_norm,
    ← norm_mul, sub_mul, one_mul, h, sub_sub_sub_cancel_right]

theorem same_radius_of_inverse (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hc : c ∈ rest X a b)
    (hd : d ∈ rest X a b) (h : view a b c * view a b d = 1) :
    ∃ r, OnCircleOfRadius {c,a,b} r ∧ OnCircleOfRadius {d,a,b} r := by
  obtain ⟨p,hp,hvp,hne⟩ := view_center_ne gp ha hb hab hc
  obtain ⟨q,hq,hvq,_⟩ := view_center_ne gp ha hb hab hd
  have eq : ‖view a b c - 1‖ = ‖view a b d - 1‖ := by
    rw [← one_mul ‖view a b d - 1‖, ← view_norm a b c, ← norm_mul, mul_sub, h, mul_one,
      norm_sub_rev]
  have e : dist b p = dist b q := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [view_radius hvp, eq, view_radius hvq]
  exact ⟨_,hp,e.symm ▸ hq⟩

lemma inverse_iff (p q x y : ℝ²) :
    view p q x * view p q y = 1 ↔ axis p x * axis p y = axis q x * axis q y := by
  simp only [view, div_mul_div_comm, div_eq_iff (mul_ne_zero (axis_ne q x) (axis_ne q y)), one_mul]

/-- Equalities on the two chords ua and ad propagate to ud. -/
theorem propagate (gp : InGeneralPosition (X : Set ℝ²))
    {u : ℝ²} (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {s r : ℝ} (hb' : OnCircleOfRadius {b,u,a} s) (hc' : OnCircleOfRadius {c,u,a} s)
    (h₁ : OnCircleOfRadius {b,a,d} r) (h₂ : OnCircleOfRadius {c,a,d} r) :
    ∃ t, OnCircleOfRadius {b,u,d} t ∧ OnCircleOfRadius {c,u,d} t := by
  have h := view_inverse gp.2 hu ha hb hc hua hub.symm hab.symm huc.symm hac.symm hbc hb' hc'
  have k := view_inverse gp.2 ha hd hb hc had hab.symm hbd hac.symm hcd hbc h₁ h₂
  exact same_radius_of_inverse gp hu hd hud (mem_rest.mpr ⟨hbd, hub.symm, hb⟩)
    (mem_rest.mpr ⟨hcd, huc.symm, hc⟩)
    ((inverse_iff ..).mpr (((inverse_iff ..).mp h).trans ((inverse_iff ..).mp k)))

/-- The centers of two different equal-radius triangles on a chord sum
to the sum of its endpoints. -/
private theorem center_sum (h : NoFourConcyclic (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r : ℝ} {p q : ℝ²}
    (ap : dist a p = r) (bp : dist b p = r) (cp : dist c p = r)
    (aq : dist a q = r) (bq : dist b q = r) (dq : dist d q = r) :
    a + b = p + q := by
  refine chord_sum hab (four_mem_ne_centers h r hc hd ha hb ?_ ?_ ?_) ap aq bp bq
  · simp [hcd,hac.symm,hbc.symm,had.symm,hbd.symm,hab]
  all_goals
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

-- Adapted using the center-sum lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ca037177030d42d7386d3ee69854eaf28aa996f/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.lean#L2030-L2100 (via LTS Wiki)
theorem four_cycle (gp : InGeneralPosition (X : Set ℝ²))
    {u : ℝ²} (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r : ℝ} (uab : OnCircleOfRadius {u,a,b} r) (uac : OnCircleOfRadius {u,a,c} r)
    (udb : OnCircleOfRadius {u,d,b} r) (udc : OnCircleOfRadius {u,d,c} r) : a+d = b+c := by
  obtain ⟨p,hp⟩ := uab
  obtain ⟨q,hq⟩ := uac
  obtain ⟨s,hs⟩ := udb
  obtain ⟨t,ht⟩ := udc
  have A := center_sum gp.2 hu ha hb hc hua hub huc hab hac hbc
    (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp))
    (hq _ (by simp)) (hq _ (by simp)) (hq _ (by simp))
  have B := center_sum gp.2 hu hb ha hd hub hua hud hab.symm hbd had
    (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp))
    (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
  have C := center_sum gp.2 hu hc ha hd huc hua hud hac.symm hcd had
    (hq _ (by simp)) (hq _ (by simp)) (hq _ (by simp))
    (ht _ (by simp)) (ht _ (by simp)) (ht _ (by simp))
  have D := center_sum gp.2 hu hd hb hc hud hub huc hbd.symm hcd.symm hbc
    (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
    (ht _ (by simp)) (ht _ (by simp)) (ht _ (by simp))
  apply add_left_cancel (a := u+u)
  calc
    _ = (u+a)+(u+d) := by abel
    _ = (u+b)+(u+c) := by rw [A,B,C,D]; abel
    _ = _ := by abel

-- Adapted using the center-sum lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ca037177030d42d7386d3ee69854eaf28aa996f/reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.lean#L245-L326 (via LTS Wiki)
theorem no_parallelogram (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r) (abd : OnCircleOfRadius {a,b,d} r)
    (acd : OnCircleOfRadius {a,c,d} r) : a+d ≠ b+c := by
  obtain ⟨p,hp⟩ := abc
  obtain ⟨q,hq⟩ := abd
  obtain ⟨s,hs⟩ := acd
  have B := center_sum gp.2 ha hb hc hd hab hac had hbc hbd hcd
    (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp))
    (hq _ (by simp)) (hq _ (by simp)) (hq _ (by simp))
  have C := center_sum gp.2 ha hc hb hd hac hab had hbc.symm hcd hbd
    (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp))
    (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
  have D := center_sum gp.2 ha hd hb hc had hab hac hbd.symm hcd.symm hbc
    (hq _ (by simp)) (hq _ (by simp)) (hq _ (by simp))
    (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
  intro eq
  have H : p+p = a+a := by
    apply add_right_cancel (b := q+s)
    calc
      _ = (p+q)+(p+s) := by abel
      _ = _ := by rw [← B,← C,← D,eq]; abel
  have hpa : p = a := by
    ext i
    have E := congrArg (fun z : ℝ² => z i) H
    change p i + p i = a i + a i at E
    linarith
  subst p
  exact hab.symm (dist_eq_zero.mp
    ((hp b (by simp)).trans ((hp a (by simp)).symm.trans (dist_self _))))

variable {K : Finset ℝ²} {u : ℝ²} {r : ℝ} {f : Finset ℝ² → ℝ}

structure Block (K : Finset ℝ²) (u : ℝ²) (r : ℝ) (f : Finset ℝ² → ℝ) : Prop where
  outside : u ∉ K
  gp : InGeneralPosition (↑(insert u K) : Set ℝ²)
  same : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r
  sat : ∀ B ⊆ K, B.card = 2 → ¬ OnCircleOfRadius (insert u B) r
  color : ∀ T ⊆ insert u K, T.card = 3 → ∀ s, f T = s ↔ OnCircleOfRadius T s
  bound : ∀ B ⊆ insert u K, B.card = 2 → ∀ s,
    (((insert u K) \ B).filter fun x => f (insert x B) = s).card ≤ 2

lemma Block.ne (h : Block K u r f) (ha : a ∈ K) : u ≠ a := by
  rintro rfl
  exact h.outside ha

lemma Block.edge (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (s : ℝ) :
    f {u,a,b} = s ↔ OnCircleOfRadius {u,a,b} s := by
  exact h.color _ (insert_subset (mem_insert_self ..) (Subset.trans
    (by simp [insert_subset_iff, ha, hb] : ({a,b} : Finset ℝ²) ⊆ K) (subset_insert ..)))
    (by simp [h.ne ha, h.ne hb, hab]) s

lemma Block.off (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    f {u,a,b} ≠ r :=
  fun e => h.sat _ (by simp [insert_subset_iff,ha,hb]) (card_pair hab) ((h.edge ha hb hab r).mp e)

lemma rotate (x y z : ℝ²) : ({z,x,y} : Finset ℝ²) = {x,y,z} := by
  rw [insert_comm z x, pair_comm z y]

lemma Block.passes (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) : f {u,d,b} = f {u,d,c} := by
  have p := (h.edge ha hb hab _).mp e
  have q := (h.edge ha hc hac _).mp rfl
  rw [← rotate] at p
  conv at q => arg 1; rw [← rotate]
  obtain ⟨s,hb',hc'⟩ := propagate h.gp (mem_insert_self ..) (mem_insert_of_mem ha)
    (mem_insert_of_mem hb) (mem_insert_of_mem hc) (mem_insert_of_mem hd)
    (h.ne ha) (h.ne hb) (h.ne hc) (h.ne hd) hab hac had hbc hbd hcd p q
    (h.same _ (by simp [insert_subset_iff,hb,ha,hd]) (by simp [hab.symm,hbd,had]))
    (h.same _ (by simp [insert_subset_iff,hc,ha,hd]) (by simp [hac.symm,hcd,had]))
  rw [rotate] at hb' hc'
  exact ((h.edge hd hb hbd.symm s).mpr hb').trans ((h.edge hd hc hcd.symm s).mpr hc').symm

lemma Block.third (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) : f {u,a,b} ≠ f {u,a,d} := by
  intro eq
  have bound := h.bound {u,a} (insert_subset (mem_insert_self ..)
    (singleton_subset_iff.mpr (mem_insert_of_mem ha))) (card_pair (h.ne ha)) (f {u,a,b})
  have mem (x : ℝ²) (hx : x ∈ K) (hax : a ≠ x) (ex : f {u,a,b} = f {u,a,x}) :
      x ∈ (((insert u K) \ {u,a}).filter fun z => f (insert z {u,a}) = f {u,a,b}) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hx,
      by simp [(h.ne hx).symm, hax.symm]⟩, by rw [rotate, ex]⟩
  exact (not_lt.mpr bound) (two_lt_card_iff.mpr
    ⟨b,c,d,mem b hb hab rfl,mem c hc hac e,mem d hd had eq,hbc,hbd,hcd⟩)

lemma Block.opposite (h : Block K u r f)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) (e' : f {u,d,b} = f {u,d,c}) : f {u,a,b} ≠ f {u,d,b} := by
  intro eq
  have par := four_cycle h.gp (mem_insert_self ..) (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    (mem_insert_of_mem hc) (mem_insert_of_mem hd) (h.ne ha) (h.ne hb) (h.ne hc) (h.ne hd)
    hab hac had hbc hbd hcd ((h.edge ha hb hab _).mp rfl) ((h.edge ha hc hac _).mp e.symm)
    ((h.edge hd hb hbd.symm _).mp eq.symm) ((h.edge hd hc hcd.symm _).mp (eq.trans e').symm)
  apply no_parallelogram h.gp (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    (mem_insert_of_mem hc) (mem_insert_of_mem hd) hab hac had hbc hbd hcd
    (h.same _ (by simp [insert_subset_iff,ha,hb,hc]) (by simp [hab,hac,hbc]))
    (h.same _ (by simp [insert_subset_iff,ha,hb,hd]) (by simp [hab,had,hbd]))
    (h.same _ (by simp [insert_subset_iff,ha,hc,hd]) (by simp [hac,had,hcd])) par

lemma subface (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    {T : Finset ℝ²} (h : T ⊆ ({u,a,b,c} : Finset ℝ²)) (h3 : T.card = 3) :
    T = {a,b,c} ∨ T = {u,a,b} ∨ T = {u,a,c} ∨ T = {u,b,c} := by
  have eq (x y z w : ℝ²) (hw : w ∉ T) (sub : T ⊆ ({w,x,y,z} : Finset ℝ²)) : T = {x,y,z} := by
    apply eq_of_subset_of_card_le _ (card_le_three.trans h3.ge)
    intro v hv
    exact (mem_insert.mp (sub hv)).resolve_left (by rintro rfl; exact hw hv)
  by_cases hu : u ∈ T
  · by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact Or.inr (Or.inl (eq_of_subset_of_card_le
          (insert_subset hu (insert_subset ha (singleton_subset_iff.mpr hb)))
          (by simp [h3,hua,hub,hab]) |>.symm))
      · exact Or.inr (Or.inr (Or.inl (eq u a c b hb
          (by rw [insert_comm b u,insert_comm b a]; exact h))))
    · exact Or.inr (Or.inr (Or.inr (eq u b c a ha (by rw [insert_comm a u]; exact h))))
  · exact Or.inl (eq a b c u hu h)

lemma Block.good (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : f {u,a,b} ≠ f {u,a,c}) (y : f {u,a,b} ≠ f {u,b,c}) (z : f {u,a,c} ≠ f {u,b,c}) :
    HasDistinctCircumradii {u,a,b,c} := by
  have S : ({u,a,b,c} : Finset ℝ²) ⊆ insert u K :=
    by simp [insert_subset_iff,ha,hb,hc]
  have H : ({a,b,c} : Finset ℝ²) ⊆ K := by simp [insert_subset_iff,ha,hb,hc]
  have N : ({a,b,c} : Finset ℝ²).card = 3 := by simp [hab,hac,hbc]
  have e := (h.color _ (H.trans (subset_insert ..)) N _).mpr (h.same _ H N)
  have nx := h.off ha hb hab
  have ny := h.off ha hc hac
  have nz := h.off hb hc hbc
  intro s hs t ht h3 h3' ne w hs' ht'
  have eq := ((h.color _ (hs.trans S) h3 w).mpr hs').trans
    ((h.color _ (ht.trans S) h3' w).mpr ht').symm
  rcases subface (h.ne ha) (h.ne hb) hab hs h3 with rfl|rfl|rfl|rfl <;>
    rcases subface (h.ne ha) (h.ne hb) hab ht h3' with rfl|rfl|rfl|rfl <;>
      grind only

lemma Block.bad (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e : f {u,a,b} = f {u,a,c}) :
    ¬ HasDistinctCircumradii {u,a,b,c} := by
  intro H
  refine H {u,a,b} (by simp [insert_subset_iff]) {u,a,c} (by simp [insert_subset_iff])
    (by simp [h.ne ha,h.ne hb,hab]) (by simp [h.ne ha,h.ne hc,hac]) ?_ _
    ((h.edge ha hb hab _).mp e) ((h.edge ha hc hac _).mp rfl)
  intro eq
  have m : b ∈ ({u,a,c} : Finset ℝ²) := eq ▸ (by simp : b ∈ ({u,a,b} : Finset ℝ²))
  simp [(h.ne hb).symm,hab.symm,hbc] at m

lemma Block.clean_of_swap (h : Block K u r f)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) : HasDistinctCircumradii {u,a,d,b} := by
  have e' := h.passes ha hb hc hd hab hac had hbc hbd hcd e
  have t := h.third ha hb hc hd hab hac had hbc hbd hcd e
  have t' := h.third hd hb hc ha hbd.symm hcd.symm had.symm hbc hab.symm hac.symm e'
  rw [pair_comm d a] at t'
  exact h.good ha hd hb had hab hbd.symm t.symm t'.symm
    (h.opposite ha hb hc hd hab hac had hbc hbd hcd e e')

def clean (K : Finset ℝ²) (u : ℝ²) :=
  (K.powersetCard 3).filter fun T => HasDistinctCircumradii (insert u T)

lemma count_two {V F : Finset (Finset ℝ²)} {x y z w : Finset ℝ²}
    (hv : V.card = 4) (sub : F ⊆ V)
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
    (hz : z ∈ V) (hw : w ∈ V) (hne : z ≠ w) (nz : z ∉ F) (nw : w ∉ F) : F.card = 2 := by
  have h1 := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have h2 : 1 < (V \ F).card :=
    one_lt_card.mpr ⟨z, mem_sdiff.mpr ⟨hz,nz⟩, w, mem_sdiff.mpr ⟨hw,nw⟩, hne⟩
  rw [card_sdiff_of_subset sub] at h2
  omega

lemma Block.exact_two (h : Block K u r f) (hk : K.card = 4)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e : f {u,a,b} = f {u,a,c}) : (clean K u).card = 2 := by
  have H : ({a,b,c} : Finset ℝ²) ⊆ K := by simp [insert_subset_iff,ha,hb,hc]
  have N : ({a,b,c} : Finset ℝ²).card = 3 := by simp [hab,hac,hbc]
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (K \ {a,b,c}).card by
    rw [card_sdiff_of_subset H,hk,N]; decide)
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨hda,hdb,hdc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := hn
  have e' := h.passes ha hb hc hd hab hac hda.symm hbc hdb.symm hdc.symm e
  have A := h.clean_of_swap ha hb hc hd hab hac hda.symm hbc hdb.symm hdc.symm e
  have B := h.clean_of_swap ha hc hb hd hac hab hda.symm hbc.symm hdc.symm hdb.symm e.symm
  have no₁ := h.bad ha hb hc hab hac hbc e
  have no₂ := h.bad hd hb hc hdb hdc hbc e'
  refine count_two (V := K.powersetCard 3) (x := {a,d,b}) (y := {a,d,c})
    (z := {a,b,c}) (w := {d,b,c}) (by rw [card_powersetCard,hk]; decide) (filter_subset ..)
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,A⟩)
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,B⟩) ?_
    (mem_powersetCard.mpr ⟨H,N⟩) (mem_powersetCard.mpr ⟨?_,?_⟩) ?_
    (fun q => no₁ (mem_filter.mp q).2) (fun q => no₂ (mem_filter.mp q).2)
  · simp [insert_subset_iff,ha,hd,hb]
  · simp [hda.symm,hab,hdb]
  · simp [insert_subset_iff,ha,hd,hc]
  · simp [hda.symm,hac,hdc]
  · intro eq
    have m : b ∈ ({a,d,c} : Finset ℝ²) := eq ▸ (by simp : b ∈ ({a,d,b} : Finset ℝ²))
    simp [hab.symm,hdb.symm,hbc] at m
  · simp [insert_subset_iff,hd,hb,hc]
  · simp [hdb,hdc,hbc]
  · intro eq
    have m : a ∈ ({d,b,c} : Finset ℝ²) := eq ▸ (by simp : a ∈ ({a,b,c} : Finset ℝ²))
    simp [hda.symm,hab,hac] at m

/-- An outside point spoils exactly two faces or none. -/
theorem dichotomy (hk : K.card = 4) (hu : u ∉ K)
    (gp : InGeneralPosition (↑(insert u K) : Set ℝ²))
    (same : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r)
    (sat : ∀ B ⊆ K, B.card = 2 → ¬ OnCircleOfRadius (insert u B) r) :
    (clean K u).card = 2 ∨ (clean K u).card = 4 := by
  obtain ⟨f,col,bnd⟩ := radius_coloring _ gp
  have h : Block K u r f := ⟨hu,gp,same,sat,col,bnd⟩
  by_cases H : ∀ T ∈ K.powersetCard 3, HasDistinctCircumradii (insert u T)
  · right
    rw [clean, filter_eq_self.mpr H, card_powersetCard, hk]
    decide
  left
  push Not at H
  obtain ⟨T,hT,bad⟩ := H
  obtain ⟨S,N⟩ := mem_powersetCard.mp hT
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp N
  have ha : a ∈ K := S (by simp)
  have hb : b ∈ K := S (by simp)
  have hc : c ∈ K := S (by simp)
  by_cases x : f {u,a,b} = f {u,a,c}
  · exact h.exact_two hk ha hb hc hab hac hbc x
  by_cases y : f {u,a,b} = f {u,b,c}
  · rw [pair_comm a b] at y
    exact h.exact_two hk hb ha hc hab.symm hbc hac y
  by_cases z : f {u,a,c} = f {u,b,c}
  · rw [pair_comm a c, pair_comm b c] at z
    exact h.exact_two hk hc ha hb hac.symm hbc.symm hab z
  exact (bad (h.good ha hb hc hab hac hbc x y z)).elim

end
end Block827

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1.H1 := by
  intro K hk u hu gp r same sat
  rcases Block827.dichotomy hk hu gp same sat with e|e
  · exact e.ge
  · exact (show 2 ≤ 4 by decide).trans e.ge

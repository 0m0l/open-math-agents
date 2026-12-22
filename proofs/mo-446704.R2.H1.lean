import OMAReductions.R_mo_446704_R2

-- Credit: @zy32tang
/- The collision hypothesis cannot hold. Keep at least half the points on one
   closed semicircle and reflect it upward if necessary. Strictly decreasing
   chord slopes make each pinned row and column of the area table strictly
   monotone when the two selected sets lie on opposite sides of the apex. -/

open OMA.S_mo_446704 Finset
open scoped Classical

private def upperPt (a : ℝ × ℝ) : Prop := a.1 ^ 2 + a.2 ^ 2 = 1 ∧ 0 ≤ a.2

private noncomputable def slopeU (a b : ℝ × ℝ) : ℝ := (b.2 - a.2) / (b.1 - a.1)

private theorem slopes_down {a b c : ℝ × ℝ} (ha : upperPt a) (hb : upperPt b)
    (hc : upperPt c) (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    slopeU b c < slopeU a b := by
  refine lt_of_mul_lt_mul_left (a := b.2) (lt_trans (b := -b.1) ?_ ?_) hb.2
  · rw [slopeU, ← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr hbc)]
    nlinarith only [hb.1, hc.1, sq_pos_of_pos (sub_pos.mpr hbc), sq_nonneg (c.2 - b.2)]
  · rw [slopeU, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hab)]
    nlinarith only [ha.1, hb.1, sq_pos_of_pos (sub_pos.mpr hab), sq_nonneg (b.2 - a.2)]

private theorem half_median (U : Finset (ℝ × ℝ)) (m : ℕ) (size : 2 * m + 1 ≤ U.card)
    (inj : Set.InjOn Prod.fst (↑U : Set (ℝ × ℝ))) :
    ∃ p ∈ U, ∃ A ⊆ U, ∃ B ⊆ U, A.card = m ∧ B.card = m ∧
      (∀ a ∈ A, a.1 < p.1) ∧ (∀ b ∈ B, p.1 < b.1) := by
  have enough : 2 * m + 1 ≤ (U.image Prod.fst).card := by
    rwa [card_image_of_injOn inj]
  let x := (U.image Prod.fst).orderEmbOfCardLe enough
  have lift (i : Fin (2 * m + 1)) : ∃ p ∈ U, p.1 = x i :=
    mem_image.mp ((U.image Prod.fst).orderEmbOfCardLe_mem enough i)
  choose q hq coord using lift
  have qinj : Function.Injective q := by
    intro i j eq
    apply x.injective
    rw [← coord i, ← coord j, eq]
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  let left (i : Fin m) : Fin (2 * m + 1) := ⟨i.val, by omega⟩
  let right (i : Fin m) : Fin (2 * m + 1) := ⟨m + 1 + i.val, by omega⟩
  have sub (f : Fin m → Fin (2 * m + 1)) : univ.image (q ∘ f) ⊆ U := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hq (f i)
  refine ⟨q mid, hq mid, _, sub left, _, sub right, ?_, ?_, ?_, ?_⟩
  · have hi : Function.Injective left := by
      intro i j e
      have h := congrArg Fin.val e
      exact Fin.ext h
    rw [card_image_of_injective _ (qinj.comp hi), card_univ, Fintype.card_fin]
  · have hi : Function.Injective right := by
      intro i j e
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    rw [card_image_of_injective _ (qinj.comp hi), card_univ, Fintype.card_fin]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rw [Function.comp_apply, coord, coord]
    exact x.strictMono (show left i < mid from i.isLt)
  · intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    rw [Function.comp_apply, coord, coord]
    apply x.strictMono
    change m < m + 1 + i.val
    omega

private theorem positive_formula {a p b : ℝ × ℝ} (ha : upperPt a) (hp : upperPt p)
    (hb : upperPt b) (h : a.1 < p.1) (g : p.1 < b.1) :
    area p a b = ((a.1-p.1)*(b.2-p.2) - (b.1-p.1)*(a.2-p.2)) / 2 := by
  have t := (div_lt_div_iff₀ (sub_pos.mpr g) (sub_pos.mpr h)).mp (slopes_down ha hp hb h g)
  unfold area
  rw [abs_of_pos (by linarith only [t] :
    0 < (a.1-p.1)*(b.2-p.2) - (b.1-p.1)*(a.2-p.2))]

private theorem strict_areas {a p b d : ℝ × ℝ} (ha : upperPt a) (hp : upperPt p)
    (hb : upperPt b) (hd : upperPt d) (h : a.1 < p.1) (g : p.1 < b.1) (l : b.1 < d.1) :
    area p a b < area p a d ∧ area b p d < area b a d := by
  have sl := (slopes_down hp hb hd g l).trans (slopes_down ha hp hb h g)
  have t := (div_lt_div_iff₀ (sub_pos.mpr l) (sub_pos.mpr h)).mp sl
  rw [positive_formula ha hp hb h g, positive_formula ha hp hd h (g.trans l),
    positive_formula hp hb hd g l, positive_formula ha hb hd (h.trans g) l]
  constructor <;> linarith only [t]

private def liftHalf (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, s*p.2)

private theorem half_area (s : ℝ) (hs : s = 1 ∨ s = -1) (p a b : ℝ × ℝ) :
    area (liftHalf s p) (liftHalf s a) (liftHalf s b) = area p a b := by
  unfold liftHalf area
  rcases hs with rfl | rfl
  · simp
  · simp only [neg_one_mul]
    congr 1
    rw [show (a.1-p.1)*(-b.2 - -p.2) - (b.1-p.1)*(-a.2 - -p.2) =
        -((a.1-p.1)*(b.2-p.2) - (b.1-p.1)*(a.2-p.2)) by ring, abs_neg]

private theorem choose_half (P : Finset (ℝ × ℝ))
    (circle : ∀ x ∈ P, x.1^2 + x.2^2 = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ U ⊆ P, P.card ≤ 2 * U.card ∧
      (∀ x ∈ U, upperPt (liftHalf s x)) ∧
      Set.InjOn Prod.fst (↑U : Set (ℝ × ℝ)) := by
  have choice : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ U ⊆ P, P.card ≤ 2 * U.card ∧
      ∀ x ∈ U, 0 ≤ s * x.2 := by
    have count := card_filter_add_card_filter_not (s := P) (fun x => 0 ≤ x.2)
    by_cases h : P.card ≤ 2 * (P.filter fun x => 0 ≤ x.2).card
    · refine ⟨1, Or.inl rfl, _, filter_subset _ P, h, ?_⟩
      intro x hx
      simpa using (mem_filter.mp hx).2
    · refine ⟨-1, Or.inr rfl, P.filter (fun x => ¬ 0 ≤ x.2), filter_subset _ P, by omega, ?_⟩
      intro x hx
      have k := (mem_filter.mp hx).2
      simp only [neg_one_mul]
      exact neg_nonneg.mpr (le_of_not_ge k)
  obtain ⟨s,hs,U,sub,sz,sign⟩ := choice
  have up (x) (hx : x ∈ U) : upperPt (liftHalf s x) := by
    refine ⟨?_,sign x hx⟩
    rcases hs with rfl | rfl <;> simpa [liftHalf] using circle x (sub hx)
  refine ⟨s, hs, U, sub, sz, up, ?_⟩
  intro x hx y hy h
  change x.1 = y.1 at h
  have ex := circle x (sub hx)
  have ey := circle y (sub hy)
  rw [h] at ex
  have sq : x.2 ^ 2 = y.2 ^ 2 := by linarith
  have sx := sign x hx
  have sy := sign y hy
  refine Prod.ext h ?_
  rcases hs with rfl | rfl <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e <;> linarith

theorem OMA.solution : OMA.R_mo_446704_R2.H1 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro P count circle collision
  exfalso
  by_cases small : P.card ≤ 8
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
    have two : 1 < (P.erase p).card := by rw [card_erase_of_mem hp]; omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
    obtain ⟨ap,ha⟩ := mem_erase.mp ha
    obtain ⟨bp,hb⟩ := mem_erase.mp hb
    have bad := collision p hp {a} (singleton_subset_iff.mpr ha) {b}
      (singleton_subset_iff.mpr hb) (by simp [ab]) (by simp [Ne.symm ap])
      (by simp [Ne.symm bp]) (by simp) (by simpa using small)
    simp at bad
  obtain ⟨s,hs,U,sub,sz,up,inj⟩ := choose_half P circle
  let m := (P.card + 7) / 8
  have size : 2 * m + 1 ≤ U.card := by unfold m; omega
  obtain ⟨p,hp,A,hA,B,hB,ca,cb,left,right⟩ := half_median U m size inj
  have dis : Disjoint A B := disjoint_left.mpr fun x ax bx => (left x ax).asymm (right x bx)
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ne,h,eq⟩ := collision p (sub hp) A (Subset.trans hA sub) B
    (Subset.trans hB sub) dis (fun h => lt_irrefl _ (left p h))
    (fun h => lt_irrefl _ (right p h)) (ca.trans cb.symm) (by rw [ca]; unfold m; omega)
  have mono {w x y z : ℝ × ℝ} (hw : w ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (u : w.1 < x.1) (v : x.1 < y.1) (r : y.1 < z.1) :
      area x w y < area x w z ∧ area y x z < area y w z := by
    simpa only [half_area s hs] using
      strict_areas (up w hw) (up x hx) (up y hy) (up z hz) u v r
  rcases h with rfl | rfl
  · rcases lt_trichotomy b.1 d.1 with bd | bd | bd
    · exact (mono (hA ha) hp (hB hb) (hB hd) (left a ha) (right b hb) bd).1.ne eq
    · exact ne (Prod.ext rfl (inj (hB hb) (hB hd) bd))
    · exact (mono (hA ha) hp (hB hd) (hB hb) (left a ha) (right d hd) bd).1.ne eq.symm
  · rcases lt_trichotomy a.1 c.1 with ac | ac | ac
    · exact (mono (hA ha) (hA hc) hp (hB hb) ac (left c hc) (right b hb)).2.ne eq.symm
    · exact ne (Prod.ext (inj (hA ha) (hA hc) ac) rfl)
    · exact (mono (hA hc) (hA ha) hp (hB hb) ac (left a ha) (right b hb)).2.ne eq

import OMAStatements.S_mo_283072
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Set
open scoped BigOperators NNReal

namespace OMA.X283072
open OMA.S_mo_283072

variable {X : Type}

theorem curve_ext {p q : Curve X} (h1 : p.time = q.time) (h2 : p.path = q.path) : p = q := by
  cases p; cases q; simp_all

theorem join_le (p q : Curve X) {t : ℝ} (ht : t ≤ p.time) : (p.join q).path t = p.path t := by
  simp [Curve.join, ht]

theorem join_gt (p q : Curve X) {t : ℝ} (ht : (p.time : ℝ) < t) :
    (p.join q).path t = p.path p.time + q.path (t - p.time) := by
  simp [Curve.join, not_le.2 ht]

theorem join_time (p q : Curve X) : (p.join q).time = p.time + q.time := rfl

theorem empty_join (q : Curve X) (hq : ∀ t ≤ 0, q.path t = 0) : (Curve.empty X).join q = q := by
  apply curve_ext
  · simp [join_time, Curve.empty]
  · funext t
    by_cases ht : t ≤ 0
    · rw [join_le _ _ (by simpa [Curve.empty] using ht), hq t ht]; rfl
    · rw [join_gt _ _ (by simpa [Curve.empty] using ht)]; simp [Curve.empty]

theorem join_empty (q : Curve X) (hq : ∀ t ≥ (q.time : ℝ), q.path t = q.path q.time) :
    q.join (Curve.empty X) = q := by
  apply curve_ext
  · simp [join_time, Curve.empty]
  · funext t
    by_cases ht : t ≤ q.time
    · rw [join_le _ _ ht]
    · rw [join_gt _ _ (not_le.1 ht), hq t (not_le.1 ht).le]; simp [Curve.empty]

theorem join_assoc (a b c : Curve X) (hb : b.path 0 = 0) :
    (a.join b).join c = a.join (b.join c) := by
  apply curve_ext
  · simp [join_time, add_assoc]
  · funext t
    have hTb : (0 : ℝ) ≤ b.time := b.time.2
    by_cases h1 : t ≤ a.time
    · rw [join_le _ _ (by simp [join_time]; linarith), join_le _ _ h1, join_le _ _ h1]
    · rw [join_gt a _ (not_le.1 h1)]
      by_cases h2 : t ≤ (a.time : ℝ) + b.time
      · rw [join_le _ _ (by simpa [join_time] using h2), join_gt _ _ (not_le.1 h1),
          join_le _ _ (by linarith)]
      · rw [join_gt _ _ (by simpa [join_time] using not_le.1 h2),
          join_gt b _ (by linarith)]
        simp only [join_time, NNReal.coe_add]
        by_cases h3 : (b.time : ℝ) = 0
        · rw [join_le _ _ (by linarith), h3, hb]
          simp only [add_zero]
          congr 2; ring
        · rw [join_gt _ _ (by have := lt_of_le_of_ne hTb (Ne.symm h3); linarith)]
          rw [add_sub_cancel_left, add_assoc]; congr 3; ring

theorem join_cancel (p u v : Curve X) (hu : ∀ t ≤ 0, u.path t = 0) (hv : ∀ t ≤ 0, v.path t = 0)
    (h : p.join u = p.join v) : u = v := by
  apply curve_ext
  · have := congrArg Curve.time h
    simpa [join_time] using this
  · funext t
    by_cases ht : t ≤ 0
    · rw [hu t ht, hv t ht]
    · have := congrFun (congrArg Curve.path h) (t + p.time)
      rw [join_gt _ _ (by linarith), join_gt _ _ (by linarith)] at this
      simpa using this

theorem slice_time (f : ℝ → Space X) (a b : ℝ) (h : a ≤ b) :
    ((slice f a b h).time : ℝ) = b - a := rfl

theorem slice_path (f : ℝ → Space X) (a b : ℝ) (h : a ≤ b) (t : ℝ) :
    (slice f a b h).path t = f (max a (min b (a + t))) - f a := rfl

theorem join_slice (p : Curve X) (hp0 : ∀ t ≤ 0, p.path t = 0)
    (hpT : ∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) (c : ℝ) (hc0 : 0 ≤ c)
    (hcT : c ≤ p.time) : (slice p.path 0 c hc0).join (slice p.path c p.time hcT) = p := by
  have h00 : p.path 0 = 0 := hp0 0 le_rfl
  apply curve_ext
  · apply NNReal.eq; rw [join_time, NNReal.coe_add, slice_time, slice_time]; ring
  · funext t
    by_cases ht : t ≤ c
    · rw [join_le _ _ (by rw [slice_time]; linarith), slice_path, h00, sub_zero, zero_add]
      by_cases ht0 : t ≤ 0
      · rw [max_eq_left (min_le_of_right_le ht0), hp0 t ht0, h00]
      · rw [min_eq_right ht, max_eq_right (not_le.1 ht0).le]
    · rw [join_gt _ _ (by rw [slice_time]; linarith), slice_time, slice_path, slice_path]
      simp only [h00, sub_zero, zero_add, min_self, max_eq_right hc0]
      have e : c + (t - c) = t := by ring
      rw [e, max_eq_right (le_min hcT (not_le.1 ht).le)]
      by_cases htT : t ≤ p.time
      · rw [min_eq_right htT]; abel
      · rw [min_eq_left (not_le.1 htT).le, hpT t (not_le.1 htT).le]; abel

end OMA.X283072

namespace OMA.X283072
open OMA.S_mo_283072

variable {X : Type} [Fintype X] {linear : Bool}

theorem empty_adm : Admissible linear (Curve.empty X) := by
  refine ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => le_rfl, ∅, ?_, ?_⟩
  · intro t ht; simp [Curve.empty] at ht <;> linarith [ht.1, ht.2]
  · intro _ a b ha hab hb; simp [Curve.empty] at hb <;> linarith

theorem join_ge (p q : Curve X) (hq : q.path 0 = 0) {t : ℝ} (ht : (p.time : ℝ) ≤ t) :
    (p.join q).path t = p.path p.time + q.path (t - p.time) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [join_le _ _ h.symm.le, ← h, sub_self, hq, add_zero]
  · exact join_gt _ _ h

theorem join_adm {p q : Curve X} (hp : Admissible linear p) (hq : Admissible linear q) :
    Admissible linear (p.join q) := by
  obtain ⟨hpc, hp0, hpT, hpn, Cp, hpd, hpl⟩ := hp
  obtain ⟨hqc, hq0, hqT, hqn, Cq, hqd, hql⟩ := hq
  have hq00 : q.path 0 = 0 := hq0 0 le_rfl
  have hTp : (0 : ℝ) ≤ p.time := p.time.2
  have hTq : (0 : ℝ) ≤ q.time := q.time.2
  refine ⟨?_, ?_, ?_, ?_, Cp ∪ Cq.image (· + (p.time : ℝ)) ∪ {(p.time : ℝ)}, ?_, ?_⟩
  · show Continuous (fun t => if t ≤ (p.time : ℝ) then p.path t else
      p.path p.time + q.path (t - p.time))
    refine Continuous.if_le hpc ?_ continuous_id continuous_const ?_
    · exact continuous_const.add (hqc.comp (continuous_id.sub continuous_const))
    · intro t ht; rw [ht, sub_self, hq00, add_zero]
  · intro t ht; rw [join_le _ _ (by linarith), hp0 t ht]
  · intro t ht
    have ht' : (p.time : ℝ) + q.time ≤ t := ht
    show _ = (p.join q).path ((p.time : ℝ) + q.time)
    rw [join_ge _ _ hq00 (by linarith), join_ge _ _ hq00 (by linarith), add_sub_cancel_left,
      hqT (t - p.time) (by linarith)]
  · intro t x
    by_cases ht : t ≤ p.time
    · rw [join_le _ _ ht]; exact hpn t x
    · rw [join_gt _ _ (not_le.1 ht)]; exact add_nonneg (hpn _ x) (hqn _ x)
  · intro t ht htc
    simp only [join_time, NNReal.coe_add, Set.mem_Ioo] at ht
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or] at htc
    obtain ⟨⟨htp, htq⟩, htT⟩ := htc
    rcases lt_or_gt_of_ne htT with h | h
    · obtain ⟨v, hv, hd⟩ := hpd t ⟨ht.1, h⟩ htp
      refine ⟨v, hv, hd.congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds h] with s hs
      exact join_le _ _ (le_of_lt hs)
    · obtain ⟨v, hv, hd⟩ := hqd (t - p.time) ⟨by linarith, by linarith⟩
        (fun hc => htq ⟨_, hc, by ring⟩)
      refine ⟨v, hv, ?_⟩
      have hd' : HasDerivAt (fun s => p.path p.time + q.path (s - p.time)) v t :=
        (hd.comp_sub_const t _).const_add _
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact join_gt _ _ hs
  · intro hlin a b ha hab hb hcut
    simp only [join_time, NNReal.coe_add] at hb
    have hTa : ¬ ((p.time : ℝ) ∈ Set.Ioo a b) :=
      hcut _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hTa
    rcases hTa.symm with h | h
    · obtain ⟨v, hv⟩ := hpl hlin a b ha hab (by linarith) (fun c hc =>
        hcut c (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
      refine ⟨v, fun t ht => ?_⟩
      rw [join_le _ _ (by linarith [ht.2]), join_le _ _ (by linarith [ht.1]), hv t ht]
    · obtain ⟨v, hv⟩ := hql hlin (a - p.time) (b - p.time) (by linarith) (by linarith)
        (by linarith) (fun c hc hc' => hcut (c + p.time)
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
          ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
      refine ⟨v, fun t ht => ?_⟩
      rw [join_ge _ _ hq00 (by linarith [ht.1]), join_ge _ _ hq00 h,
        hv (t - p.time) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      rw [show t - p.time - (a - p.time) = t - a by ring, add_assoc]

noncomputable instance wordMonoid : Monoid (Word X linear) where
  mul p q := ⟨p.val.join q.val, join_adm p.2 q.2⟩
  one := ⟨Curve.empty X, empty_adm⟩
  mul_assoc p q r := Subtype.ext (join_assoc _ _ _ (q.2.2.1 0 le_rfl))
  one_mul p := Subtype.ext (empty_join _ p.2.2.1)
  mul_one p := Subtype.ext (join_empty _ p.2.2.2.1)

theorem word_mul_val (p q : Word X linear) : (p * q).val = p.val.join q.val := rfl

theorem word_one_val : (1 : Word X linear).val = Curve.empty X := rfl

end OMA.X283072

namespace OMA.X283072
open OMA.S_mo_283072

variable {X : Type} [Fintype X] {linear : Bool}

/-- The property defining a piece. -/
abbrev PieceProp (linear : Bool) (p : Curve X) : Prop :=
  Continuous p.path ∧ (∀ t ≤ 0, p.path t = 0) ∧
    (∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) ∧ GoodOn linear p.path 0 p.time

theorem affine_restrict {f : ℝ → Space X} {a b a' b' : ℝ} {v : Space X}
    (hl : ∀ t ∈ Icc a b, f t = f a + (t - a) • v) (ha : a ≤ a') (hb : b' ≤ b) (hab : a' ≤ b') :
    ∀ t ∈ Icc a' b', f t = f a' + (t - a') • v := by
  intro t ht
  rw [hl t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hl a' ⟨ha, by linarith⟩, add_assoc,
    ← add_smul]
  congr 2; ring

theorem slice_piece (f : ℝ → Space X) (hc : Continuous f) (a b : ℝ) (h : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, ∃ v, Velocity v ∧ HasDerivAt f v t)
    (hl : linear = true → ∃ v : Space X, ∀ t ∈ Icc a b, f t = f a + (t - a) • v) :
    PieceProp linear (slice f a b h) := by
  have hmid : ∀ t, 0 ≤ t → t ≤ b - a → (slice f a b h).path t = f (a + t) - f a := by
    intro t h0 h1
    rw [slice_path, min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun t => f (max a (min b (a + t))) - f a)
    fun_prop
  · intro t ht
    rw [slice_path, max_eq_left (min_le_of_right_le (by linarith)), sub_self]
  · intro t ht
    rw [slice_time] at ht ⊢
    rw [slice_path, slice_path, min_eq_left (by linarith), min_eq_left (by linarith)]
  · intro t ht
    rw [slice_time] at ht
    obtain ⟨v, hv, hdv⟩ := hd (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨v, hv, ((hdv.comp_const_add a t).sub_const (f a)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hmid s hs.1.le hs.2.le
  · intro hlin
    obtain ⟨v, hv⟩ := hl hlin
    refine ⟨v, fun t ht => ?_⟩
    rw [slice_time] at ht
    rw [hmid t ht.1 ht.2, hmid 0 le_rfl (by linarith [ht.1, ht.2]), add_zero, sub_self,
      zero_add, sub_zero, hv (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp

theorem piece_nonneg (p : Curve X) (hp : PieceProp linear p) : ∀ t x, 0 ≤ p.path t x := by
  obtain ⟨hc, h0, hT, hd, -⟩ := hp
  have hT0 : (0 : ℝ) ≤ p.time := p.time.2
  have key : ∀ x, MonotoneOn (fun t => p.path t x) (Icc 0 (p.time : ℝ)) := by
    intro x
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuous_apply x).comp hc).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v, -, hdv⟩ := hd t ht
      exact (hasDerivAt_pi.1 hdv x).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v, hv, hdv⟩ := hd t ht
      rw [(hasDerivAt_pi.1 hdv x).deriv]
      exact hv.1 x
  intro t x
  have h00 : p.path 0 x = 0 := by rw [h0 0 le_rfl]; rfl
  by_cases ht : t ≤ 0
  · rw [h0 t ht]; exact le_rfl
  by_cases ht' : t ≤ p.time
  · rw [← h00]
    exact key x ⟨le_rfl, hT0⟩ ⟨(not_le.1 ht).le, ht'⟩ (not_le.1 ht).le
  · rw [hT t (not_le.1 ht').le, ← h00]
    exact key x ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0

theorem piece_adm (p : Curve X) (hp : PieceProp linear p) : Admissible linear p := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, piece_nonneg p hp, ∅, ?_, ?_⟩
  · intro t ht _; exact hp.2.2.2.1 t ht
  · intro hlin a b ha hab hb _
    obtain ⟨v, hv⟩ := hp.2.2.2.2 hlin
    exact ⟨v, affine_restrict hv ha hb hab.le⟩

theorem clamped_ext (p q : Curve X) (hp0 : ∀ t ≤ 0, p.path t = 0)
    (hpT : ∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) (hq0 : ∀ t ≤ 0, q.path t = 0)
    (hqT : ∀ t ≥ (q.time : ℝ), q.path t = q.path q.time) (htime : p.time = q.time)
    (h : ∀ t ∈ Icc 0 (p.time : ℝ), p.path t = q.path t) : p = q := by
  have hT0 : (0 : ℝ) ≤ p.time := p.time.2
  apply curve_ext htime
  funext t
  by_cases ht : t ≤ 0
  · rw [hp0 t ht, hq0 t ht]
  by_cases ht' : t ≤ p.time
  · exact h t ⟨(not_le.1 ht).le, ht'⟩
  · rw [hpT t (not_le.1 ht').le, hqT t (by rw [← htime]; exact (not_le.1 ht').le),
      h _ ⟨hT0, le_rfl⟩, htime]

end OMA.X283072

namespace OMA.X283072
open OMA.S_mo_283072

variable {X : Type} [Fintype X] {linear : Bool}

noncomputable def toW (p : Piece (X := X) linear) : Word X linear :=
  ⟨p.val, piece_adm p.val p.2⟩

theorem toW_zero (p : Piece (X := X) linear) (h : p.val.time = 0) : toW p = 1 := by
  apply Subtype.ext
  rw [word_one_val]
  apply clamped_ext _ _ p.2.2.1 p.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) h
  intro t ht
  rw [h] at ht
  have : t = 0 := le_antisymm (by simpa using ht.2) ht.1
  rw [this, p.2.2.1 0 le_rfl]; rfl

theorem rel_respect : ∀ a b, CutRelation X linear a b →
    FreeMonoid.lift (toW (X := X) (linear := linear)) a = FreeMonoid.lift toW b := by
  intro a b h
  cases h with
  | zero p h => simp [toW_zero p h]
  | cut p l r s hs ht hl hr =>
    simp only [FreeMonoid.lift_eval_of, map_mul]
    apply Subtype.ext
    rw [word_mul_val]
    show p.val = l.val.join r.val
    rw [hl, hr, join_slice _ p.2.2.1 p.2.2.2.1]

noncomputable def phi : Presented X linear →* Word X linear :=
  PresentedMonoid.lift toW rel_respect

theorem phi_of (p : Piece (X := X) linear) :
    phi (PresentedMonoid.of (CutRelation X linear) p) = toW p := rfl

theorem of_zero (p : Piece (X := X) linear) (h : p.val.time = 0) :
    PresentedMonoid.of (CutRelation X linear) p = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (CutRelation.zero p h)

theorem prod_time (l : List (Piece (X := X) linear)) :
    ((l.map toW).prod).val.time = (l.map (fun p => p.val.time)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, word_mul_val,
      join_time, ih]; rfl

theorem prod_one_of (l : List (Piece (X := X) linear))
    (h : (l.map toW).prod = 1) :
    (l.map (PresentedMonoid.of (CutRelation X linear))).prod = 1 := by
  have ht := prod_time l
  rw [h, word_one_val] at ht
  have hz : ∀ p ∈ l, p.val.time = 0 := by
    intro p hp
    have h0 : (l.map (fun p => p.val.time)).sum = 0 := by rw [← ht]; rfl
    rw [List.sum_eq_zero_iff] at h0
    exact h0 _ (List.mem_map_of_mem hp)
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact of_zero p (hz p hp)

theorem word_zero (w : Word X linear) : ∀ t ≤ 0, w.val.path t = 0 := w.2.2.1

theorem inj_step (n : ℕ)
    (IH : ∀ a b : List (Piece (X := X) linear), a.length + b.length < n →
      (a.map toW).prod = (b.map toW).prod →
      (a.map (PresentedMonoid.of (CutRelation X linear))).prod =
        (b.map (PresentedMonoid.of (CutRelation X linear))).prod)
    (p q : Piece (X := X) linear) (a b : List (Piece (X := X) linear))
    (hn : a.length + b.length + 2 ≤ n) (hpq : p.val.time ≤ q.val.time)
    (h : toW p * (a.map toW).prod = toW q * (b.map toW).prod) :
    PresentedMonoid.of (CutRelation X linear) p *
        (a.map (PresentedMonoid.of (CutRelation X linear))).prod =
      PresentedMonoid.of (CutRelation X linear) q *
        (b.map (PresentedMonoid.of (CutRelation X linear))).prod := by
  set s : ℝ := ((p.val.time : ℝ≥0) : ℝ)
  have hs0 : 0 ≤ s := p.val.time.2
  have hsT : s ≤ q.val.time := hpq
  obtain ⟨hqc, hq0, hqT, hqd, hql⟩ := q.2
  let l : Piece (X := X) linear := ⟨slice q.val.path 0 s hs0, slice_piece _ hqc 0 s hs0
    (fun t ht => hqd t ⟨ht.1, by linarith [ht.2]⟩)
    (fun hlin => by
      obtain ⟨v, hv⟩ := hql hlin
      exact ⟨v, affine_restrict hv le_rfl hsT hs0⟩)⟩
  let r : Piece (X := X) linear := ⟨slice q.val.path s q.val.time hsT, slice_piece _ hqc s _ hsT
    (fun t ht => hqd t ⟨by linarith [ht.1], ht.2⟩)
    (fun hlin => by
      obtain ⟨v, hv⟩ := hql hlin
      exact ⟨v, affine_restrict hv hs0 le_rfl hsT⟩)⟩
  have hcut : PresentedMonoid.of (CutRelation X linear) q =
      PresentedMonoid.of (CutRelation X linear) l * PresentedMonoid.of (CutRelation X linear) r :=
    PresentedMonoid.mk_eq_mk_of_rel (CutRelation.cut q l r s hs0 hsT rfl rfl)
  have hWq : toW q = toW l * toW r := by
    have := congrArg phi hcut
    rwa [map_mul] at this
  have hlp : l = p := by
    apply Subtype.ext
    apply clamped_ext _ _ l.2.2.1 l.2.2.2.1 p.2.2.1 p.2.2.2.1 (by apply NNReal.eq; simp [l, slice_time, s])
    intro t ht
    have ht2 : t ≤ s := by have := ht.2; simpa [l, slice_time] using this
    have e1 := congrArg (fun w : Word X linear => w.val.path t) h
    simp only [word_mul_val] at e1
    rw [join_le _ _ (show t ≤ (toW p).val.time from ht2),
      join_le _ _ (show t ≤ (toW q).val.time by show t ≤ (q.val.time : ℝ); linarith)] at e1
    show q.val.path (max 0 (min s (0 + t))) - q.val.path 0 = p.val.path t
    rw [zero_add, min_eq_right ht2, max_eq_right ht.1, hq0 0 le_rfl, sub_zero]
    exact e1.symm
  rw [hWq, ← hlp, mul_assoc] at h
  have h2 : (a.map toW).prod = ((r :: b).map toW).prod := by
    have := join_cancel _ _ _ (word_zero _) (word_zero _) (congrArg Subtype.val h)
    exact Subtype.ext this
  have := IH a (r :: b) (by simp; omega) h2
  rw [this, hcut, ← hlp, List.map_cons, List.prod_cons, mul_assoc]

theorem inj_lists : ∀ n, ∀ a b : List (Piece (X := X) linear), a.length + b.length < n →
      (a.map toW).prod = (b.map toW).prod →
      (a.map (PresentedMonoid.of (CutRelation X linear))).prod =
        (b.map (PresentedMonoid.of (CutRelation X linear))).prod := by
  intro n
  induction n with
  | zero => intro a b h; omega
  | succ n IH =>
    intro a b hn h
    match a, b with
    | [], b => rw [List.map_nil, List.prod_nil, (prod_one_of b h.symm)]
    | a, [] => rw [List.map_nil, List.prod_nil, (prod_one_of a h)]
    | p :: a, q :: b =>
      simp only [List.map_cons, List.prod_cons] at h ⊢
      simp only [List.length_cons] at hn
      rcases le_total p.val.time q.val.time with hpq | hpq
      · exact inj_step (n) IH p q a b (by omega) hpq h
      · exact (inj_step (n) (fun a b h1 h2 => (IH b a (by omega) h2.symm).symm) q p b a
          (by omega) hpq h.symm).symm

theorem mk_ofList (l : List (Piece (X := X) linear)) :
    PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.ofList l) =
      (l.map (PresentedMonoid.of (CutRelation X linear))).prod := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [FreeMonoid.ofList_cons, map_mul, ih]; rfl

theorem phi_injective : Function.Injective (phi (X := X) (linear := linear)) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk x
  obtain ⟨w, rfl⟩ := PresentedMonoid.surjective_mk y
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList w, mk_ofList, mk_ofList] at hxy ⊢
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map] at hxy
  exact inj_lists _ _ _ (Nat.lt_succ_self _) hxy

end OMA.X283072

namespace OMA.X283072
open OMA.S_mo_283072

variable {X : Type} [Fintype X] {linear : Bool}

def BasicReg (linear : Bool) (p : Curve X) (C : Finset ℝ) : Prop :=
  Continuous p.path ∧ (∀ t ≤ 0, p.path t = 0) ∧
    (∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) ∧
    (∀ t ∈ Set.Ioo 0 (p.time : ℝ), t ∉ C → ∃ v, Velocity v ∧ HasDerivAt p.path v t) ∧
    (linear = true →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (p.time : ℝ) →
        (∀ c ∈ C, c ∉ Set.Ioo a b) →
        ∃ v : Space X, ∀ t ∈ Set.Icc a b, p.path t = p.path a + (t - a) • v)

theorem slice_basic (p : Curve X) (C : Finset ℝ) (hp : BasicReg linear p C) (a b : ℝ)
    (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ p.time) :
    BasicReg linear (slice p.path a b h) (C.image (· - a)) := by
  obtain ⟨hc, h0, hT, hd, hl⟩ := hp
  have hmid : ∀ t, 0 ≤ t → t ≤ b - a → (slice p.path a b h).path t = p.path (a + t) - p.path a := by
    intro t h0 h1
    rw [slice_path, min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun t => p.path (max a (min b (a + t))) - p.path a)
    fun_prop
  · intro t ht
    rw [slice_path, max_eq_left (min_le_of_right_le (by linarith)), sub_self]
  · intro t ht
    rw [slice_time] at ht ⊢
    rw [slice_path, slice_path, min_eq_left (by linarith), min_eq_left (by linarith)]
  · intro t ht htC
    rw [slice_time] at ht
    have hC : a + t ∉ C := fun hm => htC (Finset.mem_image.2 ⟨a + t, hm, by ring⟩)
    obtain ⟨v, hv, hdv⟩ := hd (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hC
    refine ⟨v, hv, ((hdv.comp_const_add a t).sub_const (p.path a)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hmid s hs.1.le hs.2.le
  · intro hlin a' b' ha' hab' hb' hcut
    rw [slice_time] at hb'
    obtain ⟨v, hv⟩ := hl hlin (a + a') (a + b') (by linarith) (by linarith) (by linarith)
      (fun c hc hc' => hcut (c - a) (Finset.mem_image.2 ⟨c, hc, rfl⟩)
        ⟨by linarith [hc'.1], by linarith [hc'.2]⟩)
    refine ⟨v, fun t ht => ?_⟩
    rw [hmid t (by linarith [ht.1]) (by linarith [ht.2]), hmid a' ha' (by linarith),
      hv (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [show a + t - (a + a') = t - a' by ring]
    abel

theorem slice_card (C : Finset ℝ) (a b : ℝ) :
    ((C.image (· - a)).filter (fun c => 0 < c ∧ c < b - a)).card ≤
      (C.filter (fun c => a < c ∧ c < b)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := (· - a)))
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
  obtain ⟨⟨c, hc, rfl⟩, h1, h2⟩ := hx
  exact ⟨c, ⟨hc, by linarith, by linarith⟩, rfl⟩

theorem base_case (p : Curve X) (C : Finset ℝ) (hp : BasicReg linear p C)
    (hnone : ∀ c ∈ C, ¬ (0 < c ∧ c < (p.time : ℝ))) :
    ∃ m : Presented X linear, (phi m).val = p := by
  obtain ⟨hc, h0, hT, hd, hl⟩ := hp
  have hpp : PieceProp linear p := by
    refine ⟨hc, h0, hT, fun t ht => hd t ht (fun htC => hnone t htC ht), fun hlin => ?_⟩
    have hT0 : (0 : ℝ) ≤ p.time := p.time.2
    rcases eq_or_lt_of_le hT0 with he | hlt
    · refine ⟨0, fun t ht => ?_⟩
      have : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
      rw [this]; simp
    · exact hl hlin 0 p.time le_rfl hlt le_rfl (fun c hc hc' => hnone c hc hc')
  exact ⟨PresentedMonoid.of (CutRelation X linear) ⟨p, hpp⟩, rfl⟩

theorem surj_aux : ∀ n (p : Curve X) (C : Finset ℝ), BasicReg linear p C →
    (C.filter (fun c => 0 < c ∧ c < (p.time : ℝ))).card ≤ n →
    ∃ m : Presented X linear, (phi m).val = p := by
  intro n
  induction n with
  | zero =>
    intro p C hp hn
    have hnone : ∀ c ∈ C, ¬ (0 < c ∧ c < (p.time : ℝ)) := by
      intro c hc hc'
      have : c ∈ C.filter (fun c => 0 < c ∧ c < (p.time : ℝ)) := Finset.mem_filter.2 ⟨hc, hc'⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
      simp at this
    exact base_case p C hp hnone
  | succ n IH =>
    intro p C hp hn
    by_cases hex : ∃ c ∈ C, 0 < c ∧ c < (p.time : ℝ)
    · obtain ⟨c, hcC, hc0, hcT⟩ := hex
      obtain ⟨hc, h0, hT, hd, hl⟩ := hp
      have hp' : BasicReg linear p C := ⟨hc, h0, hT, hd, hl⟩
      have hl1 := slice_basic p C hp' 0 c le_rfl hc0.le hcT.le
      have hr1 := slice_basic p C hp' c p.time hc0.le hcT.le le_rfl
      have hsub1 : C.filter (fun x => 0 < x ∧ x < c) ⊂ C.filter (fun x => 0 < x ∧ x < (p.time : ℝ)) := by
        refine ⟨fun x hx => ?_, fun hs => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
        · have := hs (Finset.mem_filter.2 ⟨hcC, hc0, hcT⟩)
          simp at this
      have hsub2 : C.filter (fun x => c < x ∧ x < (p.time : ℝ)) ⊂ C.filter (fun x => 0 < x ∧ x < (p.time : ℝ)) := by
        refine ⟨fun x hx => ?_, fun hs => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
        · have := hs (Finset.mem_filter.2 ⟨hcC, hc0, hcT⟩)
          simp at this
      have c1 := Finset.card_lt_card hsub1
      have c2 := Finset.card_lt_card hsub2
      have s1 := slice_card C 0 c
      have s2 := slice_card C c p.time
      obtain ⟨m1, hm1⟩ := IH _ _ hl1 (by rw [slice_time]; omega)
      obtain ⟨m2, hm2⟩ := IH _ _ hr1 (by rw [slice_time]; omega)
      refine ⟨m1 * m2, ?_⟩
      rw [map_mul, word_mul_val, hm1, hm2]
      exact join_slice p h0 hT c hc0.le hcT.le
    · push Not at hex
      exact base_case p C hp (fun c hc h' => (not_lt.2 (hex c hc h'.1)) h'.2)

end OMA.X283072

namespace OMA.X283072
open OMA.S_mo_283072

variable (X : Type) [Fintype X] (linear : Bool)

theorem phi_surjective : Function.Surjective (phi (X := X) (linear := linear)) := by
  intro w
  obtain ⟨hc, h0, hT, -, C, hd, hl⟩ := w.2
  obtain ⟨m, hm⟩ := surj_aux _ w.val C ⟨hc, h0, hT, hd, hl⟩ le_rfl
  exact ⟨m, Subtype.ext hm⟩

noncomputable def phiEquiv : Presented X linear ≃* Word X linear :=
  MulEquiv.ofBijective phi ⟨phi_injective, phi_surjective X linear⟩


noncomputable def isoI : (⊥_ (PieceModels X linear)) ≅
    Under.mk (𝟙 (MonCat.of (Presented X linear))) :=
  initialIsoIsInitial Under.mkIdInitial

noncomputable def eR : (⊥_ (PieceModels X linear)).right ≃* Presented X linear :=
  ((Under.forget _).mapIso (isoI X linear)).monCatIsoToMulEquiv

theorem eR_hom (x : Presented X linear) :
    eR X linear ((⊥_ (PieceModels X linear)).hom x) = x := by
  change ((isoI X linear).hom.right) (((⊥_ (PieceModels X linear)).hom) x) = x
  rw [← ConcreteCategory.comp_apply, Under.w]
  rfl

end OMA.X283072

namespace OMA.X283072
open OMA.S_mo_283072

variable {X : Type} [Fintype X] {linear : Bool}

noncomputable def letterCurve (x : X) : Curve X :=
  ⟨1, fun t => (max 0 (min 1 t)) • axis x⟩

theorem axis_velocity (x : X) : Velocity (axis x) := by
  classical
  refine ⟨fun y => ?_, ?_⟩
  · unfold axis; split_ifs <;> norm_num
  · unfold axis; simp

theorem letter_prop (x : X) : PieceProp linear (letterCurve x) := by
  have hmid : ∀ t, 0 ≤ t → t ≤ 1 → (letterCurve x).path t = t • axis x := by
    intro t h0 h1
    show (max 0 (min 1 t)) • OMA.S_mo_283072.axis x = _
    rw [min_eq_right h1, max_eq_right h0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun t : ℝ => (max 0 (min 1 t)) • axis x)
    fun_prop
  · intro t ht
    show (max 0 (min 1 t)) • axis x = 0
    rw [max_eq_left (min_le_of_right_le ht), zero_smul]
  · intro t ht
    have ht' : (1 : ℝ) ≤ t := ht
    show (max 0 (min 1 t)) • axis x = (max 0 (min 1 ((1 : ℝ≥0) : ℝ))) • axis x
    rw [min_eq_left ht']; simp
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ht
    refine ⟨axis x, axis_velocity x, ?_⟩
    have hd : HasDerivAt (fun s : ℝ => s • axis x) (axis x) t := by
      simpa using (hasDerivAt_id t).smul_const (axis x)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact hmid s hs.1.le hs.2.le
  · intro _
    refine ⟨axis x, fun t ht => ?_⟩
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht
    rw [hmid t ht'.1 ht'.2, hmid 0 le_rfl zero_le_one]
    simp

noncomputable def letterW (x : X) : Word X linear :=
  toW ⟨letterCurve x, letter_prop x⟩

noncomputable def jmap : FreeMonoid X →* Word X linear := FreeMonoid.lift letterW

theorem jmap_ofList (l : List X) :
    (jmap (linear := linear) (FreeMonoid.ofList l)) = (l.map letterW).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [FreeMonoid.ofList_cons, map_mul, ih]; rfl

theorem time_letters (l : List X) :
    (((l.map (letterW (linear := linear))).prod).val.time : ℝ) = l.length := by
  induction l with
  | nil => simp [word_one_val, Curve.empty]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, word_mul_val, join_time, NNReal.coe_add, ih]
    simp [letterW, toW, letterCurve]; ring

theorem axis_inj {x y : X} (h : axis x = axis y) : x = y := by
  classical
  have := congrFun h x
  unfold axis at this
  by_contra hne
  simp [Ne.symm hne] at this

theorem letters_inj : ∀ a b : List X,
    (a.map (letterW (linear := linear))).prod = (b.map letterW).prod → a = b := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y b =>
      have := congrArg (fun w : Word X linear => (w.val.time : ℝ)) h
      simp only [time_letters] at this
      have hb : (0:ℝ) ≤ b.length := Nat.cast_nonneg _
      simp at this; linarith
  | cons x a ih =>
    intro b h
    cases b with
    | nil =>
      have := congrArg (fun w : Word X linear => (w.val.time : ℝ)) h
      simp only [time_letters] at this
      have hb : (0:ℝ) ≤ a.length := Nat.cast_nonneg _
      simp at this; linarith
    | cons y b =>
      simp only [List.map_cons, List.prod_cons] at h
      have h1 := congrArg (fun w : Word X linear => w.val.path 1) h
      simp only [word_mul_val] at h1
      rw [join_le _ _ (by simp [letterW, toW, letterCurve]),
        join_le _ _ (by simp [letterW, toW, letterCurve])] at h1
      have hxy : x = y := by
        apply axis_inj
        simpa [letterW, toW, letterCurve] using h1
      subst hxy
      have h2 := join_cancel _ _ _ (word_zero _) (word_zero _) (congrArg Subtype.val h)
      rw [ih b (Subtype.ext h2)]

theorem jmap_injective : Function.Injective (jmap (X := X) (linear := linear)) := by
  intro a b h
  rw [← FreeMonoid.ofList_toList a, ← FreeMonoid.ofList_toList b, jmap_ofList,
    jmap_ofList] at h
  rw [← FreeMonoid.ofList_toList a, ← FreeMonoid.ofList_toList b, letters_inj _ _ h]

theorem word_ext_iff (p q : Word X linear) : p = q ↔
    p.val.time = q.val.time ∧ ∀ t ∈ Icc 0 (p.val.time : ℝ), p.val.path t = q.val.path t := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨h1, h2⟩
    exact Subtype.ext (clamped_ext _ _ p.2.2.1 p.2.2.2.1 q.2.2.1 q.2.2.2.1 h1 h2)

theorem interval_ext (p : Curve X) (hp : IntervalAdmissible linear p) :
    ∃ q : Word X linear, q.val.time = p.time ∧
      ∀ t ∈ Icc 0 (p.time : ℝ), q.val.path t = p.path t := by
  obtain ⟨hc, h0, hn, C, hd, hl⟩ := hp
  have hT0 : (0 : ℝ) ≤ p.time := p.time.2
  let q : Curve X := ⟨p.time, fun t => p.path (max 0 (min p.time t))⟩
  have hmid : ∀ t ∈ Icc 0 (p.time : ℝ), q.path t = p.path t := by
    intro t ht
    show p.path (max 0 (min p.time t)) = _
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hadm : Admissible linear q := by
    refine ⟨?_, ?_, ?_, ?_, C, ?_, ?_⟩
    · show Continuous (fun t => p.path (max 0 (min p.time t)))
      exact hc.comp_continuous (by fun_prop)
        (fun t => ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩)
    · intro t ht
      show p.path (max 0 (min p.time t)) = 0
      rw [max_eq_left (min_le_of_right_le ht), h0]
    · intro t ht
      have ht' : (p.time : ℝ) ≤ t := ht
      show p.path (max 0 (min p.time t)) = p.path (max 0 (min p.time p.time))
      rw [min_eq_left ht', min_self]
    · intro t x
      exact hn _ ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩ x
    · intro t ht htC
      obtain ⟨v, hv, hdv⟩ := hd t ht htC
      refine ⟨v, hv, ?_⟩
      have hA : HasDerivAt p.path v t := hdv.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      refine hA.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hmid s ⟨hs.1.le, hs.2.le⟩
    · intro hlin a b ha hab hb hcut
      obtain ⟨v, hv⟩ := hl hlin a b ha hab hb hcut
      refine ⟨v, fun t ht => ?_⟩
      rw [hmid t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hmid a ⟨ha, by linarith⟩, hv t ht]
  exact ⟨⟨q, hadm⟩, rfl, hmid⟩

theorem word_interval (p : Word X linear) : IntervalAdmissible linear p.val := by
  obtain ⟨hc, h0, -, hn, C, hd, hl⟩ := p.2
  refine ⟨hc.continuousOn, h0 0 le_rfl, fun t _ x => hn t x, C, ?_, hl⟩
  intro t ht htC
  obtain ⟨v, hv, hdv⟩ := hd t ht htC
  exact ⟨v, hv, hdv.hasDerivWithinAt⟩

end OMA.X283072

theorem OMA.solution : type_of% @OMA.S_mo_283072.main := by
  intro X _ linear
  refine ⟨@Mon.trivial _ _ (OMA.S_mo_283072.pieceModelsMonoidal X linear), OMA.X283072.wordMonoid, ?_, fun p q => rfl, rfl, ?_, ?_, ?_,
    OMA.X283072.word_ext_iff, OMA.X283072.interval_ext, OMA.X283072.word_interval⟩
  · intro M
    exact ⟨default, trivial, fun g _ => Subsingleton.elim _ _⟩
  · refine ⟨(OMA.X283072.eR X linear).trans (OMA.X283072.phiEquiv X linear), fun p => ?_⟩
    have := OMA.X283072.eR_hom X linear (PresentedMonoid.of _ p)
    exact congrArg (fun z => ((OMA.X283072.phiEquiv X linear) z).val) this
  · intro M f hf0
    have hf : ∀ a b, OMA.S_mo_283072.CutRelation X linear a b →
        FreeMonoid.lift f a = FreeMonoid.lift f b := hf0
    refine ⟨(PresentedMonoid.lift f hf).comp (OMA.X283072.eR X linear).toMonoidHom, ?_, ?_⟩
    · intro p
      have := OMA.X283072.eR_hom X linear (PresentedMonoid.of _ p)
      exact congrArg (PresentedMonoid.lift f hf) this
    · intro k hk
      have h1 : k.comp (OMA.X283072.eR X linear).symm.toMonoidHom = PresentedMonoid.lift f hf := by
        apply PresentedMonoid.ext
        intro p
        have := OMA.X283072.eR_hom X linear (PresentedMonoid.of _ p)
        refine (congrArg (fun z => k ((OMA.X283072.eR X linear).symm z)) this).symm.trans ?_
        refine (congrArg k ((OMA.X283072.eR X linear).symm_apply_apply _)).trans ?_
        exact hk p
      ext y
      rw [← h1]
      exact (congrArg k ((OMA.X283072.eR X linear).symm_apply_apply y)).symm
  · exact ⟨OMA.X283072.jmap, OMA.X283072.jmap_injective, fun x => ⟨rfl, fun t ht => by
      show (max 0 (min 1 t)) • OMA.S_mo_283072.axis x = _
      rw [min_eq_right ht.2, max_eq_right ht.1]⟩⟩

import OMAStatements.S_oeis_a362939

/-!
A nine-piece rectangle dissection of the regular 13-gon.

The geometry was inspired by Gavin Theobald's ten-piece 13-gon
construction (RectangleOpt, www.gavin-theobald.uk), and by
N. J. A. Sloane and G. A. Theobald, On Dissecting Polygons into Rectangles,
arXiv 2309.14866. The quarter-edge split and the stepped partition
allow one fewer piece. No assertion of optimality is needed.
Formal statement from the OMA statements collection. Disproof by @nbtedit.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section
namespace Nine

/- Signed crossings for a horizontal ray. -/

def area2 (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

variable {a b c p : ℂ}

lemma turn (a b c : ℂ) : area2 a b c = area2 b c a := by
  unfold area2
  ring

lemma back (a b c : ℂ) : area2 b a c = -area2 a b c := by
  unfold area2
  ring

lemma cycSum (a b c p : ℂ) :
    area2 b c p + area2 c a p + area2 a b p = area2 a b c := by
  unfold area2
  ring

lemma weights (a b c p : ℂ) :
    area2 b c p * (a.im - p.im) + area2 c a p * (b.im - p.im) +
      area2 a b p * (c.im - p.im) = 0 := by
  unfold area2
  ring

lemma relHt (a b c p : ℂ) :
    area2 c a p * (b.im - a.im) + area2 a b p * (c.im - a.im) =
      area2 a b c * (p.im - a.im) := by
  unfold area2
  ring

def up (p a b : ℂ) : ℤ :=
  if a.im ≤ p.im ∧ p.im < b.im ∧ 0 < area2 a b p then 1 else 0

def ray (p a b : ℂ) : ℤ := up p a b - up p b a

lemma ray_flip (p a b : ℂ) : ray p b a = -ray p a b := by simp [ray]

def wind (p a b c : ℂ) : ℤ := ray p a b + ray p b c + ray p c a

lemma wind_turn (p a b c : ℂ) : wind p a b c = wind p b c a := by
  unfold wind
  abel

lemma wind_rev (p a b c : ℂ) : wind p b a c = -wind p a b c := by
  unfold wind
  simp only [ray]
  abel

def tri (a b c : ℂ) : Set ℂ :=
  {p | 0 ≤ area2 a b p ∧ 0 ≤ area2 b c p ∧ 0 ≤ area2 c a p}

def triOpen (a b c : ℂ) : Set ℂ :=
  {p | 0 < area2 a b p ∧ 0 < area2 b c p ∧ 0 < area2 c a p}

def Counts (p a b c : ℂ) : Prop :=
  (0 ≤ wind p a b c ∧ wind p a b c ≤ 1) ∧
  (0 < wind p a b c → p ∈ tri a b c) ∧
  (p ∈ triOpen a b c → wind p a b c = 1) ∧
  (area2 a b c = 0 → wind p a b c = 0)

lemma Counts.turn (hh : Counts p b c a) : Counts p a b c := by
  unfold Counts tri triOpen at *
  rw [wind_turn, Nine.turn a b c]
  simp only [mem_ofPred_eq] at *
  tauto

lemma count_low (h : 0 ≤ area2 a b c) (ha : a.im ≤ p.im) (hb : p.im < b.im)
    (hc : p.im < c.im) : Counts p a b c := by
  have h1 : a.im < b.im := ha.trans_lt hb
  have h2 : a.im < c.im := ha.trans_lt hc
  have hw : wind p a b c =
      (if 0 < area2 a b p then 1 else 0) - (if area2 c a p < 0 then 1 else 0) := by
    simp [wind, ray, up, ha, hb, hc, not_le.mpr hb, not_le.mpr hc, back c a p,
      sub_eq_add_neg]
  have aux : area2 c a p < 0 → 0 < area2 a b p := by
    intro hp
    by_contra! hq
    have u := mul_neg_of_neg_of_pos hp (sub_pos.mpr h1)
    have v := mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr h2.le)
    linarith only [u, v, relHt a b c p, mul_nonneg h (sub_nonneg.mpr ha)]
  unfold Counts
  rw [hw]
  simp only [tri, triOpen, mem_ofPred_eq]
  by_cases hn : area2 c a p < 0
  · simp [hn, aux hn, not_lt.mpr hn.le]
  have hr : 0 ≤ area2 c a p := le_of_not_gt hn
  by_cases ht : 0 < area2 a b p
  · have hv : 0 < area2 b c p := by
      by_contra! hx
      have t := mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr ha)
      have t' := mul_nonneg hr (sub_nonneg.mpr hb.le)
      linarith only [t,t',mul_pos ht (sub_pos.mpr hc), weights a b c p]
    have hi : 0 < area2 a b c := by linarith only [cycSum a b c p,hr,ht,hv]
    simp [ht,ht.le,hn,hv.le,hr,hi.ne']
  · simp [ht,hn]

lemma count_high (h : 0 ≤ area2 a b c) (ha : p.im < a.im) (hb : b.im ≤ p.im)
    (hc : c.im ≤ p.im) : Counts p a b c := by
  have h1 : b.im < a.im := hb.trans_lt ha
  have h2 : c.im < a.im := hc.trans_lt ha
  have hw : wind p a b c =
      -(if area2 a b p < 0 then 1 else 0) + (if 0 < area2 c a p then 1 else 0) := by
    simp [wind, ray, up, ha, hb, hc, not_le.mpr ha, not_lt.mpr hb, not_lt.mpr hc,
      back a b p]
  have aux : area2 a b p < 0 → 0 < area2 c a p := by
    intro hp
    by_contra! hq
    have u := mul_pos_of_neg_of_neg hp (sub_neg.mpr h2)
    have t := mul_nonneg_of_nonpos_of_nonpos hq (sub_nonpos.mpr h1.le)
    linarith only [u,t,relHt a b c p,mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr ha.le)]
  unfold Counts
  rw [hw]
  simp only [tri, triOpen, mem_ofPred_eq]
  by_cases hn : area2 a b p < 0
  · simp [hn,aux hn,not_lt.mpr hn.le]
  have hr : 0 ≤ area2 a b p := le_of_not_gt hn
  by_cases ht : 0 < area2 c a p
  · have hv : 0 ≤ area2 b c p := by
      by_contra! hx
      have t := mul_neg_of_neg_of_pos hx (sub_pos.mpr ha)
      have t' := mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hc)
      linarith only [t,t',mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hb),
        weights a b c p]
    have hi : 0 < area2 a b c := by linarith only [cycSum a b c p,hr,ht,hv]
    simp [ht,ht.le,hn,hv,hr,hi.ne']
  · simp [ht,hn]

lemma counts (h : 0 ≤ area2 a b c) (p : ℂ) : Counts p a b c := by
  have hb' : 0 ≤ area2 b c a := (turn a b c) ▸ h
  have hc' : 0 ≤ area2 c a b := (turn b c a) ▸ hb'
  rcases le_or_gt a.im p.im with ha|ha <;>
    rcases le_or_gt b.im p.im with hb|hb <;>
    rcases le_or_gt c.im p.im with hc|hc
  · have w : wind p a b c = 0 := by
      simp [wind,ray,up, not_lt.mpr ha,not_lt.mpr hb,not_lt.mpr hc]
    have e : p ∉ triOpen a b c := by
      rintro ⟨x,y,z⟩
      have t := weights a b c p
      have u := mul_nonpos_of_nonneg_of_nonpos x.le (sub_nonpos.mpr hc)
      have s := mul_nonpos_of_nonneg_of_nonpos z.le (sub_nonpos.mpr hb)
      have r := mul_nonpos_of_nonneg_of_nonpos y.le (sub_nonpos.mpr ha)
      have la : a.im = p.im := ha.eq_of_not_lt fun l => by
        linarith only [s, u, t, mul_neg_of_pos_of_neg y (sub_neg.mpr l)]
      have lb : b.im = p.im := hb.eq_of_not_lt fun l => by
        linarith only [r, u, t, mul_neg_of_pos_of_neg z (sub_neg.mpr l)]
      simp [area2, la, lb] at x
    simp [Counts,w,e]
  · exact (count_high hc' hc ha hb).turn.turn
  · exact (count_high hb' hb hc ha).turn
  · exact count_low h ha hb hc
  · exact count_high h ha hb hc
  · exact (count_low hb' hb hc ha).turn
  · exact (count_low hc' hc ha hb).turn.turn
  · have w : wind p a b c = 0 := by
      simp [wind,ray,up, not_le.mpr ha,not_le.mpr hb,not_le.mpr hc]
    have e : p ∉ triOpen a b c := by
      rintro ⟨x,y,z⟩
      linarith only [weights a b c p, mul_pos y (sub_pos.mpr ha),
        mul_pos z (sub_pos.mpr hb), mul_pos x (sub_pos.mpr hc)]
    simp [Counts,w,e]

lemma ray_split (h : area2 a b c = 0) (p : ℂ) :
    ray p a c = ray p a b + ray p b c := by
  have e := (counts h.ge p).2.2.2 h
  unfold wind at e
  rw [ray_flip p a c] at e
  omega

lemma det_aff (a b x y : ℂ) (r s : ℝ) (h : r+s = 1) :
    area2 a b (r • x + s • y) = r * area2 a b x + s * area2 a b y := by
  simp only [area2, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination (a.im * b.re - a.re * b.im) * h

lemma cv_side (a b : ℂ) : Convex ℝ {p : ℂ | 0 ≤ area2 a b p} := by
  intro x hx y hy r s hr hs h
  change 0 ≤ area2 a b (r • x + s • y)
  rw [det_aff a b x y r s h]
  exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)

lemma cv_tri (a b c : ℂ) : Convex ℝ (tri a b c) :=
  (cv_side a b).inter ((cv_side b c).inter (cv_side c a))

lemma tri_cycle (a b c : ℂ) : tri a b c = tri b c a := by
  ext p
  simp only [tri, mem_ofPred_eq]
  tauto

lemma first_tri (h : 0 ≤ area2 a b c) : a ∈ tri a b c := by
  rw [turn] at h
  refine ⟨?_, h, ?_⟩
  · simp [area2]
  · unfold area2
    exact le_of_eq (by ring)

lemma tri_sub {S : Set ℂ} (hs : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (ht : 0 < area2 a b c) : tri a b c ⊆ S := by
  rintro x ⟨hx,hy,hz⟩
  let w : Fin 3 → ℝ := ![area2 b c x / area2 a b c, area2 c a x / area2 a b c,
    area2 a b x / area2 a b c]
  let z : Fin 3 → ℂ := ![a,b,c]
  have hp : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg hy ht.le
    · exact div_nonneg hz ht.le
    · exact div_nonneg hx ht.le
  have ho : ∑ i, w i = 1 := by
    simp only [w, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [← add_div, ← add_div, ← add_assoc, cycSum, div_self ht.ne']
  have hmem : ∀ i ∈ Finset.univ, z i ∈ S := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h := hs.sum_mem hp ho hmem
  have heq : ∑ i, w i • z i = x := by
    simp only [w,z, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] <;> field_simp <;> unfold area2 <;> ring
  rwa [heq] at h

lemma tri_eq (ht : 0 < area2 a b c) : tri a b c = convexHull ℝ ({a,b,c} : Set ℂ) := by
  apply Subset.antisymm
  · exact tri_sub (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ht
  · refine convexHull_min ?_ (cv_tri a b c)
    simp only [insert_subset_iff,singleton_subset_iff]
    refine ⟨first_tri ht.le, ?_, ?_⟩
    · rw [tri_cycle]
      exact first_tri ((turn a b c) ▸ ht.le)
    · rw [tri_cycle,tri_cycle b c a]
      apply first_tri
      rw [turn c a b]
      exact ht.le

lemma wind_out {S : Set ℂ} (hs : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hp : p ∉ S) : wind p a b c = 0 := by
  have aux : ∀ {a b c : ℂ}, a ∈ S → b ∈ S → c ∈ S →
      0 ≤ area2 a b c → wind p a b c = 0 := by
    intro x y z hx hy hz h
    rcases counts h p with ⟨⟨lo,_⟩,cov,_,degen⟩
    rcases h.eq_or_lt with he|he
    · exact degen he.symm
    exact lo.eq_or_lt.elim Eq.symm (fun l => (hp (tri_sub hs hx hy hz he (cov l))).elim)
  rcases le_total 0 (area2 a b c) with h|h
  · exact aux ha hb hc h
  · have e := aux hb ha hc (by rw [back a b c]; exact neg_nonneg.mpr h)
    rwa [wind_rev,neg_eq_zero] at e

/- A certificate is nonnegative everywhere and positive on a dense open
part of the closed set. This avoids a convention for points on cut lines. -/

structure Mark (s : Set ℂ) (f : ℂ → ℤ) : Prop where
  nn : ∀ x, 0 ≤ f x
  inside : ∀ x, 0 < f x → x ∈ s
  dense : s ⊆ closure (interior {x | 0 < f x})

variable {s t : Set ℂ} {f g : ℂ → ℤ}

lemma Mark.sum (h : Mark s f) (i : Mark t g) : Mark (s ∪ t) (fun x => f x + g x) where
  nn x := add_nonneg (h.nn x) (i.nn x)
  inside x hx := by
    rcases lt_or_ge 0 (f x) with hf|hf
    · exact Or.inl (h.inside x hf)
    · exact Or.inr (i.inside x (by omega))
  dense := union_subset
    (h.dense.trans (closure_mono (interior_mono fun x hx => add_pos_of_pos_of_nonneg hx (i.nn x))))
    (i.dense.trans (closure_mono (interior_mono fun x hx => add_pos_of_nonneg_of_pos (h.nn x) hx)))

lemma Mark.alter (h : Mark s f) (e : ∀ p, f p = g p) : Mark s g :=
  funext e ▸ h

lemma Mark.stable (h : Mark s f) (hs : IsClosed s) : closure (interior s) = s :=
  Subset.antisymm (closure_minimal interior_subset hs)
    (h.dense.trans (closure_mono (interior_mono (fun x => h.inside x))))

lemma strict_of_interior (a b : ℂ) (h : ∀ x ∈ s, 0 ≤ area2 a b x)
    (w : ∃ y, 0 < area2 a b y) (hp : p ∈ interior s) : 0 < area2 a b p := by
  obtain ⟨y,hy⟩ := w
  have hc : Continuous (fun r : ℝ => (1 + r) • p + (-r) • y) := by fun_prop
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, (1 + r) • p + (-r) • y ∈ s :=
    (hc.continuousWithinAt : ContinuousWithinAt _ (Ioi (0 : ℝ)) 0).eventually
      (show ∀ᶠ z in 𝓝 ((1 + (0 : ℝ)) • p + (-(0 : ℝ)) • y), z ∈ s by
        simpa using (mem_interior_iff_mem_nhds.mp hp))
  obtain ⟨r,h1,h2⟩ := (hh.and self_mem_nhdsWithin).exists
  have hr : 0 < r := h2
  have ht := h _ h1
  rw [det_aff a b p y (1+r) (-r) (by ring)] at ht
  by_contra! hn
  have v := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1+r by linarith) hn
  linarith only [ht,v,mul_pos hr hy]

lemma cont_det (a b : ℂ) : Continuous (area2 a b) := by
  unfold area2
  fun_prop

lemma open_tri (a b c : ℂ) : IsOpen (triOpen a b c) :=
  (isOpen_lt continuous_const (cont_det a b)).inter
    ((isOpen_lt continuous_const (cont_det b c)).inter (isOpen_lt continuous_const (cont_det c a)))

lemma tri_open_sub (a b c : ℂ) : triOpen a b c ⊆ interior (tri a b c) :=
  interior_maximal (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩) (open_tri a b c)

lemma bary (h : 0 < area2 a b c) :
    (a+b+c)/3 ∈ triOpen a b c := by
  have hit : ∀ x y z : ℂ, 0 < area2 x y z → 0 < area2 x y ((x+y+z)/3) := by
    intro x y z ht
    have ee : area2 x y ((x+y+z)/3) = area2 x y z / 3 := by
      simp [area2]
      ring
    rw [ee]
    positivity
  refine ⟨hit a b c h, ?_, ?_⟩
  · rw [show a+b+c = b+c+a by abel]
    apply hit
    rwa [← turn a b c]
  · rw [show a+b+c = c+a+b by abel]
    apply hit
    rwa [turn c a b]

lemma int_tri (h : 0 < area2 a b c) : (interior (tri a b c)).Nonempty :=
  ⟨_,tri_open_sub a b c (bary h)⟩

lemma triangle_mark (h : 0 < area2 a b c) :
    Mark (tri a b c) (fun p => wind p a b c) := by
  refine ⟨fun p => (counts h.le p).1.1, fun p => (counts h.le p).2.1, ?_⟩
  have hd : tri a b c ⊆ closure (interior (tri a b c)) := by
    rw [(cv_tri a b c).closure_interior_eq_closure_of_nonempty_interior (int_tri h)]
    exact subset_closure
  refine hd.trans (closure_mono (interior_maximal ?_ isOpen_interior))
  intro p hp
  have m : p ∈ triOpen a b c :=
    ⟨strict_of_interior a b (fun _ e => e.1) ⟨c,h⟩ hp,
     strict_of_interior b c (fun _ e => e.2.1) ⟨a,by rwa [← turn a b c]⟩ hp,
     strict_of_interior c a (fun _ e => e.2.2) ⟨b,by rwa [turn c a b]⟩ hp⟩
  change 0 < wind p a b c
  rw [(counts h.le p).2.2.1 m]
  norm_num

lemma Mark.touches {x : ℂ} (m : Mark s f) (h : IsOpen t) (hx : x ∈ s) (ht : x ∈ t) :
    (t ∩ interior {p | 0 < f p}).Nonempty :=
  _root_.mem_closure_iff.mp (m.dense hx) t h ht

open OMA.S_oeis_a362939

lemma fit {n : ℕ} {S : Fin n → Set ℂ} {w : Fin n → ℂ → ℤ}
    (hs : IsClosed s) (m : Mark s f) (hmax : ∀ p, f p ≤ 1)
    (cl : ∀ i, IsClosed (S i)) (stamp : ∀ i, Mark (S i) (w i))
    (h : ∀ p, (∑ i, w i p) = f p) : tiles S s := by
  have leq : ∀ p i, w i p ≤ f p := by
    intro p i
    rw [← h]
    exact Finset.single_le_sum (f := fun j => w j p) (fun j _ => (stamp j).nn p)
      (Finset.mem_univ i)
  constructor
  · apply Subset.antisymm
    · refine iUnion_subset fun i => (stamp i).dense.trans (closure_minimal ?_ hs)
      intro p hp
      exact m.inside p (lt_of_lt_of_le (show p ∈ {x | 0 < w i x} from interior_subset hp) (leq p i))
    · refine m.dense.trans (closure_minimal ?_ (isClosed_iUnion_of_finite cl))
      intro p hp
      have hp' : 0 < f p := show p ∈ {x | 0 < f x} from interior_subset hp
      rw [← h] at hp'
      by_contra he
      have z : ∀ i, w i p = 0 := fun i =>
        le_antisymm (le_of_not_gt fun hi => he (mem_iUnion.mpr
          ⟨i,(stamp i).inside p hi⟩)) ((stamp i).nn p)
      simp [z] at hp'
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨y, ⟨hy,hj'⟩,hu⟩ := (stamp i).touches (isOpen_interior.inter isOpen_interior)
      (interior_subset hi) (show x ∈ interior (S i) ∩ interior (S j) from ⟨hi,hj⟩)
    obtain ⟨p,⟨_,hp⟩,hq⟩ := (stamp j).touches (isOpen_interior.inter isOpen_interior)
      (interior_subset hj') ⟨hj',hu⟩
    have hp' : 0 < w i p := show p ∈ {x | 0 < w i x} from interior_subset hp
    have hq' : 0 < w j p := show p ∈ {x | 0 < w j x} from interior_subset hq
    have b := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({i,j} : Finset (Fin n))) (t := Finset.univ)
      (f := fun k => w k p) (Finset.subset_univ _) (fun k _ _ => (stamp k).nn p)
    rw [Finset.sum_pair ne, h] at b
    have := hmax p
    omega

open scoped ComplexConjugate

structure Motion where
  iso : ℂ ≃ᵢ ℂ
  sg : ℤ
  law : (sg = 1 ∧ ∀ a b p : ℂ, area2 (iso a) (iso b) (iso p) = area2 a b p) ∨
    (sg = -1 ∧ ∀ a b p : ℂ, area2 (iso a) (iso b) (iso p) = -area2 a b p)

def still : Motion := ⟨IsometryEquiv.refl _, 1, Or.inl ⟨rfl,fun _ _ _ => rfl⟩⟩

lemma det_times (r x y z : ℂ) (h : ‖r‖ = 1) :
    area2 (r*x) (r*y) (r*z) = area2 x y z := by
  have h2 : r.re * r.re + r.im * r.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  simp only [area2, Complex.mul_re, Complex.mul_im]
  linear_combination ((y.re-x.re)*(z.im-x.im) - (y.im-x.im)*(z.re-x.re)) * h2

lemma det_add (x y z t : ℂ) : area2 (t+x) (t+y) (t+z) = area2 x y z := by
  simp [area2]

def spin (r t : ℂ) (hr : ‖r‖ = 1) : Motion := by
  have hi : Isometry (fun z : ℂ => t + r*z) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hr, one_mul]
  have hc : Function.Surjective (fun z : ℂ => t + r*z) := by
    intro y
    have hn : r ≠ 0 := by
      intro he
      simp [he] at hr
    exact ⟨(y-t)/r, by simp [mul_div_cancel₀ _ hn]⟩
  refine ⟨⟨Equiv.ofBijective _ ⟨hi.injective,hc⟩, hi⟩,1,Or.inl ⟨rfl,?_⟩⟩
  intro a b p
  change area2 (t+r*a) (t+r*b) (t+r*p) = area2 a b p
  rw [det_add,det_times r a b p hr]

def mirror : ℂ ≃ᵢ ℂ := by
  refine ⟨Complex.conjCLE.toEquiv,Isometry.of_dist_eq ?_⟩
  intro x y
  change dist (conj x) (conj y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]

def reflect (r t : ℂ) (hr : ‖r‖ = 1) : Motion := by
  refine ⟨mirror.trans (spin r t hr).iso,-1,Or.inr ⟨rfl,?_⟩⟩
  intro a b p
  change area2 (t+r*conj a) (t+r*conj b) (t+r*conj p) = -area2 a b p
  rw [det_add,det_times r _ _ _ hr]
  simp [area2]
  ring

abbrev Form := (ℂ → ℂ → ℤ) → ℤ

def Motion.edge (m : Motion) (p a b : ℂ) : ℤ :=
  m.sg * ray p (m.iso a) (m.iso b)

lemma Motion.opposite (m : Motion) (p a b : ℂ) : m.edge p b a = - m.edge p a b := by
  unfold Motion.edge
  rw [ray_flip, mul_neg]

def Stamp (s : Set ℂ) (F : Form) : Prop :=
  ∀ (m : Motion), Mark (m.iso '' s) (fun p => F (m.edge p))

variable {F G : Form}

lemma Stamp.sum (u : Stamp s F) (v : Stamp t G) : Stamp (s ∪ t) (fun e => F e + G e) := by
  intro m
  rw [image_union]
  exact (u m).sum (v m)

lemma Stamp.alter (u : Stamp s F) (h : ∀ m : Motion, ∀ p, F (m.edge p) = G (m.edge p)) :
    Stamp s G := fun m => (u m).alter (h m)

lemma Stamp.basic (u : Stamp s F) : Mark s (fun p => F (ray p)) := by
  have hu := u still
  have h : still.iso '' s = s := image_id _
  rw [h] at hu
  exact hu.alter fun p => by
    rw [show still.edge p = ray p from funext fun a => funext fun b => one_mul _]

lemma triangle_stamp (h : 0 < area2 a b c) :
    Stamp (tri a b c) (fun e => e a b + e b c + e c a) := by
  intro m
  rcases m.law with ⟨hs,hm⟩|⟨hs,hm⟩
  · have eq : m.iso '' tri a b c = tri (m.iso a) (m.iso b) (m.iso c) := by
      apply Set.ext
      intro z
      obtain ⟨x,rfl⟩ := m.iso.surjective z
      rw [m.iso.injective.mem_set_image]
      simp [tri,hm]
    rw [eq]
    apply (triangle_mark (show 0 < area2 (m.iso a) (m.iso b) (m.iso c) by rwa [hm])).alter
    intro p
    simp [wind,Motion.edge,hs]
  · have eq : m.iso '' tri a b c = tri (m.iso b) (m.iso a) (m.iso c) := by
      apply Set.ext
      intro z
      obtain ⟨x,rfl⟩ := m.iso.surjective z
      rw [m.iso.injective.mem_set_image]
      simp only [tri,mem_ofPred_eq,hm,back a b x,back c a x,back b c x,neg_neg]
      tauto
    rw [eq]
    apply (triangle_mark (show 0 < area2 (m.iso b) (m.iso a) (m.iso c) by
      rwa [hm,back,neg_neg])).alter
    intro p
    rw [wind_rev]
    simp [wind,Motion.edge,hs]
    abel

/- Finite unions of convex cells. Adjacent triangles have connected
interior after gluing along the common side. -/

inductive Poly : Set ℂ → Prop
| cell {u : Set ℂ} (hc : IsCompact u) (hv : Convex ℝ u) : Poly u
| glue {u v : Set ℂ} (hs : Poly u) (ht : Poly v) : Poly (u ∪ v)

lemma Poly.compact (h : Poly s) : IsCompact s := by
  induction h with
  | cell hc _ => exact hc
  | glue _ _ i j => exact i.union j

lemma Poly.null (h : Poly s) : volume (frontier s) = 0 := by
  induction h with
  | cell _ hv => exact hv.addHaar_frontier volume
  | @glue u v _ _ i j =>
    exact measure_mono_null ((frontier_union_subset u v).trans
      (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null i j)

structure Region (s : Set ℂ) : Prop where
  poly : Poly s
  conn : IsConnected (interior s)
  reg : closure (interior s) = s

lemma Region.closed (h : Region s) : IsClosed s := h.poly.compact.isClosed

lemma triangle_region (h : 0 < area2 a b c) : Region (tri a b c) := by
  have hc : IsCompact (tri a b c) := by
    rw [tri_eq h]
    exact Set.Finite.isCompact_convexHull ℝ (by simp)
  exact ⟨.cell hc (cv_tri a b c), (cv_tri a b c).interior.isConnected (int_tri h),
    (triangle_mark h).stable hc.isClosed⟩

def Wing (s : Set ℂ) (a b : ℂ) : Prop :=
  ∀ᶠ x in 𝓝 ((a+b)/2), 0 ≤ area2 a b x → x ∈ s

lemma Wing.mono (h : Wing s a b) (ht : s ⊆ t) : Wing t a b :=
  Filter.Eventually.mono h fun _ hx he => ht (hx he)

lemma triangle_wing (h : 0 < area2 a b c) : Wing (tri a b c) a b := by
  have e : area2 b c ((a+b)/2) = area2 a b c / 2 := by simp [area2]; ring
  have d : area2 c a ((a+b)/2) = area2 a b c / 2 := by simp [area2]; ring
  have u := (isOpen_lt continuous_const (cont_det b c)).eventually_mem
    (show (a+b)/2 ∈ {x | 0 < area2 b c x} from lt_of_lt_of_eq (half_pos h) e.symm)
  have v := (isOpen_lt continuous_const (cont_det c a)).eventually_mem
    (show (a+b)/2 ∈ {x | 0 < area2 c a x} from lt_of_lt_of_eq (half_pos h) d.symm)
  exact (u.and v).mono fun _ hx ha => ⟨ha,le_of_lt hx.1,le_of_lt hx.2⟩

lemma Wing.seam (ha : Wing s a b) (hb : Wing t b a) : (a+b)/2 ∈ interior (s ∪ t) := by
  unfold Wing at ha hb
  rw [add_comm b a] at hb
  apply mem_interior_iff_mem_nhds.mpr
  apply (ha.and hb).mono
  intro x hx
  rcases le_total 0 (area2 a b x) with h|h
  · exact Or.inl (hx.1 h)
  · exact Or.inr (hx.2 (by rw [back]; exact neg_nonneg.mpr h))

lemma Wing.mem (ha : Wing s a b) : (a+b)/2 ∈ s :=
  Filter.Eventually.self_of_nhds ha (by
    have h : area2 a b ((a+b)/2) = 0 := by simp [area2]; ring
    exact h.ge)

lemma Region.bridge (u : Region s) (v : Region t) (ha : Wing s a b) (hb : Wing t b a) :
    Region (s ∪ t) := by
  let x := (a+b)/2
  have xs : x ∈ s := ha.mem
  have xt : x ∈ t := by simpa [x, add_comm b a] using hb.mem
  have xi : x ∈ interior (s ∪ t) := ha.seam hb
  have hsi : interior s ⊆ interior (s ∪ t) := interior_mono subset_union_left
  have hti : interior t ⊆ interior (s ∪ t) := interior_mono subset_union_right
  have e : closure (interior s ∪ interior t) = s ∪ t := by rw [closure_union,u.reg,v.reg]
  have f : s ∪ t ⊆ closure (interior (s ∪ t)) :=
    e.ge.trans (closure_mono (union_subset hsi hti))
  refine ⟨.glue u.poly v.poly,⟨⟨x,xi⟩,?_⟩,
    Subset.antisymm (closure_minimal interior_subset (u.closed.union v.closed)) f⟩
  have cs : IsPreconnected (insert x (interior s)) :=
    u.conn.isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset (u.reg.symm ▸ xs) subset_closure)
  have ct : IsPreconnected (insert x (interior t)) :=
    v.conn.isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset (v.reg.symm ▸ xt) subset_closure)
  refine (IsPreconnected.union x (mem_insert _ _) (mem_insert _ _) cs ct).subset_closure
    (union_subset (insert_subset xi hsi) (insert_subset xi hti)) ?_
  refine interior_subset.trans ?_
  conv_lhs => rw [← e]
  exact closure_mono (union_subset_union (subset_insert _ _) (subset_insert _ _))

/- A chain from a to b is a single edge, or a triangulated part with
a closing edge from b to a. -/

def Solid (a b : ℂ) (F : Form) : Prop :=
  ∃ u, Region u ∧ Wing u b a ∧ Stamp u (fun e => F e + e b a)

def Chain (a b : ℂ) (F : Form) : Prop :=
  F = (fun e => e a b) ∨ Solid a b F

lemma Chain.edge (a b : ℂ) : Chain a b (fun e => e a b) := Or.inl rfl

lemma Solid.part (h : Solid a b F) : Chain a b F := Or.inr h

lemma attach (u : Region s) (wa : Wing s a b) (v : Stamp s (fun e => G e + e a b))
    (l : Chain a b F) : ∃ t, Region t ∧ s ⊆ t ∧ Stamp t (fun e => G e + F e) := by
  rcases l with rfl|⟨t,ht,hw,hf⟩
  · exact ⟨s,u,Subset.rfl,v⟩
  refine ⟨s ∪ t,u.bridge ht wa hw,subset_union_left, (v.sum hf).alter ?_⟩
  intro m p
  rw [m.opposite p a b]
  abel

lemma join (h : 0 < area2 a b c) (l : Chain a b F) (r : Chain b c G) :
    Solid a c (fun e => F e + G e) := by
  have wb : Wing (tri a b c) b c := by
    rw [tri_cycle a b c]
    exact triangle_wing (by rwa [← turn a b c])
  have wc : Wing (tri a b c) c a := by
    rw [← tri_cycle c a b]
    exact triangle_wing (by rwa [turn c a b])
  obtain ⟨s,hs,hsub,hF⟩ := attach (G := fun e => e b c + e c a)
    (triangle_region h) (triangle_wing h) ((triangle_stamp h).alter (by intros; abel)) l
  obtain ⟨t,ht,hsub',hG⟩ := attach (G := fun e => F e + e c a)
    hs (wb.mono hsub) (hF.alter (by intros; abel)) r
  exact ⟨t,ht,wc.mono (hsub.trans hsub'),hG.alter (by intros; exact add_right_comm _ _ _)⟩

/- A compact convex subset of the plane with empty interior is a
segment (possibly a single point). -/

lemma collinear_on_empty (hv : Convex ℝ s) (he : interior s = ∅)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : area2 a b c = 0 := by
  have hn : ∀ {x y z : ℂ}, x ∈ s → y ∈ s → z ∈ s → ¬ 0 < area2 x y z := by
    intro x y z hx hy hz h
    have hf := (int_tri h).mono (interior_mono (tri_sub hv hx hy hz h))
    exact hf.ne_empty he
  exact le_antisymm (not_lt.mp (hn ha hb hc))
    (neg_nonpos.mp (by rw [← back]; exact not_lt.mp (hn hb ha hc)))

lemma collinear_parameter (hab : a ≠ b) (h : area2 a b c = 0) :
    ∃ t : ℝ, c = a + t • (b-a) := by
  let d := (c-a)/(b-a)
  have h0 : d.im = 0 := by
    unfold d
    rw [Complex.div_im]
    simp only [Complex.sub_re,Complex.sub_im]
    unfold area2 at h
    rw [← sub_div,show (c.im-a.im)*(b.re-a.re) - (c.re-a.re)*(b.im-a.im) = 0 by
      linear_combination h, zero_div]
  refine ⟨d.re,?_⟩
  rw [Complex.real_smul, show (d.re : ℂ) = d by apply Complex.ext <;> simp [h0]]
  unfold d
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm),add_sub_cancel]

lemma on_span (hab : a ≠ b) (h : area2 a b c = 0)
    (hl : dist c a ≤ dist b a) (hr : dist c b ≤ dist b a) : c ∈ segment ℝ a b := by
  obtain ⟨t,rfl⟩ := collinear_parameter hab h
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hl
  rw [dist_eq_norm,dist_eq_norm, show a + t • (b-a) - b = (t-1) • (b-a) by
    rw [sub_smul,one_smul]; abel, norm_smul,Real.norm_eq_abs] at hr
  have h₁ := (mul_le_iff_le_one_left hn).mp hl
  have h₂ := (mul_le_iff_le_one_left hn).mp hr
  rw [segment_eq_image']
  exact ⟨t, ⟨by linarith [(abs_le.mp h₂).1], (abs_le.mp h₁).2⟩,rfl⟩

abbrev Arc := C(unitInterval, ℂ)

def traces (A : Set Arc) := ⋃ u ∈ A, Set.range u

def Lined (s : Set ℂ) : Prop :=
  ∃ (A : Set Arc) (e : Set ℂ), A.Finite ∧ e.Finite ∧
    (∀ u ∈ A, Function.Injective u ∧ Set.range u ⊆ s) ∧ s ⊆ traces A ∪ e

lemma dots (hs : s.Finite) : Lined s :=
  ⟨∅,s,finite_empty,hs,fun _ h => h.elim,subset_union_right⟩

lemma thin (hk : IsCompact s) (hv : Convex ℝ s) (he : interior s = ∅) : Lined s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact dots finite_empty
  obtain ⟨⟨b,a⟩,⟨hb,ha⟩,hm⟩ := (hk.prod hk).exists_isMaxOn (hs.prod hs)
    (continuous_fst.dist continuous_snd).continuousOn
  have h₁ : ∀ c ∈ s, dist c a ≤ dist b a := fun c hc => isMaxOn_iff.mp hm (c,a) ⟨hc,ha⟩
  have h₂ : ∀ c ∈ s, dist c b ≤ dist b a := fun c hc => isMaxOn_iff.mp hm (c,b) ⟨hc,hb⟩
  by_cases hab : a = b
  · subst b
    apply dots
    exact (finite_singleton a).subset fun c hc =>
      mem_singleton_iff.mpr (dist_le_zero.mp (by simpa using h₁ c hc))
  let u : Arc := (Path.segment a b).toContinuousMap
  have hu : range u = segment ℝ a b := Path.range_segment a b
  refine ⟨{u},∅,finite_singleton _,finite_empty,?_,?_⟩
  · rintro v (rfl : v = u)
    constructor
    · intro x y e
      exact Subtype.ext (AffineMap.lineMap_injective ℝ hab e)
    · rw [hu]
      exact hv.segment_subset ha hb
  · simp [traces,hu]
    exact fun c hc => on_span hab (collinear_on_empty hv he ha hb hc) (h₁ c hc) (h₂ c hc)

lemma trace_mono {A B : Set Arc} (h : A ⊆ B) : traces A ⊆ traces B :=
  iUnion₂_mono' fun u hu => ⟨u,h hu,Subset.rfl⟩

lemma Lined.union (u : Lined s) (v : Lined t) : Lined (s ∪ t) := by
  obtain ⟨A,e,hA,he,ha,hs⟩ := u
  obtain ⟨B,d,hB,hd,hb,ht⟩ := v
  refine ⟨A ∪ B,e ∪ d,hA.union hB,he.union hd,?_,union_subset ?_ ?_⟩
  · rintro x (hx|hx)
    · exact ⟨(ha x hx).1,(ha x hx).2.trans subset_union_left⟩
    · exact ⟨(hb x hx).1,(hb x hx).2.trans subset_union_right⟩
  · exact hs.trans (union_subset_union (trace_mono subset_union_left) subset_union_left)
  · exact ht.trans (union_subset_union (trace_mono subset_union_right) subset_union_right)

lemma Lined.all {ι : Type} [Finite ι] (S : ι → Set ℂ) (hs : ∀ i, Lined (S i)) :
    Lined (⋃ i, S i) := by
  have hh : ∀ F : Set ι, F.Finite → Lined (⋃ i ∈ F, S i) := by
    intro F h
    induction F, h using Set.Finite.induction_on with
    | empty => simpa using (dots (finite_empty : (∅ : Set ℂ).Finite))
    | @insert i F _ _ h => simpa using (hs i).union h
  simpa using hh univ finite_univ

lemma Poly.inter (hs : Poly s) (ht : Poly t) : Poly (s ∩ t) := by
  induction hs with
  | cell ck cv =>
    induction ht with
    | cell dk dv => exact .cell (ck.inter_right dk.isClosed) (cv.inter dv)
    | glue _ _ hi hj => rw [inter_union_distrib_left]; exact .glue hi hj
  | glue _ _ hi hj => rw [union_inter_distrib_right]; exact .glue hi hj

lemma Poly.lined (hs : Poly s) (he : interior s = ∅) : Lined s := by
  induction hs with
  | cell ck cv => exact thin ck cv he
  | glue _ _ hi hj =>
    exact (hi (eq_empty_of_subset_empty ((interior_mono subset_union_left).trans he.le))).union
      (hj (eq_empty_of_subset_empty ((interior_mono subset_union_right).trans he.le)))

lemma closed_traces {A : Set Arc} (hA : A.Finite) : IsClosed (traces A) :=
  hA.isClosed_biUnion (fun u _ => (isCompact_range u.continuous).isClosed)

lemma Region.radius (hs : Region s) (hx : p ∈ s) : ∃ r : ℝ, 0 < r ∧
    ∀ d ∈ Ioo 0 r, (sphere p d ∩ s).Nonempty := by
  have ho : ¬ interior s ⊆ {p} := by
    intro h
    have h0 := interior_maximal h isOpen_interior
    rw [interior_singleton] at h0
    exact hs.conn.nonempty.ne_empty (eq_empty_of_subset_empty h0)
  obtain ⟨y,hy,hne⟩ := Set.not_subset.mp ho
  have hc : IsPreconnected s := hs.reg ▸ hs.conn.isPreconnected.closure
  refine ⟨dist y p,dist_pos.mpr (show y ≠ p from hne),?_⟩
  intro d hd
  obtain ⟨z,hz,he⟩ := hc.intermediate_value hx (interior_subset hy)
    (continuous_id.dist (continuous_const (y := p))).continuousOn
    (show d ∈ Icc (dist p p) (dist y p) from ⟨by rw [dist_self];exact hd.1.le,hd.2.le⟩)
  exact ⟨z,mem_sphere.mpr he,hz⟩

variable {n : ℕ} {S : Fin n → Set ℂ}

def others (S : Fin n → Set ℂ) (i : Fin n) : Set ℂ :=
  ⋃ j ∈ ({i}ᶜ : Set (Fin n)), S j

lemma mem_others {i : Fin n} : p ∈ others S i ↔ ∃ j, j ≠ i ∧ p ∈ S j :=
  by simp [others]

lemma closed_others (hs : ∀ i, Region (S i)) (i : Fin n) : IsClosed (others S i) :=
  (Set.toFinite _).isClosed_biUnion (fun j _ => (hs j).closed)

lemma split_tiles (h : tiles S s) (i : Fin n) : s = S i ∪ others S i := by
  apply Set.ext
  intro x
  rw [← h.1,mem_iUnion,mem_union,mem_others]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hh : j = i
    · exact Or.inl (hh ▸ hj)
    · exact Or.inr ⟨j,hh,hj⟩
  · rintro (hi|⟨j,_,hj⟩)
    · exact ⟨i,hi⟩
    · exact ⟨j,hj⟩

def seams (S : Fin n → Set ℂ) := ⋃ i, S i ∩ others S i

lemma seam_member {i j : Fin n} (h : j ≠ i) (hi : p ∈ S i) (hj : p ∈ S j) :
    p ∈ seams S := mem_iUnion.mpr ⟨i,hi,mem_others.mpr ⟨j,h,hj⟩⟩

lemma seam_lined (hs : ∀ i, Region (S i)) (h : tiles S s) : Lined (seams S) := by
  apply Lined.all
  intro i
  have he : S i ∩ others S i = ⋃ j : {j // j ≠ i}, S i ∩ S j := by
    apply Set.ext
    intro p
    rw [mem_inter_iff, mem_others,mem_iUnion]
    constructor
    · rintro ⟨hp,j,hj,hpj⟩
      exact ⟨⟨j,hj⟩,hp,hpj⟩
    · rintro ⟨j,hp,hpj⟩
      exact ⟨hp,j,j.property,hpj⟩
  rw [he]
  apply Lined.all
  intro j
  apply ((hs i).poly.inter (hs j).poly).lined
  rw [interior_inter]
  exact disjoint_iff_inter_eq_empty.mp (h.2 j.property.symm)

lemma seam_subset (h : tiles S s) : seams S ⊆ s := by
  rintro x hx
  obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
  exact h.1 ▸ mem_iUnion.mpr ⟨i,hi⟩

lemma seam_away (hs : ∀ i, Region (S i)) (h : tiles S s)
    (i : Fin n) (hx : p ∈ interior (S i)) : p ∉ seams S := by
  intro hp
  have uniq : ∀ j, p ∈ S j → j = i := by
    intro j hj
    by_contra ne
    have hd := (h.2 (Ne.symm ne)).closure_right isOpen_interior
    rw [(hs j).reg] at hd
    exact Set.disjoint_left.mp hd hx hj
  obtain ⟨j,hj,h'⟩ := mem_iUnion.mp hp
  obtain ⟨k,hk,hk'⟩ := mem_others.mp h'
  exact hk ((uniq k hk').trans (uniq j hj).symm)

/- Inside the figure every seam point is reached by a nondegenerate
segment. A small circle meets both pieces and is connected. -/
lemma seam_closure (hs : ∀ i, Region (S i)) (h : tiles S s)
    {e : Set ℂ} (he : e.Finite) (ht : IsClosed t) (hc : seams S ⊆ t ∪ e)
    (hp : p ∈ interior s) (hm : p ∈ seams S) : p ∈ t := by
  by_contra hpt
  obtain ⟨i,hi,hoth⟩ := mem_iUnion.mp hm
  obtain ⟨j,hj,hpj⟩ := mem_others.mp hoth
  obtain ⟨ri,hi0,hri⟩ := (hs i).radius hi
  obtain ⟨rj,hj0,hrj⟩ := (hs j).radius hpj
  obtain ⟨R,hR,hball⟩ := isOpen_iff.mp (isOpen_interior.sdiff ht) p
    (show p ∈ interior s \ t from ⟨hp,hpt⟩)
  obtain ⟨r,⟨hr,hlt⟩,hne⟩ :=
    (Set.Ioo_infinite (lt_min hR (lt_min hi0 hj0))).exists_notMem_finite
      (he.image (fun x => dist x p))
  have cc : IsPreconnected (sphere p r) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) p hr.le).isPreconnected
  have sb : sphere p r ⊆ interior s \ t :=
    (sphere_subset_ball (lt_min_iff.mp hlt).1).trans hball
  have hd : sphere p r ∩ (S i ∩ others S i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hx'⟩
    rcases hc (mem_iUnion.mpr ⟨i,hx'⟩) with ht'|he'
    · exact (sb hx).2 ht'
    · exact hne ⟨x,he',mem_sphere.mp hx⟩
  have cov : sphere p r ⊆ S i ∪ others S i := by
    rw [← split_tiles h]
    exact (sb.trans sdiff_subset).trans interior_subset
  have lt' := lt_min_iff.mp (lt_min_iff.mp hlt).2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp cc (S i) (others S i)
      (hs i).closed (closed_others hs i) cov hd with ha|ha
  · obtain ⟨x,hx,hx'⟩ := hrj r ⟨hr,lt'.2⟩
    exact (Set.disjoint_iff_inter_eq_empty.mpr hd).le_bot
      ⟨hx,ha hx,mem_others.mpr ⟨j,hj,hx'⟩⟩
  · obtain ⟨x,hx,hx'⟩ := hri r ⟨hr,lt'.1⟩
    exact (Set.disjoint_iff_inter_eq_empty.mpr hd).le_bot ⟨hx,hx',ha hx⟩

lemma after_cut (hs : ∀ i, Region (S i)) (h : tiles S s)
    {e : Set ℂ} (he : e.Finite) (ht : IsClosed t)
    (hc : seams S ⊆ t ∪ e) (hl : t ⊆ seams S) :
    interior s \ t = ⋃ i, interior (S i) := by
  apply Set.ext
  intro x
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx,hn⟩
    have h0 : x ∉ seams S := fun a => hn (seam_closure hs h he ht hc hx a)
    have ha : x ∈ ⋃ i, S i := h.1.symm ▸ interior_subset hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    have ho : x ∉ others S i := fun b => h0 (mem_iUnion.mpr ⟨i,hi,b⟩)
    refine ⟨i,interior_maximal (s := S i) ?_
      (isOpen_interior.sdiff (closed_others hs i)) ⟨hx,ho⟩⟩
    intro y hy
    have hy' := interior_subset hy.1
    rw [split_tiles h i] at hy'
    exact hy'.resolve_right hy.2
  · rintro ⟨i,hi⟩
    have hi' : S i ⊆ s := (subset_iUnion S i).trans h.1.le
    exact ⟨interior_mono hi' hi,fun b => seam_away hs h i hi (hl b)⟩

lemma pieces_are_components (hs : ∀ i, Region (S i)) (h : tiles S s) (i : Fin n) :
    ∃ x ∈ ⋃ j, interior (S j), S i = closure (connectedComponentIn (⋃ j, interior (S j)) x) := by
  let J := fun j => interior (S j)
  obtain ⟨x,hx⟩ := (hs i).conn.nonempty
  have hx' := (subset_iUnion J i) hx
  refine ⟨x,hx',?_⟩
  have ho : IsOpen (others J i) := isOpen_biUnion (fun _ _ => isOpen_interior)
  have hd : Disjoint (J i) (others J i) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨j,hj,hj'⟩ := mem_others.mp hy'
    exact Set.disjoint_left.mp (h.2 hj.symm) hy hj'
  have hc : (⋃ j, J j) ⊆ J i ∪ others J i := by
    apply iUnion_subset
    intro j y hy
    by_cases he : j = i
    · exact Or.inl (he ▸ hy)
    · exact Or.inr (mem_others.mpr ⟨j,he,hy⟩)
  have he : connectedComponentIn (⋃ j, J j) x = interior (S i) := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
        isOpen_interior ho hd ((connectedComponentIn_subset _ _).trans hc)
        ⟨x,mem_connectedComponentIn hx',hx⟩
    · exact (hs i).conn.isPreconnected.subset_connectedComponentIn hx (subset_iUnion J i)
  exact (hs i).reg.symm.trans (congrArg closure he.symm)

lemma cuts (hs : ∀ i, Region (S i)) (h : tiles S s) : cutAlongArcs s S := by
  obtain ⟨A,e,hA,he,ha,hc⟩ := seam_lined hs h
  let _ := hA.fintype
  let k := Fintype.card A
  let eq : Fin k ≃ A := (Fintype.equivFin A).symm
  let arcs : Fin k → Arc := fun i => (eq i).val
  refine ⟨k,arcs,fun i => ⟨(ha _ (eq i).property).1,
    (ha _ (eq i).property).2.trans (seam_subset h)⟩,?_⟩
  have ht : (⋃ i, range (arcs i)) = traces A := by
    apply Subset.antisymm
    · exact iUnion_subset fun i x hx => mem_iUnion₂.mpr ⟨(eq i).val,(eq i).property,hx⟩
    · refine iUnion₂_subset fun u hu => ?_
      obtain ⟨i,hi⟩ := eq.surjective ⟨u,hu⟩
      exact (show range u = range (arcs i) by simp [arcs,hi]).le.trans
        (subset_iUnion (fun j => range (arcs j)) i)
  have hl : traces A ⊆ seams S := iUnion₂_subset fun u hu => (ha u hu).2
  have hr := after_cut hs h he (closed_traces hA) hc hl
  dsimp only
  rw [ht,hr]
  exact pieces_are_components hs h

/- The volume calculation uses the same isometry argument as the proof
for OEIS A362938 by @nbtedit. -/
lemma move_area (g : ℂ ≃ᵢ ℂ) (A : Set ℂ) :
    volume (g '' A) = volume A := by
  have h : MeasurePreserving g volume volume := by
    have H := (measurePreserving_add_right volume (g 0)).comp
      g.toRealLinearIsometryEquiv.measurePreserving
    simpa [Function.comp_def] using H
  rw [← h.measure_preimage_emb g.toHomeomorph.measurableEmbedding, g.injective.preimage_image]

lemma tile_sum (hs : ∀ i, IsClosed (S i)) (hn : ∀ i, volume (frontier (S i)) = 0)
    (h : tiles S s) : volume s = ∑' i, volume (S i) := by
  rw [← h.1]
  refine measure_iUnion₀ ?_ (fun i => (hs i).measurableSet.nullMeasurableSet)
  intro i j ne
  apply measure_mono_null _ (measure_union_null (hn i) (hn j))
  rintro x ⟨hi,hj⟩
  rw [(hs i).frontier_eq,(hs j).frontier_eq]
  by_cases hx : x ∈ interior (S i)
  · exact Or.inr ⟨hj,Set.disjoint_left.mp (h.2 ne) hx⟩
  · exact Or.inl ⟨hi,hx⟩

lemma moved_closed {A : Set ℂ} (h : Region A) (m : ℂ ≃ᵢ ℂ) : IsClosed (m '' A) :=
  (h.poly.compact.image m.continuous).isClosed

lemma tile_area (hs : ∀ i, Region (S i)) (m : Fin n → ℂ ≃ᵢ ℂ) (u : tiles S s)
    (v : tiles (fun i => (m i) '' S i) t) : volume t = volume s := by
  have h : ∀ i, volume (frontier ((m i) '' S i)) = 0 := by
    intro i
    have he : (m i) '' frontier (S i) = frontier ((m i) '' S i) :=
      (m i).toHomeomorph.image_frontier _
    rw [← he,move_area,(hs i).poly.null]
  rw [tile_sum (fun i => moved_closed (hs i) (m i)) h v,
    tile_sum (fun i => (hs i).closed) (fun i => (hs i).poly.null) u]
  exact tsum_congr fun i => move_area _ _

structure Frame (s : Set ℂ) (F : Form) : Prop where
  closed : IsClosed s
  mark : Mark s (fun p => F (ray p))
  bound : ∀ p, F (ray p) ≤ 1

lemma move_tiles (h : tiles S s) (e : ℂ ≃ᵢ ℂ) :
    tiles (fun i => e '' S i) (e '' s) := by
  constructor
  · rw [← image_iUnion,h.1]
  intro i j ne
  have eq : ∀ t : Set ℂ, e '' interior t = interior (e '' t) := e.toHomeomorph.image_interior
  rw [← eq,← eq]
  exact (Set.disjoint_image_iff e.injective).mpr (h.2 ne)

def box (a : ℂ) (w h : ℝ) :=
  {z : ℂ | z.re - a.re ∈ Icc 0 w ∧ z.im - a.im ∈ Icc 0 h}

lemma dissection {k : ℕ} {a : ℂ} {w h : ℝ} {P : Fin n → Form} (m : Fin n → Motion)
    (hw : 0 < w) (hh : 0 < h)
    (u : Frame (regularPolygon k) F) (v : Frame (box a w h) G)
    (hp : ∀ i, ∃ s, Region s ∧ Stamp s (P i))
    (hu : ∀ p, (∑ i, P i (ray p)) = F (ray p))
    (hv : ∀ p, (∑ i, P i ((m i).edge p)) = G (ray p)) :
    attainable k n := by
  choose S hs hf using hp
  have ta : tiles S (regularPolygon k) :=
    fit u.closed u.mark u.bound (fun i => (hs i).closed) (fun i => (hf i).basic) hu
  have tb : tiles (fun i => (m i).iso '' S i) (box a w h) :=
    fit v.closed v.mark v.bound (fun i => moved_closed (hs i) _)
      (fun i => hf i (m i)) hv
  let e := (spin 1 (-a) (by simp)).iso
  let M := fun i => (m i).iso.trans e
  let rect := {z : ℂ | z.re ∈ Icc 0 w ∧ z.im ∈ Icc 0 h}
  have he : e '' box a w h = rect := by
    apply Set.ext
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    change z ∈ box a w h ↔ -a + 1*z ∈ rect
    simp [rect,box,sub_eq_neg_add]
  have tc : tiles (fun i => M i '' S i) rect := by
    have b := move_tiles tb e
    simp only [image_image,he] at b
    exact b
  exact ⟨S,M,w,h,hw,hh,tile_area hs M ta tc,cuts hs ta,ta,tc⟩

/- Count a convex polygon by splitting its boundary into two chains
monotone in height. Horizontal edges are allowed in either chain. -/

def step (p a : ℂ) : ℤ := if p.im < a.im then 1 else 0

def cap (rising : Bool) (p a b : ℂ) : ℤ :=
  if rising then step p b - step p a else 0

structure Side (s : Set ℂ) (a b : ℂ) : Prop where
  first : a ∈ s
  last : b ∈ s
  support : ∀ p ∈ s, 0 ≤ area2 a b p
  strict : ∃ p, 0 < area2 a b p

structure Along (rising : Bool) (s : Set ℂ) (a b : ℂ) (F : Form) : Prop where
  first : a ∈ s
  last : b ∈ s
  major : ∀ p, F (ray p) ≤ cap rising p a b
  inside : ∀ p ∈ s, 0 ≤ F (ray p)
  full : ∀ p ∈ interior s, F (ray p) = cap rising p a b
  outside : ∀ p ∉ s, F (ray p) = ray p a b

lemma Side.upward (h : Side s a b) (hy : a.im ≤ b.im) :
    Along true s a b (fun e => e a b) := by
  have eq : ∀ p, ray p a b = up p a b := by
    intro p
    unfold ray
    rw [show up p b a = 0 by
      unfold up
      exact if_neg (fun hh => (hy.trans hh.1).not_gt hh.2.1),sub_zero]
  refine ⟨h.first,h.last,?_,?_,?_,fun _ _ => rfl⟩
  · intro p
    rw [eq]
    simp only [up,cap,step,if_true]
    split_ifs <;> grind
  · intro p _
    rw [eq]
    unfold up
    split <;> norm_num
  · intro p hp
    have hh := strict_of_interior a b h.support h.strict hp
    rw [eq]
    simp only [up,cap,step,if_true,hh,and_true]
    split_ifs <;> grind

lemma Side.downward (h : Side s a b) (hy : b.im ≤ a.im) :
    Along false s a b (fun e => e a b) := by
  have hz : ∀ p, up p a b = 0 := fun p =>
    if_neg fun hw => (hy.trans hw.1).not_gt hw.2.1
  have z : ∀ p ∈ s, ray p a b = 0 := by
    intro p hp
    have hn : ¬ 0 < area2 b a p := by rw [back]; exact not_lt.mpr (neg_nonpos.mpr (h.support p hp))
    rw [ray,hz]
    simp [up,hn]
  refine ⟨h.first,h.last,?_,fun p hp => (z p hp).ge,
    fun p hp => z p (interior_subset hp),fun _ _ => rfl⟩
  intro p
  rw [ray,hz]
  change 0 - up p b a ≤ 0
  unfold up
  split <;> norm_num

lemma Along.thenSide {r : Bool} (hs : Convex ℝ s) (h : Along r s a b F) (k : Along r s b c G) :
    Along r s a c (fun e => F e + G e) := by
  have cc : ∀ p, cap r p a b + cap r p b c = cap r p a c := by
    intro p
    cases r <;> simp [cap]
  refine ⟨h.first,k.last,fun p => (add_le_add (h.major p) (k.major p)).trans (cc p).le,
    fun p hp => add_nonneg (h.inside p hp) (k.inside p hp),?_,?_⟩
  · intro p hp
    rw [h.full p hp,k.full p hp,cc]
  · intro p hp
    have v := wind_out hs h.first h.last k.last hp
    rw [wind,ray_flip p a c] at v
    rw [h.outside p hp,k.outside p hp]
    omega

lemma Frame.alter (v : Frame s F) (h : ∀ p, F (ray p) = G (ray p)) :
    Frame s G :=
  ⟨v.closed,v.mark.alter h,fun p => (h p).ge.trans (v.bound p)⟩

lemma close_chains (hs : IsClosed s) (cv : Convex ℝ s) (hn : (interior s).Nonempty)
    (upward : Along true s a b F) (downward : Along false s b a G)
    (hab : a.im < b.im) (hy : ∀ p ∈ s, a.im ≤ p.im ∧ p.im ≤ b.im) :
    Frame s (fun e => F e + G e) := by
  have out : ∀ p ∉ s, F (ray p) + G (ray p) = 0 := by
    intro p hp
    rw [upward.outside p hp,downward.outside p hp,ray_flip p a b,add_neg_cancel]
  refine ⟨hs,⟨?_,?_,?_⟩,?_⟩
  · intro p
    by_cases hp : p ∈ s
    · exact add_nonneg (upward.inside p hp) (downward.inside p hp)
    · exact (out p hp).ge
  · intro p hp
    by_contra h
    exact (out p h).not_gt hp
  · have d1 : ∀ p, area2 a (a+1) p = p.im - a.im := by intro p; simp [area2]
    have d2 : ∀ p, area2 b (b-1) p = b.im - p.im := by
      intro p
      simp [area2]
    have e : s ⊆ closure (interior s) := by
      rw [cv.closure_interior_eq_closure_of_nonempty_interior hn]
      exact subset_closure
    refine e.trans (closure_mono (interior_maximal ?_ isOpen_interior))
    intro p hp
    have l := strict_of_interior a (a+1) (fun p hi => by
      rw [d1]; exact sub_nonneg.mpr (hy p hi).1) ⟨b,by rw [d1];exact sub_pos.mpr hab⟩ hp
    have r := strict_of_interior b (b-1) (fun p hi => by
      rw [d2]; exact sub_nonneg.mpr (hy p hi).2) ⟨a,by rw [d2];exact sub_pos.mpr hab⟩ hp
    rw [d1,sub_pos] at l
    rw [d2,sub_pos] at r
    change 0 < F (ray p) + G (ray p)
    rw [upward.full p hp,downward.full p hp]
    simp [cap,step,r,l.not_gt]
  · intro p
    apply (add_le_add (upward.major p) (downward.major p)).trans
    simp only [cap,step,if_true,Bool.false_eq_true,if_false]
    split_ifs <;> norm_num

lemma box_closed (a : ℂ) (w h : ℝ) : IsClosed (box a w h) :=
  (isClosed_Icc.preimage (show Continuous (fun z : ℂ => z.re - a.re) from
    Complex.continuous_re.sub continuous_const)).inter
  (isClosed_Icc.preimage (show Continuous (fun z : ℂ => z.im - a.im) from
    Complex.continuous_im.sub continuous_const))

lemma box_convex (a : ℂ) (w h : ℝ) : Convex ℝ (box a w h) := by
  intro x hx y hy r u hr hu e
  have hm : ∀ {x y l d : ℝ}, x-l ∈ Icc 0 d → y-l ∈ Icc 0 d → r*x + u*y - l ∈ Icc 0 d := by
    intro i j l d hi hj
    rw [show r*i + u*j - l = r*(i-l) + u*(j-l) by linear_combination l*e]
    exact convex_Icc (0 : ℝ) d hi hj hr hu e
  unfold box
  simp only [mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  exact ⟨hm hx.1 hy.1,hm hx.2 hy.2⟩

lemma box_frame {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {d : ℂ}
    (eb : b = a + w) (ec : c = d + w) (ed : d = a + h * Complex.I) :
    Frame (box a w h) (fun e => e a b + e b c + e c d + e d a) := by
  have rb : b.re = a.re + w := by simp [eb]
  have ib : b.im = a.im := by simp [eb]
  have rc : c.re = a.re + w := by simp [ec,ed]
  have ic : c.im = a.im + h := by simp [ec,ed]
  have rd : d.re = a.re := by simp [ed]
  have id' : d.im = a.im + h := by simp [ed]
  have ha : a ∈ box a w h := by simp [box, hw.le, hh.le]
  have hb : b ∈ box a w h := by simp [box,rb,ib,hw.le,hh.le,add_comm]
  have hc : c ∈ box a w h := by simp [box,rc,ic,hw.le,hh.le,add_comm]
  have hd : d ∈ box a w h := by simp [box,rd,id',hw.le,hh.le,add_comm]
  have e1 : ∀ p, area2 a b p = w * (p.im - a.im) := by intro p; simp [area2,rb,ib]
  have e2 : ∀ p, area2 b c p = h * (w - (p.re - a.re)) := by
    intro p
    simp [area2,rb,ib,rc,ic]
    ring
  have e3 : ∀ p, area2 c d p = w * (h - (p.im - a.im)) := by
    intro p
    simp [area2,rc,ic,rd,id']
    ring
  have e4 : ∀ p, area2 d a p = h * (p.re - a.re) := by intro p; simp [area2,rd,id']
  have h1 : 0 < area2 a b c := by simp [e1,ic,mul_pos hw hh]
  have s1 : Side (box a w h) a b := ⟨ha,hb,fun p hp =>
    by rw [e1];exact mul_nonneg hw.le hp.2.1,⟨c,h1⟩⟩
  have s2 : Side (box a w h) b c := ⟨hb,hc,fun p hp =>
    by rw [e2];exact mul_nonneg hh.le (sub_nonneg.mpr hp.1.2),⟨a,by rwa [← turn a b c]⟩⟩
  have s3 : Side (box a w h) c d := ⟨hc,hd,fun p hp =>
    by rw [e3];exact mul_nonneg hw.le (sub_nonneg.mpr hp.2.2),⟨a,by simp [e3,mul_pos hw hh]⟩⟩
  have s4 : Side (box a w h) d a := ⟨hd,ha,fun p hp =>
    by rw [e4];exact mul_nonneg hh.le hp.1.1,⟨b,by simp [e4,rb,mul_pos hh hw]⟩⟩
  have cv := box_convex a w h
  have hn := (int_tri h1).mono (interior_mono (tri_sub cv ha hb hc h1))
  have hm : a.im < c.im := by rw [ic]; exact lt_add_of_pos_right _ hh
  have f := (s1.upward ib.ge).thenSide cv (s2.upward (ib.le.trans hm.le))
  have g := (s3.downward (by rw [ic,id'])).thenSide cv (s4.downward (by rw [id']; linarith))
  have y : ∀ p ∈ box a w h, a.im ≤ p.im ∧ p.im ≤ c.im := fun p hp =>
    ⟨sub_nonneg.mp hp.2.1, by rw [ic]; linarith only [hp.2.2]⟩
  exact (close_chains (box_closed a w h) cv hn f g hm y).alter
    fun _ => (add_assoc _ _ _).symm

/- Unit circle coordinates. The vertex numbers are ordinary natural
numbers, with vertex 13 equal to vertex 0. -/

def theta : ℝ := Real.pi / 13
def u : ℂ := Complex.exp (theta * Complex.I)
def z : ℂ := u^2
def P (j : ℕ) : ℂ := z^j
def base : Set ℂ := range fun i : Fin 13 => P i.val

lemma turn_pow (k : ℕ) : u^k = Complex.exp ((k:ℂ) * (theta * Complex.I)) :=
  (Complex.exp_nat_mul _ _).symm

lemma u_unit : ‖u‖ = 1 := by simp [u,Complex.norm_exp]

lemma u_thirteen : u^13 = -1 := by
  rw [turn_pow]
  norm_num [theta]
  rw [show (13 : ℂ) * (Real.pi / 13 * Complex.I) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma z_unit : ‖z‖ = 1 := by rw [z,norm_pow,u_unit,one_pow]

lemma P_unit (j : ℕ) : ‖P j‖ = 1 := by rw [P,norm_pow,z_unit,one_pow]

lemma P_mul (i j : ℕ) : P i * P j = P (i+j) := (pow_add _ _ _).symm

lemma P_zero : P 0 = 1 := pow_zero _

lemma P_one : P 1 = z := pow_one _

lemma P_thirteen : P 13 = 1 := by
  rw [P,z,← pow_mul,Nat.mul_comm,pow_mul,u_thirteen]
  norm_num

lemma P_period (j : ℕ) : P (j+13) = P j := by rw [← P_mul,P_thirteen,mul_one]

lemma polygon_vertices : regularPolygon 13 = convexHull ℝ base := by
  unfold regularPolygon base
  congr 2
  funext i
  rw [P,z,← pow_mul,turn_pow]
  push_cast
  unfold theta
  push_cast
  ring_nf

lemma cancel_unit {v : ℂ} (hv : ‖v‖ = 1) : v * conj v = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hv,one_pow,Complex.ofReal_one]

lemma P_shift (i j : ℕ) (hi : i < 13) (hj : j < 13) :
    ∃ k, k < 13 ∧ P i = P j * P k := by
  by_cases h : j ≤ i
  · exact ⟨i-j,by omega,by rw [P_mul,Nat.add_sub_of_le h]⟩
  · refine ⟨(i+13)-j,by omega,?_⟩
    rw [P_mul,Nat.add_sub_of_le (by omega : j ≤ i+13),P_period]

lemma P_conj (i j : ℕ) (h : i+j = 13) : conj (P i) = P j := by
  calc
    _ = conj (P i) * (P i * P j) := by rw [P_mul,h,P_thirteen,mul_one]
    _ = P j := by rw [← mul_assoc,mul_comm (conj _),cancel_unit (P_unit i),one_mul]

lemma P_six : P 6 = -conj u := by
  have h : P 6 * u = -1 := by rw [P,z,← pow_mul,← pow_succ]; exact u_thirteen
  calc
    _ = P 6 * u * conj u := by rw [mul_assoc,cancel_unit u_unit,mul_one]
    _ = _ := by rw [h,neg_one_mul]

lemma P_seven : P 7 = -u := by
  rw [← P_conj 6 7 rfl,P_six,map_neg,starRingEnd_self_apply]

lemma P_twelve : P 12 = conj u ^ 2 := by
  rw [← P_conj 1 12 rfl,P_one,z,map_pow]

lemma P_mem (i : ℕ) (h : i ≤ 13) : P i ∈ convexHull ℝ base := by
  apply subset_convexHull
  rcases h.eq_or_lt with he|he
  · rw [he,P_thirteen,← P_zero]
    exact ⟨0,rfl⟩
  · exact ⟨⟨i,he⟩,rfl⟩

def FirstSide : Prop :=
  ∀ i : ℕ, i < 13 → 0 ≤ area2 (P 0) (P 1) (P i)

lemma P_side (f : FirstSide) (h2 : 0 < area2 (P 0) (P 1) (P 2))
    (j : ℕ) (h : j < 13) : Side (convexHull ℝ base) (P j) (P (j+1)) := by
  have rot : ∀ i, area2 (P j) (P (j+1)) (P j * P i) = area2 (P 0) (P 1) (P i) := by
    intro i
    have hh := det_times (P j) (P 0) (P 1) (P i) (P_unit j)
    rwa [P_mul j 0,Nat.add_zero,P_mul j 1] at hh
  refine ⟨P_mem j h.le,P_mem (j+1) h,?_,⟨_,(rot 2).symm ▸ h2⟩⟩
  change convexHull ℝ base ⊆ {p | 0 ≤ area2 (P j) (P (j+1)) p}
  refine convexHull_min ?_ (cv_side _ _)
  rintro _ ⟨i,rfl⟩
  obtain ⟨k,hk,he⟩ := P_shift i.val j i.isLt h
  change 0 ≤ area2 (P j) (P (j+1)) (P i.val)
  rw [he,rot]
  exact f k hk

structure Heights : Prop where
  y10 : (P 10).im ≤ (P 11).im
  y11 : (P 11).im ≤ (P 12).im
  y12 : (P 12).im ≤ (P 0).im
  y0 : (P 0).im ≤ (P 1).im
  y1 : (P 1).im ≤ (P 2).im
  y2 : (P 2).im ≤ (P 3).im
  y3 : (P 4).im ≤ (P 3).im
  y4 : (P 5).im ≤ (P 4).im
  y5 : (P 6).im ≤ (P 5).im
  y6 : (P 7).im ≤ (P 6).im
  y7 : (P 8).im ≤ (P 7).im
  y8 : (P 9).im ≤ (P 8).im
  y9 : (P 10).im ≤ (P 9).im
  diff : (P 10).im < (P 3).im

lemma between_extremes (y : Heights) : ∀ p ∈ convexHull ℝ base,
    (P 10).im ≤ p.im ∧ p.im ≤ (P 3).im := by
  change convexHull ℝ base ⊆ {p | (P 10).im ≤ p.im ∧ p.im ≤ (P 3).im}
  apply convexHull_min
  · rintro _ ⟨i,rfl⟩
    change (P 10).im ≤ (P i.val).im ∧ (P i.val).im ≤ (P 3).im
    fin_cases i
    · exact ⟨(y.y10.trans (y.y11.trans y.y12)),(y.y0.trans (y.y1.trans y.y2))⟩
    · exact ⟨(y.y10.trans (y.y11.trans (y.y12.trans y.y0))),(y.y1.trans y.y2)⟩
    · exact ⟨(y.y10.trans (y.y11.trans (y.y12.trans (y.y0.trans y.y1)))),y.y2⟩
    · exact ⟨(y.y10.trans (y.y11.trans (y.y12.trans (y.y0.trans (y.y1.trans y.y2))))),le_rfl⟩
    · exact ⟨(y.y9.trans (y.y8.trans (y.y7.trans (y.y6.trans (y.y5.trans y.y4))))),y.y3⟩
    · exact ⟨(y.y9.trans (y.y8.trans (y.y7.trans (y.y6.trans y.y5)))),(y.y4.trans y.y3)⟩
    · exact ⟨(y.y9.trans (y.y8.trans (y.y7.trans y.y6))),(y.y5.trans (y.y4.trans y.y3))⟩
    · exact ⟨(y.y9.trans (y.y8.trans y.y7)),(y.y6.trans (y.y5.trans (y.y4.trans y.y3)))⟩
    · exact ⟨(y.y9.trans y.y8),(y.y7.trans (y.y6.trans (y.y5.trans (y.y4.trans y.y3))))⟩
    · exact ⟨y.y9,(y.y8.trans (y.y7.trans (y.y6.trans (y.y5.trans (y.y4.trans y.y3)))))⟩
    · exact ⟨le_rfl,(y.y10.trans (y.y11.trans (y.y12.trans (y.y0.trans (y.y1.trans y.y2)))))⟩
    · exact ⟨y.y10,(y.y11.trans (y.y12.trans (y.y0.trans (y.y1.trans y.y2))))⟩
    · exact ⟨(y.y10.trans y.y11),(y.y12.trans (y.y0.trans (y.y1.trans y.y2)))⟩
  · have l : {p : ℂ | (P 10).im ≤ p.im} =
        {p | 0 ≤ area2 (P 10) (P 10+1) p} := by
      ext p
      simp [area2]
    have r : {p : ℂ | p.im ≤ (P 3).im} = {p | 0 ≤ area2 (P 3) (P 3-1) p} := by
      ext p
      simp [area2]
    change Convex ℝ ({p : ℂ | (P 10).im ≤ p.im} ∩ {p | p.im ≤ (P 3).im})
    rw [l,r]
    exact (cv_side _ _).inter (cv_side _ _)

def boundary13 : Form := fun e =>
    (e (P 10) (P 11) +
      e (P 11) (P 12) +
      e (P 12) (P 0) +
      e (P 0) (P 1) +
      e (P 1) (P 2) +
      e (P 2) (P 3)) +
    (e (P 3) (P 4) +
      e (P 4) (P 5) +
      e (P 5) (P 6) +
      e (P 6) (P 7) +
      e (P 7) (P 8) +
      e (P 8) (P 9) +
      e (P 9) (P 10))

lemma poly_frame (f : FirstSide) (h2 : 0 < area2 (P 0) (P 1) (P 2)) (y : Heights) :
    Frame (regularPolygon 13) boundary13 := by
  rw [polygon_vertices]
  have cv := convex_convexHull ℝ base
  have hc : IsClosed (convexHull ℝ base) :=
    ((finite_range _).isCompact_convexHull ℝ).isClosed
  have hn := (int_tri h2).mono (interior_mono
    (tri_sub cv (P_mem 0 (by decide)) (P_mem 1 (by decide)) (P_mem 2 (by decide)) h2))
  have w12 : Side (convexHull ℝ base) (P 12) (P 0) := by
    rw [P_zero,← P_thirteen]
    exact P_side f h2 12 (by decide)
  have r := ((P_side f h2 10 (by decide)).upward y.y10)
    |>.thenSide cv ((P_side f h2 11 (by decide)).upward y.y11)
    |>.thenSide cv (w12.upward y.y12)
    |>.thenSide cv ((P_side f h2 0 (by decide)).upward y.y0)
    |>.thenSide cv ((P_side f h2 1 (by decide)).upward y.y1)
    |>.thenSide cv ((P_side f h2 2 (by decide)).upward y.y2)
  have l := ((P_side f h2 3 (by decide)).downward y.y3)
    |>.thenSide cv ((P_side f h2 4 (by decide)).downward y.y4)
    |>.thenSide cv ((P_side f h2 5 (by decide)).downward y.y5)
    |>.thenSide cv ((P_side f h2 6 (by decide)).downward y.y6)
    |>.thenSide cv ((P_side f h2 7 (by decide)).downward y.y7)
    |>.thenSide cv ((P_side f h2 8 (by decide)).downward y.y8)
    |>.thenSide cv ((P_side f h2 9 (by decide)).downward y.y9)
  exact close_chains hc cv hn r l y.diff (between_extremes y)

section Intervals

/- Integer endpoints with a common denominator. Arithmetic rounds outward.
Each numerical comparison below reduces to inequalities between integers. -/

def scale : ℤ := 100000000000000

lemma scale_pos : 0 < scale := by decide

lemma scale_real : (0 : ℝ) < scale := by exact_mod_cast scale_pos

structure Band where
  lo : ℤ
  hi : ℤ

structure Within (x : ℝ) (i : Band) : Prop where
  le : i.lo ≤ x * (scale : ℝ)
  ge : x * (scale : ℝ) ≤ i.hi

variable {i j k : Band} {x y : ℝ}

def Band.nest (i j : Band) := j.lo ≤ i.lo ∧ i.hi ≤ j.hi

instance (i j : Band) : Decidable (i.nest j) := by unfold Band.nest; infer_instance

lemma Within.enclose (hx : Within x i) (h : i.nest j) : Within x j :=
  ⟨(Int.cast_le.mpr h.1).trans hx.le,hx.ge.trans (Int.cast_le.mpr h.2)⟩

lemma Within.lt (hx : Within x i) (hy : Within y j) (h : i.hi < j.lo) : x < y :=
  lt_of_mul_lt_mul_right (hx.ge.trans_lt ((Int.cast_lt.mpr h).trans_le hy.le)) scale_real.le

lemma Within.pos (hx : Within x i) (h : 0 < i.lo) : 0 < x := by
  have hp : (0:ℝ) < i.lo := by exact_mod_cast h
  exact pos_of_mul_pos_left (hp.trans_le hx.le) scale_real.le

lemma Within.negVal (hx : Within x i) (h : i.hi < 0) : x < 0 := by
  have hp : (i.hi:ℝ) < 0 := by exact_mod_cast h
  exact neg_of_mul_neg_left (hx.ge.trans_lt hp) scale_real.le

def Band.plus (i j : Band) : Band := ⟨i.lo+j.lo,i.hi+j.hi⟩

def Band.neg (i : Band) : Band := ⟨-i.hi,-i.lo⟩

lemma Within.add (hx : Within x i) (hy : Within y j) :
    Within (x+y) (i.plus j) := by
  constructor <;> simp only [Band.plus,Int.cast_add,add_mul]
  · exact add_le_add hx.le hy.le
  · exact add_le_add hx.ge hy.ge

lemma Within.neg (hx : Within x i) : Within (-x) i.neg := by
  constructor <;> simp only [Band.neg,Int.cast_neg,neg_mul]
  · exact neg_le_neg hx.ge
  · exact neg_le_neg hx.le

lemma Within.sub (hx : Within x i) (hy : Within y j) :
    Within (x-y) (i.plus j.neg) := by rw [sub_eq_add_neg];exact hx.add hy.neg

lemma min_product {u l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r) :
    min (l*u) (r*u) ≤ t*u := by
  rcases le_total 0 u with h|h
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hl h)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hr h)

def Band.lower (i j : Band) : ℤ :=
  min (min (i.lo*j.lo) (i.hi*j.lo)) (min (i.lo*j.hi) (i.hi*j.hi)) / scale

def Band.times (i j : Band) : Band := ⟨i.lower j,-(i.lower j.neg)⟩

lemma Within.lower (hx : Within x i) (hy : Within y j) :
    (i.lower j : ℝ) ≤ x*y * (scale : ℝ) := by
  apply le_of_mul_le_mul_right _ scale_real
  have e : ∀ n : ℤ, (↑(n / scale) : ℝ) * scale ≤ n := by
    intro n
    exact_mod_cast Int.ediv_mul_le n scale_pos.ne'
  refine (e _).trans ?_
  simp only [Int.cast_min,Int.cast_mul]
  apply (min_le_min (min_product hx.le hx.ge) (min_product hx.le hx.ge)).trans
  rw [mul_comm (x * (scale : ℝ)) (j.lo : ℝ),mul_comm (x * (scale : ℝ)) (j.hi : ℝ)]
  exact (min_product hy.le hy.ge).trans (by apply le_of_eq; ring)

lemma Within.mul (hx : Within x i) (hy : Within y j) :
    Within (x*y) (i.times j) := by
  refine ⟨hx.lower hy,?_⟩
  simp only [Band.times,Int.cast_neg]
  have hh := hx.lower hy.neg
  rwa [mul_neg,neg_mul,le_neg] at hh

lemma Within.ratio (hx : Within x i) (hy : Within y j) (k : Band)
    (h : 0 < j.lo ∧ 0 ≤ k.lo ∧ 0 ≤ k.hi ∧
      k.lo * j.hi ≤ i.lo * scale ∧ i.hi * scale ≤ k.hi * j.lo) :
    Within (x / y) k := by
  obtain ⟨hp,hl,hu,h₁,h₂⟩ := h
  have hey := hy.pos hp
  have h3 : (0:ℝ) ≤ k.lo := by exact_mod_cast hl
  have h4 : (0:ℝ) ≤ k.hi := by exact_mod_cast hu
  have h5 : (k.lo:ℝ)*j.hi ≤ i.lo*(scale:ℝ) := by exact_mod_cast h₁
  have h6 : (i.hi:ℝ)*scale ≤ k.hi*(j.lo:ℝ) := by exact_mod_cast h₂
  constructor <;> rw [div_mul_eq_mul_div]
  · rw [le_div_iff₀ hey]
    apply le_of_mul_le_mul_right _ scale_real
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy.ge h3).trans
      (h5.trans (mul_le_mul_of_nonneg_right hx.le scale_real.le))
  · rw [div_le_iff₀ hey]
    apply le_of_mul_le_mul_right _ scale_real
    rw [mul_assoc (k.hi : ℝ)]
    exact (mul_le_mul_of_nonneg_right hx.ge scale_real.le).trans
      (h6.trans (mul_le_mul_of_nonneg_left hy.le h4))

lemma Within.sqrt (hx : Within x i) (j : Band)
    (h : 0 < i.lo ∧ 0 ≤ j.hi ∧ j.lo ^ 2 ≤ i.lo * scale ∧ i.hi * scale ≤ j.hi ^ 2) :
    Within (Real.sqrt x) j := by
  obtain ⟨hp,hq,h1,h2⟩ := h
  have e := hx.pos hp
  have ej : 0 ≤ (j.hi : ℝ) := by exact_mod_cast hq
  have es : 0 ≤ Real.sqrt x * (scale : ℝ) := mul_nonneg (Real.sqrt_nonneg _) scale_real.le
  have eq : (Real.sqrt x * (scale : ℝ))^2 = x * scale * scale := by
    rw [mul_pow,Real.sq_sqrt e.le,sq,mul_assoc]
  have l : (j.lo : ℝ)^2 ≤ i.lo * (scale : ℝ) := by exact_mod_cast h1
  have d : (i.hi : ℝ)*scale ≤ (j.hi : ℝ)^2 := by exact_mod_cast h2
  constructor
  · exact le_of_sq_le_sq ((l.trans (mul_le_mul_of_nonneg_right hx.le scale_real.le)).trans eq.ge) es
  · exact le_of_sq_le_sq (eq.le.trans ((mul_le_mul_of_nonneg_right hx.ge scale_real.le).trans d)) ej

def pointBand (a : ℤ) : Band := ⟨a,a⟩

lemma wzero : Within 0 (pointBand 0) := by constructor <;> simp [pointBand]
lemma wone : Within 1 (pointBand scale) := by constructor <;> simp [pointBand]
lemma whalf : Within (1/2) (pointBand 50000000000000) := by
  constructor <;> norm_num [pointBand,scale]
lemma wquarter : Within (1/4) (pointBand 25000000000000) := by
  constructor <;> norm_num [pointBand,scale]

lemma Within.half (hx : Within x i) :
    Within (x/2) (i.times (pointBand 50000000000000)) := by
  rw [show x/2 = x*(1/2) by ring]
  exact hx.mul whalf

structure Window where
  re : Band
  im : Band

structure Fits (a : ℂ) (A : Window) : Prop where
  re : Within a.re A.re
  im : Within a.im A.im

def win (r s t u : ℤ) : Window := ⟨⟨r,s⟩,⟨t,u⟩⟩

variable {A B C : Window}

lemma Fits.enclose (ha : Fits a A) (B : Window) (h : A.re.nest B.re ∧ A.im.nest B.im) :
    Fits a B := ⟨ha.re.enclose h.1,ha.im.enclose h.2⟩

lemma Fits.add (ha : Fits a A) (hb : Fits b B) :
    Fits (a+b) ⟨A.re.plus B.re,A.im.plus B.im⟩ :=
  ⟨ha.re.add hb.re,ha.im.add hb.im⟩

lemma Fits.neg (ha : Fits a A) : Fits (-a) ⟨A.re.neg,A.im.neg⟩ :=
  ⟨ha.re.neg,ha.im.neg⟩

lemma Fits.sub (ha : Fits a A) (hb : Fits b B) :
    Fits (a-b) ⟨A.re.plus B.re.neg,A.im.plus B.im.neg⟩ :=
  ⟨ha.re.sub hb.re,ha.im.sub hb.im⟩

lemma Fits.bar (ha : Fits a A) : Fits (conj a) ⟨A.re,A.im.neg⟩ :=
  ⟨ha.re,ha.im.neg⟩

lemma Fits.mul (ha : Fits a A) (hb : Fits b B) :
    Fits (a*b)
      ⟨(A.re.times B.re).plus (A.im.times B.im).neg,
       (A.re.times B.im).plus (A.im.times B.re)⟩ :=
  ⟨(ha.re.mul hb.re).sub (ha.im.mul hb.im),(ha.re.mul hb.im).add (ha.im.mul hb.re)⟩

lemma Within.fits (h : Within x i) : Fits (x : ℂ) ⟨i,pointBand 0⟩ := ⟨h,wzero⟩

lemma Fits.half (ha : Fits a A) :
    Fits (a/2) ⟨A.re.times (pointBand 50000000000000),
      A.im.times (pointBand 50000000000000)⟩ := by
  constructor
  · simpa using ha.re.half
  · simpa using ha.im.half

lemma Fits.quarter (ha : Fits a A) :
    Fits (a/4) ⟨A.re.times (pointBand 25000000000000),
      A.im.times (pointBand 25000000000000)⟩ := by
  constructor
  · simpa [one_div,div_eq_mul_inv] using ha.re.mul wquarter
  · simpa [one_div,div_eq_mul_inv] using ha.im.mul wquarter

lemma fone : Fits 1 (win scale scale 0 0) := ⟨wone,wzero⟩
lemma fI : Fits Complex.I (win 0 0 scale scale) := ⟨wzero,wone⟩

def orient (A B C : Window) : Band :=
  ((B.re.plus A.re.neg).times (C.im.plus A.im.neg)).plus
    ((B.im.plus A.im.neg).times (C.re.plus A.re.neg)).neg

lemma Fits.det (ha : Fits a A) (hb : Fits b B) (hc : Fits c C)
    (e : 0 < (orient A B C).lo) : 0 < area2 a b c :=
  (((hb.re.sub ha.re).mul (hc.im.sub ha.im)).sub
    ((hb.im.sub ha.im).mul (hc.re.sub ha.re))).pos e

end Intervals

/- Bound a small angle using the sine and cosine estimates, then
square the corresponding unit complex number seven times. -/
def smallAngle : ℝ := theta / 128

lemma small_bounds : Within smallAngle ⟨188797635432,188797635433⟩ := by
  constructor <;> norm_num [smallAngle,theta,scale] <;>
    linarith [Real.pi_gt_d20,Real.pi_lt_d20]

lemma wSixth : Within (1/6) ⟨16666666666666,16666666666667⟩ := by
  constructor <;> norm_num [scale]

lemma Within.sandwich {x y z : ℝ} {i j : Band} (hx : Within x i) (hz : Within z j)
    (hl : x ≤ y) (hu : y ≤ z) : Within y ⟨i.lo,j.hi⟩ :=
  ⟨hx.le.trans (mul_le_mul_of_nonneg_right hl scale_real.le),
    (mul_le_mul_of_nonneg_right hu scale_real.le).trans hz.ge⟩

lemma cos_interval {x : ℝ} {i : Band} (hx : Within x i) (hp : 0 < x) (hq : x ≤ 1) :
    Within (Real.cos x)
      ⟨(scale + -((i.times i).times (pointBand 50000000000000)).hi),
       scale + -((i.times i).times (pointBand 50000000000000)).lo +
        (((i.times i).times i).times i).hi⟩ := by
  have hl := wone.sub (hx.mul hx).half
  have hu := hl.add (((hx.mul hx).mul hx).mul hx)
  apply hl.sandwich hu
  · simpa only [sq] using (Real.one_sub_sq_div_two_le_cos (x := x))
  · have he := (abs_le.mp (Real.cos_bound (x := x)
      (by rw [abs_of_pos hp]; exact hq))).2
    rw [abs_of_pos hp] at he
    linarith only [he,show 0 < x^4 by positivity]

lemma sin_interval {x : ℝ} {i : Band} (hx : Within x i) (hp : 0 < x) (hq : x ≤ 1) :
    Within (Real.sin x)
      ⟨i.lo + -(((i.times i).times i).times ⟨16666666666666,16666666666667⟩).hi,
       i.hi + -(((i.times i).times i).times ⟨16666666666666,16666666666667⟩).lo +
        ((((i.times i).times i).times i).times i).hi⟩ := by
  have hl := hx.sub (((hx.mul hx).mul hx).mul wSixth)
  have hu := hl.add ((((hx.mul hx).mul hx).mul hx).mul hx)
  apply hl.sandwich hu
  · linarith only [Real.sin_gt_sub_cube hp]
  · have he := (abs_le.mp (Real.sin_bound (x := x)
      (by rw [abs_of_pos hp]; exact hq))).2
    rw [abs_of_pos hp] at he
    linarith only [he,show 0 < x^5 by positivity]

def smallU := Complex.exp (smallAngle * Complex.I)

lemma small_window :
    Fits smallU (win 99999821777264 99999821778536 188797523271 188797523277) := by
  have hp := small_bounds.pos (by decide)
  have hq := (small_bounds.lt wone (by decide)).le
  constructor
  · rw [smallU,Complex.exp_ofReal_mul_I_re]
    exact (cos_interval small_bounds hp hq).enclose (by decide)
  · rw [smallU,Complex.exp_ofReal_mul_I_im]
    exact (sin_interval small_bounds hp hq).enclose (by decide)

lemma Fits.square {A : Window} (h : Fits a A) (B : Window)
    (e : ((A.re.times A.re).plus (A.im.times A.im).neg).nest B.re ∧
      ((A.re.times A.im).plus (A.im.times A.re)).nest B.im) :
    Fits (a ^ 2) B := by
  rw [sq]
  exact (h.mul h).enclose B e

lemma unit_square :
    Fits (smallU ^ 2) (win 99999287109797 99999287112343 377594373580 377594373600) :=
  small_window.square _ (by decide)

lemma u_window : Fits u (win 97094181732642 97094181897473 23931566426692 23931566466738) := by
  have eq : u = smallU ^ 128 := by
    rw [u, smallU, ← Complex.exp_nat_mul]
    unfold smallAngle
    push_cast
    congr 1
    ring
  have powers : u = (((((((smallU^2)^2)^2)^2)^2)^2)^2) := by
    simp only [← pow_mul]
    exact eq
  rw [powers]
  have h2 := unit_square.square (win 99997148449566 99997148454660 755183363492 755183363554) (by decide)
  have h3 := h2.square (win 99988593961319 99988593971510 1510323658114 1510323658316) (by decide)
  have h4 := h3.square (win 99954378448086 99954378468473 3020302780026 3020302780740) (by decide)
  have h5 := h4.square (win 99817555420557 99817555461358 6037849742050 6037849744710) (by decide)
  have h6 := h5.square (win 99270887405962 99270887487738 12053668024960 12053668035200) (by decide)
  have h7 := h6.square (win 97094181732642 97094181897473 23931566426692 23931566466738) (by decide)
  exact h7

lemma p0_win : Fits (P 0) (win 100000000000000 100000000000000 0 0) := by
  rw [P_zero]
  exact fone

lemma p1_win : Fits (P 1) (win 88545602527794 88545602867045 46472317195600 46472317352260) := by
  rw [P_one,z]
  exact u_window.square _ (by decide)

lemma p2_win : Fits (P 2) (win 56806474469208 56806475215601 82298386538942 82298387131690) := by
  rw [show P 2 = P 1 * P 1 from (P_mul 1 1).symm]
  exact (p1_win.mul p1_win).enclose _ (by decide)

lemma p3_win : Fits (P 3) (win 12053667449926 12053668707935 99270887234526 99270888474438) := by
  rw [show P 3 = P 2 * P 1 from (P_mul 2 1).symm]
  exact (p2_win.mul p1_win).enclose _ (by decide)

lemma p4_win : Fits (P 4) (win (-35460489860016) (-35460487973477) 93501623807529 93501625845706) := by
  rw [show P 4 = P 3 * P 1 from (P_mul 3 1).symm]
  exact (p3_win.mul p1_win).enclose _ (by decide)

lemma p5_win : Fits (P 5) (win (-74851076818699) (-74851073934282) 66312264791234 66312267845429) := by
  rw [show P 5 = P 4 * P 1 from (P_mul 4 1).symm]
  exact (p4_win.mul p1_win).enclose _ (by decide)

lemma p6_win : Fits (P 6) (win (-97094184778201) (-97094180447002) 23931564448454 23931568835493) := by
  rw [show P 6 = P 5 * P 1 from (P_mul 5 1).symm]
  exact (p5_win.mul p1_win).enclose _ (by decide)

lemma p7_win : Fits (P 7) (win (-97094184778201) (-97094180447002) (-23931568835493) (-23931564448454)) := by
  rw [← P_conj 6 7 rfl]
  exact p6_win.bar

lemma p8_win : Fits (P 8) (win (-74851076818699) (-74851073934282) (-66312267845429) (-66312264791234)) := by
  rw [← P_conj 5 8 rfl]
  exact p5_win.bar

lemma p9_win : Fits (P 9) (win (-35460489860016) (-35460487973477) (-93501625845706) (-93501623807529)) := by
  rw [← P_conj 4 9 rfl]
  exact p4_win.bar

lemma p10_win : Fits (P 10) (win 12053667449926 12053668707935 (-99270888474438) (-99270887234526)) := by
  rw [← P_conj 3 10 rfl]
  exact p3_win.bar

lemma p11_win : Fits (P 11) (win 56806474469208 56806475215601 (-82298387131690) (-82298386538942)) := by
  rw [← P_conj 2 11 rfl]
  exact p2_win.bar

lemma p12_win : Fits (P 12) (win 88545602527794 88545602867045 (-46472317352260) (-46472317195600)) := by
  rw [← P_conj 1 12 rfl]
  exact p1_win.bar

lemma turn_first : 0 < area2 (P 0) (P 1) (P 2) :=
  p0_win.det p1_win p2_win (by decide)

lemma support0 : FirstSide := by
  intro i hi
  interval_cases i
  · simp [area2]
  · simp [area2,mul_comm]
  · exact turn_first.le
  · exact (p0_win.det p1_win p3_win (by decide)).le
  · exact (p0_win.det p1_win p4_win (by decide)).le
  · exact (p0_win.det p1_win p5_win (by decide)).le
  · exact (p0_win.det p1_win p6_win (by decide)).le
  · exact (p0_win.det p1_win p7_win (by decide)).le
  · exact (p0_win.det p1_win p8_win (by decide)).le
  · exact (p0_win.det p1_win p9_win (by decide)).le
  · exact (p0_win.det p1_win p10_win (by decide)).le
  · exact (p0_win.det p1_win p11_win (by decide)).le
  · exact (p0_win.det p1_win p12_win (by decide)).le

lemma heights13 : Heights where
  y10 := (p10_win.im.lt p11_win.im (by decide)).le
  y11 := (p11_win.im.lt p12_win.im (by decide)).le
  y12 := (p12_win.im.lt p0_win.im (by decide)).le
  y0 := (p0_win.im.lt p1_win.im (by decide)).le
  y1 := (p1_win.im.lt p2_win.im (by decide)).le
  y2 := (p2_win.im.lt p3_win.im (by decide)).le
  y3 := (p4_win.im.lt p3_win.im (by decide)).le
  y4 := (p5_win.im.lt p4_win.im (by decide)).le
  y5 := (p6_win.im.lt p5_win.im (by decide)).le
  y6 := (p7_win.im.lt p6_win.im (by decide)).le
  y7 := (p8_win.im.lt p7_win.im (by decide)).le
  y8 := (p9_win.im.lt p8_win.im (by decide)).le
  y9 := (p10_win.im.lt p9_win.im (by decide)).le
  diff := (p10_win.im.lt p3_win.im (by decide))

lemma shape13 : Frame (regularPolygon 13) boundary13 :=
  poly_frame support0 turn_first heights13

/- The cut points. C lies one quarter of the way from P 4 to P 3.
The line through C, J and K separates the two upper pieces. -/

def W : ℝ := (P 1 - P 6).re
def C : ℂ := P 4 + (P 3 - P 4)/4
def rr : ℝ := (W/2 - (conj u * (C - P 6)).re) / u.im
def A : ℂ := P 6 - Complex.I * rr
def B : ℂ := P 1 - Complex.I * rr
def J : ℂ := A + u * W/2
def K : ℂ := B - u * W/2
def M : ℂ := (A+B)/2
def O : ℂ := M + (W:ℂ)/2
def F1 : ℂ := P 6 + C - P 4
def F2 : ℂ := P 6 + C - P 5
def G1 : ℂ := C + P 1 - P 2
def G2 : ℂ := C + P 1 - P 3

/- Rotate the two hexagons and the small triangle to fit the steps. -/
def a0 : ℂ := 1 - P 12
def b0 : ℂ := P 1 - 1
def g0 : ℂ := P 12 * a0
def d0 : ℂ := a0 + a0/2 - b0 + g0
def q0 : ℝ := (d0.re + d0.re) / W
def q : ℂ := (q0:ℂ) - Complex.I * (Real.sqrt (1-q0*q0) : ℂ)
def aa : ℂ := q * a0
def bb : ℂ := q * b0
def gg : ℂ := q * g0
def v : ℂ := aa + bb
def eta : ℝ := v.im/2
def D : ℂ := O - v
def X : ℂ := M - v/2
def Y : ℂ := D + Complex.I * eta
def Z : ℂ := O - v/2
def N : ℂ := O - Complex.I * eta
def L : ℂ := D - q * d0
def E1 : ℂ := L + aa
def E2 : ℂ := E1 + gg/4
def E3 : ℂ := E2 - bb
def E4 : ℂ := E3 + gg - gg/4
def R : ℂ := D + aa/2

/- Corners of the rectangle before the final translation. -/
def U : ℂ := P 7 + conj u * (K-C)
def V : ℂ := P 12 + conj u * (J-C)
def TopR : ℂ := O + Complex.I * eta
def TopL : ℂ := TopR - W
def H : ℝ := (TopL-U).im

lemma W_win : Within W ⟨185639782974796,185639787645246⟩ :=
  ((p1_win.sub p6_win).re).enclose (by decide)

lemma C_win :
    Fits C (win (-23581951004166) (-23581948331489) 94943939154734 94943942012434) :=
  (p4_win.add (p3_win.sub p4_win).quarter).enclose _ (by decide)

lemma rr_win : Within rr ⟨18592232918710,18592278993491⟩ :=
  (W_win.half.sub (u_window.bar.mul (C_win.sub p6_win)).re).ratio u_window.im _ (by decide)

lemma A_win :
    Fits A (win (-97094184778201) (-97094180447002) 5339285454963 5339335916783) :=
  (p6_win.sub (fI.mul rr_win.fits)).enclose _ (by decide)

lemma B_win :
    Fits B (win 88545602527794 88545602867045 27880038202109 27880084433550) :=
  (p1_win.sub (fI.mul rr_win.fits)).enclose _ (by decide)

lemma J_win :
    Fits J (win (-6971470653386) (-6971463901823) 27552539443453 27552590501300) :=
  (A_win.add (u_window.mul W_win.fits).half).enclose _ (by decide)

lemma K_win :
    Fits K (win (-1577114017385) (-1577111257770) 5666783617592 5666830445060) :=
  (B_win.sub (u_window.mul W_win.fits).half).enclose _ (by decide)

lemma M_win :
    Fits M (win (-4274291125204) (-4274288789978) 16609661828536 16609710175167) :=
  ((A_win.add B_win).half).enclose _ (by decide)

lemma O_win :
    Fits O (win 88545600362194 88545605032645 16609661828536 16609710175167) :=
  (M_win.add W_win.fits.half).enclose _ (by decide)

lemma F1_win :
    Fits F1 (win (-85215647808890) (-85215638918475) 25373877757482 25373887040398) :=
  ((p6_win.add C_win).sub p4_win).enclose _ (by decide)

lemma F2_win :
    Fits F2 (win (-45825061848085) (-45825051959792) 52563235757759 52563246056693) :=
  ((p6_win.add C_win).sub p5_win).enclose _ (by decide)

lemma G1_win :
    Fits G1 (win 8157176308027 8157180066348 59117869218644 59117872825752) :=
  ((C_win.add p1_win).sub p2_win).enclose _ (by decide)

lemma G2_win :
    Fits G2 (win 52909982815693 52909987085630 42145367875896 42145372130168) :=
  ((C_win.add p1_win).sub p3_win).enclose _ (by decide)

lemma a0_win :
    Fits a0 (win 11454397132955 11454397472206 46472317195600 46472317352260) :=
  (fone.sub p12_win).enclose _ (by decide)

lemma b0_win :
    Fits b0 (win (-11454397472206) (-11454397132955) 46472317195600 46472317352260) :=
  (p1_win.sub fone).enclose _ (by decide)

lemma g0_win :
    Fits g0 (win 31739127612585 31739128097445 35826069325398 35826069797375) :=
  (p12_win.mul a0_win).enclose _ (by decide)

lemma d0_win :
    Fits d0 (win 60375120444972 60375121777960 59062227766538 59062228630165) :=
  (((a0_win.add a0_win.half).sub b0_win).add g0_win).enclose _ (by decide)

lemma q0_win : Within q0 ⟨65045453036552,65045456109112⟩ :=
  (d0_win.re.add d0_win.re).ratio W_win _ (by decide)

lemma sq_win : Within (Real.sqrt (1-q0*q0)) ⟨75954516913462,75954519544724⟩ :=
  (wone.sub (q0_win.mul q0_win)).sqrt _ (by decide)

lemma q_win :
    Fits q (win 65045453036552 65045456109112 (-75954519544724) (-75954516913462)) :=
  (q0_win.fits.sub (fI.mul sq_win.fits)).enclose _ (by decide)

lemma aa_win :
    Fits aa (win 42748388532145 42748390446556 21527996689703 21527998778567) :=
  (q_win.mul a0_win).enclose _ (by decide)

lemma bb_win :
    Fits bb (win 27847258944062 27847260858473 38928261264146 38928263353010) :=
  (q_win.mul b0_win).enclose _ (by decide)

lemma gg_win :
    Fits gg (win 47856377230643 47856379822393 (-804073156205) (-804070545014)) :=
  (q_win.mul g0_win).enclose _ (by decide)

lemma v_win :
    Fits v (win 70595647476207 70595651305029 60456257953849 60456262131577) :=
  (aa_win.add bb_win).enclose _ (by decide)

lemma eta_win : Within eta ⟨30228128976924,30228131065789⟩ :=
  (v_win.im.half).enclose (by decide)

lemma D_win :
    Fits D (win 17949949057165 17949957556438 (-43846600303041) (-43846547778682)) :=
  (O_win.sub v_win).enclose _ (by decide)

lemma X_win :
    Fits X (win (-39572116777719) (-39572112528081) (-13618469237253) (-13618418801757)) :=
  (M_win.sub v_win.half).enclose _ (by decide)

lemma Y_win :
    Fits Y (win 17949949057165 17949957556438 (-13618471326117) (-13618416712893)) :=
  (D_win.add (fI.mul eta_win.fits)).enclose _ (by decide)

lemma Z_win :
    Fits Z (win 53247774709679 53247781294542 (-13618469237253) (-13618418801757)) :=
  (O_win.sub v_win.half).enclose _ (by decide)

lemma N_win :
    Fits N (win 88545600362194 88545605032645 (-13618469237253) (-13618418801757)) :=
  (O_win.sub (fI.mul eta_win.fits)).enclose _ (by decide)

lemma L_win :
    Fits L (win (-66181756268190) (-66181742836759) (-36406265233840) (-36406207731914)) :=
  (D_win.sub (q_win.mul d0_win)).enclose _ (by decide)

lemma E1_win :
    Fits E1 (win (-23433367736045) (-23433352390203) (-14878268544137) (-14878208953347)) :=
  (L_win.add aa_win).enclose _ (by decide)

lemma E2_win :
    Fits E2 (win (-11469273428385) (-11469257434604) (-15079286833189) (-15079226589600)) :=
  (E1_win.add gg_win.quarter).enclose _ (by decide)

lemma E3_win :
    Fits E3 (win (-39316534286858) (-39316516378666) (-54007550186199) (-54007487853746)) :=
  (E2_win.sub bb_win).enclose _ (by decide)

lemma E4_win :
    Fits E4 (win (-3424252011814) (-3424230863933) (-54610605706151) (-54610540109708)) :=
  ((E3_win.add gg_win).sub gg_win.quarter).enclose _ (by decide)

lemma R_win :
    Fits R (win 39324143323237 39324152779716 (-33082601958190) (-33082548389398)) :=
  (D_win.add aa_win.half).enclose _ (by decide)

lemma U_win :
    Fits U (win (-97094193460176) (-97094171892073) (-115880598250084) (-115880544165636)) :=
  (p7_win.add (u_window.bar.mul (K_win.sub C_win))).enclose _ (by decide)

lemma V_win :
    Fits V (win 88545591612568 88545614059411 (-115880598107192) (-115880543228569)) :=
  (p12_win.add (u_window.bar.mul (J_win.sub C_win))).enclose _ (by decide)

lemma TopR_win :
    Fits TopR (win 88545600362194 88545605032645 46837790805460 46837841240956) :=
  (O_win.add (fI.mul eta_win.fits)).enclose _ (by decide)

lemma TopL_win :
    Fits TopL (win (-97094187283052) (-97094177942151) 46837790805460 46837841240956) :=
  (TopR_win.sub W_win.fits).enclose _ (by decide)

lemma H_win : Within H ⟨162718334971096,162718439491040⟩ :=
  ((TopL_win.sub U_win).im).enclose (by decide)

/- Each join adds a strictly positive triangle. In total there are 44. -/
def span1 : Form := fun e =>
  (e A J + ((e J C + e C F2) + e F2 F1)) + e F1 (P 6)

def piece1 : Form := fun e => span1 e + e (P 6) A

lemma make1 : Solid A (P 6) span1 :=
  join (A_win.det F1_win p6_win (by decide))
      (join (A_win.det J_win F1_win (by decide))
        (Chain.edge A J)
        (join (J_win.det F2_win F1_win (by decide))
          (join (J_win.det C_win F2_win (by decide))
            (Chain.edge J C)
            (Chain.edge C F2)).part
          (Chain.edge F2 F1)).part).part
      (Chain.edge F1 (P 6))

def span2 : Form := fun e =>
  (((e K B + e B (P 1)) + e (P 1) G2) + e G2 G1) + e G1 C

def piece2 : Form := fun e => span2 e + e C K

lemma make2 : Solid K C span2 :=
  join (K_win.det G1_win C_win (by decide))
      (join (K_win.det G2_win G1_win (by decide))
        (join (K_win.det p1_win G2_win (by decide))
          (join (K_win.det B_win p1_win (by decide))
            (Chain.edge K B)
            (Chain.edge B (P 1))).part
          (Chain.edge (P 1) G2)).part
        (Chain.edge G2 G1)).part
      (Chain.edge G1 C)

def span3 : Form := fun e =>
  ((e (P 6) F1 + (e F1 F2 + e F2 C)) + e C (P 4)) + e (P 4) (P 5)

def piece3 : Form := fun e => span3 e + e (P 5) (P 6)

lemma make3 : Solid (P 6) (P 5) span3 :=
  join (p6_win.det p4_win p5_win (by decide))
      (join (p6_win.det C_win p4_win (by decide))
        (join (p6_win.det F1_win C_win (by decide))
          (Chain.edge (P 6) F1)
          (join (F1_win.det F2_win C_win (by decide))
            (Chain.edge F1 F2)
            (Chain.edge F2 C)).part).part
        (Chain.edge C (P 4))).part
      (Chain.edge (P 4) (P 5))

def span4 : Form := fun e =>
  e C G1 + (e G1 G2 + ((e G2 (P 1) + e (P 1) (P 2)) + e (P 2) (P 3)))

def piece4 : Form := fun e => span4 e + e (P 3) C

lemma make4 : Solid C (P 3) span4 :=
  join (C_win.det G1_win p3_win (by decide))
      (Chain.edge C G1)
      (join (G1_win.det G2_win p3_win (by decide))
        (Chain.edge G1 G2)
        (join (G2_win.det p2_win p3_win (by decide))
          (join (G2_win.det p1_win p2_win (by decide))
            (Chain.edge G2 (P 1))
            (Chain.edge (P 1) (P 2))).part
          (Chain.edge (P 2) (P 3))).part).part

def span5 : Form := fun e =>
  e (P 12) (P 0) + e (P 0) (P 1)

def piece5 : Form := fun e => span5 e + e (P 1) (P 12)

lemma make5 : Solid (P 12) (P 1) span5 :=
  join (p12_win.det p0_win p1_win (by decide))
      (Chain.edge (P 12) (P 0))
      (Chain.edge (P 0) (P 1))

def span6 : Form := fun e =>
  e (P 7) (P 8) + (((((e (P 8) (P 9) + (e (P 9) (P 10) + ((e (P 10) (P 11) + (((e (P 11) (P 12) +
        ((e (P 12) N + e N Z) + e Z R)) + e R D) + e D E4)) + e E4 E3))) + e E3 E2) + e E2 E1) +
        e E1 L) + (e L M + (e M J + e J A)))

def piece6 : Form := fun e => span6 e + e A (P 7)

lemma make6 : Solid (P 7) A span6 :=
  join (p7_win.det p8_win A_win (by decide))
      (Chain.edge (P 7) (P 8))
      (join (p8_win.det L_win A_win (by decide))
        (join (p8_win.det E1_win L_win (by decide))
          (join (p8_win.det E2_win E1_win (by decide))
            (join (p8_win.det E3_win E2_win (by decide))
              (join (p8_win.det p9_win E3_win (by decide))
                (Chain.edge (P 8) (P 9))
                (join (p9_win.det p10_win E3_win (by decide))
                  (Chain.edge (P 9) (P 10))
                  (join (p10_win.det E4_win E3_win (by decide))
                    (join (p10_win.det p11_win E4_win (by decide))
                      (Chain.edge (P 10) (P 11))
                      (join (p11_win.det D_win E4_win (by decide))
                        (join (p11_win.det R_win D_win (by decide))
                          (join (p11_win.det p12_win R_win (by decide))
                            (Chain.edge (P 11) (P 12))
                            (join (p12_win.det Z_win R_win (by decide))
                              (join (p12_win.det N_win Z_win (by decide))
                                (Chain.edge (P 12) N)
                                (Chain.edge N Z)).part
                              (Chain.edge Z R)).part).part
                          (Chain.edge R D)).part
                        (Chain.edge D E4)).part).part
                    (Chain.edge E4 E3)).part).part).part
              (Chain.edge E3 E2)).part
            (Chain.edge E2 E1)).part
          (Chain.edge E1 L)).part
        (join (L_win.det M_win A_win (by decide))
          (Chain.edge L M)
          (join (M_win.det J_win A_win (by decide))
            (Chain.edge M J)
            (Chain.edge J A)).part).part).part

def span7 : Form := fun e =>
  e M X + (e X N + (e N B + e B K))

def piece7 : Form := fun e => span7 e + e K M

lemma make7 : Solid M K span7 :=
  join (M_win.det X_win K_win (by decide))
      (Chain.edge M X)
      (join (X_win.det N_win K_win (by decide))
        (Chain.edge X N)
        (join (N_win.det B_win K_win (by decide))
          (Chain.edge N B)
          (Chain.edge B K)).part).part

def span8 : Form := fun e =>
  (e X L + e L E1) + (e E1 E2 + (((e E2 E3 + e E3 E4) + e E4 D) + e D Y))

def piece8 : Form := fun e => span8 e + e Y X

lemma make8 : Solid X Y span8 :=
  join (X_win.det E1_win Y_win (by decide))
      (join (X_win.det L_win E1_win (by decide))
        (Chain.edge X L)
        (Chain.edge L E1)).part
      (join (E1_win.det E2_win Y_win (by decide))
        (Chain.edge E1 E2)
        (join (E2_win.det D_win Y_win (by decide))
          (join (E2_win.det E4_win D_win (by decide))
            (join (E2_win.det E3_win E4_win (by decide))
              (Chain.edge E2 E3)
              (Chain.edge E3 E4)).part
            (Chain.edge E4 D)).part
          (Chain.edge D Y)).part).part

def span9 : Form := fun e =>
  (e Y D + e D R) + e R Z

def piece9 : Form := fun e => span9 e + e Z Y

lemma make9 : Solid Y Z span9 :=
  join (Y_win.det R_win Z_win (by decide))
      (join (Y_win.det D_win R_win (by decide))
        (Chain.edge Y D)
        (Chain.edge D R)).part
      (Chain.edge R Z)

lemma Solid.exists_piece (h : Solid a b F) :
    ∃ s, Region s ∧ Stamp s (fun e => F e + e b a) := by
  obtain ⟨u,hu,_,hm⟩ := h
  exact ⟨u,hu,hm⟩

def pieces : Fin 9 → Form :=
  ![piece1, piece2, piece3, piece4, piece5, piece6, piece7, piece8, piece9]

lemma shapes : ∀ i, ∃ s, Region s ∧ Stamp s (pieces i) := by
  intro i
  fin_cases i
  · exact make1.exists_piece
  · exact make2.exists_piece
  · exact make3.exists_piece
  · exact make4.exists_piece
  · exact make5.exists_piece
  · exact make6.exists_piece
  · exact make7.exists_piece
  · exact make8.exists_piece
  · exact make9.exists_piece

lemma width_pos : 0 < W := W_win.pos (by decide)

lemma height_pos : 0 < H := H_win.pos (by decide)

lemma q0_pos : 0 < q0 := q0_win.pos (by decide)

lemma q0_small : q0 < 1 := q0_win.lt wone (by decide)

lemma q_unit : ‖q‖ = 1 := by
  have h : 0 ≤ 1 - q0*q0 := sub_nonneg.mpr
    ((mul_lt_one_of_nonneg_of_lt_one_left q0_pos.le q0_small q0_small.le).le)
  have hq : ‖q‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [q,Real.mul_self_sqrt h]
  nlinarith [norm_nonneg q]

/- Incidences are identities, independent of the interval bounds. -/
def x1 : ℂ := -(conj u * C)
def x0 : ℂ := x1 - conj u * (Complex.I * rr)
def x2 : ℂ := E2 + aa
def x3 : ℂ := E2 + v
def x4 : ℂ := E1 + v
def x5 : ℂ := L + v
def x6 : ℂ := E4 + v
def x7 : ℂ := X + v

lemma p12_re : (P 12).re = (P 1).re := by
  rw [← P_conj 1 12 rfl, Complex.conj_re]

lemma p7_re : (P 7).re = (P 6).re := by
  rw [← P_conj 6 7 rfl,Complex.conj_re]

lemma h_shift (j : ℕ) : conj u * P j = -P (6+j) := by
  rw [← P_mul,P_six,neg_mul,neg_neg]

lemma h6 : conj u * P 6 = -P 12 := h_shift 6
lemma h1 : conj u * P 1 = -P 7 := h_shift 1

lemma h_u : conj u * u = 1 := by rw [mul_comm,cancel_unit u_unit]

lemma hA : conj u * A = -P 12 - conj u * (Complex.I * rr) := by rw [A,mul_sub,h6]
lemma hB : conj u * B = -P 7 - conj u * (Complex.I * rr) := by rw [B,mul_sub,h1]

lemma V_eq : V = x0 + (W:ℂ)/2 := by
  rw [V,mul_sub,J,mul_add,hA,mul_div_assoc',← mul_assoc (conj u) u,h_u,x0,x1]
  ring

lemma U_eq : U = x0 - (W:ℂ)/2 := by
  rw [U,mul_sub,K,mul_sub,hB,mul_div_assoc',← mul_assoc (conj u) u,h_u,x0,x1]
  ring

lemma project_rr : u.im * rr = W/2 - (conj u * (C-P 6)).re := by
  have hp := u_window.im.pos (by decide)
  rw [rr, mul_div_cancel₀ _ hp.ne']

lemma x0_re : x0.re = (P 1).re - W/2 := by
  have h := project_rr
  rw [mul_sub,h6,Complex.sub_re,Complex.neg_re,p12_re] at h
  rw [x0,x1,Complex.sub_re,Complex.neg_re,
    show (conj u * (Complex.I * rr)).re = u.im * rr by simp]
  linarith only [h]

lemma A_re : A.re = (P 6).re := by simp [A]
lemma B_re : B.re = (P 1).re := by simp [B]

lemma M_re : M.re = (P 1).re - W/2 := by
  simp [M,A_re,B_re,W]
  ring

lemma O_re : O.re = (P 1).re := by simp [O,M_re]
lemma N_re : N.re = (P 1).re := by simp [N,O_re]
lemma V_re : V.re = (P 1).re := by simp [V_eq,x0_re]

lemma U_re : U.re = (P 6).re := by
  simp [U_eq,x0_re,W]
  ring

lemma TR_re : TopR.re = (P 1).re := by simp [TopR,O_re]

lemma TL_re : TopL.re = (P 6).re := by simp [TopL,TR_re,W]

lemma V_U : V = U + W := by rw [V_eq,U_eq];ring
lemma TR_TL : TopR = TopL + W := by rw [TopL,sub_add_cancel]

lemma TL_U : TopL = U + H * Complex.I := by
  apply Complex.ext <;> simp [H,TL_re,U_re]

def boundaryBox : Form := fun e => e U V + e V TopR + e TopR TopL + e TopL U

lemma rect_shape : Frame (box U W H) boundaryBox :=
  box_frame width_pos height_pos V_U TR_TL TL_U

lemma midpoint_AB : 2*M = A+B := by rw [M];ring
lemma midpoint_JK : 2*M = J+K := by rw [midpoint_AB,J,K];ring

lemma hJ : (conj u * J).re = (conj u * C).re := by
  have h := V_re
  rw [V,mul_sub,Complex.add_re,Complex.sub_re,p12_re] at h
  linarith only [h]

lemma hK : (conj u * K).re = (conj u * C).re := by
  have h := U_re
  rw [U,mul_sub,Complex.add_re,Complex.sub_re,p7_re] at h
  linarith only [h]

lemma half_re (t : ℂ) : (t / 2).re = t.re / 2 := by simp

lemma hM : (conj u * M).re = (conj u * C).re := by
  have e : conj u * M = (conj u * J + conj u * K)/2 := by
    rw [← mul_add,← midpoint_JK]
    ring
  rw [e]
  rw [half_re,Complex.add_re,hJ,hK]
  ring

lemma qb_q : conj q * q = 1 := by rw [mul_comm,cancel_unit q_unit]

lemma qb_v : conj q * v = P 1 - P 12 := by
  rw [v,aa,bb,← mul_add,← mul_assoc,qb_q,one_mul,a0,b0]
  ring

lemma qb_v_re : (conj q * v).re = 0 := by rw [qb_v,Complex.sub_re,p12_re,sub_self]

lemma q_re : q.re = q0 := by simp [q]

lemma q_proj : q0 * W = d0.re + d0.re := by
  rw [q0,div_mul_cancel₀ _ width_pos.ne']

lemma qb_L : (conj q * L).re = (conj q * M).re := by
  have h : conj q * L = conj q * M + conj q * (W:ℂ)/2 - conj q * v - d0 := by
    rw [L,D,O,mul_sub,← mul_assoc (conj q) q,qb_q]
    ring
  have hw : (conj q * (W:ℂ)).re = q0 * W := by simp [q_re]
  rw [h,Complex.sub_re,Complex.sub_re,Complex.add_re,qb_v_re]
  rw [half_re,hw,q_proj]
  ring

lemma qb_X : (conj q * X).re = (conj q * M).re := by
  have h : (conj q * v/2).re = 0 := by rw [half_re,qb_v_re,zero_div]
  rw [X,mul_sub,mul_div_assoc',Complex.sub_re,h,sub_zero]

lemma qb_x5 : (conj q * x5).re = (conj q * M).re := by
  rw [x5,mul_add,Complex.add_re,qb_v_re,add_zero,qb_L]

lemma qb_x7 : (conj q * x7).re = (conj q * M).re := by
  rw [x7,mul_add,Complex.add_re,qb_v_re,add_zero,qb_X]

lemma horizontal_row : X.im = Z.im ∧ Y.im = Z.im ∧ N.im = Z.im := by
  simp [X,Y,Z,N,D,O,eta]
  ring

lemma x7_height : x7.im = TopR.im := by
  simp [x7,X,TopR,O,eta]
  ring

lemma x1_blend : x1 = P 10 + (P 9 - P 10) / 4 := by
  rw [x1,C,mul_add,mul_div_assoc',mul_sub,h_shift,h_shift]
  change -(-P 10 + (-P 9 - -P 10) / 4) = _
  ring

lemma halfDR : E4 + R = 2 * D := by
  rw [R,E4,E3,E2,E1,L,d0,aa,bb,gg]
  ring

lemma x6_eq : x6 = R + bb := by
  have h := halfDR
  rw [R] at h
  rw [x6,v,R]
  linear_combination h

lemma halfZX : R + x6 = 2 * Z := by
  rw [x6_eq,R,Z,D,v]
  ring

lemma horizontal (e : a.im = b.im) (p : ℂ) : ray p a b = 0 := by
  have h : ∀ a b : ℂ, a.im = b.im → up p a b = 0 :=
    fun _ _ he => if_neg fun q => (he.ge.trans q.1).not_gt q.2.1
  rw [ray,h _ _ e,h _ _ e.symm,sub_self]

lemma vertical (ha : a.re = b.re) (hc : c.re = b.re) : area2 a b c = 0 := by
  simp [area2,ha,hc]

lemma slant {r : ℂ} (h : ‖r‖ = 1)
    (ha : (r*a).re = (r*b).re) (hc : (r*c).re = (r*b).re) : area2 a b c = 0 := by
  rw [← det_times r a b c h]
  exact vertical ha hc

lemma quarter_collinear (h : b = c + (a-c)/4) : area2 a b c = 0 := by
  rw [h]
  simp [area2]
  ring

lemma midway (h : a+c = 2*b) : area2 a b c = 0 := by
  have e : b = (a+c)/2 := by rw [h]; ring
  rw [e]
  simp [area2]
  ring

lemma f13split : area2 (P 3) C (P 4) = 0 := quarter_collinear rfl
lemma fboxsplit : area2 (P 9) x1 (P 10) = 0 := quarter_collinear x1_blend

lemma loop3 (h : area2 a b c = 0) (p : ℂ) :
    ray p a b + ray p b c + ray p c a = 0 := by
  rw [ray_flip p a c,ray_split h p]
  omega

lemma loop4 {d : ℂ} (h : area2 a b c = 0) (k : area2 a c d = 0) (p : ℂ) :
    ray p a b + ray p b c + ray p c d + ray p d a = 0 := by
  rw [← ray_split h p]
  exact loop3 k p

lemma loop5 {d e : ℂ} (h : area2 a b c = 0) (k : area2 a c d = 0)
    (t : area2 a d e = 0) (p : ℂ) :
    ray p a b + ray p b c + ray p c d + ray p d e + ray p e a = 0 := by
  rw [← ray_split h p]
  exact loop4 k t p

lemma sum9 (f : Fin 9 → ℤ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
  simp [Fin.sum_univ_succ]

lemma source_sum (p : ℂ) :
    (∑ i, pieces i (ray p)) = piece1 (ray p) + (piece2 (ray p) + (piece3 (ray p) + (piece4 (ray p) +
        (piece5 (ray p) + (piece6 (ray p) + (piece7 (ray p) + (piece8 (ray p) + (piece9 (ray p))))))))) := by
  rw [sum9]
  rfl

/- Cancel the inner edges on the original side. -/
lemma source_border (p : ℂ) :
    (∑ i, pieces i (ray p)) = boundary13 (ray p) := by
  rw [source_sum]
  simp only [piece1,span1,piece2,span2,piece3,span3,piece4,span4,piece5,span5,piece6,span6,piece7,
        span7,piece8,span8,piece9,span9,boundary13]
  rw [ray_split f13split p,ray_split (show area2 (P 6) A (P 7) = 0 from
    vertical A_re.symm (p7_re.trans A_re.symm)) p]
  have hn : ‖conj u‖ = 1 := by rw [Complex.norm_conj,u_unit]
  have hq : ‖conj q‖ = 1 := by rw [Complex.norm_conj,q_unit]
  have l1 : ray p J C + ray p C K + ray p K M + ray p M J = 0 :=
    loop4 (slant hn hJ hK) (slant hn (hJ.trans hK.symm) (hM.trans hK.symm)) p
  have l2 : ray p B (P 1) + ray p (P 1) (P 12) + ray p (P 12) N + ray p N B = 0 :=
    loop4 (vertical B_re p12_re) (vertical (B_re.trans p12_re.symm)
      (N_re.trans p12_re.symm)) p
  have l3 : ray p L M + ray p M X + ray p X L = 0 :=
    loop3 (slant hq qb_L qb_X) p
  obtain ⟨hx,hy,hn'⟩ := horizontal_row
  rw [horizontal hn' p,horizontal (hx.trans hn'.symm) p,
    horizontal (hy.trans hx.symm) p,horizontal hy.symm p]
  rw [ray_flip p (P 6) F1,ray_flip p F1 F2,ray_flip p F2 C,
    ray_flip p C G1,ray_flip p G1 G2,ray_flip p G2 (P 1),
    ray_flip p J A,ray_flip p B K,ray_flip p L E1,
    ray_flip p E1 E2,ray_flip p E2 E3,ray_flip p E3 E4,
    ray_flip p E4 D,ray_flip p Y D,ray_flip p D R,
    ray_flip p R Z]
  omega

/- Motions and their images. Only piece 4 is turned over. -/
def mv1 := spin (conj u) (P 12 - conj u * C) (by rw [Complex.norm_conj,u_unit])
def mv2 := spin (conj u) (P 7 - conj u * C) (by rw [Complex.norm_conj,u_unit])
def mv3 := spin (-(q * P 8)) (E1 + q * P 8 * P 6) (by simp [q_unit,P_unit])
def mv4 := reflect (q * P 2) (E3 - q * P 2 * conj C) (by simp [q_unit,P_unit])
def mv5 := spin q (L - q * P 12) q_unit
def mv6 := still
def mv7 := spin (-1) (2*M) (by simp)
def mv8 := spin 1 v (by simp)
def mv9 := spin (-1) (2*Z) (by simp)

def motions : Fin 9 → Motion := ![mv1,mv2,mv3,mv4,mv5,mv6,mv7,mv8,mv9]

def dst1 : Form := fun e =>
  e x0 V + e V (P 12) + e (P 12) (P 11) + e (P 11) (P 10) + e (P 10) x1 + e x1 x0

def dst2 : Form := fun e =>
  e U x0 + e x0 x1 + e x1 (P 9) + e (P 9) (P 8) + e (P 8) (P 7) + e (P 7) U

def dst3 : Form := fun e =>
  e E1 E2 + e E2 x2 + e x2 x3 + e x3 x4 + e x4 x5 + e x5 E1

def dst4 : Form := fun e =>
  e E4 R + e R x6 + e x6 x2 + e x2 E2 + e E2 E3 + e E3 E4

def dst5 : Form := fun e =>
  e L E1 + e E1 x5 + e x5 L

def dst6 : Form := piece6

def dst7 : Form := fun e =>
  e M x7 + e x7 TopL + e TopL A + e A J + e J M

def dst8 : Form := fun e =>
  e x7 x5 + e x5 x4 + e x4 x3 + e x3 x2 + e x2 x6 + e x6 O + e O TopR + e TopR x7

def dst9 : Form := fun e =>
  e N O + e O x6 + e x6 Z + e Z N

lemma place1 (p : ℂ) : piece1 (mv1.edge p) = dst1 (ray p) := by
  have go : ∀ t : ℂ, mv1.iso t = P 12 + conj u * (t-C) := by
    intro t
    change P 12 - conj u*C + conj u*t = _
    ring
  have e1 : mv1.iso A = x0 := by rw [go,mul_sub,hA,x0,x1];ring
  have e2 : mv1.iso J = V := go J
  have e3 : mv1.iso C = P 12 := by simp [go]
  have e4 : mv1.iso F2 = P 11 := by
    rw [go,F2,mul_sub,mul_sub,mul_add,h6,h_shift 5]
    norm_num
    ring
  have e5 : mv1.iso F1 = P 10 := by
    rw [go,F1,mul_sub,mul_sub,mul_add,h6,h_shift 4]
    norm_num
    ring
  have e6 : mv1.iso (P 6) = x1 := by rw [go,mul_sub,h6,x1];ring
  simp only [piece1,span1,Motion.edge,show mv1.sg = 1 from rfl,
    e1,e2,e3,e4,e5,e6,one_mul,dst1]
  omega

lemma place2 (p : ℂ) : piece2 (mv2.edge p) = dst2 (ray p) := by
  have go : ∀ t : ℂ, mv2.iso t = P 7 + conj u * (t-C) := by
    intro t
    change P 7 - conj u*C + conj u*t = _
    ring
  have e1 : mv2.iso K = U := go K
  have e2 : mv2.iso B = x0 := by rw [go,mul_sub,hB,x0,x1];ring
  have e3 : mv2.iso (P 1) = x1 := by rw [go,mul_sub,h1,x1];ring
  have e4 : mv2.iso G2 = P 9 := by
    rw [go,G2,mul_sub,mul_sub,mul_add,h1,h_shift 3]
    norm_num
    ring
  have e5 : mv2.iso G1 = P 8 := by
    rw [go,G1,mul_sub,mul_sub,mul_add,h1,h_shift 2]
    norm_num
    ring
  have e6 : mv2.iso C = P 7 := by simp [go]
  simp only [piece2,span2,Motion.edge,show mv2.sg = 1 from rfl,
    e1,e2,e3,e4,e5,e6,one_mul,dst2]

lemma g0_eq : g0 = P 12 - P 11 := by
  rw [g0,a0,mul_sub,mul_one,P_mul]
  exact congrArg (P 12 - ·) (P_period 11)

lemma p13e : P (8+5) = 1 := P_thirteen
lemma p14e : P (8+6) = P 1 := P_period 1

lemma hex3g : q * (P 8 * (P 4 - C)) = gg/4 := by
  have e : P 8 * (P 4 - C) = g0/4 := by
    rw [C,g0_eq]
    have h1' : P 8 * P 4 = P 12 := P_mul 8 4
    have h2' : P 8 * P 3 = P 11 := P_mul 8 3
    linear_combination h1'/4 - h2'/4
  rw [e,mul_div_assoc',gg]

lemma hex3a : q * (P 8 * (P 5 - P 4)) = aa := by
  rw [mul_sub (P 8),P_mul,P_mul,p13e,aa,a0]

lemma hex3b : q * (P 8 * (P 6 - P 5)) = bb := by
  rw [mul_sub (P 8),P_mul,P_mul,p14e,p13e,bb,b0]

lemma place3 (p : ℂ) : piece3 (mv3.edge p) = dst3 (ray p) := by
  have go : ∀ t : ℂ, mv3.iso t = E1 - q * (P 8 * (t - P 6)) := by
    intro t
    change E1 + q * P 8 * P 6 + -(q * P 8) * t = _
    ring
  have e1 : mv3.iso (P 6) = E1 := by simp [go]
  have e2 : mv3.iso F1 = E2 := by
    rw [go,F1,E2]
    linear_combination hex3g
  have e3 : mv3.iso F2 = x2 := by
    rw [go,F2,x2,E2]
    linear_combination hex3g + hex3a
  have e4 : mv3.iso C = x3 := by
    rw [go,x3,E2,v]
    linear_combination hex3g + hex3a + hex3b
  have e5 : mv3.iso (P 4) = x4 := by
    rw [go,x4,v]
    linear_combination hex3a + hex3b
  have e6 : mv3.iso (P 5) = x5 := by
    rw [go,x5,E1,v]
    linear_combination hex3b
  simp only [piece3,span3,Motion.edge,show mv3.sg = 1 from rfl,
    e1,e2,e3,e4,e5,e6,one_mul,dst3]
  omega

lemma hex4b : q * (P 2 * (conj (P 1) - conj (P 2))) = bb := by
  rw [P_conj 1 12 rfl,P_conj 2 11 rfl,mul_sub (P 2),P_mul,P_mul,bb,b0]
  rw [show P (2+12) = P 1 from P_period 1, show P (2+11) = 1 from P_thirteen]

lemma hex4a : q * (P 2 * (conj (P 2) - conj (P 3))) = aa := by
  rw [P_conj 2 11 rfl,P_conj 3 10 rfl,mul_sub (P 2),P_mul,P_mul,aa,a0]
  rw [show P (2+11) = 1 from P_thirteen]

lemma hex4g : q * (P 2 * (conj (P 3) - conj C)) = gg - gg / 4 := by
  have h : P 2 * (conj (P 3) - conj (P 4)) = g0 := by
    rw [P_conj 3 10 rfl,P_conj 4 9 rfl,mul_sub,P_mul,P_mul,g0_eq]
  have e : conj C = conj (P 4) + (conj (P 3) - conj (P 4))/4 := by
    simp [C, show conj (4 : ℂ) = 4 from map_ofNat (starRingEnd ℂ) 4]
  rw [e,gg]
  linear_combination (3*q/4) * h

lemma R_eq : R = E4 + aa := by
  have h := halfDR
  rw [R] at h
  rw [R]
  linear_combination -h

lemma place4 (p : ℂ) : piece4 (mv4.edge p) = dst4 (ray p) := by
  have go : ∀ t : ℂ, mv4.iso t = E3 + q * (P 2 * (conj t - conj C)) := by
    intro t
    change E3 - q * P 2 * conj C + q * P 2 * conj t = _
    ring
  have e1 : mv4.iso C = E3 := by simp [go]
  have e2 : mv4.iso G1 = E2 := by
    rw [go,G1,map_sub,map_add,E3]
    linear_combination hex4b
  have e3 : mv4.iso G2 = x2 := by
    rw [go,G2,map_sub,map_add,E3,x2]
    linear_combination hex4b + hex4a
  have e4 : mv4.iso (P 1) = x6 := by
    rw [go,x6,E4,v]
    linear_combination hex4b + hex4a + hex4g
  have e5 : mv4.iso (P 2) = R := by
    rw [go,R_eq,E4]
    linear_combination hex4a + hex4g
  have e6 : mv4.iso (P 3) = E4 := by
    rw [go,E4]
    linear_combination hex4g
  simp only [piece4,span4,Motion.edge,show mv4.sg = -1 from rfl,
    e1,e2,e3,e4,e5,e6,neg_one_mul,dst4]
  rw [ray_flip p E2 E3,ray_flip p x2 E2,ray_flip p x6 x2,
    ray_flip p R x6,ray_flip p E4 R,ray_flip p E3 E4]
  omega

lemma place5 (p : ℂ) : piece5 (mv5.edge p) = dst5 (ray p) := by
  have go : ∀ t : ℂ, mv5.iso t = L + q * (t-P 12) := by
    intro t
    change L - q*P 12 + q*t = _
    ring
  have e1 : mv5.iso (P 12) = L := by simp [go]
  have e2 : mv5.iso (P 0) = E1 := by rw [go,P_zero,E1,aa,a0]
  have e3 : mv5.iso (P 1) = x5 := by rw [go,x5,v,aa,bb,a0,b0];ring
  simp only [piece5,span5,Motion.edge,show mv5.sg = 1 from rfl,
    e1,e2,e3,one_mul,dst5]

lemma place6 (p : ℂ) : piece6 (mv6.edge p) = dst6 (ray p) := by
  have h : mv6.edge p = ray p := funext fun a => funext fun b => one_mul _
  rw [h]
  rfl

lemma place7 (p : ℂ) : piece7 (mv7.edge p) = dst7 (ray p) := by
  have go : ∀ t : ℂ, mv7.iso t = 2*M-t := by
    intro t
    change 2*M + (-1)*t = _
    ring
  have e1 : mv7.iso M = M := by rw [go];ring
  have e2 : mv7.iso X = x7 := by rw [go,x7,X];ring
  have e3 : mv7.iso N = TopL := by rw [go,TopL,N,TopR,O];ring
  have e4 : mv7.iso B = A := by rw [go,midpoint_AB,add_sub_cancel_right]
  have e5 : mv7.iso K = J := by rw [go,midpoint_JK,add_sub_cancel_right]
  simp only [piece7,span7,Motion.edge,show mv7.sg = 1 from rfl,
    e1,e2,e3,e4,e5,one_mul,dst7]
  omega

lemma place8 (p : ℂ) : piece8 (mv8.edge p) = dst8 (ray p) := by
  have go : ∀ t : ℂ, mv8.iso t = t+v := by
    intro t
    change v + 1*t = _
    ring
  have e1 : mv8.iso X = x7 := go X
  have e2 : mv8.iso L = x5 := go L
  have e3 : mv8.iso E1 = x4 := go E1
  have e4 : mv8.iso E2 = x3 := go E2
  have e5 : mv8.iso E3 = x2 := by rw [go,x2,E3,v];ring
  have e6 : mv8.iso E4 = x6 := go E4
  have e7 : mv8.iso D = O := by rw [go,D,sub_add_cancel]
  have e8 : mv8.iso Y = TopR := by rw [go,Y,D,TopR];ring
  simp only [piece8,span8,Motion.edge,show mv8.sg = 1 from rfl,
    e1,e2,e3,e4,e5,e6,e7,e8,one_mul,dst8]
  omega

lemma place9 (p : ℂ) : piece9 (mv9.edge p) = dst9 (ray p) := by
  have go : ∀ t : ℂ, mv9.iso t = 2*Z-t := by
    intro t
    change 2*Z + (-1)*t = _
    ring
  have e1 : mv9.iso Y = N := by rw [go,Y,D,Z,N];ring
  have e2 : mv9.iso D = O := by rw [go,D,Z];ring
  have e3 : mv9.iso R = x6 := by rw [go,← halfZX,add_sub_cancel_left]
  have e4 : mv9.iso Z = Z := by rw [go];ring
  simp only [piece9,span9,Motion.edge,show mv9.sg = 1 from rfl,
    e1,e2,e3,e4,one_mul,dst9]

lemma target_sum (p : ℂ) :
    (∑ i, pieces i ((motions i).edge p)) =
    dst1 (ray p) + (dst2 (ray p) + (dst3 (ray p) + (dst4 (ray p) + (dst5 (ray p) + (dst6 (ray p) +
        (dst7 (ray p) + (dst8 (ray p) + (dst9 (ray p))))))))) := by
  rw [sum9]
  change piece1 (mv1.edge p) + (piece2 (mv2.edge p) + (piece3 (mv3.edge p) + (piece4 (mv4.edge p) +
        (piece5 (mv5.edge p) + (piece6 (mv6.edge p) + (piece7 (mv7.edge p) + (piece8 (mv8.edge p) +
        (piece9 (mv9.edge p))))))))) = _
  rw [place1,place2,place3,place4,place5,place6,place7,place8,place9]

lemma target_border (p : ℂ) :
    (∑ i, pieces i ((motions i).edge p)) = boundaryBox (ray p) := by
  have l1 : ray p V (P 12) + ray p (P 12) N + ray p N O + ray p O TopR + ray p TopR V = 0 :=
    loop5 (vertical (V_re.trans p12_re.symm) (N_re.trans p12_re.symm))
      (vertical (V_re.trans N_re.symm) (O_re.trans N_re.symm))
      (vertical (V_re.trans O_re.symm) (TR_re.trans O_re.symm)) p
  rw [ray_flip p V TopR] at l1
  have l2 : ray p TopL A + ray p A (P 7) + ray p (P 7) U + ray p U TopL = 0 :=
    loop4 (vertical (TL_re.trans A_re.symm) (p7_re.trans A_re.symm))
      (vertical (TL_re.trans p7_re.symm) (U_re.trans p7_re.symm)) p
  rw [ray_flip p TopL U] at l2
  have hq : ‖conj q‖ = 1 := by rw [Complex.norm_conj,q_unit]
  have l3 : ray p x5 L + ray p L M + ray p M x7 + ray p x7 x5 = 0 :=
    loop4 (slant hq (qb_x5.trans qb_L.symm) qb_L.symm) (slant hq qb_x5 qb_x7) p
  have l4 := loop3 (midway ((add_comm R E4).trans halfDR)) p
  have l5 := loop3 (midway ((add_comm x6 R).trans halfZX)) p
  have t : TopL.im = TopR.im := by simp [TopL]
  have h : U.im = x0.im := by simp [U_eq]
  have k : V.im = x0.im := by simp [V_eq]
  rw [target_sum]
  simp only [dst1,dst2,dst3,dst4,dst5,dst6,piece6,span6,dst7,dst8,dst9,boundaryBox]
  rw [horizontal (h.trans k.symm) p,horizontal h p,horizontal k.symm p,
    horizontal t.symm p,horizontal (x7_height.trans t.symm) p,horizontal x7_height.symm p]
  rw [ray_split fboxsplit p,ray_flip p (P 9) x1,ray_flip p x1 (P 10)]
  rw [ray_flip p x0 x1,ray_flip p x2 E2,ray_flip p E1 x5,
    ray_flip p (P 7) (P 8),ray_flip p (P 8) (P 9),ray_flip p (P 10) (P 11),
    ray_flip p (P 11) (P 12),ray_flip p E4 E3,ray_flip p E3 E2,
    ray_flip p E2 E1,ray_flip p E1 L,ray_flip p A J,
    ray_flip p J M,ray_flip p x5 x4,ray_flip p x4 x3,
    ray_flip p x3 x2,ray_flip p x2 x6,ray_flip p O x6,
    ray_flip p Z N]
  omega

theorem nine : attainable 13 9 :=
  dissection motions width_pos height_pos shape13 rect_shape shapes source_border target_border

end Nine

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362939.main) := by
  intro h
  have least := h (10 : Fin 14)
  have bad : (10 : ℕ) ≤ 9 := least.2 Nine.nine
  exact (by decide : ¬ (10 : ℕ) ≤ 9) bad

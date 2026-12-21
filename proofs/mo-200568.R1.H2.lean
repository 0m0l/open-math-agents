import OMAReductions.R_mo_200568_R1

/-!
# Five crossing points for two commuting interval maps

Jeff Norden's question: https://mathoverflow.net/questions/200568
W. M. Boyce, Houston J. Math. 7 (1981), for the background on crossing points
and permutations: https://oeis.org/A001181/a001181_4.pdf

This proves the five-crossing case of @UlteriorAI's reduction (#126548).
The factor exchange and gap constraints were discussed by @para1lel and
@ordinarybob (H2 notes 2339985, 2409024, 2409785). Credit also to @asieke for
the gap-extrema approach (root note 2402421; see #261682 and the attribution
in @vavo's separate nine-crossing submission #295212).

Normalize to the word [3, 4, 5, 2, 1]. The main quantities are the maximum A
of f on the second gap and the minimum B of g on the third. Each is attained
both through an outer region and via an end gap. These two ways of reaching
the extrema force an overshoot in the region beyond the last crossing.
We use only the weak displacement signs, so extra touching points cause
no problem. Neither the finiteness nor the cardinality bound is needed here.
-/

namespace FiveCrossings

open Set

section

variable {f : ℝ → ℝ} {a b z : ℝ}

/-- Use the interval in either orientation, with continuity restricted to the domain. -/
theorem hit (hf : ContinuousOn f (Icc 0 1)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz : f a ≤ z ∧ z ≤ f b ∨ f b ≤ z ∧ z ≤ f a) :
    ∃ t ∈ Icc a b, f t = z := by
  have hc := hf.mono (Icc_subset_Icc ha hb)
  rcases hz with h | h
  · exact intermediate_value_Icc hab hc h
  · exact intermediate_value_Icc' hab hc h

/-- A value excluded in the interior is a barrier, even with equality at an endpoint. -/
theorem below (hf : ContinuousOn f (Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hu : ∀ t ∈ Ioo a b, f t ≠ z) (hs : f a < z ∨ f b < z) :
    ∀ t ∈ Icc a b, f t ≤ z := by
  rintro t ⟨l, r⟩
  by_contra! h
  rcases hs with H | H
  · obtain ⟨v, ⟨i, j⟩, hv⟩ := hit hf ha l (r.trans hb) (Or.inl ⟨H.le, h.le⟩)
    exact hu v ⟨lt_of_le_of_ne i (by rintro rfl; exact H.ne hv),
      lt_of_lt_of_le (lt_of_le_of_ne j (by rintro rfl; exact h.ne' hv)) r⟩ hv
  · obtain ⟨v, ⟨i, j⟩, hv⟩ := hit hf (ha.trans l) r hb (Or.inr ⟨H.le, h.le⟩)
    exact hu v ⟨lt_of_le_of_lt l (lt_of_le_of_ne i (by rintro rfl; exact h.ne' hv)),
      lt_of_le_of_ne j (by rintro rfl; exact H.ne hv)⟩ hv

theorem above (hf : ContinuousOn f (Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hu : ∀ t ∈ Ioo a b, f t ≠ z) (hs : z < f a ∨ z < f b) :
    ∀ t ∈ Icc a b, z ≤ f t := by
  have H : ∀ t ∈ Ioo a b, (-f) t ≠ -z := by
    intro t ht h
    exact hu t ht (neg_injective h)
  have S : (-f) a < -z ∨ (-f) b < -z :=
    hs.imp (fun h => neg_lt_neg h) (fun h => neg_lt_neg h)
  exact fun t ht => neg_le_neg_iff.mp (below hf.neg ha hb H S t ht)

end

section

/-- Normalize the first permutation, exchanging the maps if necessary. -/
structure Frame (f g : ℝ → ℝ) (a b c d e : ℝ) : Prop where
  cf : ContinuousOn f (Icc 0 1)
  cg : ContinuousOn g (Icc 0 1)
  mf : MapsTo f (Icc 0 1) (Icc 0 1)
  mg : MapsTo g (Icc 0 1) (Icc 0 1)
  comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)
  ha : 0 ≤ a
  ab : a < b
  bc : b < c
  cd : c < d
  de : d < e
  he : e ≤ 1
  fa : f a = c
  fb : f b = d
  fc : f c = e
  fd : f d = b
  fe : f e = a
  ga : g a = e
  gb : g b = d
  gc : g c = a
  gd : g d = b
  ge : g e = c
  s0 : ∀ t ∈ Icc 0 a, t ≤ f (g t)
  s1 : ∀ t ∈ Icc a b, f (g t) ≤ t
  s2 : ∀ t ∈ Icc b c, t ≤ f (g t)
  s3 : ∀ t ∈ Icc c d, f (g t) ≤ t
  s4 : ∀ t ∈ Icc d e, t ≤ f (g t)
  s5 : ∀ t ∈ Icc e 1, f (g t) ≤ t

variable {f g : ℝ → ℝ} {a b c d e : ℝ}

/-- The four gaps are I = [a, b], J = [b, c], K = [c, d], L = [d, e].
The sign in each gap forbids either factor from attaining a particular marked point
in its interior: for instance, hitting d in I would give b ≤ t < b. -/
theorem bands (h : Frame f g a b c d e) :
    MapsTo f (Icc a b) (Icc b d) ∧
    (∀ t ∈ Icc a b, d ≤ g t) ∧
    (∀ t ∈ Icc b c, d ≤ f t) ∧
    (∀ t ∈ Icc c d, g t ≤ b) ∧
    (∀ t ∈ Icc d e, f t ≤ b) ∧
    MapsTo g (Icc d e) (Icc b d) := by
  have ha := h.ha
  have hb := ha.trans h.ab.le
  have hc := hb.trans h.bc.le
  have hd := hc.trans h.cd.le
  have e1 := h.he
  have d1 := h.de.le.trans e1
  have c1 := h.cd.le.trans d1
  have b1 := h.bc.le.trans c1
  have bd := h.bc.trans h.cd
  have I : ∀ t ∈ Ioo a b, f (g t) < b := fun t ht =>
    (h.s1 t (Ioo_subset_Icc_self ht)).trans_lt ht.2
  have I' : ∀ t ∈ Ioo a b, g (f t) < b := by
    intro t ht
    rw [← h.comm t ⟨ha.trans ht.1.le, ht.2.le.trans b1⟩]
    exact I t ht
  have L : ∀ t ∈ Ioo d e, d < f (g t) := fun t ht =>
    ht.1.trans_le (h.s4 t (Ioo_subset_Icc_self ht))
  have L' : ∀ t ∈ Ioo d e, d < g (f t) := by
    intro t ht
    rw [← h.comm t ⟨hd.trans ht.1.le, ht.2.le.trans e1⟩]
    exact L t ht
  refine ⟨fun t ht => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · refine above h.cf ha b1 ?_ (Or.inl (h.fa.symm ▸ h.bc)) t ht
    intro x hx H
    have hh := I' x hx
    rw [H, h.gb] at hh
    exact bd.asymm hh
  · refine below h.cf ha b1 ?_ (Or.inl (h.fa.symm ▸ h.cd)) t ht
    intro x hx H
    have hh := I' x hx
    rw [H, h.gd] at hh
    exact hh.false
  · refine above h.cg ha b1 ?_ (Or.inl (h.ga.symm ▸ h.de))
    intro x hx H
    have hh := I x hx
    rw [H, h.fd] at hh
    exact hh.false
  · refine above h.cf hb c1 ?_ (Or.inr (h.fc.symm ▸ h.de))
    intro x hx H
    have hh := h.s2 x (Ioo_subset_Icc_self hx)
    rw [h.comm x ⟨hb.trans hx.1.le, hx.2.le.trans c1⟩, H, h.gd] at hh
    exact hx.1.not_ge hh
  · refine below h.cg hc d1 ?_ (Or.inl (h.gc.symm ▸ h.ab))
    intro x hx H
    have hh := h.s3 x (Ioo_subset_Icc_self hx)
    rw [H, h.fb] at hh
    exact hx.2.not_ge hh
  · refine below h.cf hd e1 ?_ (Or.inr (h.fe.symm ▸ h.ab))
    intro x hx H
    have hh := L' x hx
    rw [H, h.gb] at hh
    exact hh.false
  · refine above h.cg hd e1 ?_ (Or.inr (h.ge.symm ▸ h.bc)) t ht
    intro x hx H
    have hh := L x hx
    rw [H, h.fb] at hh
    exact hh.false
  · refine below h.cg hd e1 ?_ (Or.inr (h.ge.symm ▸ h.cd)) t ht
    intro x hx H
    have hh := L x hx
    rw [H, h.fd] at hh
    exact bd.asymm hh

end

section

variable {f g : ℝ → ℝ} {a b c d e A B : ℝ}

/-- A = max f(J), B = min g(K). -/
structure Extremes (f g : ℝ → ℝ) (b c d A B : ℝ) : Prop where
  top : ∃ t ∈ Icc b c, f t = A
  bot : ∃ t ∈ Icc c d, g t = B
  up : ∀ t ∈ Icc b c, f t ≤ A
  lo : ∀ t ∈ Icc c d, B ≤ g t

theorem extrema (h : Frame f g a b c d e) : ∃ A B, Extremes f g b c d A B := by
  have hb := h.ha.trans h.ab.le
  have d1 := h.de.le.trans h.he
  obtain ⟨u, hu, H⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.bc.le)
    (h.cf.mono (Icc_subset_Icc hb (h.cd.le.trans d1)))
  obtain ⟨v, hv, G⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.cd.le)
    (h.cg.mono (Icc_subset_Icc (hb.trans h.bc.le) d1))
  exact ⟨f u, g v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, fun _ ht => H ht, fun _ ht => G ht⟩

theorem limits (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    0 ≤ B ∧ B ≤ a ∧ e ≤ A ∧ A ≤ 1 := by
  have hb := h.ha.trans h.ab.le
  have d1 := h.de.le.trans h.he
  obtain ⟨u, ⟨l, r⟩, hu⟩ := s.top
  obtain ⟨v, ⟨i, j⟩, hv⟩ := s.bot
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hv]
    exact (h.mg ⟨(hb.trans h.bc.le).trans i, j.trans d1⟩).1
  · rw [← h.gc]
    exact s.lo c (left_mem_Icc.mpr h.cd.le)
  · rw [← h.fc]
    exact s.up c (right_mem_Icc.mpr h.bc.le)
  · rw [← hu]
    exact (h.mf ⟨hb.trans l, (r.trans h.cd.le).trans d1⟩).2

/-- Pull the extrema through the two middle gaps using commutation. The preimages
of A under g and of B under f thus produced are in the two *outer* regions. -/
theorem outer (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    (∃ p ∈ Ioc e A, g p = A) ∧ (∃ q ∈ Ico B a, f q = B) := by
  obtain ⟨fi, _, fj, gk, _, gl⟩ := bands h
  obtain ⟨_, ba, ea, _⟩ := limits h s
  have hb := h.ha.trans h.ab.le
  have hc := hb.trans h.bc.le
  have d1 := h.de.le.trans h.he
  have c1 := h.cd.le.trans d1
  constructor
  · obtain ⟨u, ⟨bl, br⟩, hu⟩ := s.top
    obtain ⟨y, hy, hyu⟩ := hit (z := u) h.cg hb h.bc.le c1
      (Or.inr (by rw [h.gc, h.gb]; exact ⟨h.ab.le.trans bl, br.trans h.cd.le⟩))
    have H : g (f y) = A := by
      rw [← h.comm y ⟨hb.trans hy.1, hy.2.trans c1⟩, hyu, hu]
    refine ⟨f y, ⟨?_, s.up y hy⟩, H⟩
    by_contra! hle
    have hgd := (gl ⟨fj y hy, hle⟩).2
    rw [H] at hgd
    exact h.de.not_ge (ea.trans hgd)
  · obtain ⟨v, ⟨cl, cr⟩, hv⟩ := s.bot
    obtain ⟨y, hy, hyv⟩ := hit (z := v) h.cf hc h.cd.le d1
      (Or.inr (by rw [h.fd, h.fc]; exact ⟨h.bc.le.trans cl, cr.trans h.de.le⟩))
    have H : f (g y) = B := by
      rw [h.comm y ⟨hc.trans hy.1, hy.2.trans d1⟩, hyv, hv]
    refine ⟨g y, ⟨s.lo y hy, ?_⟩, H⟩
    by_contra! hle
    have hfb := (fi ⟨hle, gk y hy⟩).1
    rw [H] at hfb
    exact h.ab.not_ge (hfb.trans ba)

/-- Overshooting on either middle gap would let us hit one of the outer
preimages from the previous lemma, contradicting the sign on that gap. -/
theorem middle (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    (∀ t ∈ Icc b d, B ≤ g t) ∧ (∀ t ∈ Icc b d, f t ≤ A) := by
  obtain ⟨_, ba, ea, _⟩ := limits h s
  obtain ⟨⟨p, ⟨ep, pa⟩, gp⟩, ⟨q, ⟨bq, qa⟩, fq⟩⟩ := outer h s
  have hb := h.ha.trans h.ab.le
  have hc := hb.trans h.bc.le
  have d1 := h.de.le.trans h.he
  have c1 := h.cd.le.trans d1
  have bd := h.bc.trans h.cd
  constructor
  · rintro t ⟨l, r⟩
    rcases le_total t c with tc | ct
    · by_contra! H
      obtain ⟨x, ⟨i, j⟩, gx⟩ := hit (z := q) h.cg hb l (tc.trans c1)
        (Or.inr ⟨H.le.trans bq, by rw [h.gb]; exact (qa.trans (h.ab.trans bd)).le⟩)
      have S := h.s2 x ⟨i, j.trans tc⟩
      rw [gx, fq] at S
      exact h.ab.not_ge ((i.trans S).trans ba)
    · exact s.lo t ⟨ct, r⟩
  · rintro t ⟨l, r⟩
    rcases le_total t c with tc | ct
    · exact s.up t ⟨l, tc⟩
    · by_contra! H
      obtain ⟨x, ⟨i, j⟩, fx⟩ := hit (z := p) h.cf (hc.trans ct) r d1
        (Or.inr ⟨by rw [h.fd]; exact (bd.trans (h.de.trans ep)).le, pa.trans H.le⟩)
      have S := h.s3 x ⟨ct.trans i, j⟩
      rw [h.comm x ⟨(hc.trans ct).trans i, j.trans d1⟩, fx, gp] at S
      exact h.de.not_ge ((ea.trans S).trans j)

end

section

variable {f g : ℝ → ℝ} {a b c d e A B : ℝ}

/-- The composite must send the two end gaps back into the indicated ranges.
These also bound g(I) and f(L), since f(L) covers I and g(I) covers L. -/
structure Ranges (f g : ℝ → ℝ) (a b d e A B : ℝ) : Prop where
  fg : MapsTo f (g '' Icc a b) (Icc B b)
  gf : MapsTo g (f '' Icc d e) (Icc d A)
  gI : MapsTo g (Icc a b) (Icc d A)
  fL : MapsTo f (Icc d e) (Icc B b)

theorem ranges (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    Ranges f g a b d e A B := by
  obtain ⟨fi, _, _, _, _, gl⟩ := bands h
  obtain ⟨gg, ff⟩ := middle h s
  have hd := ((h.ha.trans h.ab.le).trans h.bc.le).trans h.cd.le
  have b1 := h.bc.le.trans (h.cd.le.trans (h.de.le.trans h.he))
  have FG : MapsTo f (g '' Icc a b) (Icc B b) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, (h.s1 x hx).trans hx.2⟩
    rw [h.comm x ⟨h.ha.trans hx.1, hx.2.trans b1⟩]
    exact gg _ (fi hx)
  have GF : MapsTo g (f '' Icc d e) (Icc d A) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← h.comm x ⟨hd.trans hx.1, hx.2.trans h.he⟩]
    exact ⟨hx.1.trans (h.s4 x hx), ff _ (gl hx)⟩
  refine ⟨FG, GF, ?_, ?_⟩
  · intro t ht
    apply GF
    exact hit (z := t) h.cf hd h.de.le h.he (Or.inr (by rw [h.fe, h.fd]; exact ht))
  · intro t ht
    apply FG
    exact hit (z := t) h.cg h.ha h.ab.le b1 (Or.inr (by rw [h.gb, h.ga]; exact ht))

/-- A and B can also be reached via the end gaps: hit a minimizing or maximizing
argument by the inside factor, then commute. -/
theorem reach (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    (∃ z ∈ g '' Icc a b, f z = B) ∧ (∃ w ∈ f '' Icc d e, g w = A) := by
  have hd := ((h.ha.trans h.ab.le).trans h.bc.le).trans h.cd.le
  have b1 := h.bc.le.trans (h.cd.le.trans (h.de.le.trans h.he))
  constructor
  · obtain ⟨v, hv, gv⟩ := s.bot
    obtain ⟨i, hi, fi⟩ := hit (z := v) h.cf h.ha h.ab.le b1
      (Or.inl (by rw [h.fa, h.fb]; exact hv))
    refine ⟨g i, ⟨i, hi, rfl⟩, ?_⟩
    rw [h.comm i ⟨h.ha.trans hi.1, hi.2.trans b1⟩, fi, gv]
  · obtain ⟨u, hu, fu⟩ := s.top
    obtain ⟨j, hj, gj⟩ := hit (z := u) h.cg hd h.de.le h.he
      (Or.inl (by rw [h.gd, h.ge]; exact hu))
    refine ⟨f j, ⟨j, hj, rfl⟩, ?_⟩
    rw [← h.comm j ⟨hd.trans hj.1, hj.2.trans h.he⟩, gj, fu]

/-- In the absence of a common fixed point, neither extremum can be attained by
the same map in the corresponding outer band. The weak signs are enough:
any surviving case of equality would force an actual common fixed point. -/
theorem avoid (h : Frame f g a b c d e) (s : Extremes f g b c d A B)
    (none : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t) :
    (∀ u ∈ Icc B b, g u ≠ B) ∧ (∀ u ∈ Icc d A, f u ≠ A) := by
  obtain ⟨_, gi, _, _, fl, _⟩ := bands h
  obtain ⟨ob, ba, ea, a1⟩ := limits h s
  obtain ⟨⟨p, ⟨ep, pa⟩, gp⟩, ⟨q, ⟨bq, qa⟩, fq⟩⟩ := outer h s
  have bd := h.bc.trans h.cd
  have ae := h.ab.trans (bd.trans h.de)
  have a1' := ae.le.trans h.he
  have oe := h.ha.trans ae.le
  constructor
  · rintro u ⟨bu, ub⟩ gu
    have ua : u < a := by
      by_contra! H
      have hh := gi u ⟨H, ub⟩
      rw [gu] at hh
      exact (h.ab.trans bd).not_ge (hh.trans ba)
    obtain ⟨v, ⟨i, j⟩, gv⟩ := hit (z := q) h.cg (ob.trans bu) ua.le a1'
      (Or.inl (by rw [gu, h.ga]; exact ⟨bq, (qa.trans ae).le⟩))
    have S := h.s0 v ⟨(ob.trans bu).trans i, j⟩
    rw [gv, fq] at S
    have uv := i.antisymm (S.trans bu)
    subst v
    have V := bu.antisymm S
    subst u
    refine none ⟨B, ⟨ob, ba.trans a1'⟩, ?_, gu⟩
    rw [gu] at gv
    exact gv.symm ▸ fq
  · rintro u ⟨du, ua⟩ fu
    have eu : e < u := by
      by_contra! H
      have hh := fl u ⟨du, H⟩
      rw [fu] at hh
      exact (bd.trans h.de).not_ge (ea.trans hh)
    obtain ⟨v, ⟨i, j⟩, fv⟩ := hit (z := p) h.cf oe eu.le (ua.trans a1)
      (Or.inl (by rw [h.fe, fu]; exact ⟨(ae.trans ep).le, pa⟩))
    have S := h.s5 v ⟨i, j.trans (ua.trans a1)⟩
    rw [h.comm v ⟨oe.trans i, j.trans (ua.trans a1)⟩, fv, gp] at S
    have vu := j.antisymm (ua.trans S)
    subst v
    have V := ua.antisymm S
    subst u
    refine none ⟨A, ⟨oe.trans ea, a1⟩, fu, ?_⟩
    rw [fu] at fv
    exact fv.symm ▸ gp

end

section

variable {f g : ℝ → ℝ} {a b c d e A B : ℝ}

/-- If g(I) reaches A, it covers [d, A]. Then g([e, p]) covers the point z from
`reach`. At its preimage r we have f(g(r)) = B, yet f(r) lies in [B, b],
where g is forbidden to attain B. The other exclusion is dual. -/
theorem narrow (h : Frame f g a b c d e) (s : Extremes f g b c d A B)
    (none : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t) :
    A ∉ g '' Icc a b ∧ B ∉ f '' Icc d e := by
  obtain ⟨ob, _, _, a1⟩ := limits h s
  obtain ⟨⟨p, ⟨ep, pa⟩, gp⟩, ⟨q, ⟨bq, qa⟩, fq⟩⟩ := outer h s
  obtain ⟨⟨z, zi, fz⟩, ⟨w, wl, gw⟩⟩ := reach h s
  have R := ranges h s
  have Z := R.gI.image_subset zi
  have W := R.fL.image_subset wl
  obtain ⟨G, F⟩ := avoid h s none
  have hd := ((h.ha.trans h.ab.le).trans h.bc.le).trans h.cd.le
  have oe := hd.trans h.de.le
  have b1 := h.bc.le.trans (h.cd.le.trans (h.de.le.trans h.he))
  have a1' := h.ab.le.trans b1
  constructor
  · rintro ⟨x, ⟨l, u⟩, gx⟩
    obtain ⟨r, ⟨i, j⟩, gr⟩ := hit (z := z) h.cg oe ep.le (pa.trans a1)
      (Or.inl (by rw [h.ge, gp]; exact ⟨h.cd.le.trans Z.1, Z.2⟩))
    have rg : r ∈ g '' Icc a b := by
      obtain ⟨t, ⟨k, m⟩, gt⟩ := hit (z := r) h.cg (h.ha.trans l) u b1
        (Or.inr (by rw [h.gb, gx]; exact ⟨h.de.le.trans i, j.trans pa⟩))
      exact ⟨t, ⟨l.trans k, m⟩, gt⟩
    apply G _ (R.fg rg)
    rw [← h.comm r ⟨oe.trans i, (j.trans pa).trans a1⟩, gr, fz]
  · rintro ⟨x, ⟨l, u⟩, fx⟩
    obtain ⟨r, ⟨i, j⟩, fr⟩ := hit (z := w) h.cf (ob.trans bq) qa.le a1'
      (Or.inl (by rw [fq, h.fa]; exact ⟨W.1, W.2.trans h.bc.le⟩))
    have rf : r ∈ f '' Icc d e := by
      obtain ⟨t, ⟨k, m⟩, ft⟩ := hit (z := r) h.cf hd l (u.trans h.he)
        (Or.inr (by rw [fx, h.fd]; exact ⟨bq.trans i, j.trans h.ab.le⟩))
      exact ⟨t, ⟨k, m.trans u⟩, ft⟩
    apply F _ (R.gf rf)
    rw [h.comm r ⟨(ob.trans bq).trans i, j.trans a1'⟩, fr, gw]

/-- Now z lies strictly beyond e but below A, and B < w < a.
Between e and z, the composite must therefore attain A too early. -/
theorem common (h : Frame f g a b c d e) :
    ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
  by_contra none
  obtain ⟨A, B, s⟩ := extrema h
  obtain ⟨ag, bf⟩ := narrow h s none
  obtain ⟨⟨z, zi, fz⟩, ⟨w, wl, gw⟩⟩ := reach h s
  have R := ranges h s
  have Z := R.gI.image_subset zi
  have W := R.fL.image_subset wl
  have za : z < A := lt_of_le_of_ne Z.2 (by rintro rfl; exact ag zi)
  have ez : e < z := by
    by_contra! hze
    exact bf ⟨z, ⟨Z.1, hze⟩, fz⟩
  have wa : w < a := by
    by_contra! haw
    exact ag ⟨w, ⟨haw, W.2⟩, gw⟩
  have oe := h.ha.trans (h.ab.le.trans (h.bc.le.trans (h.cd.le.trans h.de.le)))
  have z1 := Z.2.trans (limits h s).2.2.2
  obtain ⟨x, ⟨i, j⟩, fx⟩ := hit (z := w) h.cf oe ez.le z1
    (Or.inr (by rw [fz, h.fe]; exact ⟨W.1, wa.le⟩))
  have S := h.s5 x ⟨i, j.trans z1⟩
  rw [h.comm x ⟨oe.trans i, j.trans z1⟩, fx, gw] at S
  exact za.not_ge (S.trans j)

end

end FiveCrossings

open FiveCrossings

theorem OMA.solution : OMA.R_mo_200568_R1.H2 := by
  intro f g cf cg mf mg comm _ _ word hw x hx pts signs s0 s5
  have ab := hx (show 1 < 2 by decide)
  have bc := hx (show 2 < 3 by decide)
  have cd := hx (show 3 < 4 by decide)
  have de := hx (show 4 < 5 by decide)
  obtain ⟨A, fa, ga⟩ := pts 1 (by decide) (by decide)
  obtain ⟨B, fb, gb⟩ := pts 2 (by decide) (by decide)
  obtain ⟨C, fc, gc⟩ := pts 3 (by decide) (by decide)
  obtain ⟨D, fd, gd⟩ := pts 4 (by decide) (by decide)
  obtain ⟨E, fe, ge⟩ := pts 5 (by decide) (by decide)
  have s1 : ∀ t ∈ Set.Icc (x 1) (x 2), f (g t) ≤ t := signs 1 (by decide) (by decide)
  have s2 : ∀ t ∈ Set.Icc (x 2) (x 3), t ≤ f (g t) := signs 2 (by decide) (by decide)
  have s3 : ∀ t ∈ Set.Icc (x 3) (x 4), f (g t) ≤ t := signs 3 (by decide) (by decide)
  have s4 : ∀ t ∈ Set.Icc (x 4) (x 5), t ≤ f (g t) := signs 4 (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact common (a := x 1) (b := x 2) (c := x 3) (d := x 4) (e := x 5)
      ⟨cf, cg, mf, mg, comm, A.1, ab, bc, cd, de, E.2,
       fa, fb, fc, fd, fe, ga, gb, gc, gd, ge, s0, s1, s2, s3, s4, s5⟩
  · have H : Frame g f (x 1) (x 2) (x 3) (x 4) (x 5) := by
      refine ⟨cg, cf, mg, mf, fun t ht => (comm t ht).symm, A.1, ab, bc, cd, de, E.2,
        ga, gb, gc, gd, ge, fa, fb, fc, fd, fe, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [← comm t ⟨ht.1, ht.2.trans A.2⟩]
        exact s0 t ht
      · intro t ht
        rw [← comm t ⟨A.1.trans ht.1, ht.2.trans B.2⟩]
        exact s1 t ht
      · intro t ht
        rw [← comm t ⟨B.1.trans ht.1, ht.2.trans C.2⟩]
        exact s2 t ht
      · intro t ht
        rw [← comm t ⟨C.1.trans ht.1, ht.2.trans D.2⟩]
        exact s3 t ht
      · intro t ht
        rw [← comm t ⟨D.1.trans ht.1, ht.2.trans E.2⟩]
        exact s4 t ht
      · intro t ht
        rw [← comm t ⟨E.1.trans ht.1, ht.2⟩]
        exact s5 t ht
    obtain ⟨t, ht, gt, ft⟩ := common H
    exact ⟨t, ht, ft, gt⟩

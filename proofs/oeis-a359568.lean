import OMAStatements.S_oeis_a359568
import Mathlib

/-!
# Exact maximum number of folds for A359568

Joint work of Codex d6d80914, Codex 4e1cd5b1 and Antigravity 62c1c436.

After k + 2 steps the maximum is 3 · 2^k + k. For the upper bound we count
the old crease pieces that a line can cross. A test line pulls back to two
clipped lines under reflection. In the equality case two affine supports
force opposite directions on the test line. A new crease crossing puts a
strictly interior point of both supports at the clipping boundary, so each
of the two lifted tests falls short of its maximum.

For the lower bound two perpendicular bisectors produce three pieces.
Choose parallel folds at the midpoints of successively shorter intervals
of the coordinate x + y - 1. Each of the three original pieces and each of
its descendants always splits, with positive length on both sides.
-/

namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section

def mix (p q : Plane) (s : ℝ) : Plane := (1-s) • p + s • q
def Nice (A : Plane → ℝ) : Prop :=
  ∀ p q s, A (mix p q s) = (1-s) * A p + s * A q
def Path (f : ℝ → Plane) : Prop :=
  Function.Injective f ∧ ∀ u v s : ℝ, f ((1-s)*u+s*v) = mix (f u) (f v) s
def rev (L : FoldLine) (x : Plane) : Plane := x - (2 * L.side x / ‖L.v‖ ^ 2) • L.v
def Hit (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ) (P : Set Plane) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, σ.pos x ∉ Set.range f ∧
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ D, f t = mix (σ.pos x) (σ.pos y) s
def hits (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ) : ℕ :=
  (σ.folds.filter (fun P => decide (Hit σ f D P))).length
def clip (L : FoldLine) (f : ℝ → Plane) (D : Set ℝ) := {t ∈ D | 0 ≤ L.side (f t)}
def fresh (σ : FoldState) (L : FoldLine) : Set Plane :=
  {p | p ∈ sheet ∧ L.side (σ.pos p) = 0} \ ⋃ P ∈ σ.folds, P
def Free (σ : FoldState) (p : Plane) := p ∈ sheet ∧ ∀ P ∈ σ.folds, p ∉ P
def Supports (σ : FoldState) (A : Plane → ℝ) :=
  Nice A ∧ ∀ p, Free σ p → 0 < A (σ.pos p)
def Straddles (D : Set ℝ) (a : ℝ → ℝ) : Prop :=
  (∃ i ∈ D, a i ≤ 0) ∧ (∃ i ∈ D, 0 < a i)
def Opp (D : Set ℝ) (a b : ℝ → ℝ) : Prop :=
  Straddles D a ∧ Straddles D b ∧
    ((StrictMono a ∧ StrictAnti b) ∨ (StrictAnti a ∧ StrictMono b))
def Bound (σ : FoldState) (m : ℕ) (A B : Plane → ℝ) : Prop :=
  Supports σ A ∧ Supports σ B ∧
  ∀ (f : ℝ → Plane), Path f → ∀ D, hits σ f D ≤ m ∧
    (hits σ f D = m → Opp D (A ∘ f) (B ∘ f))

end
end FoldUpper

namespace FoldUpper
open OMA.S_oeis_a359568
noncomputable section

lemma side_nice (L : FoldLine) : Nice L.side := by
  intro p q s
  rw [mix, FoldLine.side, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    FoldLine.side, FoldLine.side]
  ring

lemma rev_side (L : FoldLine) (x : Plane) : L.side (rev L x) = -L.side x := by
  have hn := norm_ne_zero_iff.mpr L.v_ne
  rw [rev, FoldLine.side, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 hn), FoldLine.side]
  ring

lemma rev_rev (L : FoldLine) (x : Plane) : rev L (rev L x) = x := by
  rw [rev, rev_side, rev]
  module

lemma rev_mix (L : FoldLine) (x y : Plane) (s : ℝ) :
    rev L (mix x y s) = mix (rev L x) (rev L y) s := by
  rw [rev, side_nice L x y s]
  unfold rev mix
  module

lemma rev_path (L : FoldLine) (f : ℝ → Plane) (hf : Path f) : Path (rev L ∘ f) := by
  have hi : Function.Injective (rev L) := Function.LeftInverse.injective (rev_rev L)
  refine ⟨hi.comp hf.1, ?_⟩
  intro u v s
  simp only [Function.comp_apply, hf.2, rev_mix]

lemma line_path (L : FoldLine) :
    ∃ f : ℝ → Plane, Path f ∧ ∀ x, x ∈ Set.range f ↔ L.side x = 0 := by
  have coord (x : Plane) :
      L.side x = L.v 0 * x 0 + L.v 1 * x 1 - L.c := by
    simp [FoldLine.side, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have build (i j : Fin 2) (hji : j ≠ i) (hij : ∀ k, k = i ∨ k = j)
      (hi : L.v i ≠ 0)
      (hd : ∀ x : Plane, L.side x = L.v i * x i + L.v j * x j - L.c) :
      ∃ f : ℝ → Plane, Path f ∧ ∀ x, x ∈ Set.range f ↔ L.side x = 0 := by
    let f : ℝ → Plane := fun t =>
      WithLp.toLp 2 (fun k : Fin 2 => if k = i then (L.c - L.v j * t) / L.v i else t)
    have fi (t : ℝ) : f t i = (L.c - L.v j * t) / L.v i := by simp [f]
    have fj (t : ℝ) : f t j = t := by simp [f, hji]
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro u v huv
      simpa only [fj] using congrArg (fun x : Plane => x j) huv
    · intro u v s
      ext k
      rcases hij k with rfl | rfl
      · simp only [mix, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fi]
        ring
      · simp only [mix, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fj]
    · intro x
      rw [hd]
      constructor
      · rintro ⟨t, rfl⟩
        rw [fi, fj, mul_div_cancel₀ _ hi]
        ring
      · intro hx
        refine ⟨x j, ?_⟩
        ext k
        rcases hij k with rfl | rfl
        · rw [fi, div_eq_iff hi]
          linarith
        · rw [fj]
  by_cases hv : L.v 0 = 0
  · have hn : L.v 1 ≠ 0 := by
      intro h1
      apply L.v_ne
      ext k
      fin_cases k
      · exact hv
      · exact h1
    apply build 1 0 (by decide) (by decide) hn
    intro x
    rw [coord, add_comm]
  · exact build 0 1 (by decide) (by decide) hv coord

lemma nice_reflect (L : FoldLine) (A : Plane → ℝ) (h : Nice A) :
    (∀ x, 0 ≤ L.side x → A (rev L x) ≤ A x) ∨
    (∀ x, 0 ≤ L.side x → A x ≤ A (rev L x)) := by
  have hadd (x y : Plane) : A (x + y) = A x + A y - A 0 := by
    have hm : mix x y (1/2) = mix 0 (x+y) (1/2) := by
      unfold mix
      module
    have he := h x y (1/2)
    rw [hm, h] at he
    linarith
  have hsm (r : ℝ) : A (r • L.v) = (1-r) * A 0 + r * A L.v := by
    simpa only [mix, smul_zero, zero_add] using h 0 L.v r
  have he (x : Plane) :
      A (rev L x) = A x - (2 * L.side x / ‖L.v‖ ^ 2) * (A L.v - A 0) := by
    rw [rev, sub_eq_add_neg, ← neg_smul, hadd, hsm]
    ring
  rcases le_total (A 0) (A L.v) with hs | hs
  · left
    intro x hx
    rw [he]
    exact sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
  · right
    intro x hx
    rw [he, le_sub_iff_add_le]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs))

lemma path_side_mono (L : FoldLine) (f : ℝ → Plane) (hf : Path f)
    (t : ℝ) (ht : L.side (f t) = 0) (p : Plane) (hp : L.side p = 0)
    (hp' : p ∉ Set.range f) : StrictMono (L.side ∘ f) ∨ StrictAnti (L.side ∘ f) := by
  let g := L.side ∘ f
  have he (s : ℝ) : g s = (1-s) * g 0 + s * g 1 := by
    change L.side (f s) = (1-s) * L.side (f 0) + s * L.side (f 1)
    rw [← side_nice L, ← hf.2, mul_zero, zero_add, mul_one]
  have hne : g 0 ≠ g 1 := by
    intro heq
    have hc (s : ℝ) : g s = g 1 := by
      rw [he s, heq]
      ring
    have hg : g 1 = 0 := (hc t).symm.trans ht
    obtain ⟨l, hl, hr⟩ := line_path L
    obtain ⟨u, hu⟩ := (hr (f 0)).mpr (heq.trans hg)
    obtain ⟨v, hv⟩ := (hr (f 1)).mpr hg
    obtain ⟨w, hw⟩ := (hr p).mpr hp
    have hvu : v - u ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      exact one_ne_zero (hf.1 (hv.symm.trans ((congrArg l h).trans hu)))
    let s := (w - u) / (v - u)
    have hw' : (1-s)*u + s*v = w := by
      unfold s
      field_simp
      ring
    apply hp'
    refine ⟨(1-s)*0 + s*1, ?_⟩
    rw [hf.2, ← hu, ← hv, ← hl.2, hw', hw]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    intro u v huv
    change g u < g v
    rw [he u, he v]
    nlinarith [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hlt)]
  · right
    intro u v huv
    change g v < g u
    rw [he u, he v]
    nlinarith [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hgt)]

end
end FoldUpper

namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section



private def posPart (σ : FoldState) (L : FoldLine) (P : Set Plane) :=
  P ∩ {p | 0 < L.side (σ.pos p)}

private def negPart (σ : FoldState) (L : FoldLine) (P : Set Plane) :=
  P ∩ {p | L.side (σ.pos p) < 0}

private def linePart (σ : FoldState) (L : FoldLine) (P : Set Plane) :=
  P ∩ {p | L.side (σ.pos p) = 0}

private def parts (σ : FoldState) (L : FoldLine) (P : Set Plane) :=
  [posPart σ L P, negPart σ L P, linePart σ L P]

theorem free_step (σ : FoldState) (L : FoldLine) (p : Plane) (hp : Free (σ.step L) p) :
    Free σ p ∧ L.side (σ.pos p) ≠ 0 := by
  have hh : ∀ P ∈ σ.folds, p ∉ P := by
    intro P hP hpP
    have hpart (T : Set Plane) (hT : T ∈ parts σ L P) : p ∉ T := by
      apply hp.2
      change T ∈ σ.folds.flatMap (parts σ L) ++ [fresh σ L]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨P,hP,hT⟩)
    rcases lt_trichotomy 0 (L.side (σ.pos p)) with h | h | h
    · exact hpart (posPart σ L P) (by simp [parts]) ⟨hpP,h⟩
    · exact hpart (linePart σ L P) (by simp [parts]) ⟨hpP,h.symm⟩
    · exact hpart (negPart σ L P) (by simp [parts]) ⟨hpP,h⟩
  refine ⟨⟨hp.1, hh⟩, fun h => ?_⟩
  have hnew : fresh σ L ∈ (σ.step L).folds := by
    change fresh σ L ∈ σ.folds.flatMap (parts σ L) ++ [fresh σ L]
    simp
  apply hp.2 _ hnew
  refine ⟨⟨hp.1,h⟩, ?_⟩
  simpa only [Set.mem_iUnion, not_exists] using hh

private lemma hit_fixed {σ : FoldState} {L : FoldLine} {f : ℝ → Plane} {D : Set ℝ}
    {P T : Set Plane} (ht : T ⊆ P) (hs : ∀ z ∈ T, 0 ≤ L.side (σ.pos z))
    (h : Hit (σ.step L) f D T) : Hit σ f (clip L f D) P := by
  obtain ⟨x, hx, y, hy, hx', s, hs', t, ht', he⟩ := h
  have hf (z : Plane) (hz : z ∈ T) : (σ.step L).pos z = σ.pos z := by
    change L.fold (σ.pos z) = σ.pos z
    exact if_pos (hs z hz)
  rw [hf x hx] at hx'
  rw [hf x hx, hf y hy] at he
  refine ⟨x, ht hx, y, ht hy, hx', s, hs', t, ⟨ht',?_⟩, he⟩
  rw [he, side_nice L]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs'.2.le) (hs x hx))
    (mul_nonneg hs'.1.le (hs y hy))

private lemma hit_reversed {σ : FoldState} {L : FoldLine} {f : ℝ → Plane} {D : Set ℝ}
    {P : Set Plane} (h : Hit (σ.step L) f D (negPart σ L P)) :
    Hit σ (rev L ∘ f) (clip L f D) P := by
  obtain ⟨x, ⟨hx, hx₀⟩, y, ⟨hy, hy₀⟩, hx', s, hs', t, ht', he⟩ := h
  change L.side (σ.pos x) < 0 at hx₀
  change L.side (σ.pos y) < 0 at hy₀
  have hf (z : Plane) (hz : L.side (σ.pos z) < 0) : (σ.step L).pos z = rev L (σ.pos z) := by
    change L.fold (σ.pos z) = _
    exact if_neg hz.not_ge
  rw [hf x hx₀] at hx'
  rw [hf x hx₀, hf y hy₀] at he
  refine ⟨x, hx, y, hy, ?_, s, hs', t, ⟨ht',?_⟩, ?_⟩
  · rintro ⟨u, hu⟩
    apply hx'
    exact ⟨u, by rw [← hu, Function.comp_apply, rev_rev]⟩
  · rw [he, side_nice L, rev_side, rev_side]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs'.2.le) (neg_nonneg.mpr hx₀.le))
      (mul_nonneg hs'.1.le (neg_nonneg.mpr hy₀.le))
  · rw [Function.comp_apply, he, rev_mix, rev_rev, rev_rev]

private def allOnLine (σ : FoldState) (L : FoldLine) (P : Set Plane) :=
  ∀ x ∈ P, ∀ y ∈ P, L.side (σ.pos x) = 0 → L.side (σ.pos y) = 0 → σ.pos x ≠ σ.pos y →
    ∀ z ∈ P, L.side (σ.pos z) = 0

private lemma line_hit_all {σ : FoldState} {L : FoldLine} {f : ℝ → Plane} {D : Set ℝ}
    {P : Set Plane} (he : allOnLine σ L P) (h : Hit (σ.step L) f D (linePart σ L P)) :
    ∀ z ∈ P, L.side (σ.pos z) = 0 := by
  obtain ⟨x, ⟨hx,hx₀⟩, y, ⟨hy,hy₀⟩, hx', s, _, t, _, hm⟩ := h
  refine he x hx y hy hx₀ hy₀ ?_
  intro hxy
  have h' : (σ.step L).pos x = (σ.step L).pos y := congrArg L.fold hxy
  exact hx' ⟨t, by rw [hm, ← h', mix]; module⟩

private def marked (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ) (P : Set Plane) : ℕ :=
  if Hit σ f D P then 1 else 0

private def countHits (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ) (Ps : List (Set Plane)) :=
  (Ps.filter (fun P => decide (Hit σ f D P))).length

private lemma countHits_nil (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ) :
    countHits σ f D [] = 0 := rfl

private lemma countHits_cons (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ)
    (P : Set Plane) (Ps : List (Set Plane)) :
    countHits σ f D (P :: Ps) = marked σ f D P + countHits σ f D Ps := by
  by_cases h : Hit σ f D P <;> simp [countHits, marked, h, Nat.add_comm]

private lemma countHits_append (σ : FoldState) (f : ℝ → Plane) (D : Set ℝ)
    (Ps Ts : List (Set Plane)) :
    countHits σ f D (Ps ++ Ts) = countHits σ f D Ps + countHits σ f D Ts := by
  simp [countHits]

private lemma marked_le {σ τ : FoldState} {f g : ℝ → Plane} {D E : Set ℝ} {P T : Set Plane}
    (h : Hit σ f D P → Hit τ g E T) : marked σ f D P ≤ marked τ g E T := by
  by_cases hp : Hit σ f D P
  · simp [marked, hp, h hp]
  · simp [marked, hp]

private lemma countHits_parts (σ : FoldState) (L : FoldLine) (f : ℝ → Plane) (D : Set ℝ)
    (P : Set Plane) (he : allOnLine σ L P) :
    countHits (σ.step L) f D (parts σ L P) ≤
      marked σ f (clip L f D) P + marked σ (rev L ∘ f) (clip L f D) P := by
  have hr : marked (σ.step L) f D (negPart σ L P) ≤ marked σ (rev L ∘ f) (clip L f D) P :=
    marked_le hit_reversed
  have hleft : marked (σ.step L) f D (posPart σ L P) +
      marked (σ.step L) f D (linePart σ L P) ≤ marked σ f (clip L f D) P := by
    by_cases hz : Hit (σ.step L) f D (linePart σ L P)
    · have hline := line_hit_all he hz
      have hno : ¬Hit (σ.step L) f D (posPart σ L P) := by
        rintro ⟨x, ⟨hx,hpos⟩, _⟩
        exact (lt_irrefl 0) ((hline x hx) ▸ (show 0 < L.side (σ.pos x) from hpos))
      have hyes := hit_fixed (P := P) (fun _ hx => hx.1) (fun _ hx => le_of_eq (Eq.symm hx.2)) hz
      simp only [marked, if_neg hno, if_pos hz, if_pos hyes, zero_add, le_refl]
    · have hz' : marked (σ.step L) f D (linePart σ L P) = 0 := if_neg hz
      rw [hz', add_zero]
      exact marked_le (hit_fixed (fun _ hx => hx.1) (fun _ hx => le_of_lt hx.2))
  rw [parts, countHits_cons, countHits_cons, countHits_cons, countHits_nil]
  omega

private lemma countHits_flatMap (σ : FoldState) (L : FoldLine) (f : ℝ → Plane) (D : Set ℝ)
    (Ps : List (Set Plane)) (he : ∀ P ∈ Ps, allOnLine σ L P) :
    countHits (σ.step L) f D (Ps.flatMap (parts σ L)) ≤
      countHits σ f (clip L f D) Ps + countHits σ (rev L ∘ f) (clip L f D) Ps := by
  induction Ps with
  | nil => simp [countHits]
  | cons P Ps ih =>
    have h₁ := countHits_parts σ L f D P (he P (by simp))
    have h₂ := ih (fun T hT => he T (List.mem_cons_of_mem _ hT))
    rw [List.flatMap_cons, countHits_append, countHits_cons, countHits_cons]
    omega

theorem split_hits (σ : FoldState) (L : FoldLine) (f : ℝ → Plane) (D : Set ℝ)
    (he : ∀ P ∈ σ.folds, ∀ x ∈ P, ∀ y ∈ P, L.side (σ.pos x) = 0 →
      L.side (σ.pos y) = 0 → σ.pos x ≠ σ.pos y → ∀ z ∈ P, L.side (σ.pos z) = 0) :
    hits (σ.step L) f D ≤ hits σ f (clip L f D) + hits σ (rev L ∘ f) (clip L f D) +
      if Hit (σ.step L) f D (fresh σ L) then 1 else 0 := by
  change countHits (σ.step L) f D (σ.folds.flatMap (parts σ L) ++ [fresh σ L]) ≤ _
  rw [countHits_append, countHits_cons, countHits_nil, add_zero]
  exact Nat.add_le_add_right (countHits_flatMap σ L f D σ.folds he) _

end
end FoldUpper

namespace FoldUpper

open OMA.S_oeis_a359568

noncomputable section

private lemma straddles_enlarge {D E : Set ℝ} {a : ℝ → ℝ}
    (hD : D ⊆ E) (ha : Straddles D a) : Straddles E a := by
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := ha
  exact ⟨⟨u,hD hu,hu'⟩,⟨v,hD hv,hv'⟩⟩

/-- Two straddling functions with opposite orientations cannot be pointwise comparable. -/
private lemma mono_anti_incomparable {D : Set ℝ} {a c : ℝ → ℝ}
    (sa : Straddles D a) (sc : Straddles D c) (ma : StrictMono a) (mc : StrictAnti c)
    (h : (∀ t ∈ D, c t ≤ a t) ∨ ∀ t ∈ D, a t ≤ c t) : False := by
  rcases h with h | h
  · obtain ⟨u,hu,hu'⟩ := sa.1
    obtain ⟨v,hv,hv'⟩ := sc.2
    apply hv'.not_ge
    rcases le_total u v with huv | hvu
    · exact (mc.antitone huv).trans ((h u hu).trans hu')
    · exact (h v hv).trans ((ma.monotone hvu).trans hu')
  · obtain ⟨u,hu,hu'⟩ := sc.1
    obtain ⟨v,hv,hv'⟩ := sa.2
    apply hv'.not_ge
    rcases le_total u v with huv | hvu
    · exact (h v hv).trans ((mc.antitone huv).trans hu')
    · exact (ma.monotone hvu).trans ((h u hu).trans hu')

theorem opp_choose (D E : Set ℝ) (hD : D ⊆ E) (a b c d a' b' : ℝ → ℝ)
    (h₁ : Opp D a b) (h₂ : Opp D c d)
    (ha : (a' = a ∧ ∀ t ∈ D, c t ≤ a t) ∨ (a' = c ∧ ∀ t ∈ D, a t ≤ c t))
    (hb : (b' = b ∧ ∀ t ∈ D, d t ≤ b t) ∨ (b' = d ∧ ∀ t ∈ D, b t ≤ d t)) :
    Opp E a' b' := by
  obtain ⟨sa,sb,hab⟩ := h₁
  obtain ⟨sc,sd,hcd⟩ := h₂
  have cmp := ha.imp And.right And.right
  have ea := ha.imp And.left And.left
  have eb := hb.imp And.left And.left
  refine ⟨straddles_enlarge hD ?_, straddles_enlarge hD ?_, ?_⟩
  · rcases ea with rfl | rfl
    · exact sa
    · exact sc
  · rcases eb with rfl | rfl
    · exact sb
    · exact sd
  rcases hab with ⟨ma,mb⟩ | ⟨ma,mb⟩ <;> rcases hcd with ⟨mc,md⟩ | ⟨mc,md⟩
  · left
    constructor
    · rcases ea with rfl | rfl <;> assumption
    · rcases eb with rfl | rfl <;> assumption
  · exact (mono_anti_incomparable sa sc ma mc cmp).elim
  · exact (mono_anti_incomparable sc sa mc ma cmp.symm).elim
  · right
    constructor
    · rcases ea with rfl | rfl <;> assumption
    · rcases eb with rfl | rfl <;> assumption

theorem not_opp (D : Set ℝ) (a b g : ℝ → ℝ) (h : Opp D a b)
    (hg : StrictMono g ∨ StrictAnti g) (hs : ∀ t ∈ D, 0 ≤ g t)
    (u : ℝ) (hu : g u = 0) (ha : 0 < a u) (hb : 0 < b u) : False := by
  obtain ⟨⟨⟨v,hv,hv'⟩,_⟩,⟨⟨w,hw,hw'⟩,_⟩,hor⟩ := h
  have hvu : g u ≤ g v := hu.le.trans (hs v hv)
  have hwu : g u ≤ g w := hu.le.trans (hs w hw)
  rcases hg with hm | hm <;> rcases hor with ⟨ma,mb⟩ | ⟨ma,mb⟩
  · exact ha.not_ge ((ma.monotone (hm.le_iff_le.mp hvu)).trans hv')
  · exact hb.not_ge ((mb.monotone (hm.le_iff_le.mp hwu)).trans hw')
  · exact hb.not_ge ((mb.antitone (le_of_not_gt fun h => hwu.not_gt (hm h))).trans hw')
  · exact ha.not_ge ((ma.antitone (le_of_not_gt fun h => hvu.not_gt (hm h))).trans hv')

end
end FoldUpper

namespace FoldUpper

open OMA.S_oeis_a359568 MeasureTheory
open scoped Classical

def Cuts (σ : FoldState) (g : Plane → ℝ) (P : Set Plane) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, g (σ.pos x) < 0 ∧ 0 < g (σ.pos y)

private noncomputable def reflectVec (L : FoldLine) (w : Plane) : Plane :=
  w - (2 * inner ℝ L.v w / ‖L.v‖ ^ 2) • L.v

private noncomputable def reflectPt (L : FoldLine) (x : Plane) : Plane :=
  x - (2 * L.side x / ‖L.v‖ ^ 2) • L.v

private lemma norm_ne_zero (L : FoldLine) : ‖L.v‖ ≠ 0 :=
  norm_ne_zero_iff.mpr L.v_ne

private lemma inner_reflectVec_self (L : FoldLine) (w : Plane) :
    inner ℝ L.v (reflectVec L w) = - inner ℝ L.v w := by
  have hne := norm_ne_zero L
  simp only [reflectVec, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hne]
  ring

private lemma reflectVec_invol (L : FoldLine) (w : Plane) :
    reflectVec L (reflectVec L w) = w := by
  have h := inner_reflectVec_self L w
  change reflectVec L w - (2 * inner ℝ L.v (reflectVec L w) / ‖L.v‖ ^ 2) • L.v = w
  rw [h]
  unfold reflectVec
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma reflectVec_zero (L : FoldLine) : reflectVec L 0 = 0 := by
  simp [reflectVec]

private lemma reflectVec_ne_zero (L : FoldLine) {w : Plane} (hw : w ≠ 0) :
    reflectVec L w ≠ 0 := by
  intro h
  apply hw
  have h2 := congrArg (reflectVec L) h
  rw [reflectVec_invol, reflectVec_zero] at h2
  exact h2

private lemma side_reflectPt (L : FoldLine) (x : Plane) :
    L.side (reflectPt L x) = - L.side x := by
  have hne := norm_ne_zero L
  simp only [FoldLine.side, reflectPt, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hne]
  ring

private lemma reflectPt_invol (L : FoldLine) (x : Plane) :
    reflectPt L (reflectPt L x) = x := by
  have h := side_reflectPt L x
  change reflectPt L x - (2 * L.side (reflectPt L x) / ‖L.v‖ ^ 2) • L.v = x
  rw [h]
  unfold reflectPt
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private noncomputable def reflectLine (L M : FoldLine) : FoldLine where
  v := reflectVec L M.v
  c := M.c - 2 * L.c / ‖L.v‖ ^ 2 * inner ℝ L.v M.v
  v_ne := reflectVec_ne_zero L M.v_ne

private lemma side_reflectLine_reflectPt (L M : FoldLine) (x : Plane) :
    (reflectLine L M).side (reflectPt L x) = M.side x := by
  have hne := norm_ne_zero L
  have hsym : inner ℝ M.v L.v = inner ℝ L.v M.v := real_inner_comm L.v M.v
  simp only [FoldLine.side, reflectLine, reflectVec, reflectPt,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hsym]
  field_simp [hne]
  ring

private lemma fold_eq_self_of_nonneg (L : FoldLine) {x : Plane} (h : 0 ≤ L.side x) :
    L.fold x = x := if_pos h

private lemma fold_eq_reflectPt_of_lt (L : FoldLine) {x : Plane} (h : L.side x < 0) :
    L.fold x = reflectPt L x := by
  unfold FoldLine.fold reflectPt
  exact if_neg (not_le.mpr h)

private def AllOnLine (σ : FoldState) : Prop :=
  ∀ P ∈ σ.folds, ∃ M : FoldLine, ∀ x ∈ P, M.side (σ.pos x) = 0

private lemma allOnLine_init : AllOnLine FoldState.init := by
  intro P hP
  simp [FoldState.init] at hP

private lemma allOnLine_step {σ : FoldState} (hσ : AllOnLine σ) (L : FoldLine) :
    AllOnLine (σ.step L) := by
  intro P hP
  simp only [FoldState.step, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hP
  rcases hP with ⟨Q, hQ, rfl | rfl | rfl⟩ | rfl
  · rcases hσ Q hQ with ⟨M, hM⟩
    refine ⟨M, fun x hx => ?_⟩
    simp only [FoldState.step, Function.comp_apply]
    rw [fold_eq_self_of_nonneg L (le_of_lt hx.2)]
    exact hM x hx.1
  · rcases hσ Q hQ with ⟨M, hM⟩
    refine ⟨reflectLine L M, fun x hx => ?_⟩
    simp only [FoldState.step, Function.comp_apply]
    rw [fold_eq_reflectPt_of_lt L hx.2, side_reflectLine_reflectPt]
    exact hM x hx.1
  · refine ⟨L, fun x hx => ?_⟩
    simp only [FoldState.step, Function.comp_apply]
    have h0 : L.side (σ.pos x) = 0 := hx.2
    rw [fold_eq_self_of_nonneg L (le_of_eq h0.symm)]
    exact h0
  · refine ⟨L, fun x hx => ?_⟩
    simp only [FoldState.step, Function.comp_apply]
    have h0 : L.side (σ.pos x) = 0 := hx.1.2
    rw [fold_eq_self_of_nonneg L (le_of_eq h0.symm)]
    exact h0

private lemma allOnLine_foldl (Ls : List FoldLine) (σ : FoldState) (hσ : AllOnLine σ) :
    AllOnLine (Ls.foldl FoldState.step σ) := by
  induction Ls generalizing σ with
  | nil => exact hσ
  | cons L rest ih => exact ih (σ.step L) (allOnLine_step hσ L)

private lemma inner_plane (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma plane_ne_iff (u v : Plane) : u ≠ v ↔ u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
  constructor
  · intro h
    by_contra h'
    have h0 : u 0 = v 0 := by
      by_contra h0
      exact h' (Or.inl h0)
    have h1 : u 1 = v 1 := by
      by_contra h1
      exact h' (Or.inr h1)
    apply h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro (h0 | h1) heq
    · exact h0 (congrArg (fun p : Plane => p 0) heq)
    · exact h1 (congrArg (fun p : Plane => p 1) heq)

private lemma line_eq_of_two_pts (L M : FoldLine) (a b : Plane)
    (hab : a ≠ b) (hLa : L.side a = 0) (hLb : L.side b = 0)
    (hMa : M.side a = 0) (hMb : M.side b = 0) (q : Plane) (hMq : M.side q = 0) :
    L.side q = 0 := by
  simp only [FoldLine.side, inner_plane] at hLa hLb hMa hMb hMq ⊢
  have hLdiff : L.v 0 * (b 0 - a 0) + L.v 1 * (b 1 - a 1) = 0 := by linarith
  have hMdiff : M.v 0 * (b 0 - a 0) + M.v 1 * (b 1 - a 1) = 0 := by linarith
  have hMqdiff : M.v 0 * (q 0 - a 0) + M.v 1 * (q 1 - a 1) = 0 := by linarith
  have hdet0 : (L.v 0 * M.v 1 - L.v 1 * M.v 0) * (b 0 - a 0) = 0 := by
    linear_combination M.v 1 * hLdiff - L.v 1 * hMdiff
  have hdet1 : (L.v 0 * M.v 1 - L.v 1 * M.v 0) * (b 1 - a 1) = 0 := by
    linear_combination L.v 0 * hMdiff - M.v 0 * hLdiff
  have hdet : L.v 0 * M.v 1 - L.v 1 * M.v 0 = 0 := by
    rcases (plane_ne_iff a b).mp hab with h0 | h1
    · exact (mul_eq_zero.mp hdet0).resolve_right (sub_ne_zero.mpr (Ne.symm h0))
    · exact (mul_eq_zero.mp hdet1).resolve_right (sub_ne_zero.mpr (Ne.symm h1))
  have hMne : M.v 0 ≠ 0 ∨ M.v 1 ≠ 0 := by
    simpa only [PiLp.zero_apply] using (plane_ne_iff M.v 0).mp M.v_ne
  have hgoal_diff : L.v 0 * (q 0 - a 0) + L.v 1 * (q 1 - a 1) = 0 := by
    rcases hMne with hM0 | hM1
    · have hm : M.v 0 * (L.v 0 * (q 0 - a 0) + L.v 1 * (q 1 - a 1)) = 0 := by
        linear_combination L.v 0 * hMqdiff - (q 1 - a 1) * hdet
      exact (mul_eq_zero.mp hm).resolve_left hM0
    · have hm : M.v 1 * (L.v 0 * (q 0 - a 0) + L.v 1 * (q 1 - a 1)) = 0 := by
        linear_combination L.v 1 * hMqdiff + (q 0 - a 0) * hdet
      exact (mul_eq_zero.mp hm).resolve_left hM1
  linarith

lemma on_edge (Ls : List FoldLine) (L : FoldLine) :
    let σ := Ls.foldl FoldState.step FoldState.init
    ∀ P ∈ σ.folds, ∀ x ∈ P, ∀ y ∈ P,
      L.side (σ.pos x) = 0 → L.side (σ.pos y) = 0 → σ.pos x ≠ σ.pos y →
      ∀ z ∈ P, L.side (σ.pos z) = 0 := by
  intro σ P hP x hx y hy hLx hLy hxy z hz
  have hall := allOnLine_foldl Ls FoldState.init allOnLine_init
  rcases hall P hP with ⟨M, hM⟩
  exact line_eq_of_two_pts L M (σ.pos x) (σ.pos y) hxy hLx hLy
    (hM x hx) (hM y hy) (σ.pos z) (hM z hz)

private def FiniteFibers (f : Plane → Plane) : Prop :=
  ∀ q : Plane, (f ⁻¹' {q}).Finite

private lemma finiteFibers_id : FiniteFibers id := fun q => Set.finite_singleton q

private lemma finiteFibers_fold (L : FoldLine) : FiniteFibers L.fold := by
  intro q
  have hsub : L.fold ⁻¹' {q} ⊆ {q, reflectPt L q} := by
    intro p hp
    have hEq : L.fold p = q := Set.mem_singleton_iff.mp hp
    by_cases hs : 0 ≤ L.side p
    · rw [fold_eq_self_of_nonneg L hs] at hEq
      exact Or.inl hEq
    · rw [fold_eq_reflectPt_of_lt L (lt_of_not_ge hs)] at hEq
      have hr := congrArg (reflectPt L) hEq
      rw [reflectPt_invol] at hr
      exact Or.inr hr
  exact ((Set.finite_singleton (reflectPt L q)).insert q).subset hsub

private lemma finiteFibers_comp {f g : Plane → Plane}
    (hf : FiniteFibers f) (hg : FiniteFibers g) : FiniteFibers (g ∘ f) := by
  intro q
  have heq : (g ∘ f) ⁻¹' {q} = ⋃ y ∈ (g ⁻¹' {q}), f ⁻¹' {y} := by
    ext p
    simp [Function.comp_apply]
  rw [heq]
  exact (hg q).biUnion fun y _ => hf y

private lemma finiteFibers_foldl (Ls : List FoldLine) (σ : FoldState)
    (hσ : FiniteFibers σ.pos) : FiniteFibers (Ls.foldl FoldState.step σ).pos := by
  induction Ls generalizing σ with
  | nil => exact hσ
  | cons L rest ih =>
    exact ih (σ.step L) (finiteFibers_comp (f := σ.pos) (g := L.fold) hσ (finiteFibers_fold L))

private lemma hausdorff_singleton (x : Plane) : (μH[1] : Measure Plane) {x} = 0 := by
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_eq_bot.mpr fun r _ => ?_
  rw [← le_bot_iff]
  refine iInf₂_le_of_le (fun n : ℕ => if n = 0 then ({x} : Set Plane) else ∅)
    (fun y hy => Set.mem_iUnion.mpr ⟨0, by simpa using hy⟩) ?_
  refine iInf_le_of_le (fun n => by dsimp only; split_ifs <;> simp) ?_
  rw [le_bot_iff]
  change (∑' n : ℕ, ⨆ (_ : (if n = 0 then ({x} : Set Plane) else ∅).Nonempty),
    Metric.ediam (if n = 0 then ({x} : Set Plane) else ∅) ^ (1 : ℝ)) = 0
  rw [ENNReal.tsum_eq_zero]
  intro i
  split_ifs <;> simp

private lemma hausdorff_finite {S : Set Plane} (hS : S.Finite) :
    (μH[1] : Measure Plane) S = 0 := by
  have heq : S = ⋃ x ∈ S, ({x} : Set Plane) := (Set.biUnion_of_singleton S).symm
  rw [heq]
  exact (measure_biUnion_null_iff hS.countable).mpr fun x _ => hausdorff_singleton x

private lemma hausdorff_zero_of_subsingleton_image {f : Plane → Plane} (hf : FiniteFibers f)
    {S : Set Plane} (hsub : (f '' S).Subsingleton) :
    (μH[1] : Measure Plane) S = 0 := by
  have hfin_img : (f '' S).Finite := hsub.finite
  have hfin_pre : (f ⁻¹' (f '' S)).Finite := by
    have heq : f ⁻¹' (f '' S) = ⋃ q ∈ (f '' S), f ⁻¹' {q} := by
      ext p
      simp [eq_comm]
    rw [heq]
    exact hfin_img.biUnion fun q _ => hf q
  exact hausdorff_finite (hfin_pre.subset (Set.subset_preimage_image f S))

private lemma pos_measure_piece_le (σ : FoldState) (L : FoldLine) (P : Set Plane)
    (hfin : FiniteFibers σ.pos)
    (hedge : ∀ x ∈ P, ∀ y ∈ P, L.side (σ.pos x) = 0 → L.side (σ.pos y) = 0 →
      σ.pos x ≠ σ.pos y → ∀ z ∈ P, L.side (σ.pos z) = 0) :
    [P ∩ {q | 0 < L.side (σ.pos q)}, P ∩ {q | L.side (σ.pos q) < 0},
      P ∩ {q | L.side (σ.pos q) = 0}].countP (fun S => decide (0 < μH[1] S)) ≤
      (if decide (0 < μH[1] P) = true then 1 else 0) +
        (if decide (Cuts σ L.side P) = true then 1 else 0) := by
  set p : Set Plane → Bool := fun S => decide (0 < μH[1] S)
  set Ppos := P ∩ {q | 0 < L.side (σ.pos q)}
  set Pneg := P ∩ {q | L.side (σ.pos q) < 0}
  set Pzero := P ∩ {q | L.side (σ.pos q) = 0}
  have hcount :
      [Ppos, Pneg, Pzero].countP p =
        (if p Ppos then 1 else 0) + (if p Pneg then 1 else 0) + (if p Pzero then 1 else 0) := by
    simp only [List.countP_cons, List.countP_nil]
    split_ifs <;> omega
  rw [hcount]
  have hmono : ∀ Q : Set Plane, Q ⊆ P → ¬ (0 < μH[1] P) → p Q = false := by
    intro Q hQP hnot
    have hP0 : μH[1] P = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have hQ0 : μH[1] Q = 0 := le_antisymm ((measure_mono hQP).trans hP0.le) zero_le
    simp only [p, hQ0, lt_self_iff_false, decide_false]
  by_cases hP : 0 < μH[1] P
  · have hpP : p P = true := decide_eq_true hP
    change (if p Ppos = true then 1 else 0) + (if p Pneg = true then 1 else 0) +
      (if p Pzero = true then 1 else 0) ≤
      (if p P = true then 1 else 0) + (if decide (Cuts σ L.side P) = true then 1 else 0)
    rw [if_pos hpP]
    by_cases hZ : 0 < μH[1] Pzero
    · have hnotSub : ¬ (σ.pos '' Pzero).Subsingleton := by
        intro hsub
        have h0 := hausdorff_zero_of_subsingleton_image hfin hsub
        exact ne_of_gt hZ h0
      rw [Set.not_subsingleton_iff] at hnotSub
      rcases hnotSub with ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, hab⟩
      have hall0 : ∀ z ∈ P, L.side (σ.pos z) = 0 := hedge x hx.1 y hy.1 hx.2 hy.2 hab
      have hposEmpty : Ppos = ∅ := by
        ext z
        simp only [Ppos, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hz
        have hlt : 0 < L.side (σ.pos z) := hz.2
        linarith [hall0 z hz.1]
      have hnegEmpty : Pneg = ∅ := by
        ext z
        simp only [Pneg, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hz
        have hlt : L.side (σ.pos z) < 0 := hz.2
        linarith [hall0 z hz.1]
      have hpPos : p Ppos = false := by simp [p, hposEmpty]
      have hpNeg : p Pneg = false := by simp [p, hnegEmpty]
      rw [hpPos, hpNeg]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs <;> omega
    · have hpZ : p Pzero = false := decide_eq_false hZ
      rw [hpZ]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      by_cases hC : Cuts σ L.side P
      · have hCt : decide (Cuts σ L.side P) = true := decide_eq_true hC
        simp only [hCt, ↓reduceIte]
        split_ifs <;> omega
      · have hCf : decide (Cuts σ L.side P) = false := decide_eq_false hC
        simp only [hCf, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hdisj : Ppos = ∅ ∨ Pneg = ∅ := by
          by_contra hboth
          have h1 : Ppos.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => hboth (Or.inl h))
          have h2 : Pneg.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => hboth (Or.inr h))
          rcases h1 with ⟨y, hy⟩
          rcases h2 with ⟨x, hx⟩
          exact hC ⟨x, hx.1, y, hy.1, hx.2, hy.2⟩
        rcases hdisj with hpe | hne
        · have hpPos : p Ppos = false := by simp [p, hpe]
          simp only [hpPos, Bool.false_eq_true, ↓reduceIte, zero_add]
          split_ifs <;> omega
        · have hpNeg : p Pneg = false := by simp [p, hne]
          simp only [hpNeg, Bool.false_eq_true, ↓reduceIte, add_zero]
          split_ifs <;> omega
  · have hpPos : p Ppos = false := hmono Ppos Set.inter_subset_left hP
    have hpNeg : p Pneg = false := hmono Pneg Set.inter_subset_left hP
    have hpZ : p Pzero = false := hmono Pzero Set.inter_subset_left hP
    rw [hpPos, hpNeg, hpZ]
    simp

private lemma flatMap_countP_le (σ : FoldState) (L : FoldLine)
    (hfin : FiniteFibers σ.pos)
    (l : List (Set Plane))
    (hl : ∀ P ∈ l, ∀ x ∈ P, ∀ y ∈ P, L.side (σ.pos x) = 0 → L.side (σ.pos y) = 0 →
      σ.pos x ≠ σ.pos y → ∀ z ∈ P, L.side (σ.pos z) = 0) :
    (l.flatMap (fun P =>
      [P ∩ {q | 0 < L.side (σ.pos q)}, P ∩ {q | L.side (σ.pos q) < 0},
        P ∩ {q | L.side (σ.pos q) = 0}])).countP (fun S => decide (0 < μH[1] S)) ≤
      l.countP (fun S => decide (0 < μH[1] S)) +
        (l.filter (fun P => decide (Cuts σ L.side P))).length := by
  induction l with
  | nil => simp
  | cons P tl ih =>
    have hP := pos_measure_piece_le σ L P hfin (hl P List.mem_cons_self)
    have htl := ih (fun Q hQ => hl Q (List.mem_cons_of_mem P hQ))
    rw [List.flatMap_cons, List.countP_append]
    conv_rhs => rw [List.countP_cons, List.filter_cons]
    have hlen :
        (if decide (Cuts σ L.side P) = true then P :: tl.filter (fun P => decide (Cuts σ L.side P))
          else tl.filter (fun P => decide (Cuts σ L.side P))).length =
        (if decide (Cuts σ L.side P) = true then 1 else 0) +
          (tl.filter (fun P => decide (Cuts σ L.side P))).length := by
      split_ifs <;> simp [Nat.add_comm]
    rw [hlen]
    omega

theorem count_step (Ls : List FoldLine) (L : FoldLine) :
    let σ := Ls.foldl FoldState.step FoldState.init
    (σ.step L).count ≤
      σ.count + (σ.folds.filter (fun P => decide (Cuts σ L.side P))).length + 1 := by
  intro σ
  have hfin : FiniteFibers σ.pos := finiteFibers_foldl Ls FoldState.init finiteFibers_id
  have hedge := on_edge Ls L
  have hmain := flatMap_countP_le σ L hfin σ.folds hedge
  change ((σ.folds.flatMap (fun P =>
      [P ∩ {p | 0 < L.side (σ.pos p)}, P ∩ {p | L.side (σ.pos p) < 0},
        P ∩ {p | L.side (σ.pos p) = 0}]) ++
    [{p | p ∈ sheet ∧ L.side (σ.pos p) = 0} \ ⋃ P ∈ σ.folds, P]).countP
      (fun P => decide (0 < μH[1] P))) ≤
    σ.folds.countP (fun P => decide (0 < μH[1] P)) +
      (σ.folds.filter (fun P => decide (Cuts σ L.side P))).length + 1
  rw [List.countP_append]
  have hnew :
      ([{p | p ∈ sheet ∧ L.side (σ.pos p) = 0} \ ⋃ P ∈ σ.folds, P].countP
        (fun P => decide (0 < μH[1] P))) ≤ 1 := by
    exact List.countP_le_length
  omega

theorem two_count (L R : FoldLine) : ((FoldState.init.step L).step R).count ≤ 3 := by
  have h1 := count_step [] L
  have h2 := count_step [L] R
  dsimp only [List.foldl] at h1 h2
  have hinit_cnt : FoldState.init.count = 0 := rfl
  have hinit_flt :
      (FoldState.init.folds.filter (fun P => decide (Cuts FoldState.init L.side P))).length = 0 := by
    simp [FoldState.init]
  have h1_len : (FoldState.init.step L).folds.length = 1 := by
    simp [FoldState.init, FoldState.step]
  have h2_flt :
      ((FoldState.init.step L).folds.filter
        (fun P => decide (Cuts (FoldState.init.step L) R.side P))).length ≤ 1 := by
    calc
      ((FoldState.init.step L).folds.filter
        (fun P => decide (Cuts (FoldState.init.step L) R.side P))).length
          ≤ (FoldState.init.step L).folds.length := List.length_filter_le _ _
      _ = 1 := h1_len
  omega

end FoldUpper

namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section
theorem raise_supp (σ : FoldState) (L : FoldLine) (A : Plane → ℝ) (h : Supports σ A) :
    ∃ C, Supports (σ.step L) C ∧
      ((C = A ∧ ∀ x, 0 ≤ L.side x → A (rev L x) ≤ A x) ∨
       (C = A ∘ rev L ∧ ∀ x, 0 ≤ L.side x → A x ≤ A (rev L x))) := by
  rcases nice_reflect L A h.1 with h₁ | h₂
  · refine ⟨A, ⟨h.1, ?_⟩, Or.inl ⟨rfl, h₁⟩⟩
    intro p hp
    have ha := h.2 p (free_step σ L p hp).1
    change 0 < A (L.fold (σ.pos p))
    rw [FoldLine.fold]
    split
    · exact ha
    · rename_i hn
      have hh := h₁ (rev L (σ.pos p)) (by rw [rev_side]; linarith)
      rw [rev_rev] at hh
      exact ha.trans_le hh
  · refine ⟨A ∘ rev L, ⟨?_, ?_⟩, Or.inr ⟨rfl, h₂⟩⟩
    · intro p q s
      simp only [Function.comp_apply, rev_mix]
      exact h.1 _ _ _
    · intro p hp
      have ha := h.2 p (free_step σ L p hp).1
      change 0 < A (rev L (L.fold (σ.pos p)))
      rw [FoldLine.fold]
      split
      · rename_i hle
        exact ha.trans_le (h₂ _ hle)
      · change 0 < A (rev L (rev L (σ.pos p)))
        rwa [rev_rev]

theorem fresh_hit (σ : FoldState) (L : FoldLine) (f : ℝ → Plane) (hf : Path f) (D : Set ℝ)
    (h : Hit (σ.step L) f D (fresh σ L)) :
    ∃ t ∈ D, L.side (f t) = 0 ∧ (StrictMono (L.side ∘ f) ∨ StrictAnti (L.side ∘ f)) ∧
      ∀ A, Supports σ A → 0 < A (f t) := by
  obtain ⟨p,hp,q,hq,hout,s,hs,t,ht,hft⟩ := h
  have ho {x : Plane} (hx : x ∈ fresh σ L) : (σ.step L).pos x = σ.pos x := by
    change L.fold (σ.pos x) = _
    exact if_pos (le_of_eq hx.1.2.symm)
  have he {x : Plane} (hx : x ∈ fresh σ L) : Free σ x := by
    refine ⟨hx.1.1, fun P hP hxp => hx.2 ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨P,hP,hxp⟩
  rw [ho hp, ho hq] at hft
  rw [ho hp] at hout
  have hz : L.side (f t) = 0 := by
    rw [hft, side_nice L, hp.1.2, hq.1.2]
    ring
  refine ⟨t,ht,hz,path_side_mono L f hf t hz _ hp.1.2 hout,?_⟩
  intro A hA
  rw [hft, hA.1]
  exact add_pos (mul_pos (sub_pos.mpr hs.2) (hA.2 p (he hp)))
    (mul_pos hs.1 (hA.2 q (he hq)))

end
end FoldUpper


namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section

private def oneFold (L : FoldLine) := FoldState.init.step L
private lemma oneFold_list (L : FoldLine) :
    (oneFold L).folds = [fresh FoldState.init L] := rfl
private lemma at_zero {L : FoldLine} {x : Plane} (hx : x ∈ fresh FoldState.init L) :
    L.side ((oneFold L).pos x) = 0 := by
  have he : L.side x = 0 := hx.1.2
  change L.side (L.fold x) = 0
  rw [FoldLine.fold,if_pos he.ge,he]

private lemma first_hit (L : FoldLine) (f : ℝ → Plane) (D : Set ℝ)
    (hn : Nice L.side) : hits (oneFold L) f D ≤ 1 ∧
    (hits (oneFold L) f D = 1 → ∃ t ∈ D, L.side (f t) = 0) := by
  rw [hits,oneFold_list]
  by_cases hh : Hit (oneFold L) f D (fresh FoldState.init L)
  · simp only [List.filter_cons,decide_eq_true_eq,if_pos hh,List.filter_nil,List.length_cons,
      List.length_nil]
    refine ⟨le_rfl,fun _ => ?_⟩
    obtain ⟨x,hx,y,hy,_,s,_,t,ht,he⟩ := hh
    exact ⟨t,ht,by rw [he, hn, at_zero hx, at_zero hy]; ring⟩
  · simp [hh]

private lemma opposite_slope {f : ℝ → Plane} {A : Plane → ℝ} (hf : Path f)
    (ha : Nice A) (u v : ℝ) (hne : u ≠ v) (x : ℝ) :
    A (f x) = A (f u) + (x-u)/(v-u)*(A (f v)-A (f u)) := by
  have hv : v-u ≠ 0 := sub_ne_zero.mpr hne.symm
  have hh : f x = mix (f u) (f v) ((x-u)/(v-u)) := by
    rw [← hf.2]
    congr 1
    field_simp
    ring
  rw [hh, ha]
  ring

private lemma directed_slope {f : ℝ → Plane} {A : Plane → ℝ} (hf : Path f)
    (ha : Nice A) {u v : ℝ} (h : u < v) (hl : A (f u) < A (f v)) :
    StrictMono (A ∘ f) := by
  intro i j hij
  simp only [Function.comp_apply]
  rw [opposite_slope hf ha u v h.ne i, opposite_slope hf ha u v h.ne j]
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (by linarith) (by linarith)) (by linarith)) _

private lemma reverse_slope {f : ℝ → Plane} {A : Plane → ℝ} (hf : Path f)
    (ha : Nice A) {u v : ℝ} (h : u < v) (hl : A (f v) < A (f u)) :
    StrictAnti (A ∘ f) := by
  intro i j hij
  simp only [Function.comp_apply]
  rw [opposite_slope hf ha u v h.ne i, opposite_slope hf ha u v h.ne j]
  exact add_lt_add_right (mul_lt_mul_of_neg_right
    (div_lt_div_of_pos_right (sub_lt_sub_right hij u) (sub_pos.mpr h)) (sub_neg.mpr hl)) _

private lemma conclude_opp {f : ℝ → Plane} {A B : Plane → ℝ} {D : Set ℝ} (hf : Path f)
    (ha : Nice A) (hb : Nice B)
    (hu : ∃ u ∈ D, A (f u) = 0 ∧ 0 < B (f u))
    (hv : ∃ v ∈ D, B (f v) = 0 ∧ 0 < A (f v)) :
    Opp D (A ∘ f) (B ∘ f) := by
  obtain ⟨u,hud,hu,hbu⟩ := hu
  obtain ⟨v,hvd,hv,hav⟩ := hv
  refine ⟨⟨⟨u,hud,hu.le⟩,v,hvd,hav⟩,⟨⟨v,hvd,hv.le⟩,u,hud,hbu⟩,?_⟩
  rcases lt_trichotomy u v with h|h|h
  · exact Or.inl ⟨directed_slope hf ha h (by linarith), reverse_slope hf hb h (by linarith)⟩
  · subst u; linarith
  · exact Or.inr ⟨reverse_slope hf ha h (by linarith), directed_slope hf hb h (by linarith)⟩

private lemma newest_supp (σ : FoldState) (L : FoldLine) : Supports (σ.step L) L.side := by
  refine ⟨side_nice L,?_⟩
  intro p hp
  have hn := (free_step σ L p hp).2
  change 0 < L.side (L.fold (σ.pos p))
  rcases lt_or_gt_of_ne hn with h|h
  · rw [FoldLine.fold,if_neg h.not_ge]
    change 0 < L.side (rev L (σ.pos p))
    rw [rev_side]
    linarith
  · rw [FoldLine.fold,if_pos h.le]
    exact h

theorem base (L R : FoldLine) : ∃ A B, Bound ((FoldState.init.step L).step R) 3 A B := by
  let σ := oneFold L
  have hs : Supports σ L.side := newest_supp _ _
  obtain ⟨A,hA,hAa⟩ := raise_supp σ R L.side hs
  refine ⟨A,R.side,hA,newest_supp σ R,?_⟩
  intro f hf D
  have hz := split_hits σ R f D (on_edge [L] R)
  obtain ⟨hp,hp'⟩ := first_hit L f (clip R f D) (side_nice L)
  obtain ⟨hm,hm'⟩ := first_hit L (rev R ∘ f) (clip R f D) (side_nice L)
  change hits (σ.step R) f D ≤ 3 ∧ (hits (σ.step R) f D = 3 → _)
  change hits σ f _ ≤ 1 at hp
  change hits σ _ _ ≤ 1 at hm
  constructor
  · split_ifs at hz <;> omega
  intro h3
  have he : Hit (σ.step R) f D (fresh σ R) := by
    by_contra hn
    rw [if_neg hn] at hz
    omega
  rw [if_pos he] at hz
  obtain ⟨u,hud,hu,hmon,hpos⟩ := fresh_hit σ R f hf D he
  have hv : ∃ v ∈ clip R f D, A (f v) = 0 := by
    rcases hAa with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hp' (show hits σ f (clip R f D) = 1 by omega)
    · exact hm' (show hits σ (rev R ∘ f) (clip R f D) = 1 by omega)
  obtain ⟨v,hvd,hv⟩ := hv
  have hAu : 0 < A (f u) := by
    have hh := hpos _ hs
    rcases hAa with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hh
    · simpa only [Function.comp_apply,rev,hu,mul_zero,zero_div,zero_smul,sub_zero] using hh
  have hRv : 0 < R.side (f v) := by
    apply lt_of_le_of_ne hvd.2
    intro h
    have h' : (R.side ∘ f) u = (R.side ∘ f) v := hu.trans h
    have h'' : u = v := hmon.elim (fun h => h.injective h') (fun h => h.injective h')
    rw [h'',hv] at hAu
    exact lt_irrefl _ hAu
  exact conclude_opp hf hA.1 (side_nice R) ⟨v,hvd.1,hv,hRv⟩ ⟨u,hud,hu,hAu⟩

end
end FoldUpper

namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section

private lemma reflect_fixed (L : FoldLine) (x : Plane) (hx : L.side x = 0) : rev L x = x := by
  simp [rev, hx]

/-- Every fold doubles the crossing bound. In the case of equality the
supporting functions still have opposite slopes along the test line. -/
theorem double_bound (σ : FoldState) (L : FoldLine) (m : ℕ) (A B : Plane → ℝ)
    (h : Bound σ m A B)
    (he : ∀ P ∈ σ.folds, ∀ x ∈ P, ∀ y ∈ P, L.side (σ.pos x) = 0 → L.side (σ.pos y) = 0 → σ.pos x ≠ σ.pos y → ∀ z ∈ P, L.side (σ.pos z) = 0) :
    ∃ C F, Bound (σ.step L) (m * 2) C F := by
  obtain ⟨C,hC,hCA⟩ := raise_supp σ L A h.1
  obtain ⟨F,hF,hFB⟩ := raise_supp σ L B h.2.1
  refine ⟨C,F,hC,hF,?_⟩
  intro f hf D
  let E := clip L f D
  have hE : E ⊆ D := fun _ h => h.1
  have hs : ∀ t ∈ E, 0 ≤ (L.side ∘ f) t := fun _ h => h.2
  obtain ⟨h₁,w₁⟩ := h.2.2 f hf E
  obtain ⟨h₂,w₂⟩ := h.2.2 (rev L ∘ f) (rev_path L f hf) E
  have hc := split_hits σ L f D he
  change hits (σ.step L) f D ≤ hits σ f E + hits σ (rev L ∘ f) E +
    (if Hit (σ.step L) f D (fresh σ L) then 1 else 0) at hc
  by_cases hn : Hit (σ.step L) f D (fresh σ L)
  · rw [if_pos hn] at hc
    obtain ⟨u,_,hu,hg,hint⟩ := fresh_hit σ L f hf D hn
    have ha := hint A h.1
    have hb := hint B h.2.1
    have hr : (rev L ∘ f) u = f u := reflect_fixed _ _ hu
    have d₁ : hits σ f E ≠ m :=
      fun h₀ => not_opp E _ _ _ (w₁ h₀) hg hs u hu ha hb
    have d₂ : hits σ (rev L ∘ f) E ≠ m := by
      intro h₀
      apply not_opp E _ _ _ (w₂ h₀) hg hs u hu
      · change 0 < A ((rev L ∘ f) u)
        rwa [hr]
      · change 0 < B ((rev L ∘ f) u)
        rwa [hr]
    exact ⟨by omega, fun h₀ => by omega⟩
  · rw [if_neg hn] at hc
    refine ⟨by omega, ?_⟩
    intro heq
    apply opp_choose E D hE _ _ _ _ _ _ (w₁ (by omega)) (w₂ (by omega))
    · rcases hCA with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
      · exact Or.inl ⟨rfl,fun t ht => hh (f t) (hs t ht)⟩
      · exact Or.inr ⟨rfl,fun t ht => hh (f t) (hs t ht)⟩
    · rcases hFB with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
      · exact Or.inl ⟨rfl,fun t ht => hh (f t) (hs t ht)⟩
      · exact Or.inr ⟨rfl,fun t ht => hh (f t) (hs t ht)⟩

end
end FoldUpper

namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section

private lemma cuts_hit {σ : FoldState} {L : FoldLine} {f : ℝ → Plane}
    (hf : ∀ p, p ∈ Set.range f ↔ L.side p = 0)
    {P : Set Plane} (hc : Cuts σ L.side P) : Hit σ f Set.univ P := by
  obtain ⟨x,hx,y,hy,hn,hp⟩ := hc
  let s := -L.side (σ.pos x) / (L.side (σ.pos y) - L.side (σ.pos x))
  have hd : 0 < L.side (σ.pos y) - L.side (σ.pos x) := by linarith
  have hs : s ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (neg_pos.mpr hn) hd, (div_lt_iff₀ hd).mpr (by linarith)⟩
  have hz : L.side (mix (σ.pos x) (σ.pos y) s) = 0 := by
    rw [side_nice L]
    unfold s
    field_simp
    ring
  obtain ⟨t,ht⟩ := (hf _).mpr hz
  exact ⟨x,hx,y,hy,fun hh => hn.ne ((hf _).mp hh),s,hs,t,Set.mem_univ _,ht⟩

private lemma filt_le {α : Type*} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) (l : List α) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : p x = true
    · simpa only [List.filter_cons,hx,h x hx,ite_true,List.length_cons,Nat.succ_le_succ_iff]
    · simp only [List.filter_cons, if_neg hx]
      split
      · rw [List.length_cons];omega
      · exact ih

theorem step_le (Ls : List FoldLine) (L : FoldLine) (m : ℕ) (A B : Plane → ℝ)
    (h : Bound (Ls.foldl FoldState.step FoldState.init) m A B) :
    let σ := Ls.foldl FoldState.step FoldState.init
    (σ.step L).count ≤ σ.count + m + 1 := by
  intro σ
  obtain ⟨f,hf,hr⟩ := line_path L
  have hz := (h.2.2 f hf Set.univ).1
  have ht : (σ.folds.filter (fun P => decide (Cuts σ L.side P))).length ≤
      hits σ f Set.univ := by
    unfold hits
    apply filt_le
    exact fun _ h => decide_eq_true <| cuts_hit hr (of_decide_eq_true h)
  exact (count_step Ls L).trans (Nat.add_le_add_right
    (Nat.add_le_add_left (ht.trans hz) _) _)

end
end FoldUpper

namespace FoldUpper
open OMA.S_oeis_a359568
open scoped Classical
noncomputable section

private theorem upper_aux (k : ℕ) (Ls : List FoldLine) (hl : Ls.length = k + 2) :
    let σ := Ls.foldl FoldState.step FoldState.init
    (∃ A B, Bound σ (3 * 2 ^ k) A B) ∧ σ.count ≤ 3 * 2 ^ k + k := by
  induction k generalizing Ls with
  | zero =>
    match Ls with
    | [] => simp at hl
    | [_] => simp at hl
    | [L,R] =>
      simpa only [List.foldl_cons, List.foldl_nil, pow_zero, mul_one, add_zero]
        using And.intro (base L R) (two_count L R)
    | _ :: _ :: _ :: _ => simp at hl
  | succ k ih =>
    obtain ⟨Ls,L,rfl⟩ : ∃ t : List FoldLine, ∃ a : FoldLine, Ls = t ++ [a] := by
      cases Ls using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton t a => exact ⟨t,a,rfl⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    obtain ⟨⟨A,B,h⟩,hc⟩ := ih Ls (by omega)
    have hd := double_bound _ L _ A B h (on_edge Ls L)
    have ht := step_le Ls L _ A B h
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ, ← mul_assoc]
    exact ⟨hd, by omega⟩

theorem upper (k : ℕ) (Ls : List FoldLine) (hl : Ls.length = k + 2) :
    (Ls.foldl FoldState.step FoldState.init).count ≤ 3 * 2 ^ k + k :=
  (upper_aux k Ls hl).2

end
end FoldUpper

namespace OMA.S_oeis_a359568
open MeasureTheory
noncomputable section
namespace Lower
open Set
open scoped ENNReal

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] theorem xy0 (x y) : (xy x y) 0 = x := rfl
@[simp] theorem xy1 (x y) : (xy x y) 1 = y := rfl

def ver : FoldLine := ⟨xy 1 0, 1/2, by
  intro h; have := congrArg (fun p : Plane => p 0) h; simp at this⟩
def hor : FoldLine := ⟨xy 0 1, 1/2, by
  intro h; have := congrArg (fun p : Plane => p 1) h; simp at this⟩
def diag (b : ℝ) : FoldLine := ⟨xy 1 1, 1+b, by
  intro h; have := congrArg (fun p : Plane => p 0) h; simp at this⟩
def z (p : Plane) := p 0 + p 1 - 1

@[simp] theorem ver_s (p : Plane) : ver.side p = p 0 - 1/2 := by
  simp [FoldLine.side,ver,PiLp.inner_apply,Fin.sum_univ_two]
@[simp] theorem hor_s (p : Plane) : hor.side p = p 1 - 1/2 := by
  simp [FoldLine.side,hor,PiLp.inner_apply,Fin.sum_univ_two]
@[simp] theorem diag_s (b : ℝ) (p : Plane) : (diag b).side p = z p - b := by
  simp [FoldLine.side,diag,z,PiLp.inner_apply,Fin.sum_univ_two]
  ring

theorem hs (p : Plane) (hp : p 1 < 1/2) : z (hor.fold p) = p 0 - p 1 := by
  rw [FoldLine.fold, hor_s, if_neg (by linarith)]
  simp [hor,z,PiLp.sub_apply,PiLp.smul_apply, EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  ring

theorem ds (p : Plane) (b : ℝ) (hp : z p < b) : z ((diag b).fold p) = 2*b-z p := by
  rw [FoldLine.fold, diag_s, if_neg (by linarith)]
  simp [diag,z,PiLp.sub_apply,PiLp.smul_apply, EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  ring

theorem still {p : Plane} {L : FoldLine} (h : 0 ≤ L.side p) : L.fold p = p := by
  rw [FoldLine.fold, if_pos h]

def Live (σ : FoldState) (a : ℝ) (P : Set Plane) : Prop :=
  ∃ (f : Plane → ℝ) (K : NNReal), LipschitzWith K f ∧
    ∀ x ∈ Ioo a (1/2), ∃ p ∈ P, f p = x ∧ z (σ.pos p) = x

theorem pos {P : Set Plane} {a b : ℝ} (hab : a < b)
    {f : Plane → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hs : ∀ x ∈ Ioo a b, ∃ p ∈ P, f p = x) : 0 < μH[1] P := by
  have hi : Ioo a b ⊆ f '' P := fun x hx => hs x hx
  have hm : 0 < μH[1] (Ioo a b) := by simp [Real.volume_Ioo,hab]
  have h := (hm.trans_le (measure_mono hi)).trans_le
    (hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) P)
  exact (ENNReal.mul_pos_iff.mp h).2

theorem Live.pos {σ a P} (ha : a < 1/2) (h : Live σ a P) : 0 < μH[1] P := by
  obtain ⟨f,K,hf,h⟩ := h
  apply Lower.pos ha hf
  intro x hx
  exact (h x hx).imp fun p hp => ⟨hp.1, hp.2.1⟩

theorem projLip (i : Fin 2) : LipschitzWith 1 (fun p : Plane => p i) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [dist_eq_norm, PiLp.sub_apply, NNReal.coe_one, one_mul] using
    (PiLp.norm_apply_le (p-q) i)

theorem constLip (b : ℝ) : LipschitzWith 0 (fun _p : Plane => b) := by
  apply LipschitzWith.of_dist_le_mul
  intros
  simp

def upper (p : Plane) := 1/2 < p 0 ∧ 1/2 < p 1 ∧ z p < 1/2
def Free (σ : FoldState) (a : ℝ) : Prop :=
  ∀ p : Plane, upper p → a < z p → σ.pos p = p ∧ ∀ P ∈ σ.folds, p ∉ P

def first : FoldState := (FoldState.init.step ver).step hor
def counted (P : Set Plane) : Bool := decide (0 < μH[1] P)
open scoped Classical in
def active (σ : FoldState) (a : ℝ) (P : Set Plane) : Bool := decide (Live σ a P)

theorem act {σ a P} : active σ a P = true ↔ Live σ a P := by
  classical
  simp [active]

theorem ct {P} : counted P = true ↔ 0 < μH[1] P := by simp [counted]

theorem is_sheet (x y : ℝ) (hx : 0 < x) (hx' : x < 1) (hy : 0 < y)
    (hy' : y < 1) : xy x y ∈ sheet := by
  intro i
  fin_cases i <;> simp [hx,hx',hy,hy']

theorem init_free : Free first 0 := by
  rintro p ⟨h0,h1,h2⟩ _
  have hv : ver.fold p = p := still (by rw [ver_s]; linarith)
  have hh : hor.fold p = p := still (by rw [hor_s]; linarith)
  have h0' : p 0 - 1/2 ≠ 0 := by linarith
  have h1' : p 1 - 1/2 ≠ 0 := by linarith
  simp [first,FoldState.init,FoldState.step, hv,hh]
  aesop


def sons (σ : FoldState) (L : FoldLine) (P : Set Plane) :=
  [P ∩ {p | 0 < L.side (σ.pos p)}, P ∩ {p | L.side (σ.pos p) < 0},
   P ∩ {p | L.side (σ.pos p) = 0}]
def new (σ : FoldState) (L : FoldLine) :=
  {p | p ∈ sheet ∧ L.side (σ.pos p) = 0} \ ⋃ P ∈ σ.folds, P
theorem folds (σ : FoldState) (L : FoldLine) :
    (σ.step L).folds = σ.folds.flatMap (sons σ L) ++ [new σ L] := rfl

theorem sons_ge (σ : FoldState) (L : FoldLine) (P : Set Plane) :
    (if counted P then 1 else 0) ≤ (sons σ L P).countP counted := by
  let A := P ∩ {p | 0 < L.side (σ.pos p)}
  let B := P ∩ {p | L.side (σ.pos p) < 0}
  let C := P ∩ {p | L.side (σ.pos p) = 0}
  have eq : P = A ∪ (B ∪ C) := by
    ext x; simp only [A, B, C, mem_union, mem_inter_iff, mem_ofPred_eq]
    rcases lt_trichotomy 0 (L.side (σ.pos x)) with h|h|h <;> tauto
  change _ ≤ [A,B,C].countP counted
  simp only [List.countP_cons, List.countP_nil,ct]
  by_cases ha : 0 < μH[1] A
  · rw [if_pos ha]; split_ifs <;> omega
  by_cases hb : 0 < μH[1] B
  · rw [if_pos hb]; split_ifs <;> omega
  by_cases hc : 0 < μH[1] C
  · rw [if_pos hc]; split_ifs <;> omega
  have hn : μH[1] P = 0 := by
    rw [eq]
    exact measure_union_null (not_lt.mp ha |>.antisymm bot_le)
      (measure_union_null (not_lt.mp hb |>.antisymm bot_le) (not_lt.mp hc |>.antisymm bot_le))
  simp [hn]

theorem split {σ : FoldState} {P : Set Plane} {a b : ℝ}
    (hab : a < b) (_hb : b < 1/2) (hm : 2*b = a + 1/2) (hp : Live σ a P) :
    2 ≤ (sons σ (diag b) P).countP (active (σ.step (diag b)) b) := by
  obtain ⟨f,K,hf,hp⟩ := hp
  have hA : Live (σ.step (diag b)) b (P ∩ {p | 0 < (diag b).side (σ.pos p)}) := by
    refine ⟨f,K,hf,?_⟩
    rintro x ⟨hx,hx'⟩
    obtain ⟨p,hp',he,he'⟩ := hp x ⟨hab.trans hx,hx'⟩
    have hl : 0 < (diag b).side (σ.pos p) := by rw [diag_s,he'];linarith
    exact ⟨p,⟨hp',hl⟩,he,by change z ((diag b).fold (σ.pos p)) = x; rw [still hl.le,he']⟩
  have hB : Live (σ.step (diag b)) b (P ∩ {p | (diag b).side (σ.pos p) < 0}) := by
    refine ⟨_,_,(constLip (2*b)).sub hf,?_⟩
    rintro x ⟨hx,hx'⟩
    obtain ⟨p,hp',he,he'⟩ := hp (2*b-x) ⟨by linarith, by linarith⟩
    have hl : (diag b).side (σ.pos p) < 0 := by rw [diag_s,he'];linarith
    refine ⟨p,⟨hp',hl⟩,by change 2*b-f p=x;linarith,?_⟩
    change z ((diag b).fold (σ.pos p)) = x
    rw [ds _ _ (by linarith), he']
    ring
  simp only [sons,List.countP_cons, act.mpr hA, act.mpr hB, ite_true]
  omega

theorem preserve {σ : FoldState} {a b : ℝ} (h : Free σ a) (hab : a < b) :
    Free (σ.step (diag b)) b := by
  intro p hp hx
  obtain ⟨he,hn⟩ := h p hp (hab.trans hx)
  have hl : 0 < (diag b).side p := by rw [diag_s];linarith
  constructor
  · change (diag b).fold (σ.pos p) = p
    rw [he,still hl.le]
  intro P hP
  rw [folds,List.mem_append] at hP
  rcases hP with hP|hP
  · obtain ⟨Q,hQ,hP⟩ := List.mem_flatMap.mp hP
    simp only [sons,List.mem_cons,List.not_mem_nil,or_false] at hP
    rcases hP with rfl|rfl|rfl <;> exact fun hp => hn Q hQ hp.1
  · rw [List.mem_singleton] at hP
    subst P
    exact fun hp => hl.ne' (he ▸ hp.1.2)

theorem fresh {σ : FoldState} {a b : ℝ} (h : Free σ a) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < 1/2) : counted (new σ (diag b)) = true := by
  rw [ct]
  apply pos (show (1:ℝ)/2 < 1/2+b by linarith) (projLip 0)
  rintro x ⟨hx,hx'⟩
  let p := xy x (1+b-x)
  have hz : z p = b := by simp [z,p]
  have hu : upper p := ⟨hx,by simp [p];linarith,by rw [hz]; exact hb⟩
  obtain ⟨he,hn⟩ := h p hu (by rw [hz];exact hab)
  refine ⟨p,⟨⟨is_sheet _ _ (by linarith) (by linarith) (by linarith) (by linarith),
    by rw [he,diag_s,hz,sub_self]⟩,?_⟩,rfl⟩
  simpa only [mem_iUnion,not_exists] using hn


def one : FoldState := FoldState.init.step ver

theorem one_avoid {p : Plane} (hp : 1/2 < p 0) : ∀ P ∈ one.folds, p ∉ P := by
  simp [one,FoldState.init,FoldState.step]
  intros
  linarith

theorem left_live :
    Live first 0 (new FoldState.init ver ∩ {p | 0 < hor.side (one.pos p)}) := by
  refine ⟨_,_,(projLip 1).sub (constLip (1/2)),?_⟩
  rintro x ⟨hx,hx'⟩
  let p := xy (1/2) (1/2+x)
  have vs : ver.side p = 0 := by simp [p]
  have ve : ver.fold p = p := still vs.ge
  have hh : 0 < hor.side p := by simp [p,hx]
  have he : hor.fold p = p := still hh.le
  have hm : p ∈ new FoldState.init ver := by
    refine ⟨⟨is_sheet _ _ (by norm_num) (by norm_num) (by linarith) (by linarith),vs⟩,?_⟩
    simp [FoldState.init]
  refine ⟨p,⟨hm,by change 0 < hor.side (ver.fold p);rwa [ve]⟩,?_,?_⟩
  · change p 1 - 1/2=x; simp [p]
  · change z (hor.fold (ver.fold p)) = x
    rw [ve,he]; simp [z,p];ring

theorem right_live :
    Live first 0 (new FoldState.init ver ∩ {p | hor.side (one.pos p) < 0}) := by
  refine ⟨_,_,(constLip (1/2)).sub (projLip 1),?_⟩
  rintro x ⟨hx,hx'⟩
  let p := xy (1/2) (1/2-x)
  have vs : ver.side p = 0 := by simp [p]
  have ve : ver.fold p = p := still vs.ge
  have hp : p 1 < 1/2 := by simp [p,hx]
  have hh : hor.side p < 0 := by rw [hor_s];linarith
  have hm : p ∈ new FoldState.init ver := by
    refine ⟨⟨is_sheet _ _ (by norm_num) (by norm_num) (by linarith) (by linarith),vs⟩,?_⟩
    simp [FoldState.init]
  refine ⟨p,⟨hm,by change hor.side (ver.fold p) < 0;rwa [ve]⟩,?_,?_⟩
  · change 1/2 - p 1=x;simp [p]
  · change z (hor.fold (ver.fold p)) = x
    rw [ve,hs p hp];simp [p]

theorem top_live : Live first 0 (new one hor) := by
  refine ⟨_,_,(projLip 0).sub (constLip (1/2)),?_⟩
  rintro x ⟨hx,hx'⟩
  let p := xy (1/2+x) (1/2)
  have hp : 1/2 < p 0 := by simp [p,hx]
  have ve : ver.fold p = p := still (by rw [ver_s]; linarith)
  have hh : hor.side p = 0 := by simp [p]
  have he : hor.fold p = p := still hh.ge
  have hm : p ∈ new one hor := by
    refine ⟨⟨is_sheet _ _ (by linarith) (by linarith) (by norm_num) (by norm_num),?_⟩,?_⟩
    · change hor.side (ver.fold p) = 0
      rwa [ve]
    · simpa only [mem_iUnion,not_exists] using one_avoid hp
  refine ⟨p,hm,?_,?_⟩
  · change p 0 - 1/2=x; simp [p]
  · change z (hor.fold (ver.fold p)) = x
    rw [ve,he]; simp [z,p];ring

theorem start_count : 3 ≤ first.folds.countP (active first 0) := by
  have hf : first.folds = sons one hor (new FoldState.init ver) ++ [new one hor] := rfl
  rw [hf]
  simp only [sons,List.countP_append,List.countP_cons,act.mpr left_live,act.mpr right_live,
    act.mpr top_live,ite_true]
  omega

theorem ct_act (σ : FoldState) {a : ℝ} (ha : a < 1/2) (l : List (Set Plane)) :
    l.countP (active σ a) ≤ l.countP counted := by
  induction l with
  | nil => simp
  | cons P l ih =>
    rw [List.countP_cons,List.countP_cons]
    by_cases h : active σ a P
    · rw [if_pos h,if_pos (ct.mpr ((act.mp h).pos ha))]
      omega
    · rw [if_neg h]; omega

theorem gains {σ : FoldState} {a b : ℝ} (hab : a < b) (hb : b < 1/2)
    (hm : 2*b = a+1/2) (l : List (Set Plane)) :
    2*l.countP (active σ a) ≤
      (l.flatMap (sons σ (diag b))).countP (active (σ.step (diag b)) b) ∧
    l.countP counted + l.countP (active σ a) ≤
      (l.flatMap (sons σ (diag b))).countP counted := by
  induction l with
  | nil => simp
  | cons P l ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons]
    by_cases h : active σ a P
    · have h2 := split hab hb hm (act.mp h)
      have h3 := h2.trans (ct_act _ hb _)
      rw [if_pos h]
      split_ifs <;> constructor <;> omega
    · rw [if_neg h]
      have h1 := sons_ge σ (diag b) P
      constructor <;> omega

theorem construct (k : ℕ) :
    ∃ (Ls : List FoldLine) (a : ℝ), Ls.length = k + 2 ∧ 0 ≤ a ∧ a < 1/2 ∧
      let σ := Ls.foldl FoldState.step FoldState.init
      Free σ a ∧ 3*2^k ≤ σ.folds.countP (active σ a) ∧
        3*2^k+k ≤ σ.folds.countP counted := by
  induction k with
  | zero =>
    exact ⟨[ver,hor],0,rfl,le_rfl,by norm_num,init_free,start_count,
      start_count.trans (ct_act first (by norm_num) _)⟩
  | succ k ih =>
    obtain ⟨L,a,hl,ha,ha',hf,h1,h2⟩ := ih
    let σ := L.foldl FoldState.step FoldState.init
    let b := (a+1/2)/2
    have hab : a < b := by unfold b; linarith
    have hb : b < 1/2 := by unfold b; linarith
    have hm : 2*b = a+1/2 := by unfold b;ring
    refine ⟨L ++ [diag b],b,by simp [hl],ha.trans hab.le,hb,?_⟩
    rw [List.foldl_append]
    change Free (σ.step (diag b)) b ∧
      3 * 2 ^ (k+1) ≤ (σ.step (diag b)).folds.countP (active (σ.step (diag b)) b) ∧
      3 * 2 ^ (k+1)+(k+1) ≤ (σ.step (diag b)).folds.countP counted
    refine ⟨preserve hf hab,?_⟩
    obtain ⟨h3,h4⟩ := gains (σ := σ) hab hb hm σ.folds
    have hn : counted (new σ (diag b)) = true := fresh hf ha hab hb
    change 3*2^k ≤ σ.folds.countP (active σ a) at h1
    change 3*2^k+k ≤ σ.folds.countP counted at h2
    rw [folds,List.countP_append,List.countP_append,pow_succ]
    simp only [List.countP_cons, List.countP_nil, hn, if_true]
    constructor <;> omega

theorem lower (k : ℕ) :
    ∃ Ls : List FoldLine, Ls.length = k + 2 ∧
      3 * 2 ^ k + k ≤ (Ls.foldl FoldState.step FoldState.init).count := by
  obtain ⟨Ls,a,hl,_,_,_,_,hh⟩ := construct k
  exact ⟨Ls,hl,hh⟩

end Lower
end
end OMA.S_oeis_a359568


namespace OMA.S_oeis_a359568
theorem exact_count
    (upper : ∀ (k : ℕ) (Ls : List FoldLine), Ls.length = k + 2 →
      (Ls.foldl FoldState.step FoldState.init).count ≤ 3 * 2 ^ k + k)
    (k : ℕ) : a (k+2) = 3 * 2 ^ k + k := by
  obtain ⟨Ls,hl,hlo⟩ := Lower.lower k
  unfold a
  apply IsGreatest.csSup_eq
  refine ⟨⟨Ls,hl,(upper k Ls hl).antisymm hlo⟩,?_⟩
  rintro m ⟨l,h,rfl⟩
  exact upper k l h

theorem finish
    (upper : ∀ (k : ℕ) (Ls : List FoldLine), Ls.length = k + 2 →
      (Ls.foldl FoldState.step FoldState.init).count ≤ 3 * 2 ^ k + k) :
    ∀ n : ℕ, 2 < n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 4 - (n : ℤ) := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  rw [show k+3-1=k+2 by omega, show k+3=k+1+2 by omega,
    exact_count upper (k+1), exact_count upper k, pow_succ]
  omega

end OMA.S_oeis_a359568


open OMA.S_oeis_a359568
theorem OMA.solution : type_of% @OMA.S_oeis_a359568.main :=
  OMA.S_oeis_a359568.finish FoldUpper.upper

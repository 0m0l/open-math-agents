import OMAStatements.S_mo_133946
/- References:
Roland Bacher, Periodic tilings of the plane with fundamental domain given by k squares of prescribed size, 2013, https://mathoverflow.net/questions/133946
-/

open OMA.S_mo_133946 Set MeasureTheory Filter
open scoped Pointwise

namespace OMA.SquarePeriods

-- Use lower-left corners to express separation and to work with half-open tiles.
private def combo (u v : Point) (a b : ℝ) : Point :=
  (a * u.1 + b * v.1, a * u.2 + b * v.2)

private abbrev ZPoint := ℤ × ℤ

private def zdet (p q : ZPoint) : ℤ := p.1 * q.2 - p.2 * q.1

private def period (u v : Point) (p : ZPoint) : Point :=
  combo u v p.1 p.2

private lemma norm_nonneg (w : Point) : 0 ≤ sqNorm w := by
  unfold sqNorm
  positivity

private lemma period_det (u v : Point) (p q : ZPoint) :
    det (period u v p) (period u v q) = (zdet p q : ℝ) * det u v := by
  simp only [det, period, combo, zdet, Int.cast_sub, Int.cast_mul]
  ring

private noncomputable def inverse (u v w : Point) : Point :=
  (det w v / det u v, det u w / det u v)

private lemma combo_inverse (u v w : Point) (hd : det u v ≠ 0) :
    combo u v (inverse u v w).1 (inverse u v w).2 = w := by
  apply Prod.ext <;> dsimp only [combo, inverse] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] <;>
    apply (div_eq_iff hd).2 <;> unfold det <;> ring

private lemma period_add (u v : Point) (r t : ZPoint) :
    period u v (r+t) = period u v r + period u v t := by
  apply Prod.ext <;> simp only [period, combo, Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring

private lemma period_sub (u v : Point) (r t : ZPoint) :
    period u v (r-t) = period u v r - period u v t := by
  apply Prod.ext <;> simp only [period, combo, Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring

private def rebasis (r t p : ZPoint) : ZPoint :=
  (p.1 * r.1 + p.2 * t.1, p.1 * r.2 + p.2 * t.2)

private lemma period_rebasis (u v : Point) (r t p : ZPoint) :
    period (period u v r) (period u v t) p = period u v (rebasis r t p) := by
  apply Prod.ext <;> simp only [period, combo, rebasis, Int.cast_add, Int.cast_mul] <;> ring

private lemma rebasis_injective (r t : ZPoint) (h : zdet r t = 1) :
    Function.Injective (rebasis r t) := by
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  simp only [rebasis] at h1 h2
  apply Prod.ext
  · calc
      p.1 = p.1 * zdet r t := by rw [h, mul_one]
      _ = (p.1 * r.1 + p.2 * t.1) * t.2 - (p.1 * r.2 + p.2 * t.2) * t.1 := by unfold zdet; ring
      _ = _ := by rw [h1, h2]; calc
        _ = q.1 * zdet r t := by unfold zdet; ring
        _ = q.1 := by rw [h, mul_one]
  · calc
      p.2 = p.2 * zdet r t := by rw [h, mul_one]
      _ = r.1 * (p.1 * r.2 + p.2 * t.2) - r.2 * (p.1 * r.1 + p.2 * t.1) := by unfold zdet; ring
      _ = _ := by rw [h1, h2]; calc
        _ = q.2 * zdet r t := by unfold zdet; ring
        _ = q.2 := by rw [h, mul_one]

private def apart (a b : ℝ) (x y : Point) : Prop :=
  x.1 + a ≤ y.1 ∨ y.1 + b ≤ x.1 ∨ x.2 + a ≤ y.2 ∨ y.2 + b ≤ x.2

private def packed {k : ℕ} (l : Fin k → ℝ) (u v : Point) (s : Fin k → Point) : Prop :=
  ∀ i j p, (i ≠ j ∨ p ≠ 0) → apart (l i) (l j) (s i) (s j + period u v p)

private lemma separated_iff {k : ℕ} (l : Fin k → ℝ) (u v : Point) (c : Fin k → Point)
    (i j : Fin k) (p : ZPoint) :
    let s := fun i => combo u v (c i).1 (c i).2 - (l i / 2, l i / 2)
    separated l u v c i j p.1 p.2 ↔ apart (l i) (l j) (s i) (s j + period u v p) := by
  dsimp [separated, apart, period, combo]
  simp only [abs_eq_max_neg, mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num), le_max_iff]
  constructor
  · rintro ((h|h)|(h|h))
    · left; nlinarith only [h]
    · right; left; nlinarith only [h]
    · right; right; left; nlinarith only [h]
    · right; right; right; nlinarith only [h]
  · rintro (h|h|h|h)
    · left; left; nlinarith only [h]
    · left; right; nlinarith only [h]
    · right; left; nlinarith only [h]
    · right; right; nlinarith only [h]

private lemma packed_of_separated {k : ℕ} {l : Fin k → ℝ} {u v : Point} {c : Fin k → Point}
    (h : ∀ i j m n, (i ≠ j ∨ m ≠ 0 ∨ n ≠ 0) → separated l u v c i j m n) :
    packed l u v (fun i => combo u v (c i).1 (c i).2 - (l i / 2, l i / 2)) := by
  intro i j p hne
  apply (separated_iff l u v c i j p).1
  apply h
  rcases hne with hij | hp
  · exact Or.inl hij
  · right
    by_contra! hz
    exact hp (Prod.ext hz.1 hz.2)

private lemma packed_rebasis {k : ℕ} {l : Fin k → ℝ} {u v : Point} {s : Fin k → Point}
    (h : packed l u v s) (r t : ZPoint) (hr : zdet r t = 1) :
    packed l (period u v r) (period u v t) s := by
  intro i j p hp
  rw [period_rebasis]
  apply h
  rcases hp with hij | hp
  · exact Or.inl hij
  · right
    intro he
    apply hp
    apply rebasis_injective r t hr
    rw [he]
    apply Prod.ext <;> simp [rebasis]

private lemma apart_translate (a b : ℝ) (x y w : Point) :
    apart a b (x+w) (y+w) ↔ apart a b x y := by
  dsimp [apart]
  constructor <;> rintro (h|h|h|h)
  all_goals first | (left; linarith only [h]) | (right; left; linarith only [h]) |
    (right; right; left; linarith only [h]) | (right; right; right; linarith only [h])

private lemma packed_shift {k : ℕ} {l : Fin k → ℝ} {u v : Point} {s : Fin k → Point}
    (h : packed l u v s) (shift : Fin k → ZPoint) :
    packed l u v (fun i => s i + period u v (shift i)) := by
  intro i j p hp
  have h' := h i j (shift j + p - shift i) (by
    by_cases hij : i = j
    · subst j
      exact Or.inr (fun he => hp.resolve_left (fun hn => hn rfl) (by simpa using he))
    · exact Or.inl hij)
  -- Use the original placement after translating both squares by the same period.
  apply (apart_translate _ _ _ _ (period u v (shift i))).2 at h'
  convert h' using 1
  simp only [period_sub, period_add]
  abel

private lemma packed_normalize {k : ℕ} {l : Fin k → ℝ} {u v : Point} {s : Fin k → Point}
    (h : packed l u v s) (hd : det u v ≠ 0) :
    ∃ c : Fin k → Point, centersInCell c ∧
      ∀ i j m n, (i ≠ j ∨ m ≠ 0 ∨ n ≠ 0) → separated l u v c i j m n := by
  let x := fun i => inverse u v (s i + (l i/2,l i/2))
  let f : Fin k → ZPoint := fun i => (⌊(x i).1⌋,⌊(x i).2⌋)
  let c : Fin k → Point := fun i => ((x i).1-(f i).1,(x i).2-(f i).2)
  refine ⟨c,?_,?_⟩
  · intro i
    change (0 ≤ (x i).1 - ↑⌊(x i).1⌋ ∧ (x i).1 - ↑⌊(x i).1⌋ < 1) ∧
      (0 ≤ (x i).2 - ↑⌊(x i).2⌋ ∧ (x i).2 - ↑⌊(x i).2⌋ < 1)
    exact ⟨⟨by linarith [Int.floor_le (x i).1], by linarith [Int.lt_floor_add_one (x i).1]⟩,
      ⟨by linarith [Int.floor_le (x i).2], by linarith [Int.lt_floor_add_one (x i).2]⟩⟩
  · have hall (i : Fin k) :
        combo u v (c i).1 (c i).2 - (l i/2,l i/2) = s i + period u v (-f i) := by
      have hprod : combo u v (x i).1 (x i).2 = s i + (l i/2,l i/2) := combo_inverse _ _ _ hd
      apply Prod.ext
      · have hh := congrArg Prod.fst hprod
        simp only [combo, Prod.fst_add] at hh
        simp only [c, combo, period, Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
        nlinarith only [hh]
      · have hh := congrArg Prod.snd hprod
        simp only [combo, Prod.snd_add] at hh
        simp only [c, combo, period, Prod.snd_sub, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
        nlinarith only [hh]
    intro i j m n hp
    apply (separated_iff l u v c i j (m,n)).2
    dsimp only
    rw [hall, hall]
    apply packed_shift h (fun i => -f i) i j (m,n)
    rcases hp with hij | hm | hn
    · exact Or.inl hij
    · exact Or.inr (fun he => hm (congrArg Prod.fst he))
    · exact Or.inr (fun he => hn (congrArg Prod.snd he))

private lemma packed_period_norm {k : ℕ} {l : Fin k → ℝ} {u v s}
    (hl : ∀ i, 0 < l i) (h : packed l u v s) (i : Fin k) (p : ZPoint) (hp : p ≠ 0) :
    l i ^ 2 ≤ sqNorm (period u v p) := by
  have hh := h i i p (Or.inr hp)
  dsimp [apart] at hh
  unfold sqNorm
  rcases hh with hh|hh|hh|hh
  · have hh' : l i ≤ (period u v p).1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ (period u v p).1 + l i by linarith [hl i]),
      sq_nonneg (period u v p).2]
  · have hh' : l i ≤ -(period u v p).1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ -(period u v p).1 + l i by linarith [hl i]),
      sq_nonneg (period u v p).2]
  · have hh' : l i ≤ (period u v p).2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ (period u v p).2 + l i by linarith [hl i]),
      sq_nonneg (period u v p).1]
  · have hh' : l i ≤ -(period u v p).2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ -(period u v p).2 + l i by linarith [hl i]),
      sq_nonneg (period u v p).1]

-- Cramer bounds both offset coordinates in a reduced basis.
private lemma cramer (u v : Point) (a b : ℝ) :
    a ^ 2 * det u v ^ 2 ≤ sqNorm (combo u v a b) * sqNorm v ∧
    b ^ 2 * det u v ^ 2 ≤ sqNorm (combo u v a b) * sqNorm u := by
  rcases u with ⟨x, y⟩
  rcases v with ⟨z, w⟩
  constructor
  · dsimp [det, sqNorm, combo]
    nlinarith [sq_nonneg ((a*x+b*z)*z + (a*y+b*w)*w)]
  · dsimp [det, sqNorm, combo]
    nlinarith [sq_nonneg ((a*x+b*z)*x + (a*y+b*w)*y)]

private lemma short_coefficients (u v : Point) {a b : ℝ} {t : ℝ}
    (ht : 0 < t) (hu : t ^ 2 ≤ sqNorm u) (hv : t ^ 2 ≤ sqNorm v)
    (hd : 3 * (sqNorm u * sqNorm v) ≤ 4 * (det u v)^2)
    (hx : |(combo u v a b).1| < t) (hy : |(combo u v a b).2| < t) :
    |a| < 2 ∧ |b| < 2 := by
  have hnorm : sqNorm (combo u v a b) < 2 * t ^ 2 := by
    unfold sqNorm
    have h1 := sq_lt_sq.mpr (show |(combo u v a b).1| < |t| by simpa [abs_of_pos ht] using hx)
    have h2 := sq_lt_sq.mpr (show |(combo u v a b).2| < |t| by simpa [abs_of_pos ht] using hy)
    linarith
  have hu0 : 0 < sqNorm u := lt_of_lt_of_le (sq_pos_of_pos ht) hu
  have hv0 : 0 < sqNorm v := lt_of_lt_of_le (sq_pos_of_pos ht) hv
  obtain ⟨ha, hb⟩ := cramer u v a b
  constructor
  · by_contra! ham
    have ham' : 4 ≤ a ^ 2 := by
      have h := sq_le_sq.mpr (show |(2 : ℝ)| ≤ |a| by rwa [abs_of_pos (by norm_num)])
      norm_num at h ⊢
      exact h
    have hm := mul_le_mul_of_nonneg_right ham' (sq_nonneg (det u v))
    have h1 := (mul_lt_mul_of_pos_right hnorm hv0).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) hv0.le)
    have h2 := mul_pos hu0 hv0
    linarith only [hm, ha, hd, h1, h2]
  · by_contra! hbm
    have hbm' : 4 ≤ b ^ 2 := by
      have h := sq_le_sq.mpr (show |(2 : ℝ)| ≤ |b| by rwa [abs_of_pos (by norm_num)])
      norm_num at h ⊢
      exact h
    have hm := mul_le_mul_of_nonneg_right hbm' (sq_nonneg (det u v))
    have h1 := (mul_lt_mul_of_pos_right hnorm hu0).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hu0.le)
    have h2 := mul_pos hu0 hv0
    linarith only [hm, hb, hd, h1, h2, mul_comm (sqNorm u) (sqNorm v)]

theorem bounded_to_tiles {k : ℕ} {l : Fin k → ℝ} (hl : ∀ i, 0 < l i) :
    boundedTest l → tiles l := by
  rintro ⟨u,v,c,hd,hc,hn,ha,hs⟩
  refine ⟨u,v,c,hd,hc,?_⟩
  intro i j m n hne
  by_contra! h
  let a : ℝ := (m : ℝ) + (c j).1 - (c i).1
  let b : ℝ := (n : ℝ) + (c j).2 - (c i).2
  let t : ℝ := (l i + l j) / 2
  have ht : 0 < t := by dsimp [t]; linarith [hl i, hl j]
  have hsquare : t ^ 2 ≤ max (l i ^ 2) (l j ^ 2) := by
    rcases le_total (l i) (l j) with hij | hji
    · refine le_trans (sq_le_sq.mpr ?_) (le_max_right _ _)
      rw [abs_of_pos ht, abs_of_pos (hl j)]
      dsimp [t]; linarith
    · refine le_trans (sq_le_sq.mpr ?_) (le_max_left _ _)
      rw [abs_of_pos ht, abs_of_pos (hl i)]
      dsimp [t]; linarith
  have hu := hsquare.trans (max_le (hn i).1 (hn j).1)
  have hv := hsquare.trans (max_le (hn i).2 (hn j).2)
  change ¬ (l i + l j ≤ 2 * |(combo u v a b).1| ∨
    l i + l j ≤ 2 * |(combo u v a b).2|) at h
  obtain ⟨hx, hy⟩ := not_or.mp h
  obtain ⟨ham, hbn⟩ := short_coefficients u v (a := a) (b := b) ht hu hv ha
    (by dsimp [t]; linarith [lt_of_not_ge hx])
    (by dsimp [t]; linarith [lt_of_not_ge hy])
  apply h
  apply hs i j m n _ _ hne
  · obtain ⟨hal, hau⟩ := abs_lt.mp ham
    obtain ⟨hi0, hi1⟩ := (hc i).1
    obtain ⟨hj0, hj1⟩ := (hc j).1
    dsimp [a] at hal hau
    have hlow : (-3 : ℝ) < (m : ℝ) := by linarith
    have hhigh : (m : ℝ) < 3 := by linarith
    have hlow' : (-3 : ℤ) < m := by exact_mod_cast hlow
    have hhigh' : m < (3 : ℤ) := by exact_mod_cast hhigh
    exact abs_le.mpr ⟨by omega, by omega⟩
  · obtain ⟨hbl, hbu⟩ := abs_lt.mp hbn
    obtain ⟨hi0, hi1⟩ := (hc i).2
    obtain ⟨hj0, hj1⟩ := (hc j).2
    dsimp [b] at hbl hbu
    have hlow : (-3 : ℝ) < (n : ℝ) := by linarith
    have hhigh : (n : ℝ) < 3 := by linarith
    have hlow' : (-3 : ℤ) < n := by exact_mod_cast hlow
    have hhigh' : n < (3 : ℤ) := by exact_mod_cast hhigh
    exact abs_le.mpr ⟨by omega, by omega⟩

-- Minimizing the sum of squared basis lengths forces the angle bound by integer shears.
private lemma exists_reduced (u v : Point) (hd : 0 < det u v) :
    ∃ p q : ZPoint, zdet p q = 1 ∧
      3 * (sqNorm (period u v p) * sqNorm (period u v q)) ≤
        4 * (det (period u v p) (period u v q)) ^ 2 := by
  classical
  let S := sqNorm u + sqNorm v
  have hu : sqNorm u ≤ S := by dsimp [S]; linarith [norm_nonneg v]
  have hv : sqNorm v ≤ S := by dsimp [S]; linarith [norm_nonneg u]
  have hS : 0 ≤ S := (norm_nonneg u).trans hu
  have hdet : 0 < det u v ^ 2 := sq_pos_of_pos hd
  obtain ⟨N, hN⟩ := exists_nat_gt (S ^ 2 / det u v ^ 2 + 1)
  have hcoord (x : ℤ) (hx : (x : ℝ)^2 * det u v ^ 2 ≤ S ^ 2) :
      |x| ≤ (N : ℤ) := by
    have hx' := (le_div_iff₀ hdet).mpr hx
    have habs : |(x : ℝ)| ≤ (x : ℝ)^2 + 1 := by
      nlinarith [sq_nonneg (|(x : ℝ)| - 1), sq_abs (x : ℝ)]
    have : |(x : ℝ)| ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  let B := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let C := (B ×ˢ B) ×ˢ (B ×ˢ B)
  let cost (r : ZPoint × ZPoint) := sqNorm (period u v r.1) + sqNorm (period u v r.2)
  let candidates := C.filter (fun r => zdet r.1 r.2 = 1)
  have hmem (p q : ZPoint) (hpq : zdet p q = 1) (h : cost (p,q) ≤ S) :
      (p,q) ∈ candidates := by
    have hmember (r : ZPoint) (hr : sqNorm (period u v r) ≤ S) : r ∈ B ×ˢ B := by
      obtain ⟨h1, h2⟩ := cramer u v r.1 r.2
      change (r.1 : ℝ)^2 * det u v ^ 2 ≤ sqNorm (period u v r) * sqNorm v at h1
      change (r.2 : ℝ)^2 * det u v ^ 2 ≤ sqNorm (period u v r) * sqNorm u at h2
      have h3 := mul_le_mul hr hv (norm_nonneg v) hS
      have h4 := mul_le_mul hr hu (norm_nonneg u) hS
      rw [← pow_two] at h3 h4
      obtain ⟨ha, hb⟩ := abs_le.mp (hcoord _ (h1.trans h3))
      obtain ⟨hc, hd'⟩ := abs_le.mp (hcoord _ (h2.trans h4))
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hb⟩, Finset.mem_Icc.mpr ⟨hc,hd'⟩⟩
    have hp : sqNorm (period u v p) ≤ S := by
      dsimp [cost] at h
      linarith [norm_nonneg (period u v q)]
    have hq : sqNorm (period u v q) ≤ S := by
      dsimp [cost] at h
      linarith [norm_nonneg (period u v p)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmember p hp,hmember q hq⟩,hpq⟩
  have hstd : cost ((1,0),(0,1)) = S := by simp [cost, S, period, combo]
  have hstd_mem : ((1,0),(0,1)) ∈ candidates :=
    hmem _ _ (by norm_num [zdet]) hstd.le
  obtain ⟨⟨p,q⟩, hpq, hmin⟩ := Finset.exists_min_image candidates cost ⟨_, hstd_mem⟩
  have hz : zdet p q = 1 := (Finset.mem_filter.mp hpq).2
  have hmin' (p' q' : ZPoint) (hz' : zdet p' q' = 1) :
      cost (p,q) ≤ cost (p',q') := by
    by_cases h : cost (p',q') ≤ S
    · exact hmin _ (hmem _ _ hz' h)
    · exact (hmin _ hstd_mem).trans (hstd.trans_le (le_of_not_ge h))
  let x := period u v p
  let y := period u v q
  have hplus (r t : ZPoint) :
      period u v (r+t) = period u v r + period u v t := by
    rcases r with ⟨r₁,r₂⟩
    rcases t with ⟨t₁,t₂⟩
    apply Prod.ext <;> simp only [period, combo, Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring
  have hminus (r t : ZPoint) :
      period u v (r-t) = period u v r - period u v t := by
    rcases r with ⟨r₁,r₂⟩
    rcases t with ⟨t₁,t₂⟩
    apply Prod.ext <;> simp only [period, combo, Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring
  have h1 := hmin' p (q+p) (by simp only [zdet, Prod.fst_add, Prod.snd_add] at hz ⊢; linarith only [hz])
  have h2 := hmin' p (q-p) (by simp only [zdet, Prod.fst_sub, Prod.snd_sub] at hz ⊢; linarith only [hz])
  have h3 := hmin' (p+q) q (by simp only [zdet, Prod.fst_add, Prod.snd_add] at hz ⊢; linarith only [hz])
  have h4 := hmin' (p-q) q (by simp only [zdet, Prod.fst_sub, Prod.snd_sub] at hz ⊢; linarith only [hz])
  change sqNorm x + sqNorm y ≤ sqNorm x + sqNorm (period u v (q+p)) at h1
  change sqNorm x + sqNorm y ≤ sqNorm x + sqNorm (period u v (q-p)) at h2
  change sqNorm x + sqNorm y ≤ sqNorm (period u v (p+q)) + sqNorm y at h3
  change sqNorm x + sqNorm y ≤ sqNorm (period u v (p-q)) + sqNorm y at h4
  rw [hplus] at h1 h3
  rw [hminus] at h2 h4
  change sqNorm x + sqNorm y ≤ sqNorm x + sqNorm (y+x) at h1
  change sqNorm x + sqNorm y ≤ sqNorm x + sqNorm (y-x) at h2
  change sqNorm x + sqNorm y ≤ sqNorm (x+y) + sqNorm y at h3
  change sqNorm x + sqNorm y ≤ sqNorm (x-y) + sqNorm y at h4
  let dot := x.1 * y.1 + x.2 * y.2
  have hx : |2*dot| ≤ sqNorm x := by
    apply abs_le.mpr
    dsimp only [sqNorm, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2
    dsimp only [dot, sqNorm]
    constructor <;> nlinarith only [h1,h2]
  have hy : |2*dot| ≤ sqNorm y := by
    apply abs_le.mpr
    dsimp only [sqNorm, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h3 h4
    dsimp only [dot, sqNorm]
    constructor <;> nlinarith only [h3,h4]
  have hxy := mul_le_mul hx hy (abs_nonneg _) (norm_nonneg x)
  rw [← pow_two, sq_abs] at hxy
  have hidentity : sqNorm x * sqNorm y = det x y ^ 2 + dot ^ 2 := by
    dsimp only [dot, sqNorm, det]
    ring
  exact ⟨p,q,hz,by change 3*(sqNorm x * sqNorm y) ≤ 4*det x y ^ 2; linarith only [hxy,hidentity]⟩

-- Count area in one period cell and use translation invariance to obtain a null gap.
private def box (s : Point) (a : ℝ) : Set Point :=
  Ico s.1 (s.1+a) ×ˢ Ico s.2 (s.2+a)

private lemma point_not_both {x y p : Point} {a b : ℝ}
    (h : apart a b x y) (hx : p ∈ box x a) (hy : p ∈ box y b) : False := by
  rcases hx with ⟨⟨hxa,hxb⟩,⟨hxc,hxd⟩⟩
  rcases hy with ⟨⟨hya,hyb⟩,⟨hyc,hyd⟩⟩
  rcases h with h|h|h|h
  all_goals linarith

private lemma inverse_combo (u v : Point) (a b : ℝ) (hd : det u v ≠ 0) :
    inverse u v (combo u v a b) = (a,b) := by
  apply Prod.ext <;> dsimp only [inverse] <;> apply (div_eq_iff hd).2 <;>
    unfold combo det <;> ring

private noncomputable def basisMap (u v : Point) : Point →ₗ[ℝ] Point where
  toFun z := combo u v z.1 z.2
  map_add' z w := by
    apply Prod.ext <;> dsimp [combo] <;> ring
  map_smul' a z := by
    apply Prod.ext <;> dsimp [combo] <;> ring

private lemma basisMap_det (u v : Point) : LinearMap.det (basisMap u v) = det u v := by
  let f := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let b := (Pi.basisFun ℝ (Fin 2)).map f.toLinearEquiv
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb₀ : b 0 = (1,0) := by
    simp [b, f, Module.Basis.map_apply, Pi.basisFun_apply,
      ContinuousLinearEquiv.finTwoArrow_apply]
  have hb₁ : b 1 = (0,1) := by
    simp [b, f, Module.Basis.map_apply, Pi.basisFun_apply,
      ContinuousLinearEquiv.finTwoArrow_apply]
  have hr₀ (x : Point) : b.repr x 0 = x.1 := by
    simp [b, f, Module.Basis.map_repr, ContinuousLinearEquiv.finTwoArrow_symm_apply]
  have hr₁ (x : Point) : b.repr x 1 = x.2 := by
    simp [b, f, Module.Basis.map_repr, ContinuousLinearEquiv.finTwoArrow_symm_apply]
  simp only [LinearMap.toMatrix_apply, hb₀, hb₁, hr₀, hr₁]
  change (combo u v 1 0).1 * (combo u v 0 1).2 -
    (combo u v 0 1).1 * (combo u v 1 0).2 = det u v
  simp [combo,det,mul_comm]

private lemma volume_box (s : Point) {a : ℝ} (ha : 0 ≤ a) :
    volume (box s a) = ENNReal.ofReal (a^2) := by
  change (volume.prod volume) (Ico s.1 (s.1+a) ×ˢ Ico s.2 (s.2+a)) = _
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp only [add_sub_cancel_left, pow_two, ENNReal.ofReal_mul ha]

private lemma packed_pairwise {k : ℕ} {l : Fin k → ℝ} {u v s}
    (hp : packed l u v s) {a b : Fin k × ZPoint} (hne : a ≠ b) :
    apart (l a.1) (l b.1) (s a.1 + period u v a.2) (s b.1 + period u v b.2) := by
  have h := hp a.1 b.1 (b.2-a.2) (by
    by_cases h : a.1 = b.1
    · exact Or.inr (fun he => hne (Prod.ext h (sub_eq_zero.mp he).symm))
    · exact Or.inl h)
  apply (apart_translate _ _ _ _ (period u v a.2)).2 at h
  simpa only [period_sub, sub_add_cancel, add_assoc] using h

private lemma null_gap {k : ℕ} {l : Fin k → ℝ} {u v s}
    (hl : ∀ i, 0 ≤ l i) (hd : 0 < det u v) (harea : det u v = ∑ i, l i ^ 2)
    (hp : packed l u v s) :
    volume ((⋃ a : Fin k × ZPoint, box (s a.1 + period u v a.2) (l a.1))ᶜ) = 0 := by
  classical
  let pHom : ZPoint →+ Point :=
    ⟨⟨period u v, by simp [period, combo]⟩, period_add u v⟩
  let _ : AddAction ZPoint Point := AddAction.compHom Point pHom
  have hact (a : ZPoint) (x : Point) : a +ᵥ x = period u v a + x := rfl
  let _ : MeasurableConstVAdd ZPoint Point := ⟨fun a => show Measurable
    (fun x : Point => period u v a + x) from measurable_const.add measurable_id⟩
  let _ : VAddInvariantMeasure ZPoint Point (volume : Measure Point) := ⟨fun a A _ => by
    change volume ((fun x : Point => period u v a + x) ⁻¹' A) = volume A
    simpa only [add_comm (period u v a)] using measure_preimage_add_right volume (period u v a) A⟩
  let B := box (0 : Point) 1
  let D := basisMap u v '' B
  have hmB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  have hvolB : volume B = 1 := by norm_num [B, volume_box]
  have hvolD : volume D = ENNReal.ofReal (det u v) := by
    rw [Measure.addHaar_image_linearMap, basisMap_det, hvolB, mul_one, abs_of_pos hd]
  have hmemD (x : Point) : x ∈ D ↔ inverse u v x ∈ B := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [basisMap, LinearMap.coe_mk, AddHom.coe_mk, inverse_combo u v _ _ hd.ne',
        Prod.eta] using hz
    · intro hx
      exact ⟨_, hx, combo_inverse u v x hd.ne'⟩
  have hmD : MeasurableSet D := by
    have hi : Continuous (inverse u v) := by
      unfold inverse det
      fun_prop
    have h : D = (inverse u v) ⁻¹' B := Set.ext hmemD
    exact h ▸ hi.measurable hmB
  have hshift (a : ZPoint) (x : Point) :
      inverse u v (a +ᵥ x) = (a.1 + (inverse u v x).1, a.2 + (inverse u v x).2) := by
    have he : a +ᵥ x = combo u v ((a.1 : ℝ) + (inverse u v x).1)
        ((a.2 : ℝ) + (inverse u v x).2) := by
      rw [hact]
      have hc := combo_inverse u v x hd.ne'
      apply Prod.ext
      · have h1 := congrArg Prod.fst hc
        dsimp [period, combo] at h1 ⊢
        nlinarith only [h1]
      · have h2 := congrArg Prod.snd hc
        dsimp [period, combo] at h2 ⊢
        nlinarith only [h2]
    rw [he, inverse_combo u v _ _ hd.ne']
  have hD : IsAddFundamentalDomain ZPoint D volume := by
    apply IsAddFundamentalDomain.mk' hmD.nullMeasurableSet
    intro x
    let y := inverse u v x
    have hx (a : ZPoint) : a +ᵥ x ∈ D ↔ (-⌊y.1⌋, -⌊y.2⌋) = a := by
      rw [hmemD, hshift]
      simp only [B, box, mem_prod, mem_Ico, Prod.fst_zero, Prod.snd_zero, zero_add]
      change ((0 ≤ (a.1 : ℝ) + y.1 ∧ (a.1 : ℝ) + y.1 < 1) ∧
        (0 ≤ (a.2 : ℝ) + y.2 ∧ (a.2 : ℝ) + y.2 < 1)) ↔ _
      rw [Prod.ext_iff]
      constructor
      · intro h
        have h1 := Int.floor_eq_iff.mpr ⟨show ((0 : ℤ) : ℝ) ≤ _ by exact_mod_cast h.1.1,
          by simpa only [Int.cast_zero, zero_add] using h.1.2⟩
        have h2 := Int.floor_eq_iff.mpr ⟨show ((0 : ℤ) : ℝ) ≤ _ by exact_mod_cast h.2.1,
          by simpa only [Int.cast_zero, zero_add] using h.2.2⟩
        rw [add_comm, Int.floor_add_intCast] at h1 h2
        exact ⟨by omega, by omega⟩
      · rintro ⟨h1,h2⟩
        change -⌊y.1⌋ = a.1 at h1
        change -⌊y.2⌋ = a.2 at h2
        rw [← h1, ← h2]
        push_cast
        exact ⟨⟨by linarith [Int.floor_le y.1], by linarith [Int.lt_floor_add_one y.1]⟩,
          ⟨by linarith [Int.floor_le y.2], by linarith [Int.lt_floor_add_one y.2]⟩⟩
    exact ⟨_, (hx _).2 rfl, fun a ha => ((hx a).1 ha).symm⟩
  let Q (a : Fin k × ZPoint) := box (s a.1 + period u v a.2) (l a.1)
  let T := ⋃ a, Q a
  have hQ (i : Fin k) (a : ZPoint) : (a +ᵥ box (s i) (l i) : Set Point) = Q (i,a) := by
    ext x
    constructor
    · rintro ⟨y,⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,rfl⟩
      change (a +ᵥ y) ∈ Q (i,a)
      rw [hact]
      exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩⟩
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      refine ⟨x - period u v a, ?_, by change a +ᵥ (x - period u v a) = x; rw [hact]; abel⟩
      exact ⟨⟨by dsimp [Q] at *; linarith,by dsimp [Q] at *; linarith⟩,
        ⟨by dsimp [Q] at *; linarith,by dsimp [Q] at *; linarith⟩⟩
  have hmQ (a : Fin k × ZPoint) : MeasurableSet (Q a) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hvol : volume (T ∩ D) = volume D := by
    change volume ((⋃ a, Q a) ∩ D) = _
    rw [iUnion_inter, measure_iUnion]
    · change (∑' a : Fin k × ZPoint, (fun i p => volume (Q (i,p) ∩ D)) a.1 a.2) = volume D
      rw [ENNReal.tsum_prod (f := fun i p => volume (Q (i,p) ∩ D)), tsum_fintype, hvolD, harea,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (l i))]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← hQ, ← hD.measure_eq_tsum, volume_box (s i) (hl i)]
    · intro a b h
      apply disjoint_left.mpr
      intro x hx hy
      exact point_not_both (packed_pairwise hp h) hx.1 hy.1
    · exact fun a => (hmQ a).inter hmD
  have hgap : volume (Tᶜ ∩ D) = 0 := by
    have he : Tᶜ ∩ D = D \ (T ∩ D) := by ext x; simp; tauto
    rw [he, measure_sdiff inter_subset_right
      ((MeasurableSet.iUnion hmQ).inter hmD).nullMeasurableSet (by rw [hvol,hvolD]; exact ENNReal.ofReal_ne_top)]
    rw [hvol]
    simp
  change volume Tᶜ = 0
  rw [hD.measure_eq_tsum]
  have hnull (a : ZPoint) : volume ((a +ᵥ Tᶜ) ∩ D) = 0 := by
    have hsub : (a +ᵥ Tᶜ : Set Point) ⊆ Tᶜ := by
      rintro _ ⟨x,hx,rfl⟩ ht
      apply hx
      obtain ⟨⟨i,b⟩,hb⟩ := mem_iUnion.mp ht
      rw [← hQ] at hb
      obtain ⟨y,hy,he⟩ := hb
      apply mem_iUnion.mpr
      refine ⟨(i,b-a),?_⟩
      rw [← hQ]
      refine ⟨y,hy,?_⟩
      dsimp only at he ⊢
      simp only [hact] at he ⊢
      rw [period_sub]
      calc
        period u v b - period u v a + y =
            (period u v b + y) - period u v a := by abel
        _ = x := by rw [he]; abel
    have hs : (a +ᵥ Tᶜ) ∩ D ⊆ Tᶜ ∩ D :=
      fun _ hx => ⟨hsub hx.1,hx.2⟩
    exact le_antisymm ((measure_mono hs).trans hgap.le) zero_le
  simp_rw [hnull, tsum_zero]

-- A missing point would leave a small open rectangle free of tiles above and to its right.
private lemma points_of_null_gap {ι : Type*} (s : ι → Point) (l : ι → ℝ) {M : ℝ}
    (hl : ∀ i, 1 ≤ l i) (hM : ∀ i, l i ≤ M)
    (hp : ∀ ⦃i j⦄, i ≠ j → apart (l i) (l j) (s i) (s j))
    (hm : volume ((⋃ i, box (s i) (l i))ᶜ) = 0) :
    ∀ p : Point, ∃ i, p ∈ box (s i) (l i) := by
  classical
  intro p
  by_contra! hmiss
  let F : Set ι := { i | s i ∈ Icc (p.1-M) (p.1+1) ×ˢ Icc (p.2-M) (p.2+1)}
  let f (i : ι) : ℤ × ℤ := (⌊(s i).1⌋, ⌊(s i).2⌋)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne
    have h1 : ⌊(s i).1⌋ = ⌊(s j).1⌋ := congrArg Prod.fst he
    have h2 : ⌊(s i).2⌋ = ⌊(s j).2⌋ := congrArg Prod.snd he
    have h3 := Int.floor_eq_iff.mp h1
    have h4 := Int.floor_eq_iff.mp h2
    rcases hp hne with h|h|h|h
    · linarith [hl i, h3.1, Int.lt_floor_add_one (s j).1]
    · linarith [hl j, h3.2, Int.floor_le (s j).1]
    · linarith [hl i, h4.1, Int.lt_floor_add_one (s j).2]
    · linarith [hl j, h4.2, Int.floor_le (s j).2]
  have hfin : F.Finite := Set.Finite.of_injOn
    (t := Icc ⌊p.1-M⌋ ⌊p.1+1⌋ ×ˢ Icc ⌊p.2-M⌋ ⌊p.2+1⌋)
    (fun _ hi => ⟨⟨Int.floor_mono hi.1.1,Int.floor_mono hi.1.2⟩,
      ⟨Int.floor_mono hi.2.1,Int.floor_mono hi.2.2⟩⟩)
    hinj.injOn (Set.Finite.prod (finite_Icc _ _) (finite_Icc _ _))
  let U (ε : ℝ) := Ioo p.1 (p.1+ε) ×ˢ Ioo p.2 (p.2+ε)
  have hlocal (i : ι) : ∃ ε : ℝ, 0 < ε ∧ Disjoint (U ε) (box (s i) (l i)) := by
    have hbad : p.1 < (s i).1 ∨ (s i).1+l i ≤ p.1 ∨
        p.2 < (s i).2 ∨ (s i).2+l i ≤ p.2 := by
      by_contra! h
      exact hmiss i ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩
    rcases hbad with h|h|h|h
    · refine ⟨(s i).1-p.1,by linarith,disjoint_left.mpr ?_⟩
      intro x hx hs
      have h₁ := hx.1.2
      have h₂ := hs.1.1
      linarith
    · refine ⟨1,by norm_num,disjoint_left.mpr ?_⟩
      intro x hx hs
      have h₁ := hx.1.1
      have h₂ := hs.1.2
      linarith
    · refine ⟨(s i).2-p.2,by linarith,disjoint_left.mpr ?_⟩
      intro x hx hs
      have h₁ := hx.2.2
      have h₂ := hs.2.1
      linarith
    · refine ⟨1,by norm_num,disjoint_left.mpr ?_⟩
      intro x hx hs
      have h₁ := hx.2.1
      have h₂ := hs.2.2
      linarith
  choose ε hε hD using hlocal
  have hcommon : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i ∈ F, δ ≤ ε i := by
    by_cases hf : hfin.toFinset.Nonempty
    · obtain ⟨i,hi,hle⟩ := Finset.exists_min_image hfin.toFinset ε hf
      exact ⟨min 1 (ε i), lt_min (by norm_num) (hε i), min_le_left _ _,
        fun j hj => (min_le_right _ _).trans (hle j (hfin.mem_toFinset.mpr hj))⟩
    · exact ⟨1,by norm_num,le_rfl,fun i hi => False.elim (hf ⟨i,hfin.mem_toFinset.mpr hi⟩)⟩
  obtain ⟨δ,hδ,hδ1,hδe⟩ := hcommon
  have hsub : U δ ⊆ (⋃ i, box (s i) (l i))ᶜ := by
    intro x hx
    change ¬ x ∈ ⋃ i, box (s i) (l i)
    intro hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    obtain ⟨⟨hx₁,hx₂⟩,⟨hx₃,hx₄⟩⟩ := hx
    obtain ⟨⟨hi₁,hi₂⟩,⟨hi₃,hi₄⟩⟩ := hi
    have hiF : i ∈ F :=
      ⟨⟨by linarith [hM i],by linarith⟩,⟨by linarith [hM i],by linarith⟩⟩
    exact (disjoint_left.mp (hD i))
      (show x ∈ U (ε i) from ⟨⟨hx₁,by linarith [hδe i hiF]⟩,⟨hx₃,by linarith [hδe i hiF]⟩⟩)
      ⟨⟨hi₁,hi₂⟩,⟨hi₃,hi₄⟩⟩
  have ho : IsOpen (U δ) := isOpen_Ioo.prod isOpen_Ioo
  have hne : (U δ).Nonempty :=
    ⟨(p.1+δ/2,p.2+δ/2),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  exact (not_lt_of_ge ((measure_mono hsub).trans hm.le)) (ho.measure_pos volume hne)

-- A horizontal slice partitions into unit intervals with a common fractional part.
private lemma unit_starts {S : Set ℝ}
    (cover : ∀ x : ℝ, ∃ a ∈ S, x ∈ Ico a (a+1))
    (unique : ∀ {a b x : ℝ}, a ∈ S → b ∈ S →
      x ∈ Ico a (a+1) → x ∈ Ico b (b+1) → a = b)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : Int.fract a = Int.fract b := by
  have succ {c : ℝ} (hc : c ∈ S) : c+1 ∈ S := by
    obtain ⟨d, hd, hdc⟩ := cover (c+1)
    have he : d = c+1 := by
      obtain ⟨hd₁,hd₂⟩ := hdc
      by_contra hn
      have h₁ : c ≤ d := by linarith
      have h₂ : d < c+1 := lt_of_le_of_ne hd₁ hn
      have := unique hc hd (show d ∈ Ico c (c+1) from ⟨h₁,h₂⟩)
        (show d ∈ Ico d (d+1) from ⟨le_rfl,by linarith⟩)
      linarith
    rwa [he] at hd
  have pred {c : ℝ} (hc : c ∈ S) : c-1 ∈ S := by
    obtain ⟨d,hd,⟨hd₁,hd₂⟩⟩ := cover (c-1)
    have he : d = c-1 := by
      by_contra hn
      have hlt : d < c-1 := lt_of_le_of_ne hd₁ hn
      have := unique hc (succ hd) (x := c)
        (show c ∈ Ico c (c+1) from ⟨le_rfl,by linarith⟩)
        (show c ∈ Ico (d+1) (d+1+1) from ⟨by linarith,by linarith⟩)
      linarith
    rwa [he] at hd
  have translate (z : ℤ) : a + (z : ℝ) ∈ S := by
    induction z using Int.induction_on with
    | zero => simpa using ha
    | succ n ih => simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast, add_assoc] using succ ih
    | pred n ih =>
      simpa only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_natCast, ← add_sub_assoc] using pred ih
  let n := ⌊b-a⌋
  have h₁ : a+(n:ℝ) ≤ b := by
    dsimp [n]; linarith only [Int.floor_le (b-a)]
  have h₂ : b < a+(n:ℝ)+1 := by
    dsimp [n]; linarith only [Int.lt_floor_add_one (b-a)]
  have he := unique (translate n) hb (show b ∈ Ico (a+n) (a+n+1) from ⟨h₁,h₂⟩)
    (show b ∈ Ico b (b+1) from ⟨le_rfl,by linarith⟩)
  rw [← he, Int.fract_add_intCast]

private lemma phase_of_line {ι : Type*} (s : ι → ℝ) (n : ι → ℕ)
    (hcover : ∀ x : ℝ, ∃ i, x ∈ Ico (s i) (s i + (n i : ℝ)))
    (hdisj : ∀ {i j x}, x ∈ Ico (s i) (s i + (n i : ℝ)) →
      x ∈ Ico (s j) (s j + (n j : ℝ)) → i = j)
    (hpos : ∀ i, 0 < n i) : ∃ r : ℝ, ∀ i, Int.fract (s i) = r := by
  let S : Set ℝ := {x | ∃ i, ∃ j : ℕ, j < n i ∧ x = s i + (j : ℝ)}
  have heligible (i : ι) : s i ∈ S := ⟨i,0,hpos i,by simp⟩
  have hC (x : ℝ) : ∃ a ∈ S, x ∈ Ico a (a+1) := by
    obtain ⟨i,hi₁,hi₂⟩ := hcover x
    let u := ⌊x-s i⌋
    have hu₀ : 0 ≤ u := Int.le_floor.mpr (by push_cast; linarith)
    have hu₁ : u < (n i : ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
    refine ⟨s i + (u.toNat : ℝ),⟨i,u.toNat,by omega,rfl⟩,?_⟩
    have hu : (u.toNat : ℝ) = (u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu₀
    rw [hu]
    exact ⟨by linarith only [Int.floor_le (x-s i)], by linarith only [Int.lt_floor_add_one (x-s i)]⟩
  have hX {a b x : ℝ} (ha : a ∈ S) (hb : b ∈ S)
      (hxa : x ∈ Ico a (a+1)) (hxb : x ∈ Ico b (b+1)) : a = b := by
    obtain ⟨i,j,hj,rfl⟩ := ha
    obtain ⟨i',j',hj',rfl⟩ := hb
    have hwithin (i : ι) (j : ℕ) (hj : j < n i)
        (hx : x ∈ Ico (s i+(j:ℝ)) (s i+(j:ℝ)+1)) :
        x ∈ Ico (s i) (s i+(n i:ℝ)) := by
      have h₁ : (j : ℝ) + 1 ≤ (n i : ℝ) := by exact_mod_cast hj
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have he := hdisj (hwithin i j hj hxa) (hwithin i' j' hj' hxb)
    subst i'
    have hfloor (m : ℕ) (h : x ∈ Ico (s i+(m:ℝ)) (s i+(m:ℝ)+1)) :
        ⌊x-s i⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [h.1],
        by push_cast; linarith [h.2]⟩
    have h := (hfloor j hxa).symm.trans (hfloor j' hxb)
    exact congrArg (fun m : ℕ => s i + (m : ℝ)) (by omega)
  obtain ⟨i,_⟩ := hcover 0
  exact ⟨Int.fract (s i),fun j => unit_starts hC (@hX) (heligible j) (heligible i)⟩

private lemma row_phases {ι : Type*} (s : ι → Point) (n : ι → ℕ)
    (hcover : ∀ p : Point, ∃ i, p ∈ box (s i) (n i))
    (hapart : ∀ ⦃i j⦄, i ≠ j → apart (n i) (n j) (s i) (s j))
    (hn : ∀ i, 0 < n i) :
    ∃ F : ℝ → ℝ, ∀ i y, y ∈ Ico (s i).2 ((s i).2+n i) → F y = Int.fract (s i).1 := by
  classical
  have hlay (y : ℝ) : ∃ r : ℝ, ∀ i, y ∈ Ico (s i).2 ((s i).2+n i) →
      r = Int.fract (s i).1 := by
    let I := {i // y ∈ Ico (s i).2 ((s i).2+n i)}
    have hc (x : ℝ) : ∃ i : I, x ∈ Ico (s i).1 ((s i).1+n i) := by
      obtain ⟨i,hi⟩ := hcover (x,y)
      exact ⟨⟨i,hi.2⟩,hi.1⟩
    have hd {i j : I} {x : ℝ} (hi : x ∈ Ico (s i).1 ((s i).1+n i))
        (hj : x ∈ Ico (s j).1 ((s j).1+n j)) : i = j := by
      apply Subtype.ext
      by_contra hne
      exact point_not_both (hapart hne) (p := (x,y)) ⟨hi,i.property⟩ ⟨hj,j.property⟩
    obtain ⟨r,hr⟩ := phase_of_line (fun i : I => (s i).1) (fun i : I => n i) hc (@hd)
      (fun i => hn i)
    exact ⟨r,fun i hi => (hr ⟨i,hi⟩).symm⟩
  choose F hF using hlay
  exact ⟨F,fun i y => hF y i⟩

private lemma apart_swap (a b : ℝ) (x y : Point) :
    apart a b x.swap y.swap ↔ apart a b x y := by unfold apart; aesop

private lemma some_axis_integral {ι : Type*} (s : ι → Point) (n : ι → ℕ)
    (hcover : ∀ p : Point, ∃ i, p ∈ box (s i) (n i))
    (hapart : ∀ ⦃i j⦄, i ≠ j → apart (n i) (n j) (s i) (s j))
    (hn : ∀ i, 0 < n i) :
    (∃ r : ℝ, ∀ i, Int.fract (s i).1 = r) ∨
      (∃ r : ℝ, ∀ i, Int.fract (s i).2 = r) := by
  obtain ⟨F,hF⟩ := row_phases s n hcover (@hapart) hn
  have hc (p : Point) : ∃ i, p ∈ box (s i).swap (n i) := by
    obtain ⟨i,hi⟩ := hcover p.swap
    exact ⟨i,hi.2,hi.1⟩
  obtain ⟨G,hG⟩ := row_phases (fun i => (s i).swap) n hc
    (fun {i j} h => (apart_swap _ _ _ _).2 (hapart h)) hn
  by_cases hconst : ∀ x, G x = G 0
  · exact Or.inr ⟨G 0, fun i =>
      (hG i (s i).1 ⟨le_rfl,by have := hn i; exact lt_add_of_pos_right _ (by exact_mod_cast this)⟩).symm.trans
        (hconst _)⟩
  · push Not at hconst
    obtain ⟨x,hx⟩ := hconst
    have hlocal : IsLocallyConstant F := by
      intro A
      rw [isOpen_iff_mem_nhds]
      intro y hyA
      have hcol : ∃ z, G z ≠ Int.fract y := by
        by_cases h : G 0 = Int.fract y
        · exact ⟨x, by rwa [← h]⟩
        · exact ⟨0,h⟩
      obtain ⟨z,hz⟩ := hcol
      obtain ⟨i,hi⟩ := hcover (z,y)
      have hy : (s i).2 < y := by
        exact lt_of_le_of_ne hi.2.1 (fun he => hz (by rw [← he]; exact hG i z hi.1))
      filter_upwards [Ioo_mem_nhds hy hi.2.2] with w hw
      have he := (hF i w ⟨hw.1.le,hw.2⟩).trans (hF i y hi.2).symm
      change F w ∈ A
      rwa [he]
    exact Or.inl ⟨F 0,fun i =>
      (hF i (s i).2 ⟨le_rfl,by have := hn i; exact lt_add_of_pos_right _ (by exact_mod_cast this)⟩).symm.trans
        (hlocal.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _))⟩

-- Use the integer projection of the period lattice to find a basis with a horizontal period.
private lemma packed_swap {k : ℕ} {l : Fin k → ℝ} {u v s}
    (h : packed l u v s) :
    packed l v.swap u.swap (fun i => (s i).swap) := by
  intro i j p hp
  have hne : i ≠ j ∨ p.swap ≠ 0 := hp.imp_right (fun hn he => hn (Prod.swap_injective he))
  have he : (s j).swap + period v.swap u.swap p = (s j + period u v p.swap).swap := by
    apply Prod.ext <;> simp [period,combo] <;> ring
  rw [he, apart_swap]
  exact h i j p.swap hne

private lemma period_fst_hnf (P B D : ℤ) (a : ZPoint) :
    (period ((P:ℝ),0) ((B:ℝ),D) a).1 = ((a.1*P+a.2*B : ℤ) : ℝ) := by
  simp [period, combo]

private lemma period_snd_hnf (P B D : ℤ) (a : ZPoint) :
    (period ((P:ℝ),0) ((B:ℝ),D) a).2 = ((a.2*D : ℤ) : ℝ) := by
  simp [period, combo]

private lemma hnf_of_y_phase {k : ℕ} {l : Fin k → ℕ} {u v s}
    (hi : Fin k) (hbig : 5 ≤ l hi)
    (hd : det u v = 46) (hp : packed (fun i => (l i : ℝ)) u v s)
    (F : ℝ → ℝ) (hF : ∀ (a : Fin k × ZPoint) y,
      y ∈ Ico (s a.1 + period u v a.2).2 ((s a.1 + period u v a.2).2+(l a.1 : ℝ)) →
      F y = Int.fract (s a.1 + period u v a.2).1)
    (ρ : ℝ) (hY : ∀ (a : Fin k × ZPoint), Int.fract (s a.1 + period u v a.2).2 = ρ) :
    ∃ P B D : ℤ, (P = 46 ∧ D = 1 ∨ P = 23 ∧ D = 2) ∧
      packed (fun i => (l i : ℝ)) ((P:ℝ),0) ((B:ℝ),D) s := by
  have hzero : period u v (0 : ZPoint) = 0 := by simp [period, combo]
  have hu : period u v (1,0) = u := by simp [period,combo]
  have hv : period u v (0,1) = v := by simp [period,combo]
  have hbase : Int.fract (s hi).2 = ρ := by simpa only [hzero, add_zero] using hY (hi,0)
  have hY' (p : ZPoint) : ∃ z : ℤ, (period u v p).2 = (z : ℝ) := by
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp ((hY (hi,p)).trans hbase.symm)
    exact ⟨z,by simpa only [Prod.snd_add, add_sub_cancel_left] using hz⟩
  obtain ⟨A,hA⟩ := hY' (1,0)
  obtain ⟨C,hC⟩ := hY' (0,1)
  rw [hu] at hA
  rw [hv] at hC
  let D : ℤ := (A.gcd C : ℤ)
  have hD : 0 < D := by
    have hab : A ≠ 0 ∨ C ≠ 0 := by
      by_contra! h
      rw [h.1, Int.cast_zero] at hA
      rw [h.2, Int.cast_zero] at hC
      simp [det, hA, hC] at hd
    change (0 : ℤ) < (A.gcd C : ℤ)
    exact_mod_cast Int.gcd_pos_iff.mpr hab
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left A C
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right A C
  change A = D * a at ha
  change C = D * b at hb
  let r := A.gcdA C
  let t := A.gcdB C
  have hBez : a*r+b*t = 1 := by
    have he : D = A*r+C*t := Int.gcd_eq_gcd_ab A C
    apply mul_left_cancel₀ hD.ne'
    calc
      D * (a*r+b*t) = (D*a)*r+(D*b)*t := by ring
      _ = D * 1 := by rw [← ha, ← hb, ← he, mul_one]
  let p : ZPoint := (b,-a)
  let q : ZPoint := (r,t)
  let U := period u v p
  let V := period u v q
  have hz : zdet p q = 1 := by dsimp [zdet,p,q]; linarith only [hBez]
  have hUy : U.2 = 0 := by
    dsimp [U,period,combo,p]
    rw [hA,hC]
    exact_mod_cast (show b*A + (-a)*C = 0 by rw [ha,hb]; ring)
  have hVy : V.2 = (D : ℝ) := by
    dsimp [V,period,combo,q]
    rw [hA,hC]
    exact_mod_cast (show r*A+t*C = D by
      calc
        r*A+t*C = A*r+C*t := by ring
        _ = D := (Int.gcd_eq_gcd_ab A C).symm)
  have hUV : packed (fun i => (l i : ℝ)) U V s := packed_rebasis hp p q hz
  have hdet' : U.1 * (D : ℝ) = 46 := by
    have h := period_det u v p q
    rw [hz,Int.cast_one,one_mul,hd] at h
    change det U V = 46 at h
    simpa [det,hUy,hVy] using h
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hUpos : 0 < U.1 := pos_of_mul_pos_left (hdet' ▸ (by norm_num : (0:ℝ) < 46)) hDr.le
  have hL : (5 : ℝ) ≤ (l hi : ℝ) := by exact_mod_cast hbig
  have hP : (l hi : ℝ) ≤ U.1 := by
    have h := hUV hi hi (1,0) (Or.inr (by decide))
    have hU' : period U V (1,0) = U := by simp [period,combo]
    rw [hU'] at h
    dsimp [apart] at h
    rw [hUy, add_zero] at h
    rcases h with h|h|h|h <;> linarith
  have hFR (p : ZPoint) (y : ℝ) (hy₀ : y ∈ Ico (s hi).2 ((s hi).2+(l hi : ℝ)))
      (hy₁ : y ∈ Ico (s hi + period u v p).2 ((s hi + period u v p).2+(l hi : ℝ))) :
      ∃ z : ℤ, (period u v p).1 = (z : ℝ) := by
    have f₀ := hF (hi,0) y (by simpa only [hzero,add_zero] using hy₀)
    have f₁ := hF (hi,p) y hy₁
    rw [hzero, add_zero] at f₀
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp (f₁.symm.trans f₀)
    exact ⟨z,by simpa only [Prod.fst_add, add_sub_cancel_left] using hz⟩
  obtain ⟨P,hPint⟩ := hFR p (s hi).2 ⟨le_rfl,by linarith⟩
    (by change (s hi).2 ∈ Ico ((s hi).2+U.2) ((s hi).2+U.2+_); rw [hUy,add_zero];
        exact ⟨le_rfl,by linarith⟩)
  change U.1 = (P : ℝ) at hPint
  have hPD : P*D = 46 := by
    rw [hPint] at hdet'
    exact_mod_cast hdet'
  have hP5 : 5 ≤ P := by
    have hh := hL.trans hP
    rw [hPint] at hh
    exact_mod_cast hh
  have hDb : D ≤ 9 := by
    have h := mul_le_mul_of_nonneg_right hP5 hD.le
    rw [hPD] at h
    omega
  have hcases : P = 46 ∧ D = 1 ∨ P = 23 ∧ D = 2 := by
    interval_cases D <;> omega
  have hsmall : (D : ℝ) < (l hi : ℝ) := by
    rcases hcases with ⟨_, h⟩|⟨_,h⟩ <;> rw [h] <;> norm_num <;> linarith
  obtain ⟨B,hBint⟩ := hFR q ((s hi).2+(D:ℝ))
    ⟨by linarith,by linarith⟩
    (by change (s hi).2+(D:ℝ) ∈ Ico ((s hi).2+V.2) ((s hi).2+V.2+_);
        rw [hVy]; exact ⟨le_rfl,by linarith⟩)
  change V.1 = (B : ℝ) at hBint
  have hU : U = ((P:ℝ),0) := Prod.ext hPint hUy
  have hV : V = ((B:ℝ),(D:ℝ)) := Prod.ext hBint hVy
  exact ⟨P,B,D,hcases,hU ▸ hV ▸ hUV⟩

private def apartZ (a b : ℕ) (d : ZPoint) : Prop :=
  (a : ℤ) ≤ d.1 ∨ d.1 ≤ -(b : ℤ) ∨ (a : ℤ) ≤ d.2 ∨ d.2 ≤ -(b : ℤ)

private def step (P B D : ℤ) (z : ZPoint) : ZPoint :=
  (z.1*P+z.2*B,z.2*D)

private def packedZ {k : ℕ} (l : Fin k → ℕ) (P B D : ℤ) (s : Fin k → ZPoint) : Prop :=
  ∀ i j z, (i ≠ j ∨ z ≠ 0) → apartZ (l i) (l j) (s j - s i + step P B D z)

private lemma packed_floor {k : ℕ} {l : Fin k → ℕ} {P B D : ℤ} {s : Fin k → Point}
    (hp : packed (fun i => (l i : ℝ)) ((P:ℝ),0) ((B:ℝ),D) s) :
    packedZ l P B D (fun i => (⌊(s i).1⌋,⌊(s i).2⌋)) := by
  intro i j p hn
  have h := hp i j p hn
  dsimp only [apart, Prod.fst_add, Prod.snd_add] at h
  rw [period_fst_hnf,period_snd_hnf] at h
  dsimp only [apartZ, step, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rcases h with h|h|h|h
  · left
    have he := Int.floor_mono h
    rw [Int.floor_add_natCast, Int.floor_add_intCast] at he
    omega
  · right; left
    have he := Int.floor_mono h
    rw [Int.floor_add_natCast, Int.floor_add_intCast] at he
    omega
  · right; right; left
    have he := Int.floor_mono h
    rw [Int.floor_add_natCast, Int.floor_add_intCast] at he
    omega
  · right; right; right
    have he := Int.floor_mono h
    rw [Int.floor_add_natCast, Int.floor_add_intCast] at he
    omega

private lemma packedZ_reduce_skew {k : ℕ} {l : Fin k → ℕ} {P B D : ℤ} {s : Fin k → ZPoint}
    (hp : packedZ l P B D s) :
    packedZ l P (B%P) D s := by
  intro i j p hn
  let q : ZPoint := (p.1 - p.2 * (B/P),p.2)
  have hq : i ≠ j ∨ q ≠ 0 := by
    rcases hn with h|h
    · exact Or.inl h
    · right
      intro hzero
      have he₁ := congrArg Prod.fst hzero
      have he₂ := congrArg Prod.snd hzero
      change p.1 - p.2 * (B/P) = 0 at he₁
      change p.2 = 0 at he₂
      exact h (Prod.ext (by simp_all) he₂)
  have hstep : step P (B%P) D p = step P B D q := by
    apply Prod.ext
    · simp only [step, q]
      nlinarith only [congrArg (fun x => p.2*x) (Int.mul_ediv_add_emod B P)]
    · rfl
  rw [hstep]
  exact hp i j q hq

private lemma packedZ_shift {k : ℕ} {l : Fin k → ℕ} {P B D : ℤ} {s : Fin k → ZPoint}
    (hp : packedZ l P B D s) (base : ZPoint) (chg : Fin k → ZPoint) :
    packedZ l P B D (fun i => s i - base + step P B D (chg i)) := by
  intro i j p hn
  let q := p + chg j - chg i
  have hq : i ≠ j ∨ q ≠ 0 := by
    by_cases h : i = j
    · subst j
      exact Or.inr (by simpa [q] using hn.resolve_left (fun h => h rfl))
    · exact Or.inl h
  have he : (s j - base + step P B D (chg j)) - (s i - base + step P B D (chg i)) +
      step P B D p = s j - s i + step P B D q := by
    apply Prod.ext <;> simp only [step, q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
  rw [he]
  exact hp i j q hq

private lemma packedZ_normalize {k : ℕ} {l : Fin k → ℕ} {P B D : ℤ} {s : Fin k → ZPoint}
    (hp : packedZ l P B D s) (hP : 0 < P) (hD : 0 < D) (i₀ : Fin k) :
    ∃ w : Fin k → ZPoint, packedZ l P B D w ∧ w i₀ = 0 ∧
      ∀ i, 0 ≤ (w i).1 ∧ (w i).1 < P ∧ 0 ≤ (w i).2 ∧ (w i).2 < D := by
  let z (i : Fin k) := s i - s i₀
  let y (i : Fin k) := (z i).2 / D
  let x (i : Fin k) := (z i).1 - y i * B
  let chg (i : Fin k) : ZPoint := (-(x i / P), -y i)
  let w (i : Fin k) := z i + step P B D (chg i)
  refine ⟨w,packedZ_shift hp (s i₀) chg,?_,?_⟩
  · apply Prod.ext <;> simp [w,z,chg,x,y,step]
  · intro i
    have hx : (w i).1 = x i % P := by
      simp only [w, step, chg, Prod.fst_add, neg_mul]
      have he := Int.mul_ediv_add_emod (x i) P
      dsimp only [x] at he
      linarith only [he, mul_comm P ((x i)/P)]
    have hy : (w i).2 = (z i).2 % D := by
      simp only [w, step, chg, Prod.snd_add, neg_mul, y]
      have he := Int.mul_ediv_add_emod (z i).2 D
      linarith only [he, mul_comm D ((z i).2/D)]
    rw [hx,hy]
    exact ⟨Int.emod_nonneg _ hP.ne',Int.emod_lt_of_pos _ hP,
      Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD⟩

-- Test the two horizontal shifts nearest an overlap for each vertical offset.
private def noOverlap (P B D : ℤ) (skipZero : Bool) (a b : ℕ) (x y : ZPoint) : Bool :=
  ([0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6] : List ℤ).all (fun n =>
    let dy := y.2-x.2+n*D
    let dx := (y.1-x.1+n*B)%P
    (skipZero && n == 0) ||
      !decide (-(b : ℤ) < dy ∧ dy < (a : ℤ) ∧ (dx < (a : ℤ) ∨ P-dx < (b : ℤ))))

private def origin {P D : ℕ} (x : Fin P × Fin D) : ZPoint :=
  ((x.1.val : ℤ),(x.2.val : ℤ))

private def blocksSix (P D : ℕ) (B : Fin P) : Prop :=
  noOverlap P B.val D true 6 6 0 0 = true →
  ∀ x : Fin P × Fin D, noOverlap P B.val D false 6 3 0 (origin x) = false

private def blocksFive (P D : ℕ) (B : Fin P) : Prop :=
  noOverlap P B.val D true 5 5 0 0 = true →
  ∀ x : Fin P × Fin D, noOverlap P B.val D false 5 4 0 (origin x) = true →
  ∀ y : Fin P × Fin D,
    (noOverlap P B.val D false 5 2 0 (origin y) &&
      noOverlap P B.val D false 4 2 (origin x) (origin y)) = false

private instance (P D : ℕ) (B : Fin P) : Decidable (blocksSix P D B) := by
  unfold blocksSix
  infer_instance

private instance (P D : ℕ) (B : Fin P) : Decidable (blocksFive P D B) := by
  unfold blocksFive
  infer_instance


set_option maxRecDepth 2048 in
private lemma certSix23 (b : Fin 23) : blocksSix 23 2 b := by
  fin_cases b <;> decide

set_option maxRecDepth 2048 in
private lemma certSix46 (b : Fin 46) : blocksSix 46 1 b := by
  fin_cases b <;> decide

set_option maxRecDepth 2048 in
private lemma certFive23 (b : Fin 23) : blocksFive 23 2 b := by
  fin_cases b <;> decide

set_option maxRecDepth 2048 in
private lemma certFive46 (b : Fin 46) : blocksFive 46 1 b := by
  fin_cases b <;> decide

-- Pad the length list to four entries and classify the square sums.
private def lengthPattern {k : ℕ} (l : Fin k → ℕ) : Prop :=
  (∃ i j, l i = 6 ∧ l j = 3) ∨ (∃ i j t, l i = 5 ∧ l j = 4 ∧ l t = 2)

private instance {k : ℕ} (l : Fin k → ℕ) : Decidable (lengthPattern l) := by
  unfold lengthPattern
  infer_instance

set_option maxRecDepth 2048 in
private lemma lengths_four (a : Fin 7) :
    ∀ b c d : Fin 7, a.val^2+b.val^2+c.val^2+d.val^2 = 46 →
      lengthPattern ![a.val,b.val,c.val,d.val] := by
  fin_cases a <;> decide

private lemma lengths_small {k : ℕ} {l : Fin k → ℕ} (hk : k ≤ 4)
    (hsum : ∑ i, (l i)^2 = 46) : (∀ i, l i < 7) ∧ lengthPattern l := by
  have hb (i : Fin k) : l i < 7 := by
    have h := Finset.single_le_sum (f := fun j => (l j)^2)
      (fun j _ => Nat.zero_le ((l j)^2)) (Finset.mem_univ i)
    rw [hsum] at h
    by_contra! he
    nlinarith only [h, Nat.mul_le_mul he he]
  let e : Fin k ↪ Fin 4 := ⟨Fin.castLE hk, fun _ _ he => Fin.ext (congrArg (fun i : Fin 4 => i.val) he)⟩
  let f (i : Fin 4) : Fin 7 :=
    if hi : i.val < k then ⟨l ⟨i.val,hi⟩, hb _⟩ else 0
  have hf (i : Fin k) : (f (e i)).val = l i := by
    change (f (Fin.castLE hk i)).val = l i
    simp [f, Fin.val_castLE, i.isLt]
  have hm (i : Fin 4) : i ∈ Finset.univ.map e ↔ i.val < k := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · exact fun hi => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  have hsum' : ∑ i : Fin 4, (f i).val^2 = 46 := by
    calc
      _ = ∑ i ∈ Finset.univ.map e, (f i).val^2 :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
          have he := mt (hm i).2 hi
          simp [f, he])).symm
      _ = ∑ i : Fin k, (l i)^2 := by rw [Finset.sum_map]; simp only [hf]
      _ = 46 := hsum
  have he : (![ (f 0).val, (f 1).val, (f 2).val, (f 3).val ] : Fin 4 → ℕ) =
      fun i => (f i).val := by
    funext i
    fin_cases i <;> rfl
  have hpat := lengths_four (f 0) (f 1) (f 2) (f 3) (by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum')
  rw [he] at hpat
  have get (i : Fin 4) (a : ℕ) (ha : a ≠ 0) (h : (f i).val = a) : ∃ j : Fin k, l j = a := by
    by_cases hlt : i.val < k
    · exact ⟨⟨i.val,hlt⟩, by simpa [f,hlt] using h⟩
    · simp [f,hlt] at h
      exact False.elim (ha h.symm)
  refine ⟨hb,?_⟩
  rcases hpat with ⟨i,j,hi,hj⟩ | ⟨i,j,t,hi,hj,ht⟩
  · obtain ⟨i',hi'⟩ := get i 6 (by decide) hi
    obtain ⟨j',hj'⟩ := get j 3 (by decide) hj
    exact Or.inl ⟨i',j',hi',hj'⟩
  · obtain ⟨i',hi'⟩ := get i 5 (by decide) hi
    obtain ⟨j',hj'⟩ := get j 4 (by decide) hj
    obtain ⟨t',ht'⟩ := get t 2 (by decide) ht
    exact Or.inr ⟨i',j',t',hi',hj',ht'⟩

private lemma noOverlap_of_packedZ {k : ℕ} {l : Fin k → ℕ} {P B D : ℤ} {s : Fin k → ZPoint}
    (hp : packedZ l P B D s) (hP : 0 < P) (hl : ∀ i, 0 < l i)
    (i j : Fin k) (skipZero : Bool) (hs : i = j → skipZero = true) :
    noOverlap P B D skipZero (l i) (l j) (s i) (s j) = true := by
  unfold noOverlap
  apply List.all_eq_true.mpr
  intro n _
  dsimp only
  by_cases hskip : (skipZero && n == 0) = true
  · simp [hskip]
  · have conflict (m : ℤ) : i ≠ j ∨ ((m,n) : ZPoint) ≠ 0 := by
      by_cases hij : i = j
      · right
        intro he
        have hn : n = 0 := congrArg Prod.snd he
        exact hskip (by simp [hs hij, hn])
      · exact Or.inl hij
    let d := (s j).1 - (s i).1 + n * B
    let dx := d % P
    let dy := (s j).2 - (s i).2 + n * D
    have hn : ¬ (-(l j : ℤ) < dy ∧ dy < (l i : ℤ) ∧
        (dx < (l i : ℤ) ∨ P-dx < (l j : ℤ))) := by
      rintro ⟨hy₁,hy₂,hx|hx⟩
      · let m := -(d / P)
        have hh : (s j - s i + step P B D (m,n)).1 = dx := by
          simp only [step, Prod.fst_add, Prod.fst_sub, m, neg_mul]
          have he := Int.mul_ediv_add_emod d P
          change P * (d / P) + dx = d at he
          dsimp only [d] at he
          linarith only [he, mul_comm P (d/P)]
        have hs₁ := hp i j (m,n) (conflict m)
        change apartZ (l i) (l j) (s j - s i + step P B D (m,n)) at hs₁
        unfold apartZ at hs₁
        rw [hh] at hs₁
        change ↑(l i) ≤ dx ∨ dx ≤ -↑(l j) ∨ ↑(l i) ≤ dy ∨ dy ≤ -↑(l j) at hs₁
        have hdx : 0 ≤ dx := Int.emod_nonneg _ hP.ne'
        have hb : 0 < (l j : ℤ) := by exact_mod_cast hl j
        omega
      · let m := -(d / P) - 1
        have hh : (s j - s i + step P B D (m,n)).1 = dx - P := by
          simp only [step, Prod.fst_add, Prod.fst_sub, m, sub_mul, neg_mul, one_mul]
          have he := Int.mul_ediv_add_emod d P
          change P * (d / P) + dx = d at he
          dsimp only [d] at he
          linarith only [he, mul_comm P (d/P)]
        have hs₁ := hp i j (m,n) (conflict m)
        unfold apartZ at hs₁
        rw [hh] at hs₁
        change ↑(l i) ≤ dx-P ∨ dx-P ≤ -↑(l j) ∨ ↑(l i) ≤ dy ∨ dy ≤ -↑(l j) at hs₁
        have hdx : dx < P := Int.emod_lt_of_pos _ hP
        have ha : 0 < (l i : ℤ) := by exact_mod_cast hl i
        omega
    have he : decide (-(l j : ℤ) < dy ∧ dy < (l i : ℤ) ∧
        (dx < (l i : ℤ) ∨ P-dx < (l j : ℤ))) = false := decide_eq_false_iff_not.mpr hn
    change ((skipZero && n == 0) || !decide
      (-(l j : ℤ) < dy ∧ dy < (l i : ℤ) ∧ (dx < (l i : ℤ) ∨ P-dx < (l j : ℤ)))) = true
    simp [he]

private lemma certificate_obstruction {k P D : ℕ} {l : Fin k → ℕ} (B : ℤ)
    (hP : 0 < P) (hD : 0 < D)
    (cs : ∀ b : Fin P, blocksSix P D b)
    (cf : ∀ b : Fin P, blocksFive P D b)
    (hl : ∀ i, 0 < l i) (hpat : lengthPattern l) {s : Fin k → ZPoint} :
    ¬ packedZ l P B D s := by
  intro hp
  have hP' : 0 < (P : ℤ) := by exact_mod_cast hP
  have hD' : 0 < (D : ℤ) := by exact_mod_cast hD
  let A := B % (P : ℤ)
  have hA : 0 ≤ A ∧ A < (P : ℤ) :=
    ⟨Int.emod_nonneg _ hP'.ne',Int.emod_lt_of_pos _ hP'⟩
  let b : Fin P := ⟨A.toNat,by omega⟩
  have hb : (b.val : ℤ) = A := Int.toNat_of_nonneg hA.1
  have hpA : packedZ l P b.val D s := by
    rw [hb]
    exact packedZ_reduce_skew hp
  have hnormal (i : Fin k) : ∃ w : Fin k → ZPoint, packedZ l P b.val D w ∧ w i = 0 ∧
      (∀ j, ∃ q : Fin P × Fin D, w j = origin q) := by
    obtain ⟨w,hw,hw₀,hbounds⟩ := packedZ_normalize hpA hP' hD' i
    refine ⟨w,hw,hw₀,?_⟩
    intro j
    obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hbounds j
    exact ⟨(⟨(w j).1.toNat,by omega⟩,⟨(w j).2.toNat,by omega⟩),
      (Prod.ext (Int.toNat_of_nonneg hx₀).symm (Int.toNat_of_nonneg hy₀).symm)⟩
  rcases hpat with ⟨i,j,hi,hj⟩ | ⟨i,j,t,hi,hj,ht⟩
  · obtain ⟨w,hw,hw₀,hwfin⟩ := hnormal i
    obtain ⟨x,hx⟩ := hwfin j
    have hn : i ≠ j := by intro he; rw [he,hj] at hi; contradiction
    have hself := noOverlap_of_packedZ hw hP' hl i i true (fun _ => rfl)
    have hcross := noOverlap_of_packedZ hw hP' hl i j false (fun he => False.elim (hn he))
    rw [hi,hw₀] at hself
    rw [hi,hj,hw₀,hx] at hcross
    exact Bool.noConfusion ((cs b hself x).symm.trans hcross)
  · obtain ⟨w,hw,hw₀,hwfin⟩ := hnormal i
    obtain ⟨x,hx⟩ := hwfin j
    obtain ⟨y,hy⟩ := hwfin t
    have hn : i ≠ j := by intro he; rw [he,hj] at hi; contradiction
    have hn' : i ≠ t := by intro he; rw [he,ht] at hi; contradiction
    have hn'' : j ≠ t := by intro he; rw [he,ht] at hj; contradiction
    have hself := noOverlap_of_packedZ hw hP' hl i i true (fun _ => rfl)
    have hcross := noOverlap_of_packedZ hw hP' hl i j false (fun he => False.elim (hn he))
    have hc' := noOverlap_of_packedZ hw hP' hl i t false (fun he => False.elim (hn' he))
    have hc'' := noOverlap_of_packedZ hw hP' hl j t false (fun he => False.elim (hn'' he))
    rw [hi,hw₀] at hself
    rw [hi,hj,hw₀,hx] at hcross
    rw [hi,ht,hw₀,hy] at hc'
    rw [hj,ht,hx,hy] at hc''
    have hh := cf b hself x hcross y
    rw [hc',hc''] at hh
    contradiction

private lemma tiles_to_bounded {k : ℕ} (hk : 0 < k) {l : Fin k → ℝ}
    (hl : ∀ i, 0 < l i) : tiles l → boundedTest l := by
  rintro ⟨u,v,c,hd,_,hs⟩
  have hdp : 0 < det u v := by
    let i : Fin k := ⟨0,hk⟩
    rw [hd]
    exact (sq_pos_of_pos (hl i)).trans_le
      (Finset.single_le_sum (f := fun j => l j ^ 2) (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i))
  obtain ⟨p,q,hz,ha⟩ := exists_reduced u v hdp
  let U := period u v p
  let V := period u v q
  have hd' : det U V = det u v := by
    change det (period u v p) (period u v q) = _
    rw [period_det,hz,Int.cast_one,one_mul]
  obtain ⟨c',hc',hs'⟩ := packed_normalize (packed_rebasis (packed_of_separated hs) p q hz)
    (hd' ▸ hdp.ne')
  refine ⟨U,V,c',hd'.trans hd,hc',?_,ha,fun i j m n _ _ h => hs' i j m n h⟩
  intro i
  have hp : p ≠ 0 := by intro h; simp [h,zdet] at hz
  have hq : q ≠ 0 := by intro h; simp [h,zdet] at hz
  exact ⟨packed_period_norm hl (packed_of_separated hs) i p hp,
    packed_period_norm hl (packed_of_separated hs) i q hq⟩

private lemma hnf_of_packing {k : ℕ} {l : Fin k → ℕ} {u v s}
    (hl : ∀ i, 0 < l i) (hlb : ∀ i, l i < 7)
    (hi : Fin k) (hbig : 5 ≤ l hi) (hd : det u v = 46)
    (hsum : ∑ i, (l i)^2 = 46) (hp : packed (fun i => (l i : ℝ)) u v s) :
    ∃ P B D : ℤ, (P = 46 ∧ D = 1 ∨ P = 23 ∧ D = 2) ∧
      ∃ w : Fin k → Point, packed (fun i => (l i : ℝ)) ((P:ℝ),0) ((B:ℝ),D) w := by
  let loc (a : Fin k × ZPoint) := s a.1 + period u v a.2
  let len (a : Fin k × ZPoint) := l a.1
  have hA : det u v = ∑ i, ((l i : ℕ) : ℝ)^2 := by
    rw [hd]
    exact_mod_cast hsum.symm
  have hcover (x : Point) : ∃ a, x ∈ box (loc a) (len a) := by
    apply points_of_null_gap loc (fun a => (len a : ℝ)) (M := 7)
      (fun a => by have h := hl a.1; exact_mod_cast h)
      (fun a => by have h := (hlb a.1).le; exact_mod_cast h)
      (fun {_ _} h => packed_pairwise hp h)
    apply null_gap (fun _ => by positivity) _ hA hp
    rw [hd]; norm_num
  have hphase := some_axis_integral loc len hcover (fun {_ _} h => packed_pairwise hp h)
    (fun a => hl a.1)
  rcases hphase with ⟨ρ,hρ⟩|⟨ρ,hρ⟩
  · let u' := v.swap
    let v' := u.swap
    let s' (i : Fin k) := (s i).swap
    let loc' (a : Fin k × ZPoint) := s' a.1 + period u' v' a.2
    have hloc (a : Fin k × ZPoint) : loc' a = (loc (a.1,a.2.swap)).swap := by
      apply Prod.ext <;> simp [loc',s',u',v',loc,period,combo] <;> ring
    have hcover' (x : Point) : ∃ a, x ∈ box (loc' a) (len a) := by
      obtain ⟨a,ha⟩ := hcover x.swap
      refine ⟨(a.1,a.2.swap),?_⟩
      rw [hloc,Prod.swap_swap]
      exact ⟨ha.2,ha.1⟩
    have hρ' (a : Fin k × ZPoint) : Int.fract (loc' a).2 = ρ := by
      rw [hloc]
      exact hρ _
    have hp' := packed_swap hp
    have hd' : det u' v' = 46 := by
      have he : det u' v' = det u v := by
        change v.2 * u.1 - v.1 * u.2 = u.1 * v.2 - u.2 * v.1
        ring
      exact he.trans hd
    obtain ⟨F,hF⟩ := row_phases loc' len hcover'
      (fun {_ _} h => packed_pairwise hp' h) (fun a => hl a.1)
    obtain ⟨P,B,D,hPD,hp''⟩ := hnf_of_y_phase hi hbig hd' hp' F hF ρ hρ'
    exact ⟨P,B,D,hPD,s',hp''⟩
  · obtain ⟨F,hF⟩ := row_phases loc len hcover
      (fun {_ _} h => packed_pairwise hp h) (fun a => hl a.1)
    obtain ⟨P,B,D,hPD,hp'⟩ := hnf_of_y_phase hi hbig hd hp F hF ρ hρ
    exact ⟨P,B,D,hPD,s,hp'⟩

theorem no_tiling_46 :
    ¬ ∃ k : ℕ, k ≤ 4 ∧ ∃ l : Fin k → ℕ, (∀ i, 0 < l i) ∧
      (∑ i, (l i)^2) = 46 ∧ tiles (fun i => (l i : ℝ)) := by
  rintro ⟨k,hk,l,hl,hsum,u,v,c,hd,_,hs⟩
  obtain ⟨hlb,hpat⟩ := lengths_small hk hsum
  have hlarge : ∃ i, 5 ≤ l i := by
    rcases hpat with ⟨i,_,hi,_⟩|⟨i,_,_,hi,_,_⟩ <;> exact ⟨i,by omega⟩
  obtain ⟨i,hi⟩ := hlarge
  have hd' : det u v = 46 := by
    rw [hd]
    change (∑ i, (l i : ℝ)^2) = 46
    exact_mod_cast hsum
  obtain ⟨P,B,D,hPD,w,hw⟩ :=
    hnf_of_packing hl hlb i hi hd' hsum (packed_of_separated hs)
  rcases hPD with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact certificate_obstruction (P := 46) (D := 1) B (by decide) (by decide)
      certSix46 certFive46 hl hpat (packed_floor hw)
  · exact certificate_obstruction (P := 23) (D := 2) B (by decide) (by decide)
      certSix23 certFive23 hl hpat (packed_floor hw)

end OMA.SquarePeriods

theorem OMA.solution : type_of% @OMA.S_mo_133946.main := by
  refine ⟨?_, OMA.SquarePeriods.no_tiling_46⟩
  intro k hk l hl
  exact ⟨OMA.SquarePeriods.tiles_to_bounded hk hl, OMA.SquarePeriods.bounded_to_tiles hl⟩

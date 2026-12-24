import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Proof of `Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3`

We prove the symmetric non-regular diameter-pentagon bound `S.card ≤ 8`: if `p : Fin 5 → ℝ²`
is a diameter pentagon with short chords `![a, a, b, (a - 1)^2, b]` (`a, b, (a - 1)^2` pairwise
distinct in `(0, 1)`) inside a non-trilinear set `A`, and `S ⊆ A` is disjoint from `p` with all
scaled squared distances `s * dist (p i) x^2` lying in a 5-element subset `D ⊂ (0, 1)` containing
`a, b, (a - 1)^2`, then `S.card ≤ 8`.

1. From the pentagon edge and chord lengths we derive the curve relation
   `a^2 * b + b^2 - 3 * a * b - 2 * b + 1 = 0` and five exact algebraic equations (`Lin1`, `Lin2`,
   `Quad3`, `E014`, `E324`) satisfied by the five scaled squared distances of any point `x : ℝ²`.
2. By `NonTrilinear A`, each of the five short-chord perpendicular bisectors passes through a
   pentagon vertex in `A \ S` and hence contains at most one point of `S`; in particular the
   symmetry-axis set `S_on = {x ∈ S | d 0 = d 3}` has `S_on.card ≤ 1`, and any two distinct points
   of `S_off = S \ S_on` agree in at most two coordinates and cannot share any short-chord bisector.
3. Writing `D ⊆ {a, b, (a - 1)^2, t1, t2}` with `0 < t1 ≤ t2 < 1`, we cover `(0, 1)` using
   fixed-point interval arithmetic (`S = 2^20`), a `u = a^2 - 3a + 1` blow-up near the regular
   pentagon, and a `y = 1 - b` Taylor blow-up near `a = 0`, together with kernel-checked
   7-colorings of the surviving off-axis word compatibility graphs. Each 7-coloring yields an
   injective map `S_off → Fin 7`, so `S_off.card ≤ 7` and `S.card ≤ 1 + 7 = 8`.
-/

open EuclideanGeometry

namespace OMA.E1082SymPent

/- ### Part 1: Planar geometry, algebraic equations, and NonTrilinear rules -/

private def dsq (p q : ℝ²) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

private lemma dsq_eq (p q : ℝ²) : dsq p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [dsq, Real.dist_eq]

private lemma dsq_comm (p q : ℝ²) : dsq p q = dsq q p := by
  unfold dsq; ring

private def cross (o e f : ℝ²) : ℝ :=
  (e 0 - o 0) * (f 1 - o 1) - (e 1 - o 1) * (f 0 - o 0)

private lemma collinear_of_cross_zero (o e f : ℝ²) (hoe : o ≠ e) (he : cross o e f = 0) :
    Collinear ℝ ({o, e, f} : Set ℝ²) := by
  apply (collinear_iff_of_mem (k := ℝ) (Set.mem_insert o ({e, f} : Set ℝ²))).mpr
  refine ⟨e - o, ?_⟩
  intro x hx
  rcases hx with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · have hx' : x = f := h
    subst x
    dsimp [cross] at he
    have hev (i : Fin 2) (k : ℝ) : (k • (e - o) +ᵥ o) i = k * (e i - o i) + o i := rfl
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
    by_cases h0 : e 0 - o 0 = 0
    · have h1 : e 1 - o 1 ≠ 0 := by
        intro h1; apply hoe; ext i; rcases hfin2 i with rfl | rfl <;> linarith
      refine ⟨(f 1 - o 1) / (e 1 - o 1), ?_⟩
      ext i; rw [hev]; rcases hfin2 i with rfl | rfl
      · change f 0 = (f 1 - o 1) / (e 1 - o 1) * (e 0 - o 0) + o 0
        rw [h0, mul_zero, zero_add]
        have hh : f 0 - o 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -he + (f 1 - o 1) * h0 :
            (e 1 - o 1) * (f 0 - o 0) = 0)).resolve_left h1
        linarith
      · change f 1 = (f 1 - o 1) / (e 1 - o 1) * (e 1 - o 1) + o 1
        field_simp [h1]; ring
    · refine ⟨(f 0 - o 0) / (e 0 - o 0), ?_⟩
      ext i; rw [hev]; rcases hfin2 i with rfl | rfl
      · change f 0 = (f 0 - o 0) / (e 0 - o 0) * (e 0 - o 0) + o 0
        field_simp [h0]; ring
      · change f 1 = (f 0 - o 0) / (e 0 - o 0) * (e 1 - o 1) + o 1
        field_simp [h0]; linear_combination he

private lemma collinear_of_bisector (q1 q2 u v w : ℝ²) (hq : q1 ≠ q2) (huv : u ≠ v)
    (hu : dsq q1 u = dsq q2 u) (hv : dsq q1 v = dsq q2 v) (hw : dsq q1 w = dsq q2 w) :
    Collinear ℝ ({u, v, w} : Set ℝ²) := by
  apply collinear_of_cross_zero u v w huv
  unfold dsq at hu hv hw
  have h1 : 2 * (q2 0 - q1 0) * (v 0 - u 0) + 2 * (q2 1 - q1 1) * (v 1 - u 1) = 0 := by
    linear_combination hv - hu
  have h2 : 2 * (q2 0 - q1 0) * (w 0 - u 0) + 2 * (q2 1 - q1 1) * (w 1 - u 1) = 0 := by
    linear_combination hw - hu
  have hc0 : (q2 0 - q1 0) * cross u v w = 0 := by
    unfold cross; linear_combination (w 1 - u 1) / 2 * h1 - (v 1 - u 1) / 2 * h2
  have hc1 : (q2 1 - q1 1) * cross u v w = 0 := by
    unfold cross; linear_combination -(w 0 - u 0) / 2 * h1 + (v 0 - u 0) / 2 * h2
  by_cases h0 : q2 0 - q1 0 = 0
  · have hq1 : q2 1 - q1 1 ≠ 0 := by
      intro h1'; apply hq; ext i; fin_cases i <;> simp <;> linarith
    exact (mul_eq_zero.mp hc1).resolve_left hq1
  · exact (mul_eq_zero.mp hc0).resolve_left h0

private def area (a b c : ℝ) : ℝ := 4 * a * b - (a + b - c) ^ 2

private def gram (a b c d0 d1 d2 e0 e1 e2 h : ℝ) : ℝ :=
  let g := a + b - c
  let u := a + d0 - d1
  let v := b + d0 - d2
  let w := a + e0 - e1
  let z := b + e0 - e2
  2 * b * u * w - g * (u * z + v * w) + 2 * a * v * z - area a b c * (d0 + e0 - h)

private lemma gram_identity (o e f x y : ℝ²) (s : ℝ) :
    gram (s * dsq o e) (s * dsq o f) (s * dsq e f)
      (s * dsq o x) (s * dsq e x) (s * dsq f x)
      (s * dsq o y) (s * dsq e y) (s * dsq f y) (s * dsq x y) = 0 := by
  unfold gram area dsq; ring

private structure SymPentData (p : Fin 5 → ℝ²) (s a b : ℝ) : Prop where
  hs : 0 < s
  ha0 : 0 < a
  ha1 : a < 1
  hb0 : 0 < b
  hb1 : b < 1
  d01 : s * dsq (p 0) (p 1) = 1
  d12 : s * dsq (p 1) (p 2) = 1
  d23 : s * dsq (p 2) (p 3) = 1
  d34 : s * dsq (p 3) (p 4) = 1
  d40 : s * dsq (p 4) (p 0) = 1
  d02 : s * dsq (p 0) (p 2) = a
  d13 : s * dsq (p 1) (p 3) = a
  d24 : s * dsq (p 2) (p 4) = b
  d30 : s * dsq (p 3) (p 0) = (a - 1) ^ 2
  d41 : s * dsq (p 4) (p 1) = b

private lemma symPent_hrel {p : Fin 5 → ℝ²} {s a b : ℝ} (h : SymPentData p s a b) :
    a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 := by
  have hg := gram_identity (p 0) (p 1) (p 2) (p 4) (p 4) s
  have h04 : s * dsq (p 0) (p 4) = 1 := by rw [dsq_comm]; exact h.d40
  have h14 : s * dsq (p 1) (p 4) = b := by rw [dsq_comm]; exact h.d41
  have h44 : s * dsq (p 4) (p 4) = 0 := by simp [dsq]
  rw [h.d01, h.d02, h.d12, h04, h14, h.d24, h44] at hg
  unfold gram area at hg
  linear_combination hg / 2

private lemma symPent_lin1 {p : Fin 5 → ℝ²} {s a b : ℝ} (h : SymPentData p s a b) (x : ℝ²) :
    let d := fun i : Fin 5 => s * dsq (p i) x
    d 3 - d 0 - (1 - a) * (d 1 - d 2) = 0 := by
  intro d
  set v0 := (p 3 0 - p 0 0) - (1 - a) * (p 1 0 - p 2 0)
  set v1 := (p 3 1 - p 0 1) - (1 - a) * (p 1 1 - p 2 1)
  have hv_sq : s * (v0 ^ 2 + v1 ^ 2) =
      s * dsq (p 3) (p 0) + (1 - a) ^ 2 * (s * dsq (p 1) (p 2))
      - (1 - a) * (s * dsq (p 3) (p 2) + s * dsq (p 0) (p 1)
        - s * dsq (p 3) (p 1) - s * dsq (p 0) (p 2)) := by
    dsimp [v0, v1, dsq]; ring
  have h32 : s * dsq (p 3) (p 2) = 1 := by rw [dsq_comm]; exact h.d23
  have h31 : s * dsq (p 3) (p 1) = a := by rw [dsq_comm]; exact h.d13
  rw [h.d30, h.d12, h32, h.d01, h31, h.d02] at hv_sq
  have hv0 : v0 ^ 2 + v1 ^ 2 = 0 := by nlinarith only [h.hs, hv_sq]
  have hp0 : p 3 0 - p 0 0 = (1 - a) * (p 1 0 - p 2 0) := by
    have : v0 = 0 := by nlinarith only [hv0]
    linarith
  have hp1 : p 3 1 - p 0 1 = (1 - a) * (p 1 1 - p 2 1) := by
    have : v1 = 0 := by nlinarith only [hv0]
    linarith
  have hconst : s * ((p 3 0 ^ 2 + p 3 1 ^ 2) - (p 0 0 ^ 2 + p 0 1 ^ 2)
      - (1 - a) * ((p 1 0 ^ 2 + p 1 1 ^ 2) - (p 2 0 ^ 2 + p 2 1 ^ 2))) =
      (1 - a) / 2 * (s * dsq (p 3) (p 2) - s * dsq (p 3) (p 1)
        + s * dsq (p 0) (p 2) - s * dsq (p 0) (p 1)) := by
    have haux : (p 3 0 ^ 2 + p 3 1 ^ 2) - (p 0 0 ^ 2 + p 0 1 ^ 2)
        - (1 - a) * ((p 1 0 ^ 2 + p 1 1 ^ 2) - (p 2 0 ^ 2 + p 2 1 ^ 2))
        = (p 3 0 - p 0 0) * (p 3 0 + p 0 0) + (p 3 1 - p 0 1) * (p 3 1 + p 0 1)
          - (1 - a) * ((p 1 0 - p 2 0) * (p 1 0 + p 2 0) + (p 1 1 - p 2 1) * (p 1 1 + p 2 1)) := by ring
    rw [haux, hp0, hp1]
    unfold dsq; ring
  rw [h32, h31, h.d02, h.d01] at hconst
  have hconst0 : s * ((p 3 0 ^ 2 + p 3 1 ^ 2) - (p 0 0 ^ 2 + p 0 1 ^ 2)
      - (1 - a) * ((p 1 0 ^ 2 + p 1 1 ^ 2) - (p 2 0 ^ 2 + p 2 1 ^ 2))) = 0 := by
    linarith
  dsimp [d, dsq]
  linear_combination hconst0 - 2 * s * x 0 * hp0 - 2 * s * x 1 * hp1

private lemma symPent_lin2 {p : Fin 5 → ℝ²} {s a b : ℝ} (h : SymPentData p s a b) (x : ℝ²) :
    let d := fun i : Fin 5 => s * dsq (p i) x
    2 * a * (4 - a) * d 4 - (a + 2 * b - 2) * (d 0 + d 3)
      - (2 - 2 * b + 3 * a - a ^ 2) * (d 1 + d 2) + 2 * (a + 2 * b - 1 - b ^ 2) = 0 := by
  intro d
  have hrel := symPent_hrel h
  set w0 := a + 2 * b - 2
  set w1 := 2 - 2 * b + 3 * a - a ^ 2
  set w4 := -(2 * a * (4 - a))
  have hsum : 2 * w0 + 2 * w1 + w4 = 0 := by dsimp [w0, w1, w4]; ring
  set u0 := w0 * (p 0 0 + p 3 0) + w1 * (p 1 0 + p 2 0) + w4 * p 4 0
  set u1 := w0 * (p 0 1 + p 3 1) + w1 * (p 1 1 + p 2 1) + w4 * p 4 1
  have hu_id : s * (u0 ^ 2 + u1 ^ 2) =
      -(w0 * w0 * (s * dsq (p 0) (p 3)) + w1 * w1 * (s * dsq (p 1) (p 2))
        + w0 * w1 * (s * dsq (p 0) (p 1) + s * dsq (p 0) (p 2) + s * dsq (p 3) (p 1) + s * dsq (p 3) (p 2))
        + w0 * w4 * (s * dsq (p 0) (p 4) + s * dsq (p 3) (p 4))
        + w1 * w4 * (s * dsq (p 1) (p 4) + s * dsq (p 2) (p 4))) := by
    have hw4 : w4 = -(2 * w0 + 2 * w1) := by linarith
    dsimp [u0, u1, dsq]
    rw [hw4]; ring
  have h03 : s * dsq (p 0) (p 3) = (a - 1) ^ 2 := by rw [dsq_comm]; exact h.d30
  have h31 : s * dsq (p 3) (p 1) = a := by rw [dsq_comm]; exact h.d13
  have h32 : s * dsq (p 3) (p 2) = 1 := by rw [dsq_comm]; exact h.d23
  have h04 : s * dsq (p 0) (p 4) = 1 := by rw [dsq_comm]; exact h.d40
  have h14 : s * dsq (p 1) (p 4) = b := by rw [dsq_comm]; exact h.d41
  rw [h03, h.d12, h.d01, h.d02, h31, h32, h04, h.d34, h14, h.d24] at hu_id
  have hu_rhs0 :
      -(w0 * w0 * (a - 1) ^ 2 + w1 * w1 * 1 + w0 * w1 * (1 + a + a + 1)
        + w0 * w4 * (1 + 1) + w1 * w4 * (b + b)) = 0 := by
    dsimp [w0, w1, w4]
    linear_combination 4 * a * (a - 4) * hrel
  have hu_sq0 : u0 ^ 2 + u1 ^ 2 = 0 := by
    have hmul : s * (u0 ^ 2 + u1 ^ 2) = 0 := by rw [hu_id, hu_rhs0]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt h.hs)
  have hu0 : u0 = 0 := by
    have h1 : 0 ≤ u0 ^ 2 := sq_nonneg u0
    have h2 : 0 ≤ u1 ^ 2 := sq_nonneg u1
    have h0 : u0 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h0
  have hu1 : u1 = 0 := by
    have h1 : 0 ≤ u0 ^ 2 := sq_nonneg u0
    have h2 : 0 ≤ u1 ^ 2 := sq_nonneg u1
    have h0 : u1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h0
  have hstew : w0 * (d 0 + d 3) + w1 * (d 1 + d 2) + w4 * d 4 =
      w0 * (s * dsq (p 0) (p 4) + s * dsq (p 3) (p 4))
      + w1 * (s * dsq (p 1) (p 4) + s * dsq (p 2) (p 4)) := by
    dsimp [d, dsq]
    linear_combination -2 * s * (x 0 - p 4 0) * hu0 - 2 * s * (x 1 - p 4 1) * hu1
      + s * (x 0 ^ 2 + x 1 ^ 2 - p 4 0 ^ 2 - p 4 1 ^ 2) * hsum
  rw [h04, h.d34, h14, h.d24] at hstew
  dsimp [w0, w1, w4] at hstew
  linear_combination -hstew + 2 * hrel

private lemma symPent_quad3 {p : Fin 5 → ℝ²} {s a b : ℝ} (h : SymPentData p s a b) (x : ℝ²) :
    let d := fun i : Fin 5 => s * dsq (p i) x
    (d 0 + d 3 - d 1 - d 2 - a) ^ 2
      - a * (4 - a) * (2 * (d 1 + d 2) - 1 - (d 1 - d 2) ^ 2) = 0 := by
  intro d
  have hg := gram_identity (p 1) (p 2) (p 0) x x s
  have h10 : s * dsq (p 1) (p 0) = 1 := by rw [dsq_comm]; exact h.d01
  have h20 : s * dsq (p 2) (p 0) = a := by rw [dsq_comm]; exact h.d02
  have hxx : s * dsq x x = 0 := by simp [dsq]
  rw [h.d12, h10, h20, hxx] at hg
  have hl1 := symPent_lin1 h x
  dsimp [d] at hl1 ⊢
  unfold gram area at hg
  linear_combination (2 * d 0 + 2 * d 3 - 2 * d 1 - 2 * d 2 - 2 * a - (d 3 - d 0 - (1 - a) * (d 1 - d 2))) * hl1
    + 2 * hg

private lemma symPent_E014 {p : Fin 5 → ℝ²} {s a b : ℝ} (h : SymPentData p s a b) (x : ℝ²) :
    let d := fun i : Fin 5 => s * dsq (p i) x
    (4 * b - b ^ 2) * d 0 + (2 - b) * (1 + d 0 - d 1) * (1 + d 0 - d 4)
      - (1 + d 0 - d 1) ^ 2 - (1 + d 0 - d 4) ^ 2 = 0 := by
  intro d
  have hg := gram_identity (p 0) (p 1) (p 4) x x s
  have h04 : s * dsq (p 0) (p 4) = 1 := by rw [dsq_comm]; exact h.d40
  have h14 : s * dsq (p 1) (p 4) = b := by rw [dsq_comm]; exact h.d41
  have hxx : s * dsq x x = 0 := by simp [dsq]
  rw [h.d01, h04, h14, hxx] at hg
  unfold gram area at hg
  dsimp [d]; linear_combination -hg / 2

private lemma symPent_E324 {p : Fin 5 → ℝ²} {s a b : ℝ} (h : SymPentData p s a b) (x : ℝ²) :
    let d := fun i : Fin 5 => s * dsq (p i) x
    (4 * b - b ^ 2) * d 3 + (2 - b) * (1 + d 3 - d 2) * (1 + d 3 - d 4)
      - (1 + d 3 - d 2) ^ 2 - (1 + d 3 - d 4) ^ 2 = 0 := by
  intro d
  have hg := gram_identity (p 3) (p 2) (p 4) x x s
  have h32 : s * dsq (p 3) (p 2) = 1 := by rw [dsq_comm]; exact h.d23
  have hxx : s * dsq x x = 0 := by simp [dsq]
  rw [h32, h.d34, h.d24, hxx] at hg
  unfold gram area at hg
  dsimp [d]; linear_combination -hg / 2

private lemma nonTrilinear_triple {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {u v w : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ¬ Collinear ℝ ({u, v, w} : Set ℝ²) := by
  exact hNT (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw) huv hvw huw

private lemma bisector_at_most_one {A S : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    (hSA : S ⊆ A) {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hpS : ∀ i, p i ∉ S)
    (hp : Function.Injective p) {s a b : ℝ} (hd : SymPentData p s a b)
    (i : Fin 5) {x y : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hx_eq : s * dsq (p i) x = s * dsq (p (i + 2)) x)
    (hy_eq : s * dsq (p i) y = s * dsq (p (i + 2)) y) : False := by
  have hs0 : s ≠ 0 := ne_of_gt hd.hs
  have hpi : p i ≠ p (i + 2) := fun h => by
    have := hp h; fin_cases i <;> simp at this
  have hpm : dsq (p i) (p (i + 1)) = dsq (p (i + 2)) (p (i + 1)) := by
    apply mul_left_cancel₀ hs0
    have he1 : s * dsq (p i) (p (i + 1)) = 1 := by
      fin_cases i
      · exact hd.d01
      · exact hd.d12
      · exact hd.d23
      · exact hd.d34
      · exact hd.d40
    have he2 : s * dsq (p (i + 2)) (p (i + 1)) = 1 := by
      rw [dsq_comm]
      fin_cases i
      · exact hd.d12
      · exact hd.d23
      · exact hd.d34
      · exact hd.d40
      · exact hd.d01
    rw [he1, he2]
  have hcol := collinear_of_bisector (p i) (p (i + 2)) (p (i + 1)) x y hpi
    (fun h => hpS (i + 1) (h ▸ hx)) hpm (mul_left_cancel₀ hs0 hx_eq) (mul_left_cancel₀ hs0 hy_eq)
  exact nonTrilinear_triple hNT (hpA (i + 1)) (hSA hx) (hSA hy)
    (fun h => hpS (i + 1) (h ▸ hx)) (fun h => hpS (i + 1) (h ▸ hy)) hxy hcol

private lemma hamming_le_two {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) {x y : ℝ²} (hxy : x ≠ y) :
    (Finset.univ.filter (fun k : Fin 5 => s * dsq (p k) x = s * dsq (p k) y)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
  rw [Finset.card_eq_three] at ht_card
  obtain ⟨k1, k2, k3, h12, h13, h23, rfl⟩ := ht_card
  have hmem : ∀ k ∈ ({k1, k2, k3} : Finset (Fin 5)), dsq x (p k) = dsq y (p k) := by
    intro k hk
    have hf := (Finset.mem_filter.mp (ht_sub hk)).2
    have h1 := mul_left_cancel₀ (ne_of_gt hs) hf
    rw [dsq_comm x (p k), dsq_comm y (p k)]; exact h1
  have hcol := collinear_of_bisector x y (p k1) (p k2) (p k3) hxy
    (fun h => h12 (hp h))
    (hmem k1 (by simp)) (hmem k2 (by simp)) (hmem k3 (by simp))
  exact nonTrilinear_triple hNT (hpA k1) (hpA k2) (hpA k3)
    (fun h => h12 (hp h)) (fun h => h13 (hp h)) (fun h => h23 (hp h)) hcol

/- ### Part 2: Fixed-point interval arithmetic (`S = 2^20`) and soundness -/

abbrev S : Int := 1048576
abbrev S2 : Int := 2097152
abbrev S3 : Int := 3145728
abbrev S4 : Int := 4194304

private lemma S_pos_R : (0 : ℝ) < (S : ℝ) := by norm_num [S]

def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] private lemma forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

def forceInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | .ofNat n => forceNat n fun n' => k (.ofNat n')
  | .negSucc n => forceNat n fun n' => k (.negSucc n')

@[simp] private lemma forceInt_eq {α : Type} (x : Int) (k : Int → α) : forceInt x k = k x := by
  cases x <;> simp [forceInt]

structure Iv where
  lo : Int
  hi : Int

def forceIv {α : Type} (x : Iv) (k : Iv → α) : α :=
  match x with
  | ⟨lo, hi⟩ => forceInt lo fun lo' => forceInt hi fun hi' => k ⟨lo', hi'⟩

@[simp] private lemma forceIv_eq {α : Type} (x : Iv) (k : Iv → α) : forceIv x k = k x := by
  cases x; simp [forceIv]

def forceList {α β : Type} (xs : List α) (k : List α → β) : β :=
  match xs with
  | [] => k []
  | a :: t => forceList t fun t' => k (a :: t')

@[simp] private lemma forceList_eq {α β : Type} (xs : List α) (k : List α → β) :
    forceList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons a t ih => simp [forceList, ih]

def ile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

def ilt : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.blt m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.blt n m

def ieq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

private lemma ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => simp [ile, Nat.ble_eq]
    | negSucc n => simp [ile]; omega
  | negSucc m => cases b with
    | ofNat n => simp [ile]; omega
    | negSucc n => simp [ile, Nat.ble_eq]; omega

private lemma ilt_iff (a b : Int) : ilt a b = true ↔ a < b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => simp [ilt, Nat.blt_eq]
    | negSucc n => simp [ilt]; omega
  | negSucc m => cases b with
    | ofNat n => simp [ilt]; omega
    | negSucc n => simp [ilt, Nat.blt_eq]; omega

private lemma ieq_iff (a b : Int) : ieq a b = true ↔ a = b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => simp [ieq]
    | negSucc n => simp [ieq]
  | negSucc m => cases b with
    | ofNat n => simp [ieq]
    | negSucc n => simp [ieq]

def imin (a b : Int) : Int := if ile a b then a else b
def imax (a b : Int) : Int := if ile a b then b else a

private lemma imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin; split_ifs with h
  · rw [ile_iff] at h; exact (min_eq_left h).symm
  · have h' : b ≤ a := by
      have : ¬(a ≤ b) := fun hab => h ((ile_iff a b).mpr hab)
      omega
    exact (min_eq_right h').symm

private lemma imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax; split_ifs with h
  · rw [ile_iff] at h; exact (max_eq_right h).symm
  · have h' : b ≤ a := by
      have : ¬(a ≤ b) := fun hab => h ((ile_iff a b).mpr hab)
      omega
    exact (max_eq_left h').symm

def fdiv (a b : Int) : Int := Int.ediv a b
def cdiv (a b : Int) : Int := Int.neg (Int.ediv (Int.neg a) b)

@[simp] private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
@[simp] private lemma int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
@[simp] private lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
@[simp] private lemma int_neg_eq (a : Int) : Int.neg a = -a := rfl

private lemma fdiv_mul_le {a b : Int} (hb : 0 < b) : fdiv a b * b ≤ a := by
  unfold fdiv
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (ne_of_gt hb)
  nlinarith

private lemma le_cdiv_mul {a b : Int} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := fdiv_mul_le (a := -a) hb
  unfold fdiv at h1
  change a ≤ -(Int.ediv (-a) b) * b
  nlinarith

private lemma fdiv_le_R {a b : Int} (hb : 0 < b) :
    ((fdiv a b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast fdiv_mul_le hb

private lemma le_cdiv_R {a b : Int} (hb : 0 < b) :
    (a : ℝ) ≤ ((cdiv a b : Int) : ℝ) * (b : ℝ) := by
  exact_mod_cast le_cdiv_mul hb

def iv0 : Iv := ⟨0, 0⟩
def iv1 : Iv := ⟨S, S⟩
def iv2 : Iv := ⟨S2, S2⟩
def iv3 : Iv := ⟨S3, S3⟩
def iv4 : Iv := ⟨S4, S4⟩
def iv01 : Iv := ⟨0, S⟩

def ic (k : Int) : Iv := ⟨Int.mul k S, Int.mul k S⟩
def iadd (x y : Iv) : Iv := ⟨Int.add x.lo y.lo, Int.add x.hi y.hi⟩
def isub (x y : Iv) : Iv := ⟨Int.sub x.lo y.hi, Int.sub x.hi y.lo⟩
def ineg (x : Iv) : Iv := ⟨Int.neg x.hi, Int.neg x.lo⟩
def iadd2 (x : Iv) : Iv := ⟨Int.add x.lo x.lo, Int.add x.hi x.hi⟩

def imul (x y : Iv) : Iv :=
  if ile 0 x.lo && ile 0 y.lo then
    ⟨fdiv (Int.mul x.lo y.lo) S, cdiv (Int.mul x.hi y.hi) S⟩
  else
    let p1 := Int.mul x.lo y.lo
    let p2 := Int.mul x.lo y.hi
    let p3 := Int.mul x.hi y.lo
    let p4 := Int.mul x.hi y.hi
    ⟨fdiv (imin (imin p1 p2) (imin p3 p4)) S, cdiv (imax (imax p1 p2) (imax p3 p4)) S⟩

def isq (x : Iv) : Iv :=
  if ile 0 x.lo then
    ⟨fdiv (Int.mul x.lo x.lo) S, cdiv (Int.mul x.hi x.hi) S⟩
  else if ile x.hi 0 then
    ⟨fdiv (Int.mul x.hi x.hi) S, cdiv (Int.mul x.lo x.lo) S⟩
  else
    let a := Int.mul x.lo x.lo
    let b := Int.mul x.hi x.hi
    ⟨0, cdiv (imax a b) S⟩

def has0 (x : Iv) : Bool := ile x.lo 0 && ile 0 x.hi

def idiv (x y : Iv) : Iv :=
  if ilt 0 y.lo then
    let lo := if ile 0 x.lo then fdiv (Int.mul x.lo S) y.hi else fdiv (Int.mul x.lo S) y.lo
    let hi := if ile 0 x.hi then cdiv (Int.mul x.hi S) y.lo else cdiv (Int.mul x.hi S) y.hi
    ⟨lo, hi⟩
  else
    let nxl := Int.neg x.hi
    let nxh := Int.neg x.lo
    let nyl := Int.neg y.hi
    let nyh := Int.neg y.lo
    let lo := if ile 0 nxl then fdiv (Int.mul nxl S) nyh else fdiv (Int.mul nxl S) nyl
    let hi := if ile 0 nxh then cdiv (Int.mul nxh S) nyl else cdiv (Int.mul nxh S) nyh
    ⟨lo, hi⟩

def inter (x y : Iv) : Option Iv :=
  let lo := imax x.lo y.lo
  let hi := imin x.hi y.hi
  if ilt hi lo then none else some ⟨lo, hi⟩

def igram014 (c4b c2b d0 d1 d4 : Iv) : Iv :=
  forceIv (isub (iadd iv1 d0) d1) fun u1 =>
  forceIv (isub (iadd iv1 d0) d4) fun u4 =>
  let t1 := imul c4b d0
  let t2 := imul c2b (imul u1 u4)
  isub (iadd t1 t2) (iadd (isq u1) (isq u4))

private def memIv (x : ℝ) (I : Iv) : Prop :=
  (I.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.hi : ℝ)

private lemma memIv_iv0 : memIv 0 iv0 := by simp [memIv, iv0]
private lemma memIv_iv1 : memIv 1 iv1 := by simp [memIv, iv1]
private lemma memIv_iv2 : memIv 2 iv2 := by unfold memIv iv2 S2 S; norm_num
private lemma memIv_iv3 : memIv 3 iv3 := by unfold memIv iv3 S3 S; norm_num
private lemma memIv_iv4 : memIv 4 iv4 := by unfold memIv iv4 S4 S; norm_num
private lemma memIv_iv01 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : memIv x iv01 := by
  unfold memIv iv01; dsimp only; simp only [Int.cast_zero]; constructor <;> nlinarith [S_pos_R]

private lemma memIv_ic (k : Int) : memIv (k : ℝ) (ic k) := by
  unfold memIv ic; simp

private lemma memIv_iadd {x y : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv y Iy) :
    memIv (x + y) (iadd Ix Iy) := by
  unfold memIv iadd at *; simp only [int_add_eq, Int.cast_add]; constructor <;> linarith

private lemma memIv_isub {x y : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv y Iy) :
    memIv (x - y) (isub Ix Iy) := by
  unfold memIv isub at *; simp only [int_sub_eq, Int.cast_sub]; constructor <;> linarith

private lemma memIv_ineg {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv (-x) (ineg Ix) := by
  unfold memIv ineg at *; simp only [int_neg_eq, Int.cast_neg]; constructor <;> linarith

private lemma memIv_iadd2 {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv (2 * x) (iadd2 Ix) := by
  unfold memIv iadd2 at *; simp only [int_add_eq, Int.cast_add]; constructor <;> linarith

private lemma prod_box_bounds {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ c
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith))
    · by_cases hy : 0 ≤ d
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith))
  · by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ d
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases hy : 0 ≤ c
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma memIv_imul {x y : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv y Iy) :
    memIv (x * y) (imul Ix Iy) := by
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold memIv at hx hy
  unfold imul
  split_ifs with hnn
  · rw [Bool.and_eq_true, ile_iff, ile_iff] at hnn
    have hxl : (0 : ℝ) ≤ (Ix.lo : ℝ) := by exact_mod_cast hnn.1
    have hyl : (0 : ℝ) ≤ (Iy.lo : ℝ) := by exact_mod_cast hnn.2
    unfold memIv; dsimp only; simp only [int_mul_eq]
    have hlo := fdiv_le_R (a := Ix.lo * Iy.lo) hS
    have hhi := le_cdiv_R (a := Ix.hi * Iy.hi) hS
    simp only [Int.cast_mul] at hlo hhi
    constructor <;> nlinarith
  · unfold memIv; dsimp only; simp only [int_mul_eq, imin_eq, imax_eq]
    have hbox := prod_box_bounds hx.1 hx.2 hy.1 hy.2
    have hlo := fdiv_le_R (a := min (min (Ix.lo * Iy.lo) (Ix.lo * Iy.hi))
      (min (Ix.hi * Iy.lo) (Ix.hi * Iy.hi))) hS
    have hhi := le_cdiv_R (a := max (max (Ix.lo * Iy.lo) (Ix.lo * Iy.hi))
      (max (Ix.hi * Iy.lo) (Ix.hi * Iy.hi))) hS
    simp only [Int.cast_min, Int.cast_max, Int.cast_mul] at hlo hhi
    constructor <;> nlinarith

private lemma memIv_isq {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv (x ^ 2) (isq Ix) := by
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold memIv at hx
  unfold isq
  split_ifs with h1 h2
  · rw [ile_iff] at h1
    have hxl : (0 : ℝ) ≤ (Ix.lo : ℝ) := by exact_mod_cast h1
    unfold memIv; dsimp only; simp only [int_mul_eq]
    have hlo := fdiv_le_R (a := Ix.lo * Ix.lo) hS
    have hhi := le_cdiv_R (a := Ix.hi * Ix.hi) hS
    simp only [Int.cast_mul] at hlo hhi
    constructor <;> nlinarith
  · rw [ile_iff] at h2
    have hxh : (Ix.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    unfold memIv; dsimp only; simp only [int_mul_eq]
    have hlo := fdiv_le_R (a := Ix.hi * Ix.hi) hS
    have hhi := le_cdiv_R (a := Ix.lo * Ix.lo) hS
    simp only [Int.cast_mul] at hlo hhi
    constructor <;> nlinarith
  · unfold memIv; dsimp only; simp only [int_mul_eq, imax_eq]
    have hhi := le_cdiv_R (a := max (Ix.lo * Ix.lo) (Ix.hi * Ix.hi)) hS
    simp only [Int.cast_max, Int.cast_mul] at hhi
    have hsq : (x * (S : ℝ)) ^ 2 ≤ max ((Ix.lo : ℝ) * (Ix.lo : ℝ)) ((Ix.hi : ℝ) * (Ix.hi : ℝ)) := by
      by_cases hx0 : 0 ≤ x * (S : ℝ)
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    constructor
    · simp; nlinarith [sq_nonneg x]
    · nlinarith

private lemma memIv_has0 {Ix : Iv} (h : memIv 0 Ix) : has0 Ix = true := by
  unfold memIv at h
  unfold has0
  rw [Bool.and_eq_true, ile_iff, ile_iff]
  constructor
  · exact_mod_cast (by linarith : (Ix.lo : ℝ) ≤ 0)
  · exact_mod_cast (by linarith : (0 : ℝ) ≤ (Ix.hi : ℝ))

private lemma memIv_idiv_pos {x y : ℝ} {Ix Iy : Iv}
    (hx : memIv x Ix) (hy : memIv y Iy) (hypos : 0 < Iy.lo) :
    memIv (x / y) (idiv Ix Iy) := by
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold memIv at hx hy
  have hyl_R : (0 : ℝ) < (Iy.lo : ℝ) := by exact_mod_cast hypos
  have hyh_pos : 0 < Iy.hi := by
    have : (Iy.lo : ℝ) ≤ (Iy.hi : ℝ) := by linarith
    have : Iy.lo ≤ Iy.hi := by exact_mod_cast this
    omega
  have hyh_R : (0 : ℝ) < (Iy.hi : ℝ) := by exact_mod_cast hyh_pos
  have hy_pos : 0 < y := by nlinarith
  have hyS_pos : 0 < y * (S : ℝ) := mul_pos hy_pos hSR
  have hq : (x / y) * (y * (S : ℝ)) = x * (S : ℝ) := by field_simp [ne_of_gt hy_pos]
  have hq2 : (x / y * (S : ℝ)) * (y * (S : ℝ)) = (x * (S : ℝ)) * (S : ℝ) := by
    linear_combination (S : ℝ) * hq
  unfold idiv
  rw [if_pos ((ilt_iff 0 Iy.lo).mpr hypos)]
  unfold memIv; dsimp only; simp only [int_mul_eq]
  constructor
  · split_ifs with hxl
    · rw [ile_iff] at hxl
      have hfd := fdiv_le_R (a := Ix.lo * S) hyh_pos
      simp only [Int.cast_mul] at hfd
      have hnn : (0 : ℝ) ≤ ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) := by
        have : (0 : Int) ≤ fdiv (Ix.lo * S) Iy.hi :=
          Int.ediv_nonneg (mul_nonneg hxl (by decide)) (le_of_lt hyh_pos)
        exact_mod_cast this
      have h1 : ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) * (y * (S : ℝ)) ≤
          ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) * (Iy.hi : ℝ) := by nlinarith
      have h2 : (Ix.lo : ℝ) * (S : ℝ) ≤ (x * (S : ℝ)) * (S : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right (calc
        ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) * (y * (S : ℝ))
          ≤ ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) * (Iy.hi : ℝ) := h1
        _ ≤ (Ix.lo : ℝ) * (S : ℝ) := hfd
        _ ≤ (x * (S : ℝ)) * (S : ℝ) := h2
        _ = (x / y * (S : ℝ)) * (y * (S : ℝ)) := hq2.symm) hyS_pos
    · have hxl' : Ix.lo ≤ 0 := by
        have : ¬(0 ≤ Ix.lo) := fun h => hxl ((ile_iff 0 Ix.lo).mpr h)
        omega
      have hfd := fdiv_le_R (a := Ix.lo * S) hypos
      simp only [Int.cast_mul] at hfd
      have hfd_le0 : ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) ≤ 0 := by
        have hxlR : (Ix.lo : ℝ) ≤ 0 := by exact_mod_cast hxl'
        nlinarith
      have h1 : ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) * (y * (S : ℝ)) ≤
          ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) * (Iy.lo : ℝ) := by nlinarith
      have h2 : (Ix.lo : ℝ) * (S : ℝ) ≤ (x * (S : ℝ)) * (S : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right (calc
        ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) * (y * (S : ℝ))
          ≤ ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) * (Iy.lo : ℝ) := h1
        _ ≤ (Ix.lo : ℝ) * (S : ℝ) := hfd
        _ ≤ (x * (S : ℝ)) * (S : ℝ) := h2
        _ = (x / y * (S : ℝ)) * (y * (S : ℝ)) := hq2.symm) hyS_pos
  · split_ifs with hxh
    · rw [ile_iff] at hxh
      have hxhR : (0 : ℝ) ≤ (Ix.hi : ℝ) := by exact_mod_cast hxh
      have hcd := le_cdiv_R (a := Ix.hi * S) hypos
      simp only [Int.cast_mul] at hcd
      have hcd_ge0 : (0 : ℝ) ≤ ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) := by nlinarith
      have h1 : ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) * (Iy.lo : ℝ) ≤
          ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) * (y * (S : ℝ)) := by nlinarith
      have h2 : (x * (S : ℝ)) * (S : ℝ) ≤ (Ix.hi : ℝ) * (S : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right (calc
        (x / y * (S : ℝ)) * (y * (S : ℝ))
          = (x * (S : ℝ)) * (S : ℝ) := hq2
        _ ≤ (Ix.hi : ℝ) * (S : ℝ) := h2
        _ ≤ ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) * (Iy.lo : ℝ) := hcd
        _ ≤ ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) * (y * (S : ℝ)) := h1) hyS_pos
    · have hxh' : Ix.hi ≤ 0 := by
        have : ¬(0 ≤ Ix.hi) := fun h => hxh ((ile_iff 0 Ix.hi).mpr h)
        omega
      have hcd := le_cdiv_R (a := Ix.hi * S) hyh_pos
      simp only [Int.cast_mul] at hcd
      have hcd_le0 : ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) ≤ 0 := by
        have : cdiv (Ix.hi * S) Iy.hi ≤ 0 := by
          unfold cdiv; simp only [int_neg_eq]
          have : (0 : Int) ≤ Int.ediv (-(Ix.hi * S)) Iy.hi :=
            Int.ediv_nonneg (by nlinarith [show (0 : Int) < S by decide]) (le_of_lt hyh_pos)
          omega
        exact_mod_cast this
      have h1 : ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) * (Iy.hi : ℝ) ≤
          ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) * (y * (S : ℝ)) := by nlinarith
      have h2 : (x * (S : ℝ)) * (S : ℝ) ≤ (Ix.hi : ℝ) * (S : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right (calc
        (x / y * (S : ℝ)) * (y * (S : ℝ))
          = (x * (S : ℝ)) * (S : ℝ) := hq2
        _ ≤ (Ix.hi : ℝ) * (S : ℝ) := h2
        _ ≤ ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) * (Iy.hi : ℝ) := hcd
        _ ≤ ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) * (y * (S : ℝ)) := h1) hyS_pos

private lemma memIv_idiv {x y : ℝ} {Ix Iy : Iv}
    (hx : memIv x Ix) (hy : memIv y Iy) (h0 : has0 Iy = false) :
    memIv (x / y) (idiv Ix Iy) := by
  have hor : 0 < Iy.lo ∨ Iy.hi < 0 := by
    unfold has0 at h0
    by_cases h1 : ile Iy.lo 0 = true
    · rw [h1, Bool.true_and] at h0
      have h2 : ¬(0 ≤ Iy.hi) := fun hh => by rw [(ile_iff 0 Iy.hi).mpr hh] at h0; exact Bool.noConfusion h0
      right; omega
    · have h1' : ¬(Iy.lo ≤ 0) := fun hh => h1 ((ile_iff Iy.lo 0).mpr hh)
      left; omega
  rcases hor with hpos | hneg
  · exact memIv_idiv_pos hx hy hpos
  · have hnot : ilt 0 Iy.lo = false := by
      unfold memIv at hy
      have : (Iy.lo : ℝ) ≤ (Iy.hi : ℝ) := by linarith
      have : Iy.lo ≤ Iy.hi := by exact_mod_cast this
      cases h : ilt 0 Iy.lo
      · rfl
      · rw [ilt_iff] at h; omega
    have hnpos : 0 < (ineg Iy).lo := by unfold ineg; simp only [int_neg_eq]; omega
    have hres := memIv_idiv_pos (memIv_ineg hx) (memIv_ineg hy) hnpos
    have heq : (-x) / (-y) = x / y := neg_div_neg_eq x y
    rw [heq] at hres
    have hideq : idiv Ix Iy = idiv (ineg Ix) (ineg Iy) := by
      unfold idiv
      rw [hnot, if_neg (by decide : false ≠ true)]
      rw [if_pos ((ilt_iff 0 (ineg Iy).lo).mpr hnpos)]
      rfl
    rw [hideq]; exact hres

private lemma memIv_inter {x : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv x Iy) :
    ∃ Iz, inter Ix Iy = some Iz ∧ memIv x Iz := by
  unfold memIv at hx hy
  unfold inter
  have hle : max Ix.lo Iy.lo ≤ min Ix.hi Iy.hi := by
    have hR : ((max Ix.lo Iy.lo : Int) : ℝ) ≤ ((min Ix.hi Iy.hi : Int) : ℝ) := by
      simp only [Int.cast_max, Int.cast_min]
      exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
    exact_mod_cast hR
  have hnot : ilt (imin Ix.hi Iy.hi) (imax Ix.lo Iy.lo) = false := by
    cases h : ilt (imin Ix.hi Iy.hi) (imax Ix.lo Iy.lo)
    · rfl
    · rw [ilt_iff, imin_eq, imax_eq] at h; omega
  dsimp only
  rw [hnot, if_neg (by decide : false ≠ true)]
  refine ⟨⟨imax Ix.lo Iy.lo, imin Ix.hi Iy.hi⟩, rfl, ?_⟩
  unfold memIv; dsimp only
  simp only [imax_eq, imin_eq, Int.cast_max, Int.cast_min]
  exact ⟨max_le hx.1 hy.1, le_min hx.2 hy.2⟩

private lemma memIv_igram014 {b d0 d1 d4 : ℝ} {c4b c2b I0 I1 I4 : Iv}
    (hc4b : memIv (4 * b - b ^ 2) c4b) (hc2b : memIv (2 - b) c2b)
    (h0 : memIv d0 I0) (h1 : memIv d1 I1) (h4 : memIv d4 I4) :
    memIv ((4 * b - b ^ 2) * d0 + (2 - b) * (1 + d0 - d1) * (1 + d0 - d4)
      - (1 + d0 - d1) ^ 2 - (1 + d0 - d4) ^ 2) (igram014 c4b c2b I0 I1 I4) := by
  unfold igram014
  simp only [forceIv_eq]
  have hu1 := memIv_isub (memIv_iadd memIv_iv1 h0) h1
  have hu4 := memIv_isub (memIv_iadd memIv_iv1 h0) h4
  have ht1 := memIv_imul hc4b h0
  have ht2 := memIv_imul hc2b (memIv_imul hu1 hu4)
  have hres := memIv_isub (memIv_iadd ht1 ht2) (memIv_iadd (memIv_isq hu1) (memIv_isq hu4))
  convert hres using 1; ring

/- ### Part 3: Words, compatibility graph, and 7-coloring soundness -/

structure Word where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
deriving DecidableEq

def wrev (w : Word) : Word := ⟨w.w3, w.w2, w.w1, w.w0, w.w4⟩

private lemma wrev_wrev (w : Word) : wrev (wrev w) = w := by cases w; rfl

def wordLt (a b : Word) : Bool :=
  if a.w0 != b.w0 then Nat.blt a.w0 b.w0
  else if a.w1 != b.w1 then Nat.blt a.w1 b.w1
  else if a.w2 != b.w2 then Nat.blt a.w2 b.w2
  else if a.w3 != b.w3 then Nat.blt a.w3 b.w3
  else Nat.blt a.w4 b.w4

private lemma wordLt_trichotomy (a b : Word) (hne : a ≠ b) :
    wordLt a b = true ∨ wordLt b a = true := by
  cases a with | mk a0 a1 a2 a3 a4 =>
  cases b with | mk b0 b1 b2 b3 b4 =>
  unfold wordLt
  by_cases h0 : a0 = b0
  · subst h0
    by_cases h1 : a1 = b1
    · subst h1
      by_cases h2 : a2 = b2
      · subst h2
        by_cases h3 : a3 = b3
        · subst h3
          have h4 : a4 ≠ b4 := fun h => hne (by subst h; rfl)
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.blt_eq]
          omega
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, h3,
            not_false_eq_true, Ne.symm h3, Nat.blt_eq]
          omega
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, h2,
          not_false_eq_true, Ne.symm h2, Nat.blt_eq]
        omega
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, h1,
        not_false_eq_true, Ne.symm h1, Nat.blt_eq]
      omega
  · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, Ne.symm h0, Nat.blt_eq]
    omega

def reflPairs : List Word :=
  (List.range 5).flatMap fun i0 =>
  (List.range 5).flatMap fun i1 =>
  (List.range 5).flatMap fun i2 =>
  (List.range 5).flatMap fun i3 =>
    if i0 == i3 || i1 == i2 || (i0 == i1 && i3 == i2) || (i0 == i2 && i3 == i1) then []
    else (List.range 5).filterMap fun i4 =>
      let w : Word := ⟨i0, i1, i2, i3, i4⟩
      if wordLt w (wrev w) then some w else none

private lemma mem_reflPairs_or_wrev (w : Word)
    (h0 : w.w0 < 5) (h1 : w.w1 < 5) (h2 : w.w2 < 5) (h3 : w.w3 < 5) (h4 : w.w4 < 5)
    (h03 : w.w0 ≠ w.w3) (h12 : w.w1 ≠ w.w2)
    (h01 : ¬(w.w0 = w.w1 ∧ w.w3 = w.w2)) (h02 : ¬(w.w0 = w.w2 ∧ w.w3 = w.w1)) :
    w ∈ reflPairs ∨ wrev w ∈ reflPairs := by
  have hne : w ≠ wrev w := fun h => by
    have : w.w0 = (wrev w).w0 := congrArg Word.w0 h
    exact h03 this
  have hmem : ∀ u : Word, u.w0 < 5 → u.w1 < 5 → u.w2 < 5 → u.w3 < 5 → u.w4 < 5 →
      u.w0 ≠ u.w3 → u.w1 ≠ u.w2 → ¬(u.w0 = u.w1 ∧ u.w3 = u.w2) → ¬(u.w0 = u.w2 ∧ u.w3 = u.w1) →
      wordLt u (wrev u) = true → u ∈ reflPairs := by
    intro u hu0 hu1 hu2 hu3 hu4 hu03 hu12 hu01 hu02 hlt
    unfold reflPairs
    rw [List.mem_flatMap]; refine ⟨u.w0, List.mem_range.mpr hu0, ?_⟩
    rw [List.mem_flatMap]; refine ⟨u.w1, List.mem_range.mpr hu1, ?_⟩
    rw [List.mem_flatMap]; refine ⟨u.w2, List.mem_range.mpr hu2, ?_⟩
    rw [List.mem_flatMap]; refine ⟨u.w3, List.mem_range.mpr hu3, ?_⟩
    have hcond : (u.w0 == u.w3 || u.w1 == u.w2 || (u.w0 == u.w1 && u.w3 == u.w2) ||
        (u.w0 == u.w2 && u.w3 == u.w1)) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨hu03, hu12⟩, by tauto⟩, by tauto⟩
    rw [hcond, if_neg (by decide : false ≠ true)]
    rw [List.mem_filterMap]
    refine ⟨u.w4, List.mem_range.mpr hu4, ?_⟩
    cases u; simp [hlt]
  rcases wordLt_trichotomy w (wrev w) hne with hlt | hlt
  · exact Or.inl (hmem w h0 h1 h2 h3 h4 h03 h12 h01 h02 hlt)
  · right
    apply hmem (wrev w) h3 h2 h1 h0 h4 (Ne.symm h03) (Ne.symm h12)
      (fun ⟨a, b⟩ => h01 ⟨b, a⟩) (fun ⟨a, b⟩ => h02 ⟨b, a⟩)
    rw [wrev_wrev]; exact hlt

def wordsCompat (a b : Word) : Bool :=
  let eqs := (if a.w0 == b.w0 then 1 else 0) + (if a.w1 == b.w1 then 1 else 0) +
             (if a.w2 == b.w2 then 1 else 0) + (if a.w3 == b.w3 then 1 else 0) +
             (if a.w4 == b.w4 then 1 else 0)
  if Nat.ble 3 eqs then false
  else if a.w0 == a.w2 && b.w0 == b.w2 then false
  else if a.w1 == a.w3 && b.w1 == b.w3 then false
  else if a.w2 == a.w4 && b.w2 == b.w4 then false
  else if a.w3 == a.w0 && b.w3 == b.w0 then false
  else if a.w4 == a.w1 && b.w4 == b.w1 then false
  else true

def pairCompat (e1 e2 : Word × Iv × Iv) : Bool :=
  if !wordsCompat e1.1 e2.1 then false
  else match inter e1.2.1 e2.2.1, inter e1.2.2 e2.2.2 with
  | some i1, some i2 => ile i1.lo i2.hi
  | _, _ => false

private lemma pairCompat_of_valid {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {e1 e2 : Word × Iv × Iv}
    (hw : wordsCompat e1.1 e2.1 = true)
    (h11 : memIv t1 e1.2.1) (h12 : memIv t2 e1.2.2)
    (h21 : memIv t1 e2.2.1) (h22 : memIv t2 e2.2.2) :
    pairCompat e1 e2 = true := by
  unfold pairCompat
  rw [hw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨i1, hi1, hmi1⟩ := memIv_inter h11 h21
  obtain ⟨i2, hi2, hmi2⟩ := memIv_inter h12 h22
  rw [hi1, hi2]
  rw [ile_iff]
  unfold memIv at hmi1 hmi2
  have hR : (i1.lo : ℝ) ≤ (i2.hi : ℝ) := by nlinarith [S_pos_R]
  exact_mod_cast hR

def checkColorAux : List (Word × Iv × Iv) → List Nat → Bool
  | [], [] => true
  | (e :: es), (c :: cs) =>
    if Nat.ble 7 c then false
    else
      let rec go : List (Word × Iv × Iv) → List Nat → Bool
        | [], [] => true
        | (e' :: es'), (c' :: cs') =>
          if c == c' && pairCompat e e' then false else go es' cs'
        | _, _ => false
      if go es cs then checkColorAux es cs else false
  | _, _ => false

private lemma checkColorAux_go_sound (e : Word × Iv × Iv) (c : Nat)
    (es : List (Word × Iv × Iv)) (cs : List Nat)
    (hgo : checkColorAux.go e c es cs = true)
    (i : Nat) (hi : i < es.length) :
    ∃ ci, cs[i]? = some ci ∧ (c = ci → pairCompat e es[i] = false) := by
  induction es generalizing cs i with
  | nil => simp at hi
  | cons e' es' ih =>
    cases cs with
    | nil => simp [checkColorAux.go] at hgo
    | cons c' cs' =>
      simp only [checkColorAux.go] at hgo
      split_ifs at hgo with hbad
      cases i with
      | zero =>
        refine ⟨c', rfl, ?_⟩
        intro hceq
        subst hceq
        simp only [beq_self_eq_true, Bool.true_and] at hbad
        exact Bool.eq_false_iff.mpr hbad
      | succ j =>
        exact ih cs' hgo j (by simpa using hi)

private lemma checkColorAux_sound (es : List (Word × Iv × Iv)) (cs : List Nat)
    (hok : checkColorAux es cs = true) :
    es.length = cs.length ∧
    (∀ i (hi : i < es.length), ∃ ci, cs[i]? = some ci ∧ ci < 7) ∧
    (∀ i j (hi : i < es.length) (hj : j < es.length), i < j →
      cs[i]? = cs[j]? → pairCompat es[i] es[j] = false) := by
  induction es generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => simp [checkColorAux] at hok
  | cons e es' ih =>
    cases cs with
    | nil => simp [checkColorAux] at hok
    | cons c cs' =>
      simp only [checkColorAux] at hok
      split_ifs at hok with hc7 hgo
      have hclt : c < 7 := by
        have : ¬(7 ≤ c) := fun h => hc7 (Nat.ble_eq.mpr h)
        omega
      obtain ⟨hlen, hlt, hpair⟩ := ih cs' hok
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact ⟨c, rfl, hclt⟩
        | succ j => exact hlt j (by simpa using hi)
      · intro i j hi hj hij hceq
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            obtain ⟨cj, hcj, hnc⟩ := checkColorAux_go_sound e c es' cs' hgo j' (by simpa using hj)
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hceq
            rw [hcj] at hceq
            have hc : c = cj := Option.some.inj hceq
            exact hnc hc
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact hpair i' j' (by simpa using hi) (by simpa using hj) (by omega)
              (by simpa using hceq)

private lemma card_le_seven_of_coloring {S_off : Finset ℝ²} {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {wordOf : ℝ² → Word}
    (hcompat : ∀ x ∈ S_off, ∀ y ∈ S_off, x ≠ y → wordsCompat (wordOf x) (wordOf y) = true)
    {es : List (Word × Iv × Iv)} {cs : List Nat}
    (hcol : checkColorAux es cs = true)
    (hmem : ∀ x ∈ S_off, ∃ i : Fin es.length,
      (es[i.1]).1 = wordOf x ∧ memIv t1 (es[i.1]).2.1 ∧ memIv t2 (es[i.1]).2.2) :
    S_off.card ≤ 7 := by
  obtain ⟨_, hlt, hpair⟩ := checkColorAux_sound es cs hcol
  choose idx hidx_w hidx_1 hidx_2 using hmem
  have hcol_of : ∀ x : S_off, ∃ c : Fin 7, cs[(idx x.1 x.2).1]? = some c.1 := by
    intro x
    obtain ⟨ci, hci, hci7⟩ := hlt (idx x.1 x.2).1 (idx x.1 x.2).2
    exact ⟨⟨ci, hci7⟩, hci⟩
  choose f hf using hcol_of
  have hinj : Function.Injective f := by
    intro x y hfxy
    by_contra hne
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    set ix := idx x.1 x.2
    set iy := idx y.1 y.2
    have hceq : cs[ix.1]? = cs[iy.1]? := by rw [hf x, hf y, hfxy]
    have hpc_xy : pairCompat es[ix.1] es[iy.1] = true :=
      pairCompat_of_valid ht12 (by rw [hidx_w x.1 x.2, hidx_w y.1 y.2]; exact hcompat x.1 x.2 y.1 y.2 hxy)
        (hidx_1 x.1 x.2) (hidx_2 x.1 x.2) (hidx_1 y.1 y.2) (hidx_2 y.1 y.2)
    have hpc_yx : pairCompat es[iy.1] es[ix.1] = true :=
      pairCompat_of_valid ht12 (by rw [hidx_w y.1 y.2, hidx_w x.1 x.2]; exact hcompat y.1 y.2 x.1 x.2 hxy.symm)
        (hidx_1 y.1 y.2) (hidx_2 y.1 y.2) (hidx_1 x.1 x.2) (hidx_2 x.1 x.2)
    rcases lt_trichotomy ix.1 iy.1 with hlt_ij | heq_ij | hgt_ij
    · have := hpair ix.1 iy.1 ix.2 iy.2 hlt_ij hceq; rw [hpc_xy] at this; exact Bool.noConfusion this
    · have hweq : wordOf x.1 = wordOf y.1 := by
        have h1 : (es[ix.1]).1 = (es[iy.1]).1 :=
          congrArg (fun k : Fin es.length => (es[k.1]).1) (Fin.ext heq_ij)
        rw [← hidx_w x.1 x.2, ← hidx_w y.1 y.2]; exact h1
      have hwc := hcompat x.1 x.2 y.1 y.2 hxy
      rw [hweq] at hwc
      simp [wordsCompat] at hwc
    · have := hpair iy.1 ix.1 iy.2 ix.2 hgt_ij hceq.symm; rw [hpc_yx] at this; exact Bool.noConfusion this
  have := Fintype.card_le_of_injective f hinj
  simpa using this

/- ### Part 4: Curve monotonicity (`P_sign`) -/

def P_sign (a b : Int) : Int :=
  Int.add (Int.sub (Int.sub (Int.add (Int.mul (Int.mul a a) b) (Int.mul S (Int.mul b b)))
    (Int.mul (Int.mul (3 * S) a) b)) (Int.mul (2 * S * S) b)) (S * S * S)

private lemma P_sign_R (a b : Int) :
    ((P_sign a b : Int) : ℝ) =
      ((a : ℝ) ^ 2 * (b : ℝ) + (S : ℝ) * (b : ℝ) ^ 2 - 3 * (S : ℝ) * (a : ℝ) * (b : ℝ)
        - 2 * (S : ℝ) ^ 2 * (b : ℝ) + (S : ℝ) ^ 3) := by
  unfold P_sign
  simp only [int_add_eq, int_sub_eq, int_mul_eq, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  ring

private lemma curve_blo_le {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    {ahi blo : Int} (hahi : a * (S : ℝ) ≤ (ahi : ℝ)) (hahi1 : ahi ≤ S)
    (hblo0 : 0 ≤ blo) (hblo1 : blo ≤ S) (hP : 0 ≤ P_sign ahi blo) :
    (blo : ℝ) ≤ b * (S : ℝ) := by
  set a' := (ahi : ℝ) / (S : ℝ)
  set b' := (blo : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have ha_le : a ≤ a' := by dsimp [a']; rw [le_div_iff₀ hSR]; exact hahi
  have ha'1 : a' ≤ 1 := by dsimp [a']; rw [div_le_one hSR]; exact_mod_cast hahi1
  have hb'0 : 0 ≤ b' := div_nonneg (by exact_mod_cast hblo0) (le_of_lt hSR)
  have hb'1 : b' ≤ 1 := by dsimp [b']; rw [div_le_one hSR]; exact_mod_cast hblo1
  have hPR : 0 ≤ a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 := by
    have h1 : (0 : ℝ) ≤ ((P_sign ahi blo : Int) : ℝ) := by exact_mod_cast hP
    rw [P_sign_R] at h1
    have h2 : (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) * (S : ℝ) ^ 3 =
        ((ahi : ℝ) ^ 2 * (blo : ℝ) + (S : ℝ) * (blo : ℝ) ^ 2 - 3 * (S : ℝ) * (ahi : ℝ) * (blo : ℝ)
          - 2 * (S : ℝ) ^ 2 * (blo : ℝ) + (S : ℝ) ^ 3) := by
      dsimp [a', b']; field_simp [ne_of_gt hSR]
    nlinarith [pow_pos hSR 3]
  have hstep1 : a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 ≤
      a ^ 2 * b' + b' ^ 2 - 3 * a * b' - 2 * b' + 1 := by
    have hdiff : (a ^ 2 * b' + b' ^ 2 - 3 * a * b' - 2 * b' + 1) -
        (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) =
        b' * (a' - a) * (3 - a - a') := by ring
    have hnn : 0 ≤ b' * (a' - a) * (3 - a - a') :=
      mul_nonneg (mul_nonneg hb'0 (by linarith)) (by linarith)
    linarith
  have hstep2 : 0 ≤ (b - b') * (2 - b - b' + 3 * a - a ^ 2) := by
    have : (a ^ 2 * b' + b' ^ 2 - 3 * a * b' - 2 * b' + 1) -
        (a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1) =
        (b - b') * (2 - b - b' + 3 * a - a ^ 2) := by ring
    linarith
  have hpos : 0 < 2 - b - b' + 3 * a - a ^ 2 := by nlinarith
  have hb'le : b' ≤ b := by nlinarith
  dsimp [b'] at hb'le
  rwa [div_le_iff₀ hSR] at hb'le

private lemma curve_le_bhi {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    {alo bhi : Int} (halo : (alo : ℝ) ≤ a * (S : ℝ)) (halo0 : 0 ≤ alo)
    (hbhi0 : 0 ≤ bhi) (hbhi1 : bhi ≤ S) (hP : P_sign alo bhi ≤ 0) :
    b * (S : ℝ) ≤ (bhi : ℝ) := by
  set a' := (alo : ℝ) / (S : ℝ)
  set b' := (bhi : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have ha_le : a' ≤ a := by dsimp [a']; rw [div_le_iff₀ hSR]; exact halo
  have ha'0 : 0 ≤ a' := div_nonneg (by exact_mod_cast halo0) (le_of_lt hSR)
  have hb'0 : 0 ≤ b' := div_nonneg (by exact_mod_cast hbhi0) (le_of_lt hSR)
  have hb'1 : b' ≤ 1 := by dsimp [b']; rw [div_le_one hSR]; exact_mod_cast hbhi1
  have hPR : a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 ≤ 0 := by
    have h1 : ((P_sign alo bhi : Int) : ℝ) ≤ 0 := by exact_mod_cast hP
    rw [P_sign_R] at h1
    have h2 : (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) * (S : ℝ) ^ 3 =
        ((alo : ℝ) ^ 2 * (bhi : ℝ) + (S : ℝ) * (bhi : ℝ) ^ 2 - 3 * (S : ℝ) * (alo : ℝ) * (bhi : ℝ)
          - 2 * (S : ℝ) ^ 2 * (bhi : ℝ) + (S : ℝ) ^ 3) := by
      dsimp [a', b']; field_simp [ne_of_gt hSR]
    nlinarith [pow_pos hSR 3]
  have hstep1 : a ^ 2 * b' + b' ^ 2 - 3 * a * b' - 2 * b' + 1 ≤
      a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 := by
    have hdiff : (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) -
        (a ^ 2 * b' + b' ^ 2 - 3 * a * b' - 2 * b' + 1) =
        b' * (a - a') * (3 - a - a') := by ring
    have hnn : 0 ≤ b' * (a - a') * (3 - a - a') :=
      mul_nonneg (mul_nonneg hb'0 (by linarith)) (by linarith)
    linarith
  have hstep2 : 0 ≤ (b' - b) * (2 - b - b' + 3 * a - a ^ 2) := by
    have : (a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1) -
        (a ^ 2 * b' + b' ^ 2 - 3 * a * b' - 2 * b' + 1) =
        (b' - b) * (2 - b - b' + 3 * a - a ^ 2) := by ring
    linarith
  have hpos : 0 < 2 - b - b' + 3 * a - a ^ 2 := by nlinarith
  have hble : b ≤ b' := by nlinarith
  dsimp [b'] at hble
  rwa [le_div_iff₀ hSR] at hble

private lemma curve_alo_le_of_b {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    {alo bhi : Int} (hb : b * (S : ℝ) ≤ (bhi : ℝ)) (halo0 : 0 ≤ alo) (halo1 : alo ≤ S)
    (hbhi0 : 0 ≤ bhi) (hbhi1 : bhi ≤ S) (hP : 0 ≤ P_sign alo bhi) :
    (alo : ℝ) ≤ a * (S : ℝ) := by
  set a' := (alo : ℝ) / (S : ℝ)
  set b' := (bhi : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hb_le : b ≤ b' := by dsimp [b']; rw [le_div_iff₀ hSR]; exact hb
  have ha'0 : 0 ≤ a' := div_nonneg (by exact_mod_cast halo0) (le_of_lt hSR)
  have ha'1 : a' ≤ 1 := by dsimp [a']; rw [div_le_one hSR]; exact_mod_cast halo1
  have hb'0 : 0 ≤ b' := div_nonneg (by exact_mod_cast hbhi0) (le_of_lt hSR)
  have hb'1 : b' ≤ 1 := by dsimp [b']; rw [div_le_one hSR]; exact_mod_cast hbhi1
  have hPR : 0 ≤ a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 := by
    have h1 : (0 : ℝ) ≤ ((P_sign alo bhi : Int) : ℝ) := by exact_mod_cast hP
    rw [P_sign_R] at h1
    have h2 : (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) * (S : ℝ) ^ 3 =
        ((alo : ℝ) ^ 2 * (bhi : ℝ) + (S : ℝ) * (bhi : ℝ) ^ 2 - 3 * (S : ℝ) * (alo : ℝ) * (bhi : ℝ)
          - 2 * (S : ℝ) ^ 2 * (bhi : ℝ) + (S : ℝ) ^ 3) := by
      dsimp [a', b']; field_simp [ne_of_gt hSR]
    nlinarith [pow_pos hSR 3]
  have hstep1 : a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 ≤
      a' ^ 2 * b + b ^ 2 - 3 * a' * b - 2 * b + 1 := by
    have hdiff : (a' ^ 2 * b + b ^ 2 - 3 * a' * b - 2 * b + 1) -
        (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) =
        (b' - b) * (2 - b - b' + 3 * a' - a' ^ 2) := by ring
    have hnn : 0 ≤ (b' - b) * (2 - b - b' + 3 * a' - a' ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hstep2 : 0 ≤ b * (a - a') * (3 - a - a') := by
    have : (a' ^ 2 * b + b ^ 2 - 3 * a' * b - 2 * b + 1) -
        (a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1) =
        b * (a - a') * (3 - a - a') := by ring
    linarith
  have hpos : 0 < b * (3 - a - a') := mul_pos hb0 (by linarith)
  have ha'le : a' ≤ a := by nlinarith
  dsimp [a'] at ha'le
  rwa [div_le_iff₀ hSR] at ha'le

private lemma curve_le_ahi_of_b {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    {ahi blo : Int} (hb : (blo : ℝ) ≤ b * (S : ℝ)) (hahi0 : 0 ≤ ahi) (hahi1 : ahi ≤ S)
    (hblo0 : 0 ≤ blo) (hblo1 : blo ≤ S) (hP : P_sign ahi blo ≤ 0) :
    a * (S : ℝ) ≤ (ahi : ℝ) := by
  set a' := (ahi : ℝ) / (S : ℝ)
  set b' := (blo : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hb_le : b' ≤ b := by dsimp [b']; rw [div_le_iff₀ hSR]; exact hb
  have ha'0 : 0 ≤ a' := div_nonneg (by exact_mod_cast hahi0) (le_of_lt hSR)
  have ha'1 : a' ≤ 1 := by dsimp [a']; rw [div_le_one hSR]; exact_mod_cast hahi1
  have hb'0 : 0 ≤ b' := div_nonneg (by exact_mod_cast hblo0) (le_of_lt hSR)
  have hb'1 : b' ≤ 1 := by dsimp [b']; rw [div_le_one hSR]; exact_mod_cast hblo1
  have hPR : a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 ≤ 0 := by
    have h1 : ((P_sign ahi blo : Int) : ℝ) ≤ 0 := by exact_mod_cast hP
    rw [P_sign_R] at h1
    have h2 : (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) * (S : ℝ) ^ 3 =
        ((ahi : ℝ) ^ 2 * (blo : ℝ) + (S : ℝ) * (blo : ℝ) ^ 2 - 3 * (S : ℝ) * (ahi : ℝ) * (blo : ℝ)
          - 2 * (S : ℝ) ^ 2 * (blo : ℝ) + (S : ℝ) ^ 3) := by
      dsimp [a', b']; field_simp [ne_of_gt hSR]
    nlinarith [pow_pos hSR 3]
  have hstep1 : a' ^ 2 * b + b ^ 2 - 3 * a' * b - 2 * b + 1 ≤
      a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1 := by
    have hdiff : (a' ^ 2 * b' + b' ^ 2 - 3 * a' * b' - 2 * b' + 1) -
        (a' ^ 2 * b + b ^ 2 - 3 * a' * b - 2 * b + 1) =
        (b - b') * (2 - b - b' + 3 * a' - a' ^ 2) := by ring
    have hnn : 0 ≤ (b - b') * (2 - b - b' + 3 * a' - a' ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hstep2 : 0 ≤ b * (a' - a) * (3 - a - a') := by
    have : (a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1) -
        (a' ^ 2 * b + b ^ 2 - 3 * a' * b - 2 * b + 1) =
        b * (a' - a) * (3 - a - a') := by ring
    linarith
  have hpos : 0 < b * (3 - a - a') := mul_pos hb0 (by linarith)
  have hale : a ≤ a' := by nlinarith
  dsimp [a'] at hale
  rwa [le_div_iff₀ hSR] at hale

end OMA.E1082SymPent

namespace OMA.E1082SymPent

/- ### Part 5: PlainCtx, evalPlainW, PlainTree, and soundness -/

private def evalVal (a b t1 t2 : ℝ) (v : Nat) : ℝ :=
  match v with
  | 0 => a
  | 1 => b
  | 2 => (a - 1) ^ 2
  | 3 => t1
  | _ => t2

private structure ValidWord (a b t1 t2 : ℝ) (w : Word) : Prop where
  ht0 : 0 ≤ t1
  ht12 : t1 ≤ t2
  ht1 : t2 ≤ 1
  hw0 : w.w0 < 5
  hw1 : w.w1 < 5
  hw2 : w.w2 < 5
  hw3 : w.w3 < 5
  hw4 : w.w4 < 5
  hLin1 : evalVal a b t1 t2 w.w3 - evalVal a b t1 t2 w.w0
    - (1 - a) * (evalVal a b t1 t2 w.w1 - evalVal a b t1 t2 w.w2) = 0
  hLin2 : 2 * a * (4 - a) * evalVal a b t1 t2 w.w4
    - (a + 2 * b - 2) * (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3)
    - (2 - 2 * b + 3 * a - a ^ 2) * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2)
    + 2 * (a + 2 * b - 1 - b ^ 2) = 0
  hQuad3 : (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3
    - evalVal a b t1 t2 w.w1 - evalVal a b t1 t2 w.w2 - a) ^ 2
    - a * (4 - a) * (2 * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2)
      - 1 - (evalVal a b t1 t2 w.w1 - evalVal a b t1 t2 w.w2) ^ 2) = 0
  hE014 : (4 * b - b ^ 2) * evalVal a b t1 t2 w.w0
    + (2 - b) * (1 + evalVal a b t1 t2 w.w0 - evalVal a b t1 t2 w.w1)
      * (1 + evalVal a b t1 t2 w.w0 - evalVal a b t1 t2 w.w4)
    - (1 + evalVal a b t1 t2 w.w0 - evalVal a b t1 t2 w.w1) ^ 2
    - (1 + evalVal a b t1 t2 w.w0 - evalVal a b t1 t2 w.w4) ^ 2 = 0
  hE324 : (4 * b - b ^ 2) * evalVal a b t1 t2 w.w3
    + (2 - b) * (1 + evalVal a b t1 t2 w.w3 - evalVal a b t1 t2 w.w2)
      * (1 + evalVal a b t1 t2 w.w3 - evalVal a b t1 t2 w.w4)
    - (1 + evalVal a b t1 t2 w.w3 - evalVal a b t1 t2 w.w2) ^ 2
    - (1 + evalVal a b t1 t2 w.w3 - evalVal a b t1 t2 w.w4) ^ 2 = 0

private lemma ValidWord.rev {a b t1 t2 : ℝ} {w : Word} (h : ValidWord a b t1 t2 w) :
    ValidWord a b t1 t2 (wrev w) where
  ht0 := h.ht0
  ht12 := h.ht12
  ht1 := h.ht1
  hw0 := h.hw3
  hw1 := h.hw2
  hw2 := h.hw1
  hw3 := h.hw0
  hw4 := h.hw4
  hLin1 := by dsimp [wrev]; linear_combination -h.hLin1
  hLin2 := by dsimp [wrev]; linear_combination h.hLin2
  hQuad3 := by dsimp [wrev]; linear_combination h.hQuad3
  hE014 := h.hE324
  hE324 := h.hE014

structure PlainCtx where
  Ia : Iv
  Ib : Iv
  Ic : Iv
  oma : Iv
  noma : Iv
  oma_a : Iv
  oma_b : Iv
  oma_c : Iv
  noma_a : Iv
  noma_b : Iv
  noma_c : Iv
  na : Iv
  nb : Iv
  nc : Iv
  w2_03 : Iv
  w2_12 : Iv
  w2_4 : Iv
  w2_c : Iv
  p03_a : Iv
  p03_b : Iv
  p03_c : Iv
  p12_a : Iv
  p12_b : Iv
  p12_c : Iv
  p4_a : Iv
  p4_b : Iv
  p4_c : Iv
  a4ma : Iv
  c4b : Iv
  c2b : Iv

def mkPlainCtx {α : Type} (alo ahi blo bhi : Int) (k : PlainCtx → α) : α :=
  let Ia : Iv := ⟨alo, ahi⟩
  let Ib : Iv := ⟨blo, bhi⟩
  forceIv (isq (isub iv1 Ia)) fun Ic =>
  forceIv (isub iv1 Ia) fun oma =>
  forceIv (ineg oma) fun noma =>
  forceIv (imul oma Ia) fun oma_a =>
  forceIv (imul oma Ib) fun oma_b =>
  forceIv (imul oma Ic) fun oma_c =>
  forceIv (ineg oma_a) fun noma_a =>
  forceIv (ineg oma_b) fun noma_b =>
  forceIv (ineg oma_c) fun noma_c =>
  forceIv (ineg Ia) fun na =>
  forceIv (ineg Ib) fun nb =>
  forceIv (ineg Ic) fun nc =>
  forceIv (ineg (isub (iadd Ia (iadd2 Ib)) iv2)) fun w2_03 =>
  forceIv (ineg (iadd (isub iv2 (iadd2 Ib)) (isub (iadd Ia (iadd2 Ia)) (isq Ia)))) fun w2_12 =>
  forceIv (imul Ia (isub iv4 Ia)) fun a4ma =>
  forceIv (iadd2 a4ma) fun w2_4 =>
  forceIv (iadd2 (isub (iadd Ia (iadd2 Ib)) (iadd iv1 (isq Ib)))) fun w2_c =>
  forceIv (imul w2_03 Ia) fun p03_a =>
  forceIv (imul w2_03 Ib) fun p03_b =>
  forceIv (imul w2_03 Ic) fun p03_c =>
  forceIv (imul w2_12 Ia) fun p12_a =>
  forceIv (imul w2_12 Ib) fun p12_b =>
  forceIv (imul w2_12 Ic) fun p12_c =>
  forceIv (imul w2_4 Ia) fun p4_a =>
  forceIv (imul w2_4 Ib) fun p4_b =>
  forceIv (imul w2_4 Ic) fun p4_c =>
  forceIv (isub (iadd2 (iadd2 Ib)) (isq Ib)) fun c4b =>
  forceIv (isub iv2 Ib) fun c2b =>
  k ⟨Ia, Ib, Ic, oma, noma, oma_a, oma_b, oma_c, noma_a, noma_b, noma_c, na, nb, nc,
     w2_03, w2_12, w2_4, w2_c, p03_a, p03_b, p03_c, p12_a, p12_b, p12_c, p4_a, p4_b, p4_c,
     a4ma, c4b, c2b⟩

def getDs (ctx : PlainCtx) (t1 t2 : Iv) (v : Nat) : Iv :=
  match v with
  | 0 => ctx.Ia
  | 1 => ctx.Ib
  | 2 => ctx.Ic
  | 3 => t1
  | _ => t2

def stepPre (acc : Iv × Iv × Iv) (wt pa pb pc : Iv) (v : Nat) : Iv × Iv × Iv :=
  match v with
  | 0 => (acc.1, acc.2.1, iadd acc.2.2 pa)
  | 1 => (acc.1, acc.2.1, iadd acc.2.2 pb)
  | 2 => (acc.1, acc.2.1, iadd acc.2.2 pc)
  | 3 => (iadd acc.1 wt, acc.2.1, acc.2.2)
  | _ => (acc.1, iadd acc.2.1 wt, acc.2.2)

def evalPlainW (ctx : PlainCtx) (w : Word) : Option (Iv × Iv) :=
  let u1 := w.w0 == 3 || w.w1 == 3 || w.w2 == 3 || w.w3 == 3 || w.w4 == 3
  let u2 := w.w0 == 4 || w.w1 == 4 || w.w2 == 4 || w.w3 == 4 || w.w4 == 4
  let c1 :=
    stepPre
      (stepPre
        (stepPre
          (stepPre (iv0, iv0, iv0) (ineg iv1) ctx.na ctx.nb ctx.nc w.w0)
          ctx.noma ctx.noma_a ctx.noma_b ctx.noma_c w.w1)
        ctx.oma ctx.oma_a ctx.oma_b ctx.oma_c w.w2)
      iv1 ctx.Ia ctx.Ib ctx.Ic w.w3
  forceIv c1.1 fun c1_0 =>
  forceIv c1.2.1 fun c1_1 =>
  forceIv c1.2.2 fun c1_2 =>
  let step2 := fun () =>
    stepPre
      (stepPre
        (stepPre
          (stepPre
            (stepPre (iv0, iv0, ctx.w2_c) ctx.w2_03 ctx.p03_a ctx.p03_b ctx.p03_c w.w0)
            ctx.w2_12 ctx.p12_a ctx.p12_b ctx.p12_c w.w1)
          ctx.w2_12 ctx.p12_a ctx.p12_b ctx.p12_c w.w2)
        ctx.w2_03 ctx.p03_a ctx.p03_b ctx.p03_c w.w3)
      ctx.w2_4 ctx.p4_a ctx.p4_b ctx.p4_c w.w4
  let post (t1 t2 : Iv) : Option (Iv × Iv) :=
    forceIv t1 fun t1 =>
    forceIv t2 fun t2 =>
    let d0 := getDs ctx t1 t2 w.w0
    let d1 := getDs ctx t1 t2 w.w1
    let d2 := getDs ctx t1 t2 w.w2
    let d3 := getDs ctx t1 t2 w.w3
    let d4 := getDs ctx t1 t2 w.w4
    let lhs := isq (isub (isub (iadd d0 d3) (iadd d1 d2)) ctx.Ia)
    let rhs := imul ctx.a4ma (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))
    if !has0 (isub lhs rhs) then none
    else if !has0 (igram014 ctx.c4b ctx.c2b d0 d1 d4) then none
    else if !has0 (igram014 ctx.c4b ctx.c2b d3 d2 d4) then none
    else some (t1, t2)
  if !u1 && !u2 then
    if !has0 c1_2 then none
    else
      let c2 := step2 ()
      if !has0 c2.2.2 then none
      else post iv01 iv01
  else if u1 && !u2 then
    let t1o := if !has0 c1_0 then inter iv01 (idiv (ineg c1_2) c1_0) else some iv01
    match t1o with
    | none => none
    | some t1 =>
      forceIv t1 fun t1 =>
      if !has0 (iadd (imul c1_0 t1) c1_2) then none
      else
        let c2 := step2 ()
        forceIv c2.1 fun c2_0 =>
        forceIv c2.2.2 fun c2_2 =>
        let t1o' := if !has0 c2_0 then inter t1 (idiv (ineg c2_2) c2_0) else some t1
        match t1o' with
        | none => none
        | some t1' =>
          forceIv t1' fun t1' =>
          if !has0 (iadd (imul c1_0 t1') c1_2) then none
          else if !has0 (iadd (imul c2_0 t1') c2_2) then none
          else post t1' ⟨t1'.lo, S⟩
  else if u2 && !u1 then
    let t2o := if !has0 c1_1 then inter iv01 (idiv (ineg c1_2) c1_1) else some iv01
    match t2o with
    | none => none
    | some t2 =>
      forceIv t2 fun t2 =>
      if !has0 (iadd (imul c1_1 t2) c1_2) then none
      else
        let c2 := step2 ()
        forceIv c2.2.1 fun c2_1 =>
        forceIv c2.2.2 fun c2_2 =>
        let t2o' := if !has0 c2_1 then inter t2 (idiv (ineg c2_2) c2_1) else some t2
        match t2o' with
        | none => none
        | some t2' =>
          forceIv t2' fun t2' =>
          if !has0 (iadd (imul c1_1 t2') c1_2) then none
          else if !has0 (iadd (imul c2_1 t2') c2_2) then none
          else post ⟨0, t2'.hi⟩ t2'
  else
    let c2 := step2 ()
    forceIv c2.1 fun c2_0 =>
    forceIv c2.2.1 fun c2_1 =>
    forceIv c2.2.2 fun c2_2 =>
    forceIv (isub (imul c1_0 c2_1) (imul c1_1 c2_0)) fun det =>
    forceIv (isub (imul c1_1 c2_2) (imul c2_1 c1_2)) fun N1 =>
    forceIv (isub (imul c2_0 c1_2) (imul c1_0 c2_2)) fun N2 =>
    let pairO : Option (Iv × Iv) :=
      if !has0 det then
        match inter iv01 (idiv N1 det), inter iv01 (idiv N2 det) with
        | some t1, some t2 => some (t1, t2)
        | _, _ => none
      else
        match inter N1 (imul det iv01), inter N2 (imul det iv01) with
        | some _, some _ => some (iv01, iv01)
        | _, _ => none
    match pairO with
    | none => none
    | some (t1, t2) =>
      if ilt t2.hi t1.lo then none
      else post ⟨t1.lo, imin t1.hi t2.hi⟩ ⟨imax t2.lo t1.lo, t2.hi⟩

private structure PlainCtxOk (a b : ℝ) (ctx : PlainCtx) : Prop where
  ha : memIv a ctx.Ia
  hb : memIv b ctx.Ib
  hc : memIv ((a - 1) ^ 2) ctx.Ic
  homa : memIv (1 - a) ctx.oma
  hnoma : memIv (-(1 - a)) ctx.noma
  homa_a : memIv ((1 - a) * a) ctx.oma_a
  homa_b : memIv ((1 - a) * b) ctx.oma_b
  homa_c : memIv ((1 - a) * (a - 1) ^ 2) ctx.oma_c
  hnoma_a : memIv (-(1 - a) * a) ctx.noma_a
  hnoma_b : memIv (-(1 - a) * b) ctx.noma_b
  hnoma_c : memIv (-(1 - a) * (a - 1) ^ 2) ctx.noma_c
  hna : memIv (-a) ctx.na
  hnb : memIv (-b) ctx.nb
  hnc : memIv (-(a - 1) ^ 2) ctx.nc
  hw2_03 : memIv (-(a + 2 * b - 2)) ctx.w2_03
  hw2_12 : memIv (-(2 - 2 * b + 3 * a - a ^ 2)) ctx.w2_12
  hw2_4 : memIv (2 * a * (4 - a)) ctx.w2_4
  hw2_c : memIv (2 * (a + 2 * b - 1 - b ^ 2)) ctx.w2_c
  hp03_a : memIv (-(a + 2 * b - 2) * a) ctx.p03_a
  hp03_b : memIv (-(a + 2 * b - 2) * b) ctx.p03_b
  hp03_c : memIv (-(a + 2 * b - 2) * (a - 1) ^ 2) ctx.p03_c
  hp12_a : memIv (-(2 - 2 * b + 3 * a - a ^ 2) * a) ctx.p12_a
  hp12_b : memIv (-(2 - 2 * b + 3 * a - a ^ 2) * b) ctx.p12_b
  hp12_c : memIv (-(2 - 2 * b + 3 * a - a ^ 2) * (a - 1) ^ 2) ctx.p12_c
  hp4_a : memIv (2 * a * (4 - a) * a) ctx.p4_a
  hp4_b : memIv (2 * a * (4 - a) * b) ctx.p4_b
  hp4_c : memIv (2 * a * (4 - a) * (a - 1) ^ 2) ctx.p4_c
  ha4ma : memIv (a * (4 - a)) ctx.a4ma
  hc4b : memIv (4 * b - b ^ 2) ctx.c4b
  hc2b : memIv (2 - b) ctx.c2b

private lemma mkPlainCtx_ok {a b : ℝ} {alo ahi blo bhi : Int}
    (ha : memIv a ⟨alo, ahi⟩) (hb : memIv b ⟨blo, bhi⟩) :
    PlainCtxOk a b (mkPlainCtx alo ahi blo bhi id) := by
  unfold mkPlainCtx; simp only [forceIv_eq, id_eq]
  have homa := memIv_isub memIv_iv1 ha
  have hc : memIv ((a - 1) ^ 2) (isq (isub iv1 ⟨alo, ahi⟩)) := by
    convert memIv_isq homa using 1; ring
  have hnoma := memIv_ineg homa
  have homa_a := memIv_imul homa ha
  have homa_b := memIv_imul homa hb
  have homa_c := memIv_imul homa hc
  have hw2_03 : memIv (-(a + 2 * b - 2)) (ineg (isub (iadd ⟨alo, ahi⟩ (iadd2 ⟨blo, bhi⟩)) iv2)) :=
    memIv_ineg (memIv_isub (memIv_iadd ha (memIv_iadd2 hb)) memIv_iv2)
  have hw2_12 : memIv (-(2 - 2 * b + 3 * a - a ^ 2))
      (ineg (iadd (isub iv2 (iadd2 ⟨blo, bhi⟩)) (isub (iadd ⟨alo, ahi⟩ (iadd2 ⟨alo, ahi⟩)) (isq ⟨alo, ahi⟩)))) := by
    convert memIv_ineg (memIv_iadd (memIv_isub memIv_iv2 (memIv_iadd2 hb))
      (memIv_isub (memIv_iadd ha (memIv_iadd2 ha)) (memIv_isq ha))) using 1; ring
  have ha4ma := memIv_imul ha (memIv_isub memIv_iv4 ha)
  have hw2_4 : memIv (2 * a * (4 - a)) (iadd2 (imul ⟨alo, ahi⟩ (isub iv4 ⟨alo, ahi⟩))) := by
    convert memIv_iadd2 ha4ma using 1; ring
  have hw2_c : memIv (2 * (a + 2 * b - 1 - b ^ 2))
      (iadd2 (isub (iadd ⟨alo, ahi⟩ (iadd2 ⟨blo, bhi⟩)) (iadd iv1 (isq ⟨blo, bhi⟩)))) := by
    convert memIv_iadd2 (memIv_isub (memIv_iadd ha (memIv_iadd2 hb)) (memIv_iadd memIv_iv1 (memIv_isq hb))) using 1; ring
  have hc4b : memIv (4 * b - b ^ 2) (isub (iadd2 (iadd2 ⟨blo, bhi⟩)) (isq ⟨blo, bhi⟩)) := by
    convert memIv_isub (memIv_iadd2 (memIv_iadd2 hb)) (memIv_isq hb) using 1; ring
  exact
    { ha := ha, hb := hb, hc := hc, homa := homa, hnoma := hnoma
      homa_a := homa_a, homa_b := homa_b, homa_c := homa_c
      hnoma_a := by convert memIv_ineg homa_a using 1; ring
      hnoma_b := by convert memIv_ineg homa_b using 1; ring
      hnoma_c := by convert memIv_ineg homa_c using 1; ring
      hna := memIv_ineg ha, hnb := memIv_ineg hb, hnc := memIv_ineg hc
      hw2_03 := hw2_03, hw2_12 := hw2_12, hw2_4 := hw2_4, hw2_c := hw2_c
      hp03_a := memIv_imul hw2_03 ha, hp03_b := memIv_imul hw2_03 hb, hp03_c := memIv_imul hw2_03 hc
      hp12_a := memIv_imul hw2_12 ha, hp12_b := memIv_imul hw2_12 hb, hp12_c := memIv_imul hw2_12 hc
      hp4_a := memIv_imul hw2_4 ha, hp4_b := memIv_imul hw2_4 hb, hp4_c := memIv_imul hw2_4 hc
      ha4ma := ha4ma, hc4b := hc4b, hc2b := memIv_isub memIv_iv2 hb }

private lemma stepPre_sound {a b t1 t2 r0 r1 r2 wtR : ℝ}
    {acc : Iv × Iv × Iv} {wt pa pb pc : Iv} {v : Nat}
    (h0 : memIv r0 acc.1) (h1 : memIv r1 acc.2.1) (h2 : memIv r2 acc.2.2)
    (hwt : memIv wtR wt) (hpa : memIv (wtR * a) pa) (hpb : memIv (wtR * b) pb)
    (hpc : memIv (wtR * (a - 1) ^ 2) pc) :
    ∃ r0' r1' r2' : ℝ,
      memIv r0' (stepPre acc wt pa pb pc v).1 ∧
      memIv r1' (stepPre acc wt pa pb pc v).2.1 ∧
      memIv r2' (stepPre acc wt pa pb pc v).2.2 ∧
      (r0' * t1 + r1' * t2 + r2' = r0 * t1 + r1 * t2 + r2 + wtR * evalVal a b t1 t2 v) ∧
      (v ≠ 3 → r0' = r0) ∧ (v ≠ 4 → v < 5 → r1' = r1) := by
  match v with
  | 0 => exact ⟨r0, r1, r2 + wtR * a, h0, h1, memIv_iadd h2 hpa, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 1 => exact ⟨r0, r1, r2 + wtR * b, h0, h1, memIv_iadd h2 hpb, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 2 => exact ⟨r0, r1, r2 + wtR * (a - 1) ^ 2, h0, h1, memIv_iadd h2 hpc, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 3 => exact ⟨r0 + wtR, r1, r2, memIv_iadd h0 hwt, h1, h2, by simp [evalVal]; ring, fun h => absurd rfl h, fun _ _ => rfl⟩
  | k + 4 =>
    refine ⟨r0, r1 + wtR, r2, h0, memIv_iadd h1 hwt, h2, by simp [evalVal]; ring, fun _ => rfl, fun h4 h5 => by omega⟩

private lemma getDs_sound {a b t1 t2 : ℝ} {ctx : PlainCtx} {It1 It2 : Iv}
    (hctx : PlainCtxOk a b ctx) (ht1 : memIv t1 It1) (ht2 : memIv t2 It2) (v : Nat) :
    memIv (evalVal a b t1 t2 v) (getDs ctx It1 It2 v) := by
  match v with
  | 0 => exact hctx.ha
  | 1 => exact hctx.hb
  | 2 => exact hctx.hc
  | 3 => exact ht1
  | _ + 4 => exact ht2

private lemma evalPlainW_sound {a b t1 t2 : ℝ} {ctx : PlainCtx} {w : Word}
    (hctx : PlainCtxOk a b ctx) (hw : ValidWord a b t1 t2 w) :
    ∃ r : Iv × Iv, evalPlainW ctx w = some r ∧ memIv t1 r.1 ∧ memIv t2 r.2 := by
  have ht1_01 : memIv t1 iv01 := memIv_iv01 hw.ht0 (le_trans hw.ht12 hw.ht1)
  have ht2_01 : memIv t2 iv01 := memIv_iv01 (le_trans hw.ht0 hw.ht12) hw.ht1
  -- Lin1 stepPre chain
  have h1a := stepPre_sound (acc := (iv0, iv0, iv0)) (t1 := t1) (t2 := t2) (v := w.w0) memIv_iv0 memIv_iv0 memIv_iv0
    (memIv_ineg memIv_iv1) (by convert hctx.hna using 1; ring)
    (by convert hctx.hnb using 1; ring) (by convert hctx.hnc using 1; ring)
  rcases h1a with ⟨a0, b0, c0, ha0, hb0, hc0, heq0, hn30, hn40⟩
  have h1b := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w1) ha0 hb0 hc0
    hctx.hnoma hctx.hnoma_a hctx.hnoma_b hctx.hnoma_c
  rcases h1b with ⟨a1, b1, c1, ha1, hb1, hc1, heq1, hn31, hn41⟩
  have h1c := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w2) ha1 hb1 hc1
    hctx.homa hctx.homa_a hctx.homa_b hctx.homa_c
  rcases h1c with ⟨a2, b2, c2, ha2, hb2, hc2, heq2, hn32, hn42⟩
  have h1d := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w3) ha2 hb2 hc2
    memIv_iv1 (by convert hctx.ha using 1; ring) (by convert hctx.hb using 1; ring)
    (by convert hctx.hc using 1; ring)
  rcases h1d with ⟨x1, y1, z1, hx1, hy1, hz1, heq1_all, hn33, hn43⟩
  have hLin1_eq : x1 * t1 + y1 * t2 + z1 = 0 := by
    have h0 := hw.hLin1; linear_combination heq1_all + heq2 + heq1 + heq0 + h0
  -- Lin2 stepPre chain
  have h2a := stepPre_sound (acc := (iv0, iv0, ctx.w2_c)) (t1 := t1) (t2 := t2) (v := w.w0) memIv_iv0 memIv_iv0 hctx.hw2_c
    hctx.hw2_03 hctx.hp03_a hctx.hp03_b hctx.hp03_c
  rcases h2a with ⟨p0, q0, r0, hp0, hq0, hr0, h2eq0, h2n30, h2n40⟩
  have h2b := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w1) hp0 hq0 hr0
    hctx.hw2_12 hctx.hp12_a hctx.hp12_b hctx.hp12_c
  rcases h2b with ⟨p1, q1, r1, hp1, hq1, hr1, h2eq1, h2n31, h2n41⟩
  have h2c := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w2) hp1 hq1 hr1
    hctx.hw2_12 hctx.hp12_a hctx.hp12_b hctx.hp12_c
  rcases h2c with ⟨p2, q2, r2, hp2, hq2, hr2, h2eq2, h2n32, h2n42⟩
  have h2d := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w3) hp2 hq2 hr2
    hctx.hw2_03 hctx.hp03_a hctx.hp03_b hctx.hp03_c
  rcases h2d with ⟨p3, q3, r3, hp3, hq3, hr3, h2eq3, h2n33, h2n43⟩
  have h2e := stepPre_sound (t1 := t1) (t2 := t2) (v := w.w4) hp3 hq3 hr3
    hctx.hw2_4 hctx.hp4_a hctx.hp4_b hctx.hp4_c
  rcases h2e with ⟨x2, y2, z2, hx2, hy2, hz2, h2eq_all, h2n34, h2n44⟩
  have hLin2_eq : x2 * t1 + y2 * t2 + z2 = 0 := by
    have h0 := hw.hLin2; linear_combination h2eq_all + h2eq3 + h2eq2 + h2eq1 + h2eq0 + h0
  -- Helper for post
  have hpost : ∀ (It1 It2 : Iv), memIv t1 It1 → memIv t2 It2 →
      let d0 := getDs ctx It1 It2 w.w0
      let d1 := getDs ctx It1 It2 w.w1
      let d2 := getDs ctx It1 It2 w.w2
      let d3 := getDs ctx It1 It2 w.w3
      let d4 := getDs ctx It1 It2 w.w4
      let lhs := isq (isub (isub (iadd d0 d3) (iadd d1 d2)) ctx.Ia)
      let rhs := imul ctx.a4ma (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))
      has0 (isub lhs rhs) = true ∧
      has0 (igram014 ctx.c4b ctx.c2b d0 d1 d4) = true ∧
      has0 (igram014 ctx.c4b ctx.c2b d3 d2 d4) = true := by
    intro It1 It2 hIt1 hIt2
    have hd0 := getDs_sound hctx hIt1 hIt2 w.w0
    have hd1 := getDs_sound hctx hIt1 hIt2 w.w1
    have hd2 := getDs_sound hctx hIt1 hIt2 w.w2
    have hd3 := getDs_sound hctx hIt1 hIt2 w.w3
    have hd4 := getDs_sound hctx hIt1 hIt2 w.w4
    refine ⟨memIv_has0 ?_, memIv_has0 ?_, memIv_has0 ?_⟩
    · have hl := memIv_isq (memIv_isub (memIv_isub (memIv_iadd hd0 hd3) (memIv_iadd hd1 hd2)) hctx.ha)
      have hr := memIv_imul hctx.ha4ma (memIv_isub (memIv_isub (memIv_iadd2 (memIv_iadd hd1 hd2)) memIv_iv1) (memIv_isq (memIv_isub hd1 hd2)))
      have hdiff := memIv_isub hl hr
      have hzero : (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3 - (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2) - a) ^ 2
          - a * (4 - a) * (2 * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2) - 1
            - (evalVal a b t1 t2 w.w1 - evalVal a b t1 t2 w.w2) ^ 2) = 0 := by
        linear_combination hw.hQuad3
      rw [hzero] at hdiff; exact hdiff
    · have hg := memIv_igram014 hctx.hc4b hctx.hc2b hd0 hd1 hd4
      rw [hw.hE014] at hg; exact hg
    · have hg := memIv_igram014 hctx.hc4b hctx.hc2b hd3 hd2 hd4
      rw [hw.hE324] at hg; exact hg
  -- Now walk through the 4 branches of evalPlainW cleanly by abstracting c1, c2!
  unfold evalPlainW
  simp only [forceIv_eq]
  set u1 := (w.w0 == 3 || w.w1 == 3 || w.w2 == 3 || w.w3 == 3 || w.w4 == 3)
  set u2 := (w.w0 == 4 || w.w1 == 4 || w.w2 == 4 || w.w3 == 4 || w.w4 == 4)
  have hnu1 : u1 = false → x1 = 0 ∧ x2 = 0 := by
    intro h; dsimp [u1] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by rw [hn33 h.1.2, hn32 h.1.1.2, hn31 h.1.1.1.2, hn30 h.1.1.1.1],
           by rw [h2n34 h.2, h2n33 h.1.2, h2n32 h.1.1.2, h2n31 h.1.1.1.2, h2n30 h.1.1.1.1]⟩
  have hnu2 : u2 = false → y1 = 0 ∧ y2 = 0 := by
    intro h; dsimp [u2] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by rw [hn43 h.1.2 hw.hw3, hn42 h.1.1.2 hw.hw2, hn41 h.1.1.1.2 hw.hw1, hn40 h.1.1.1.1 hw.hw0],
           by rw [h2n44 h.2 hw.hw4, h2n43 h.1.2 hw.hw3, h2n42 h.1.1.2 hw.hw2, h2n41 h.1.1.1.2 hw.hw1, h2n40 h.1.1.1.1 hw.hw0]⟩
  generalize hc1_def : stepPre (stepPre (stepPre (stepPre (iv0, iv0, iv0) (ineg iv1) ctx.na ctx.nb ctx.nc w.w0) ctx.noma ctx.noma_a ctx.noma_b ctx.noma_c w.w1) ctx.oma ctx.oma_a ctx.oma_b ctx.oma_c w.w2) iv1 ctx.Ia ctx.Ib ctx.Ic w.w3 = c1 at hx1 hy1 hz1 ⊢
  generalize hc2_def : stepPre (stepPre (stepPre (stepPre (stepPre (iv0, iv0, ctx.w2_c) ctx.w2_03 ctx.p03_a ctx.p03_b ctx.p03_c w.w0) ctx.w2_12 ctx.p12_a ctx.p12_b ctx.p12_c w.w1) ctx.w2_12 ctx.p12_a ctx.p12_b ctx.p12_c w.w2) ctx.w2_03 ctx.p03_a ctx.p03_b ctx.p03_c w.w3) ctx.w2_4 ctx.p4_a ctx.p4_b ctx.p4_c w.w4 = c2 at hx2 hy2 hz2 ⊢
  clear hc1_def hc2_def
  by_cases hu1 : u1 = true <;> by_cases hu2 : u2 = true
  · simp only [hu1, hu2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hdet := memIv_isub (memIv_imul hx1 hy2) (memIv_imul hy1 hx2)
    have hN1 := memIv_isub (memIv_imul hy1 hz2) (memIv_imul hy2 hz1)
    have hN2 := memIv_isub (memIv_imul hx2 hz1) (memIv_imul hx1 hz2)
    have hC1 : (x1 * y2 - y1 * x2) * t1 = y1 * z2 - y2 * z1 := by
      linear_combination y2 * hLin1_eq - y1 * hLin2_eq
    have hC2 : (x1 * y2 - y1 * x2) * t2 = x2 * z1 - x1 * z2 := by
      linear_combination -x2 * hLin1_eq + x1 * hLin2_eq
    cases hdet0 : has0 (isub (imul c1.1 c2.2.1) (imul c1.2.1 c2.1))
    · simp only [Bool.not_false, ↓reduceIte]
      have hdet_ne : x1 * y2 - y1 * x2 ≠ 0 := fun h0 => by
        rw [h0] at hdet; exact Bool.noConfusion (hdet0.symm.trans (memIv_has0 hdet))
      have ht1_eq : t1 = (y1 * z2 - y2 * z1) / (x1 * y2 - y1 * x2) := (eq_div_iff hdet_ne).mpr (by linarith)
      have ht2_eq : t2 = (x2 * z1 - x1 * z2) / (x1 * y2 - y1 * x2) := (eq_div_iff hdet_ne).mpr (by linarith)
      have hd1 := memIv_idiv hN1 hdet hdet0
      rw [← ht1_eq] at hd1
      have hd2 := memIv_idiv hN2 hdet hdet0
      rw [← ht2_eq] at hd2
      obtain ⟨It1, hIt1_eq, hIt1⟩ := memIv_inter ht1_01 hd1
      obtain ⟨It2, hIt2_eq, hIt2⟩ := memIv_inter ht2_01 hd2
      rw [hIt1_eq, hIt2_eq]; dsimp only
      have hnotlt : ilt It2.hi It1.lo = false := by
        cases h : ilt It2.hi It1.lo
        · rfl
        · rw [ilt_iff] at h; unfold memIv at hIt1 hIt2
          have hltR : (It2.hi : ℝ) < (It1.lo : ℝ) := by exact_mod_cast h
          nlinarith only [hw.ht12, S_pos_R, hIt1.1, hIt2.2, hltR]
      rw [hnotlt, if_neg (by decide : false ≠ true)]
      have hIt1' : memIv t1 ⟨It1.lo, imin It1.hi It2.hi⟩ := by
        unfold memIv at hIt1 hIt2 ⊢; dsimp only; rw [imin_eq, Int.cast_min]
        exact ⟨hIt1.1, le_min hIt1.2 (by nlinarith only [hw.ht12, S_pos_R, hIt2.2])⟩
      have hIt2' : memIv t2 ⟨imax It2.lo It1.lo, It2.hi⟩ := by
        unfold memIv at hIt1 hIt2 ⊢; dsimp only; rw [imax_eq, Int.cast_max]
        exact ⟨max_le hIt2.1 (by nlinarith only [hw.ht12, S_pos_R, hIt1.1]), hIt2.2⟩
      obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1' hIt2'
      simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hIt1', hIt2'⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hM1 := memIv_imul hdet ht1_01; rw [hC1] at hM1
      have hM2 := memIv_imul hdet ht2_01; rw [hC2] at hM2
      obtain ⟨_, hI1, _⟩ := memIv_inter hN1 hM1
      obtain ⟨_, hI2, _⟩ := memIv_inter hN2 hM2
      rw [hI1, hI2]; dsimp only
      have hnotlt : ilt iv01.hi iv01.lo = false := by decide
      rw [hnotlt, if_neg (by decide : false ≠ true)]
      have hIt1' : memIv t1 ⟨iv01.lo, imin iv01.hi iv01.hi⟩ := by rw [imin_eq, min_self]; exact ht1_01
      have hIt2' : memIv t2 ⟨imax iv01.lo iv01.lo, iv01.hi⟩ := by rw [imax_eq, max_self]; exact ht2_01
      obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1' hIt2'
      simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hIt1', hIt2'⟩
  · have hu2f : u2 = false := Bool.eq_false_iff.mpr hu2
    obtain ⟨hy1z, hy2z⟩ := hnu2 hu2f
    have hL1 : x1 * t1 + z1 = 0 := by rw [hy1z, zero_mul, add_zero] at hLin1_eq; exact hLin1_eq
    have hL2 : x2 * t1 + z2 = 0 := by rw [hy2z, zero_mul, add_zero] at hLin2_eq; exact hLin2_eq
    simp only [hu1, hu2f, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    have hstep1 : ∃ It1, (if !has0 c1.1 then inter iv01 (idiv (ineg c1.2.2) c1.1) else some iv01) = some It1 ∧ memIv t1 It1 := by
      cases hc10 : has0 c1.1
      · simp only [Bool.not_false, ↓reduceIte]
        have hx1_ne : x1 ≠ 0 := fun h0 => by
          rw [h0] at hx1; exact Bool.noConfusion (hc10.symm.trans (memIv_has0 hx1))
        have ht1_eq : t1 = (-z1) / x1 := (eq_div_iff hx1_ne).mpr (by linarith)
        have hd := memIv_idiv (memIv_ineg hz1) hx1 hc10
        rw [← ht1_eq] at hd
        exact memIv_inter ht1_01 hd
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨iv01, rfl, ht1_01⟩
    obtain ⟨It1, hIt1_eq, hIt1⟩ := hstep1
    rw [hIt1_eq]; dsimp only
    have hchk1 : has0 (iadd (imul c1.1 It1) c1.2.2) = true := by
      have hm := memIv_iadd (memIv_imul hx1 hIt1) hz1; rw [hL1] at hm; exact memIv_has0 hm
    rw [hchk1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hstep2 : ∃ It1', (if !has0 c2.1 then inter It1 (idiv (ineg c2.2.2) c2.1) else some It1) = some It1' ∧ memIv t1 It1' := by
      cases hc20 : has0 c2.1
      · simp only [Bool.not_false, ↓reduceIte]
        have hx2_ne : x2 ≠ 0 := fun h0 => by
          rw [h0] at hx2; exact Bool.noConfusion (hc20.symm.trans (memIv_has0 hx2))
        have ht1_eq : t1 = (-z2) / x2 := (eq_div_iff hx2_ne).mpr (by linarith)
        have hd := memIv_idiv (memIv_ineg hz2) hx2 hc20
        rw [← ht1_eq] at hd
        exact memIv_inter hIt1 hd
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨It1, rfl, hIt1⟩
    obtain ⟨It1', hIt1'_eq, hIt1'⟩ := hstep2
    rw [hIt1'_eq]; dsimp only
    have hchk1' : has0 (iadd (imul c1.1 It1') c1.2.2) = true := by
      have hm := memIv_iadd (memIv_imul hx1 hIt1') hz1; rw [hL1] at hm; exact memIv_has0 hm
    have hchk2' : has0 (iadd (imul c2.1 It1') c2.2.2) = true := by
      have hm := memIv_iadd (memIv_imul hx2 hIt1') hz2; rw [hL2] at hm; exact memIv_has0 hm
    rw [hchk1', hchk2']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hIt2' : memIv t2 ⟨It1'.lo, S⟩ := by
      unfold memIv at hIt1' ⊢; dsimp only
      exact ⟨by nlinarith only [hw.ht12, S_pos_R, hIt1'.1], by nlinarith only [hw.ht1, S_pos_R]⟩
    obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1' hIt2'
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hIt1', hIt2'⟩
  · have hu1f : u1 = false := Bool.eq_false_iff.mpr hu1
    obtain ⟨hx1z, hx2z⟩ := hnu1 hu1f
    have hL1 : y1 * t2 + z1 = 0 := by rw [hx1z, zero_mul, zero_add] at hLin1_eq; exact hLin1_eq
    have hL2 : y2 * t2 + z2 = 0 := by rw [hx2z, zero_mul, zero_add] at hLin2_eq; exact hLin2_eq
    simp only [hu1f, hu2, Bool.not_false, Bool.not_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hstep1 : ∃ It2, (if !has0 c1.2.1 then inter iv01 (idiv (ineg c1.2.2) c1.2.1) else some iv01) = some It2 ∧ memIv t2 It2 := by
      cases hc11 : has0 c1.2.1
      · simp only [Bool.not_false, ↓reduceIte]
        have hy1_ne : y1 ≠ 0 := fun h0 => by
          rw [h0] at hy1; exact Bool.noConfusion (hc11.symm.trans (memIv_has0 hy1))
        have ht2_eq : t2 = (-z1) / y1 := (eq_div_iff hy1_ne).mpr (by linarith)
        have hd := memIv_idiv (memIv_ineg hz1) hy1 hc11
        rw [← ht2_eq] at hd
        exact memIv_inter ht2_01 hd
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨iv01, rfl, ht2_01⟩
    obtain ⟨It2, hIt2_eq, hIt2⟩ := hstep1
    rw [hIt2_eq]; dsimp only
    have hchk1 : has0 (iadd (imul c1.2.1 It2) c1.2.2) = true := by
      have hm := memIv_iadd (memIv_imul hy1 hIt2) hz1; rw [hL1] at hm; exact memIv_has0 hm
    rw [hchk1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hstep2 : ∃ It2', (if !has0 c2.2.1 then inter It2 (idiv (ineg c2.2.2) c2.2.1) else some It2) = some It2' ∧ memIv t2 It2' := by
      cases hc21 : has0 c2.2.1
      · simp only [Bool.not_false, ↓reduceIte]
        have hy2_ne : y2 ≠ 0 := fun h0 => by
          rw [h0] at hy2; exact Bool.noConfusion (hc21.symm.trans (memIv_has0 hy2))
        have ht2_eq : t2 = (-z2) / y2 := (eq_div_iff hy2_ne).mpr (by linarith)
        have hd := memIv_idiv (memIv_ineg hz2) hy2 hc21
        rw [← ht2_eq] at hd
        exact memIv_inter hIt2 hd
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨It2, rfl, hIt2⟩
    obtain ⟨It2', hIt2'_eq, hIt2'⟩ := hstep2
    rw [hIt2'_eq]; dsimp only
    have hchk1' : has0 (iadd (imul c1.2.1 It2') c1.2.2) = true := by
      have hm := memIv_iadd (memIv_imul hy1 hIt2') hz1; rw [hL1] at hm; exact memIv_has0 hm
    have hchk2' : has0 (iadd (imul c2.2.1 It2') c2.2.2) = true := by
      have hm := memIv_iadd (memIv_imul hy2 hIt2') hz2; rw [hL2] at hm; exact memIv_has0 hm
    rw [hchk1', hchk2']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hIt1' : memIv t1 ⟨0, It2'.hi⟩ := by
      unfold memIv at hIt2' ⊢; dsimp only; simp only [Int.cast_zero]
      exact ⟨by nlinarith only [hw.ht0, S_pos_R], by nlinarith only [hw.ht12, S_pos_R, hIt2'.2]⟩
    obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1' hIt2'
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hIt1', hIt2'⟩
  · have hu1f : u1 = false := Bool.eq_false_iff.mpr hu1
    have hu2f : u2 = false := Bool.eq_false_iff.mpr hu2
    obtain ⟨hx1z, hx2z⟩ := hnu1 hu1f
    obtain ⟨hy1z, hy2z⟩ := hnu2 hu2f
    have hz1z : z1 = 0 := by rw [hx1z, hy1z] at hLin1_eq; linarith
    have hz2z : z2 = 0 := by rw [hx2z, hy2z] at hLin2_eq; linarith
    simp only [hu1f, hu2f, Bool.not_false, Bool.and_true, ↓reduceIte]
    rw [hz1z] at hz1; rw [hz2z] at hz2
    rw [memIv_has0 hz1, memIv_has0 hz2]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hq, he1, he2⟩ := hpost iv01 iv01 ht1_01 ht2_01
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ht1_01, ht2_01⟩

private lemma foldr_survs_mem {f : Word → Option (Iv × Iv)} {cands : List Word}
    {w : Word} {r : Iv × Iv} (hw : w ∈ cands) (hf : f w = some r) :
    (w, r) ∈ cands.foldr (fun u acc => match f u with | none => acc | some s => (u, s) :: (wrev u, s) :: acc) [] ∧
    (wrev w, r) ∈ cands.foldr (fun u acc => match f u with | none => acc | some s => (u, s) :: (wrev u, s) :: acc) [] := by
  induction cands with
  | nil => simp at hw
  | cons u us ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | hmem
    · rw [hf]; simp
    · obtain ⟨h1, h2⟩ := ih hmem
      cases f u <;> simp [h1, h2]

inductive PlainTree where
  | leaf (cols : List Nat)
  | split (mid bmid : Int) (left right : PlainTree)
  | prune (mid bmid : Int) (left right : PlainTree)

def checkPlainTree : PlainTree → Int → Int → Int → Int → List Word → Bool
  | .leaf cols, alo, ahi, blo, bhi, cands =>
    mkPlainCtx alo ahi blo bhi fun ctx =>
      forceList (cands.foldr (fun w acc =>
        match evalPlainW ctx w with
        | none => acc
        | some r => (w, r) :: (wrev w, r) :: acc) []) fun survs =>
      checkColorAux survs cols
  | .split mid bmid l r, alo, ahi, blo, bhi, cands =>
    ile 0 mid && ile mid S &&
    ile 0 bmid && ile (Int.add bmid 1) S &&
    ile 0 (P_sign mid bmid) && ile (P_sign mid (Int.add bmid 1)) 0 &&
    checkPlainTree l alo mid bmid bhi cands &&
    checkPlainTree r mid ahi blo (Int.add bmid 1) cands
  | .prune mid bmid l r, alo, ahi, blo, bhi, cands =>
    ile 0 mid && ile mid S &&
    ile 0 bmid && ile (Int.add bmid 1) S &&
    ile 0 (P_sign mid bmid) && ile (P_sign mid (Int.add bmid 1)) 0 &&
    mkPlainCtx alo ahi blo bhi fun ctx =>
      forceList (cands.filter (fun w => (evalPlainW ctx w).isSome)) fun cands' =>
      checkPlainTree l alo mid bmid bhi cands' &&
      checkPlainTree r mid ahi blo (Int.add bmid 1) cands'

private lemma mkPlainCtx_eq {α : Type} (alo ahi blo bhi : Int) (k : PlainCtx → α) :
    mkPlainCtx alo ahi blo bhi k = k (mkPlainCtx alo ahi blo bhi id) := by
  unfold mkPlainCtx; simp only [forceIv_eq, id_eq]

private lemma checkPlainTree_sound {S_off : Finset ℝ²} {a b t1 t2 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (ht12 : t1 ≤ t2) {wordOf : ℝ² → Word}
    (hvalid : ∀ x ∈ S_off, ValidWord a b t1 t2 (wordOf x))
    (hcompat : ∀ x ∈ S_off, ∀ y ∈ S_off, x ≠ y → wordsCompat (wordOf x) (wordOf y) = true) :
    ∀ (t : PlainTree) (alo ahi blo bhi : Int) (cands : List Word),
      checkPlainTree t alo ahi blo bhi cands = true →
      memIv a ⟨alo, ahi⟩ → memIv b ⟨blo, bhi⟩ →
      (∀ x ∈ S_off, wordOf x ∈ cands ∨ wrev (wordOf x) ∈ cands) →
      S_off.card ≤ 7 := by
  intro t
  induction t with
  | leaf cols =>
    intro alo ahi blo bhi cands hok ha hb hcands
    unfold checkPlainTree at hok
    rw [mkPlainCtx_eq] at hok
    simp only [forceList_eq] at hok
    have hctx := mkPlainCtx_ok ha hb
    apply card_le_seven_of_coloring ht12 hcompat hok
    intro x hx
    rcases hcands x hx with hmem | hmem
    · obtain ⟨r, hr, ht1, ht2⟩ := evalPlainW_sound hctx (hvalid x hx)
      have hmin := (foldr_survs_mem hmem hr).1
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmin
      exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact ht1, by rw [heq]; exact ht2⟩
    · obtain ⟨r, hr, ht1, ht2⟩ := evalPlainW_sound hctx (hvalid x hx).rev
      have hmin := (foldr_survs_mem hmem hr).2
      rw [wrev_wrev] at hmin
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmin
      exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact ht1, by rw [heq]; exact ht2⟩
  | split mid bmid l r ihl ihr =>
    intro alo ahi blo bhi cands hok ha hb hcands
    unfold checkPlainTree at hok
    simp only [Bool.and_eq_true, ile_iff, int_add_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hmid0, hmid1⟩, hb0'⟩, hb1'⟩, hP1⟩, hP2⟩, hokL⟩, hokR⟩ := hok
    by_cases hle : a * (S : ℝ) ≤ (mid : ℝ)
    · have hbl : (bmid : ℝ) ≤ b * (S : ℝ) :=
        curve_blo_le ha0 ha1 hb0 hb1 hrel hle hmid1 hb0' (by omega) hP1
      exact ihl alo mid bmid bhi cands hokL ⟨ha.1, hle⟩ ⟨hbl, hb.2⟩ hcands
    · have hge : (mid : ℝ) ≤ a * (S : ℝ) := le_of_not_ge hle
      have hbh : b * (S : ℝ) ≤ ((bmid + 1 : Int) : ℝ) :=
        curve_le_bhi ha0 ha1 hb0 hb1 hrel hge hmid0 (by omega) hb1' hP2
      exact ihr mid ahi blo (bmid + 1) cands hokR ⟨hge, ha.2⟩ ⟨hb.1, hbh⟩ hcands
  | prune mid bmid l r ihl ihr =>
    intro alo ahi blo bhi cands hok ha hb hcands
    unfold checkPlainTree at hok
    rw [mkPlainCtx_eq] at hok
    simp only [forceList_eq, Bool.and_eq_true, ile_iff, int_add_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hmid0, hmid1⟩, hb0'⟩, hb1'⟩, hP1⟩, hP2⟩, hokL, hokR⟩ := hok
    have hctx := mkPlainCtx_ok ha hb
    have hcands' : ∀ x ∈ S_off,
        wordOf x ∈ cands.filter (fun w => (evalPlainW (mkPlainCtx alo ahi blo bhi id) w).isSome) ∨
        wrev (wordOf x) ∈ cands.filter (fun w => (evalPlainW (mkPlainCtx alo ahi blo bhi id) w).isSome) := by
      intro x hx
      rcases hcands x hx with hmem | hmem
      · left; rw [List.mem_filter]
        obtain ⟨r, hr, _, _⟩ := evalPlainW_sound hctx (hvalid x hx)
        exact ⟨hmem, by rw [hr]; rfl⟩
      · right; rw [List.mem_filter]
        obtain ⟨r, hr, _, _⟩ := evalPlainW_sound hctx (hvalid x hx).rev
        exact ⟨hmem, by rw [hr]; rfl⟩
    by_cases hle : a * (S : ℝ) ≤ (mid : ℝ)
    · have hbl : (bmid : ℝ) ≤ b * (S : ℝ) :=
        curve_blo_le ha0 ha1 hb0 hb1 hrel hle hmid1 hb0' (by omega) hP1
      exact ihl alo mid bmid bhi _ hokL ⟨ha.1, hle⟩ ⟨hbl, hb.2⟩ hcands'
    · have hge : (mid : ℝ) ≤ a * (S : ℝ) := le_of_not_ge hle
      have hbh : b * (S : ℝ) ≤ ((bmid + 1 : Int) : ℝ) :=
        curve_le_bhi ha0 ha1 hb0 hb1 hrel hge hmid0 (by omega) hb1' hP2
      exact ihr mid ahi blo (bmid + 1) _ hokR ⟨hge, ha.2⟩ ⟨hb.1, hbh⟩ hcands'

end OMA.E1082SymPent

namespace OMA.E1082SymPent

/- ### Part 6: USplit (regular pentagon blow-up) and soundness -/

structure USplit where
  r0 : Int
  r1 : Int
  rem : Iv

def forceUS {α : Type} (x : USplit) (k : USplit → α) : α :=
  match x with
  | ⟨r0, r1, rem⟩ => forceInt r0 fun r0' => forceInt r1 fun r1' => forceIv rem fun rem' => k ⟨r0', r1', rem'⟩

@[simp] private lemma forceUS_eq {α : Type} (x : USplit) (k : USplit → α) : forceUS x k = k x := by
  cases x; simp [forceUS]

def U0 : USplit := ⟨0, 0, iv0⟩
def U1 : USplit := ⟨1, 0, iv0⟩
def U2 : USplit := ⟨2, 0, iv0⟩
def U3 : USplit := ⟨3, 0, iv0⟩
def U4 : USplit := ⟨4, 0, iv0⟩

def uToIv (Ia Iu : Iv) (x : USplit) : Iv :=
  iadd (iadd (ic x.r0) (imul (ic x.r1) Ia)) (imul Iu x.rem)

def uadd (x y : USplit) : USplit := ⟨Int.add x.r0 y.r0, Int.add x.r1 y.r1, iadd x.rem y.rem⟩
def usub (x y : USplit) : USplit := ⟨Int.sub x.r0 y.r0, Int.sub x.r1 y.r1, isub x.rem y.rem⟩
def uneg (x : USplit) : USplit := ⟨Int.neg x.r0, Int.neg x.r1, ineg x.rem⟩

def umul (Ia Iu : Iv) (x y : USplit) : USplit :=
  let r0 := Int.sub (Int.mul x.r0 y.r0) (Int.mul x.r1 y.r1)
  let r1 := Int.add (Int.add (Int.mul x.r0 y.r1) (Int.mul x.r1 y.r0)) (Int.mul 3 (Int.mul x.r1 y.r1))
  let xv := iadd (ic x.r0) (imul (ic x.r1) Ia)
  let yv := iadd (ic y.r0) (imul (ic y.r1) Ia)
  let rem := iadd (iadd (ic (Int.mul x.r1 y.r1)) (iadd (imul xv y.rem) (imul yv x.rem))) (imul Iu (imul x.rem y.rem))
  ⟨r0, r1, rem⟩

def uhas0 (Ia Iu : Iv) (x : USplit) : Bool :=
  if ieq x.r0 0 && ieq x.r1 0 then has0 x.rem else has0 (uToIv Ia Iu x)

private def memUS (a u : ℝ) (v : ℝ) (x : USplit) : Prop :=
  ∃ r : ℝ, v = (x.r0 : ℝ) + (x.r1 : ℝ) * a + u * r ∧ memIv r x.rem

private lemma memUS_U0 (a u : ℝ) : memUS a u 0 U0 := ⟨0, by simp [U0], memIv_iv0⟩
private lemma memUS_U1 (a u : ℝ) : memUS a u 1 U1 := ⟨0, by simp [U1], memIv_iv0⟩
private lemma memUS_U2 (a u : ℝ) : memUS a u 2 U2 := ⟨0, by simp [U2], memIv_iv0⟩
private lemma memUS_U3 (a u : ℝ) : memUS a u 3 U3 := ⟨0, by simp [U3], memIv_iv0⟩
private lemma memUS_U4 (a u : ℝ) : memUS a u 4 U4 := ⟨0, by simp [U4], memIv_iv0⟩

private lemma memUS_uadd {a u v1 v2 : ℝ} {x y : USplit}
    (hx : memUS a u v1 x) (hy : memUS a u v2 y) : memUS a u (v1 + v2) (uadd x y) := by
  rcases hx with ⟨r1, hr1, hm1⟩; rcases hy with ⟨r2, hr2, hm2⟩
  refine ⟨r1 + r2, ?_, memIv_iadd hm1 hm2⟩
  unfold uadd; simp only [int_add_eq, Int.cast_add]; linarith

private lemma memUS_usub {a u v1 v2 : ℝ} {x y : USplit}
    (hx : memUS a u v1 x) (hy : memUS a u v2 y) : memUS a u (v1 - v2) (usub x y) := by
  rcases hx with ⟨r1, hr1, hm1⟩; rcases hy with ⟨r2, hr2, hm2⟩
  refine ⟨r1 - r2, ?_, memIv_isub hm1 hm2⟩
  unfold usub; simp only [int_sub_eq, Int.cast_sub]; linarith

private lemma memUS_uneg {a u v : ℝ} {x : USplit}
    (hx : memUS a u v x) : memUS a u (-v) (uneg x) := by
  rcases hx with ⟨r, hr, hm⟩
  refine ⟨-r, ?_, memIv_ineg hm⟩
  unfold uneg; simp only [int_neg_eq, Int.cast_neg]; linarith

private lemma memUS_umul {a u v1 v2 : ℝ} {Ia Iu : Iv} {x y : USplit}
    (hu : u = a ^ 2 - 3 * a + 1) (ha : memIv a Ia) (hIu : memIv u Iu)
    (hx : memUS a u v1 x) (hy : memUS a u v2 y) :
    memUS a u (v1 * v2) (umul Ia Iu x y) := by
  rcases hx with ⟨r1, hr1, hm1⟩; rcases hy with ⟨r2, hr2, hm2⟩
  have hxv : memIv ((x.r0 : ℝ) + (x.r1 : ℝ) * a) (iadd (ic x.r0) (imul (ic x.r1) Ia)) :=
    memIv_iadd (memIv_ic x.r0) (memIv_imul (memIv_ic x.r1) ha)
  have hyv : memIv ((y.r0 : ℝ) + (y.r1 : ℝ) * a) (iadd (ic y.r0) (imul (ic y.r1) Ia)) :=
    memIv_iadd (memIv_ic y.r0) (memIv_imul (memIv_ic y.r1) ha)
  have h11 : memIv ((x.r1 : ℝ) * (y.r1 : ℝ)) (ic (Int.mul x.r1 y.r1)) := by
    convert memIv_ic (Int.mul x.r1 y.r1) using 1; simp
  have hrem := memIv_iadd
    (memIv_iadd h11
      (memIv_iadd (memIv_imul hxv hm2) (memIv_imul hyv hm1)))
    (memIv_imul hIu (memIv_imul hm1 hm2))
  refine ⟨(x.r1 : ℝ) * (y.r1 : ℝ) + (((x.r0 : ℝ) + (x.r1 : ℝ) * a) * r2 +
      ((y.r0 : ℝ) + (y.r1 : ℝ) * a) * r1) + u * (r1 * r2), ?_, hrem⟩
  unfold umul; dsimp only
  simp only [int_add_eq, int_sub_eq, int_mul_eq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [hr1, hr2]
  linear_combination -(x.r1 : ℝ) * (y.r1 : ℝ) * hu

private lemma memUS_toIv {a u v : ℝ} {Ia Iu : Iv} {x : USplit}
    (ha : memIv a Ia) (hIu : memIv u Iu) (hx : memUS a u v x) :
    memIv v (uToIv Ia Iu x) := by
  rcases hx with ⟨r, hr, hm⟩
  rw [hr]
  exact memIv_iadd (memIv_iadd (memIv_ic x.r0) (memIv_imul (memIv_ic x.r1) ha)) (memIv_imul hIu hm)

private lemma memUS_uhas0 {a u : ℝ} {Ia Iu : Iv} {x : USplit}
    (hu_ne : u ≠ 0) (ha : memIv a Ia) (hIu : memIv u Iu) (hx : memUS a u 0 x) :
    uhas0 Ia Iu x = true := by
  unfold uhas0
  split_ifs with h0
  · rw [Bool.and_eq_true, ieq_iff, ieq_iff] at h0
    rcases hx with ⟨r, hr, hm⟩
    rw [h0.1, h0.2] at hr
    simp only [Int.cast_zero, zero_mul, zero_add] at hr
    have hr0 : r = 0 := (mul_eq_zero.mp (by linarith : u * r = 0)).resolve_left hu_ne
    rw [hr0] at hm; exact memIv_has0 hm
  · exact memIv_has0 (memUS_toIv ha hIu hx)

structure RegCtx where
  Ia : Iv
  Ib : Iv
  Ic : Iv
  Iu : Iv
  a4ma : Iv
  c4b : Iv
  c2b : Iv
  w1_0 : USplit
  w1_1 : USplit
  w1_2 : USplit
  w1_3 : USplit
  p10_a : USplit
  p10_b : USplit
  p10_c : USplit
  p11_a : USplit
  p11_b : USplit
  p11_c : USplit
  p12_a : USplit
  p12_b : USplit
  p12_c : USplit
  p13_a : USplit
  p13_b : USplit
  p13_c : USplit
  w2_03 : USplit
  w2_12 : USplit
  w2_4 : USplit
  w2_c : USplit
  p203_a : USplit
  p203_b : USplit
  p203_c : USplit
  p212_a : USplit
  p212_b : USplit
  p212_c : USplit
  p24_a : USplit
  p24_b : USplit
  p24_c : USplit

def mkRegCtx {α : Type} (alo ahi blo bhi : Int) (k : RegCtx → α) : α :=
  let Ia : Iv := ⟨alo, ahi⟩
  let Ib : Iv := ⟨blo, bhi⟩
  forceIv (isq (isub iv1 Ia)) fun Ic =>
  forceIv ⟨Int.add (Int.sub (fdiv (Int.mul ahi ahi) S) (Int.mul 3 ahi)) S,
           Int.add (Int.sub (cdiv (Int.mul alo alo) S) (Int.mul 3 alo)) S⟩ fun Iu =>
  forceIv (idiv (iadd Ib iv1) (isub iv3 (iadd Ia Ib))) fun Iq =>
  forceIv (imul Ia (isub iv4 Ia)) fun a4ma =>
  forceIv (isub (iadd2 (iadd2 Ib)) (isq Ib)) fun c4b =>
  forceIv (isub iv2 Ib) fun c2b =>
  let Ua : USplit := ⟨0, 1, iv0⟩
  let Ub : USplit := ⟨0, 1, Iq⟩
  let Uc : USplit := ⟨0, 1, iv1⟩
  let oma := usub U1 Ua
  let w1_0 := uneg U1
  let w1_1 := uneg oma
  let w1_2 := oma
  let w1_3 := U1
  forceUS (umul Ia Iu w1_0 Ua) fun p10_a =>
  forceUS (umul Ia Iu w1_0 Ub) fun p10_b =>
  forceUS (umul Ia Iu w1_0 Uc) fun p10_c =>
  forceUS (umul Ia Iu w1_1 Ua) fun p11_a =>
  forceUS (umul Ia Iu w1_1 Ub) fun p11_b =>
  forceUS (umul Ia Iu w1_1 Uc) fun p11_c =>
  forceUS (umul Ia Iu w1_2 Ua) fun p12_a =>
  forceUS (umul Ia Iu w1_2 Ub) fun p12_b =>
  forceUS (umul Ia Iu w1_2 Uc) fun p12_c =>
  forceUS (umul Ia Iu w1_3 Ua) fun p13_a =>
  forceUS (umul Ia Iu w1_3 Ub) fun p13_b =>
  forceUS (umul Ia Iu w1_3 Uc) fun p13_c =>
  forceUS (uneg (usub (uadd Ua (umul Ia Iu U2 Ub)) U2)) fun w2_03 =>
  forceUS (uneg (uadd (usub U2 (umul Ia Iu U2 Ub)) (usub (umul Ia Iu U3 Ua) (umul Ia Iu Ua Ua)))) fun w2_12 =>
  forceUS (umul Ia Iu U2 (umul Ia Iu Ua (usub U4 Ua))) fun w2_4 =>
  forceUS (umul Ia Iu U2 (usub (uadd Ua (umul Ia Iu U2 Ub)) (uadd U1 (umul Ia Iu Ub Ub)))) fun w2_c =>
  forceUS (umul Ia Iu w2_03 Ua) fun p203_a =>
  forceUS (umul Ia Iu w2_03 Ub) fun p203_b =>
  forceUS (umul Ia Iu w2_03 Uc) fun p203_c =>
  forceUS (umul Ia Iu w2_12 Ua) fun p212_a =>
  forceUS (umul Ia Iu w2_12 Ub) fun p212_b =>
  forceUS (umul Ia Iu w2_12 Uc) fun p212_c =>
  forceUS (umul Ia Iu w2_4 Ua) fun p24_a =>
  forceUS (umul Ia Iu w2_4 Ub) fun p24_b =>
  forceUS (umul Ia Iu w2_4 Uc) fun p24_c =>
  k ⟨Ia, Ib, Ic, Iu, a4ma, c4b, c2b,
     w1_0, w1_1, w1_2, w1_3, p10_a, p10_b, p10_c, p11_a, p11_b, p11_c,
     p12_a, p12_b, p12_c, p13_a, p13_b, p13_c,
     w2_03, w2_12, w2_4, w2_c, p203_a, p203_b, p203_c, p212_a, p212_b, p212_c, p24_a, p24_b, p24_c⟩

private lemma mkRegCtx_eq {α : Type} (alo ahi blo bhi : Int) (k : RegCtx → α) :
    mkRegCtx alo ahi blo bhi k = k (mkRegCtx alo ahi blo bhi id) := by
  unfold mkRegCtx; simp only [forceIv_eq, forceUS_eq, id_eq]

def stepUS (acc : USplit × USplit × USplit) (wt pa pb pc : USplit) (v : Nat) : USplit × USplit × USplit :=
  match v with
  | 0 => (acc.1, acc.2.1, uadd acc.2.2 pa)
  | 1 => (acc.1, acc.2.1, uadd acc.2.2 pb)
  | 2 => (acc.1, acc.2.1, uadd acc.2.2 pc)
  | 3 => (uadd acc.1 wt, acc.2.1, acc.2.2)
  | _ => (acc.1, uadd acc.2.1 wt, acc.2.2)

def solveReg1 (Ia Iu : Iv) (cc cv : USplit) (cur : Iv) : Option Iv :=
  if ieq cc.r0 0 && ieq cc.r1 0 then
    if ieq cv.r0 0 && ieq cv.r1 0 then
      if !has0 cc.rem then inter cur (idiv (ineg cv.rem) cc.rem) else some cur
    else
      if !has0 (iadd (imul (uToIv Ia Iu cc) cur) (uToIv Ia Iu cv)) then none else some cur
  else
    forceIv (uToIv Ia Iu cc) fun ci =>
    if !has0 ci then inter cur (idiv (ineg (uToIv Ia Iu cv)) ci) else some cur

def getDsReg (ctx : RegCtx) (t1 t2 : Iv) (v : Nat) : Iv :=
  match v with
  | 0 => ctx.Ia
  | 1 => ctx.Ib
  | 2 => ctx.Ic
  | 3 => t1
  | _ => t2

def evalRegW (ctx : RegCtx) (w : Word) : Option (Iv × Iv) :=
  let u1 := w.w0 == 3 || w.w1 == 3 || w.w2 == 3 || w.w3 == 3 || w.w4 == 3
  let u2 := w.w0 == 4 || w.w1 == 4 || w.w2 == 4 || w.w3 == 4 || w.w4 == 4
  let c1 :=
    stepUS
      (stepUS
        (stepUS
          (stepUS (U0, U0, U0) ctx.w1_0 ctx.p10_a ctx.p10_b ctx.p10_c w.w0)
          ctx.w1_1 ctx.p11_a ctx.p11_b ctx.p11_c w.w1)
        ctx.w1_2 ctx.p12_a ctx.p12_b ctx.p12_c w.w2)
      ctx.w1_3 ctx.p13_a ctx.p13_b ctx.p13_c w.w3
  let c2 :=
    stepUS
      (stepUS
        (stepUS
          (stepUS
            (stepUS (U0, U0, ctx.w2_c) ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w0)
            ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w1)
          ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w2)
        ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w3)
      ctx.w2_4 ctx.p24_a ctx.p24_b ctx.p24_c w.w4
  forceUS c1.1 fun c1_0 =>
  forceUS c1.2.1 fun c1_1 =>
  forceUS c1.2.2 fun c1_2 =>
  forceUS c2.1 fun c2_0 =>
  forceUS c2.2.1 fun c2_1 =>
  forceUS c2.2.2 fun c2_2 =>
  let post (t1 t2 : Iv) : Option (Iv × Iv) :=
    forceIv t1 fun t1 =>
    forceIv t2 fun t2 =>
    let d0 := getDsReg ctx t1 t2 w.w0
    let d1 := getDsReg ctx t1 t2 w.w1
    let d2 := getDsReg ctx t1 t2 w.w2
    let d3 := getDsReg ctx t1 t2 w.w3
    let d4 := getDsReg ctx t1 t2 w.w4
    let lhs := isq (isub (isub (iadd d0 d3) (iadd d1 d2)) ctx.Ia)
    let rhs := imul ctx.a4ma (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))
    if !has0 (isub lhs rhs) then none
    else if !has0 (igram014 ctx.c4b ctx.c2b d0 d1 d4) then none
    else if !has0 (igram014 ctx.c4b ctx.c2b d3 d2 d4) then none
    else some (t1, t2)
  if !u1 && !u2 then
    if !uhas0 ctx.Ia ctx.Iu c1_2 || !uhas0 ctx.Ia ctx.Iu c2_2 then none
    else post iv01 iv01
  else if u1 && !u2 then
    match solveReg1 ctx.Ia ctx.Iu c1_0 c1_2 iv01 with
    | none => none
    | some t1a =>
      match solveReg1 ctx.Ia ctx.Iu c2_0 c2_2 t1a with
      | none => none
      | some t1 =>
        forceIv t1 fun t1 =>
        if !has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c1_0) t1) (uToIv ctx.Ia ctx.Iu c1_2)) then none
        else if !has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c2_0) t1) (uToIv ctx.Ia ctx.Iu c2_2)) then none
        else post t1 ⟨t1.lo, S⟩
  else if u2 && !u1 then
    match solveReg1 ctx.Ia ctx.Iu c1_1 c1_2 iv01 with
    | none => none
    | some t2a =>
      match solveReg1 ctx.Ia ctx.Iu c2_1 c2_2 t2a with
      | none => none
      | some t2 =>
        forceIv t2 fun t2 =>
        if !has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c1_1) t2) (uToIv ctx.Ia ctx.Iu c1_2)) then none
        else if !has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c2_1) t2) (uToIv ctx.Ia ctx.Iu c2_2)) then none
        else post ⟨0, t2.hi⟩ t2
  else
    forceUS (usub (umul ctx.Ia ctx.Iu c1_0 c2_1) (umul ctx.Ia ctx.Iu c1_1 c2_0)) fun det =>
    forceUS (usub (umul ctx.Ia ctx.Iu c1_1 c2_2) (umul ctx.Ia ctx.Iu c2_1 c1_2)) fun N1 =>
    forceUS (usub (umul ctx.Ia ctx.Iu c2_0 c1_2) (umul ctx.Ia ctx.Iu c1_0 c2_2)) fun N2 =>
    let pairO : Option (Iv × Iv) :=
      if ieq det.r0 0 && ieq det.r1 0 then
        let t1o :=
          if !(ieq N1.r0 0 && ieq N1.r1 0) then
            match inter (uToIv ctx.Ia ctx.Iu N1) (imul (uToIv ctx.Ia ctx.Iu det) iv01) with
            | none => none | some _ => some iv01
          else if !has0 det.rem then inter iv01 (idiv N1.rem det.rem)
          else some iv01
        let t2o :=
          if !(ieq N2.r0 0 && ieq N2.r1 0) then
            match inter (uToIv ctx.Ia ctx.Iu N2) (imul (uToIv ctx.Ia ctx.Iu det) iv01) with
            | none => none | some _ => some iv01
          else if !has0 det.rem then inter iv01 (idiv N2.rem det.rem)
          else some iv01
        match t1o, t2o with
        | some t1, some t2 => some (t1, t2)
        | _, _ => none
      else
        forceIv (uToIv ctx.Ia ctx.Iu det) fun di =>
        if !has0 di then
          match inter iv01 (idiv (uToIv ctx.Ia ctx.Iu N1) di), inter iv01 (idiv (uToIv ctx.Ia ctx.Iu N2) di) with
          | some t1, some t2 => some (t1, t2)
          | _, _ => none
        else
          match inter (uToIv ctx.Ia ctx.Iu N1) (imul di iv01), inter (uToIv ctx.Ia ctx.Iu N2) (imul di iv01) with
          | some _, some _ => some (iv01, iv01)
          | _, _ => none
    match pairO with
    | none => none
    | some (t1, t2) =>
      if ilt t2.hi t1.lo then none
      else post ⟨t1.lo, imin t1.hi t2.hi⟩ ⟨imax t2.lo t1.lo, t2.hi⟩

def checkRegIv (rp : List Word) (alo ahi blo bhi : Int) (cols : List Nat) : Bool :=
  ile 0 alo && ile ahi S && ile 0 blo && ile bhi S &&
  ilt 0 (isub iv3 (iadd ⟨alo, ahi⟩ ⟨blo, bhi⟩)).lo &&
  mkRegCtx alo ahi blo bhi fun ctx =>
    forceList (rp.foldr (fun w acc =>
      match evalRegW ctx w with
      | none => acc
      | some r => (w, r) :: (wrev w, r) :: acc) []) fun survs =>
    checkColorAux survs cols

private structure RegCtxOk (a b u : ℝ) (ctx : RegCtx) : Prop where
  hu : u = a ^ 2 - 3 * a + 1
  ha : memIv a ctx.Ia
  hb : memIv b ctx.Ib
  hc : memIv ((a - 1) ^ 2) ctx.Ic
  hIu : memIv u ctx.Iu
  ha4ma : memIv (a * (4 - a)) ctx.a4ma
  hc4b : memIv (4 * b - b ^ 2) ctx.c4b
  hc2b : memIv (2 - b) ctx.c2b
  hw1_0 : memUS a u (-1) ctx.w1_0
  hw1_1 : memUS a u (-(1 - a)) ctx.w1_1
  hw1_2 : memUS a u (1 - a) ctx.w1_2
  hw1_3 : memUS a u 1 ctx.w1_3
  hp10_a : memUS a u ((-1) * a) ctx.p10_a
  hp10_b : memUS a u ((-1) * b) ctx.p10_b
  hp10_c : memUS a u ((-1) * (a - 1) ^ 2) ctx.p10_c
  hp11_a : memUS a u ((-(1 - a)) * a) ctx.p11_a
  hp11_b : memUS a u ((-(1 - a)) * b) ctx.p11_b
  hp11_c : memUS a u ((-(1 - a)) * (a - 1) ^ 2) ctx.p11_c
  hp12_a : memUS a u ((1 - a) * a) ctx.p12_a
  hp12_b : memUS a u ((1 - a) * b) ctx.p12_b
  hp12_c : memUS a u ((1 - a) * (a - 1) ^ 2) ctx.p12_c
  hp13_a : memUS a u (1 * a) ctx.p13_a
  hp13_b : memUS a u (1 * b) ctx.p13_b
  hp13_c : memUS a u (1 * (a - 1) ^ 2) ctx.p13_c
  hw2_03 : memUS a u (-(a + 2 * b - 2)) ctx.w2_03
  hw2_12 : memUS a u (-(2 - 2 * b + 3 * a - a ^ 2)) ctx.w2_12
  hw2_4 : memUS a u (2 * a * (4 - a)) ctx.w2_4
  hw2_c : memUS a u (2 * (a + 2 * b - 1 - b ^ 2)) ctx.w2_c
  hp203_a : memUS a u (-(a + 2 * b - 2) * a) ctx.p203_a
  hp203_b : memUS a u (-(a + 2 * b - 2) * b) ctx.p203_b
  hp203_c : memUS a u (-(a + 2 * b - 2) * (a - 1) ^ 2) ctx.p203_c
  hp212_a : memUS a u (-(2 - 2 * b + 3 * a - a ^ 2) * a) ctx.p212_a
  hp212_b : memUS a u (-(2 - 2 * b + 3 * a - a ^ 2) * b) ctx.p212_b
  hp212_c : memUS a u (-(2 - 2 * b + 3 * a - a ^ 2) * (a - 1) ^ 2) ctx.p212_c
  hp24_a : memUS a u (2 * a * (4 - a) * a) ctx.p24_a
  hp24_b : memUS a u (2 * a * (4 - a) * b) ctx.p24_b
  hp24_c : memUS a u (2 * a * (4 - a) * (a - 1) ^ 2) ctx.p24_c

private lemma mkRegCtx_ok {a b : ℝ} {alo ahi blo bhi : Int}
    (ha1 : a < 1) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (halo0 : 0 ≤ alo) (hahi1 : ahi ≤ S)
    (hden : 0 < (isub iv3 (iadd ⟨alo, ahi⟩ ⟨blo, bhi⟩)).lo)
    (ha : memIv a ⟨alo, ahi⟩) (hb : memIv b ⟨blo, bhi⟩) :
    RegCtxOk a b (a ^ 2 - 3 * a + 1) (mkRegCtx alo ahi blo bhi id) := by
  set u := a ^ 2 - 3 * a + 1
  have hu : u = a ^ 2 - 3 * a + 1 := rfl
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hIu : memIv u ⟨Int.add (Int.sub (fdiv (Int.mul ahi ahi) S) (Int.mul 3 ahi)) S,
      Int.add (Int.sub (cdiv (Int.mul alo alo) S) (Int.mul 3 alo)) S⟩ := by
    unfold memIv at ha ⊢; dsimp only
    simp only [int_add_eq, int_sub_eq, int_mul_eq, Int.cast_add, Int.cast_sub, Int.cast_mul]
    have h3cast : ((3 : Int) : ℝ) = 3 := by norm_num
    rw [h3cast]
    have hfd := fdiv_le_R (a := ahi * ahi) hS
    have hcd := le_cdiv_R (a := alo * alo) hS
    simp only [Int.cast_mul] at hfd hcd
    have haloR : (0 : ℝ) ≤ (alo : ℝ) := by exact_mod_cast halo0
    have hahiR : (ahi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hahi1
    have h1 : (ahi : ℝ) ^ 2 - 3 * (ahi : ℝ) * (S : ℝ) ≤ (a * (S : ℝ)) ^ 2 - 3 * (a * (S : ℝ)) * (S : ℝ) := by
      have : ((a * (S : ℝ)) ^ 2 - 3 * (a * (S : ℝ)) * (S : ℝ)) - ((ahi : ℝ) ^ 2 - 3 * (ahi : ℝ) * (S : ℝ)) =
          ((ahi : ℝ) - a * (S : ℝ)) * (3 * (S : ℝ) - (ahi : ℝ) - a * (S : ℝ)) := by ring
      nlinarith
    have h2 : (a * (S : ℝ)) ^ 2 - 3 * (a * (S : ℝ)) * (S : ℝ) ≤ (alo : ℝ) ^ 2 - 3 * (alo : ℝ) * (S : ℝ) := by
      have : ((alo : ℝ) ^ 2 - 3 * (alo : ℝ) * (S : ℝ)) - ((a * (S : ℝ)) ^ 2 - 3 * (a * (S : ℝ)) * (S : ℝ)) =
          (a * (S : ℝ) - (alo : ℝ)) * (3 * (S : ℝ) - (alo : ℝ) - a * (S : ℝ)) := by ring
      nlinarith
    have huS : (u * (S : ℝ)) * (S : ℝ) = (a * (S : ℝ)) ^ 2 - 3 * (a * (S : ℝ)) * (S : ℝ) + (S : ℝ) ^ 2 := by
      dsimp [u]; ring
    constructor
    · exact le_of_mul_le_mul_right (by nlinarith only [hfd, h1, huS]) hSR
    · exact le_of_mul_le_mul_right (by nlinarith only [hcd, h2, huS]) hSR
  have hIq : memIv ((b + 1) / (3 - a - b)) (idiv (iadd ⟨blo, bhi⟩ iv1) (isub iv3 (iadd ⟨alo, ahi⟩ ⟨blo, bhi⟩))) := by
    have hnum := memIv_iadd hb memIv_iv1
    have hd : memIv (3 - a - b) (isub iv3 (iadd ⟨alo, ahi⟩ ⟨blo, bhi⟩)) := by
      convert memIv_isub memIv_iv3 (memIv_iadd ha hb) using 1; ring
    exact memIv_idiv_pos hnum hd hden
  have hUa : memUS a u a ⟨0, 1, iv0⟩ := ⟨0, by simp, memIv_iv0⟩
  have hUb : memUS a u b ⟨0, 1, idiv (iadd ⟨blo, bhi⟩ iv1) (isub iv3 (iadd ⟨alo, ahi⟩ ⟨blo, bhi⟩))⟩ := by
    refine ⟨(b + 1) / (3 - a - b), ?_, hIq⟩
    simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul]
    have h3ne : 3 - a - b ≠ 0 := by linarith
    field_simp [h3ne]
    dsimp [u]; linear_combination -hrel
  have hUc : memUS a u ((a - 1) ^ 2) ⟨0, 1, iv1⟩ :=
    ⟨1, by simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul, mul_one]; dsimp [u]; ring, memIv_iv1⟩
  have homa := memUS_usub (memUS_U1 a u) hUa
  have hw1_0 := memUS_uneg (memUS_U1 a u)
  have hw1_1 := memUS_uneg homa
  have hw1_2 := homa
  have hw1_3 := memUS_U1 a u
  have h2Ub := memUS_umul hu ha hIu (memUS_U2 a u) hUb
  have hw2_03 := memUS_uneg (memUS_usub (memUS_uadd hUa h2Ub) (memUS_U2 a u))
  have hw2_12_raw := memUS_uneg (memUS_uadd (memUS_usub (memUS_U2 a u) h2Ub)
      (memUS_usub (memUS_umul hu ha hIu (memUS_U3 a u) hUa) (memUS_umul hu ha hIu hUa hUa)))
  have hw2_12 := (show -(2 - 2 * b + (3 * a - a * a)) = -(2 - 2 * b + 3 * a - a ^ 2) by ring) ▸ hw2_12_raw
  have hw2_4_raw := memUS_umul hu ha hIu (memUS_U2 a u) (memUS_umul hu ha hIu hUa (memUS_usub (memUS_U4 a u) hUa))
  have hw2_4 := (show 2 * (a * (4 - a)) = 2 * a * (4 - a) by ring) ▸ hw2_4_raw
  have hw2_c_raw := memUS_umul hu ha hIu (memUS_U2 a u) (memUS_usub (memUS_uadd hUa h2Ub)
      (memUS_uadd (memUS_U1 a u) (memUS_umul hu ha hIu hUb hUb)))
  have hw2_c := (show 2 * (a + 2 * b - (1 + b * b)) = 2 * (a + 2 * b - 1 - b ^ 2) by ring) ▸ hw2_c_raw
  unfold mkRegCtx; simp only [forceIv_eq, forceUS_eq, id_eq]
  exact
    { hu := hu, ha := ha, hb := hb
      hc := by convert memIv_isq (memIv_isub memIv_iv1 ha) using 1; ring
      hIu := hIu
      ha4ma := memIv_imul ha (memIv_isub memIv_iv4 ha)
      hc4b := by convert memIv_isub (memIv_iadd2 (memIv_iadd2 hb)) (memIv_isq hb) using 1; ring
      hc2b := memIv_isub memIv_iv2 hb
      hw1_0 := hw1_0, hw1_1 := hw1_1, hw1_2 := hw1_2, hw1_3 := hw1_3
      hp10_a := memUS_umul hu ha hIu hw1_0 hUa, hp10_b := memUS_umul hu ha hIu hw1_0 hUb, hp10_c := memUS_umul hu ha hIu hw1_0 hUc
      hp11_a := memUS_umul hu ha hIu hw1_1 hUa, hp11_b := memUS_umul hu ha hIu hw1_1 hUb, hp11_c := memUS_umul hu ha hIu hw1_1 hUc
      hp12_a := memUS_umul hu ha hIu hw1_2 hUa, hp12_b := memUS_umul hu ha hIu hw1_2 hUb, hp12_c := memUS_umul hu ha hIu hw1_2 hUc
      hp13_a := memUS_umul hu ha hIu hw1_3 hUa, hp13_b := memUS_umul hu ha hIu hw1_3 hUb, hp13_c := memUS_umul hu ha hIu hw1_3 hUc
      hw2_03 := hw2_03, hw2_12 := hw2_12, hw2_4 := hw2_4, hw2_c := hw2_c
      hp203_a := memUS_umul hu ha hIu hw2_03 hUa, hp203_b := memUS_umul hu ha hIu hw2_03 hUb, hp203_c := memUS_umul hu ha hIu hw2_03 hUc
      hp212_a := memUS_umul hu ha hIu hw2_12 hUa, hp212_b := memUS_umul hu ha hIu hw2_12 hUb, hp212_c := memUS_umul hu ha hIu hw2_12 hUc
      hp24_a := memUS_umul hu ha hIu hw2_4 hUa, hp24_b := memUS_umul hu ha hIu hw2_4 hUb, hp24_c := memUS_umul hu ha hIu hw2_4 hUc }

private lemma stepUS_sound {a b u t1 t2 r0 r1 r2 wtR : ℝ}
    {acc : USplit × USplit × USplit} {wt pa pb pc : USplit} {v : Nat}
    (h0 : memUS a u r0 acc.1) (h1 : memUS a u r1 acc.2.1) (h2 : memUS a u r2 acc.2.2)
    (hwt : memUS a u wtR wt) (hpa : memUS a u (wtR * a) pa) (hpb : memUS a u (wtR * b) pb)
    (hpc : memUS a u (wtR * (a - 1) ^ 2) pc) :
    ∃ r0' r1' r2' : ℝ,
      memUS a u r0' (stepUS acc wt pa pb pc v).1 ∧
      memUS a u r1' (stepUS acc wt pa pb pc v).2.1 ∧
      memUS a u r2' (stepUS acc wt pa pb pc v).2.2 ∧
      (r0' * t1 + r1' * t2 + r2' = r0 * t1 + r1 * t2 + r2 + wtR * evalVal a b t1 t2 v) ∧
      (v ≠ 3 → r0' = r0) ∧ (v ≠ 4 → v < 5 → r1' = r1) := by
  match v with
  | 0 => exact ⟨r0, r1, r2 + wtR * a, h0, h1, memUS_uadd h2 hpa, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 1 => exact ⟨r0, r1, r2 + wtR * b, h0, h1, memUS_uadd h2 hpb, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 2 => exact ⟨r0, r1, r2 + wtR * (a - 1) ^ 2, h0, h1, memUS_uadd h2 hpc, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 3 => exact ⟨r0 + wtR, r1, r2, memUS_uadd h0 hwt, h1, h2, by simp [evalVal]; ring, fun h => absurd rfl h, fun _ _ => rfl⟩
  | k + 4 =>
    refine ⟨r0, r1 + wtR, r2, h0, memUS_uadd h1 hwt, h2, by simp [evalVal]; ring, fun _ => rfl, fun h4 h5 => by omega⟩

private lemma solveReg1_sound {a u c v t : ℝ} {Ia Iu cur : Iv} {cc cv : USplit}
    (hu_ne : u ≠ 0) (ha : memIv a Ia) (hIu : memIv u Iu)
    (hc : memUS a u c cc) (hv : memUS a u v cv) (ht : memIv t cur) (heq : c * t + v = 0) :
    ∃ cur', solveReg1 Ia Iu cc cv cur = some cur' ∧ memIv t cur' := by
  unfold solveReg1; simp only [forceIv_eq]
  split_ifs with hcc hcv hrem hcv0 hci
  · rw [Bool.and_eq_true, ieq_iff, ieq_iff] at hcc hcv
    simp only [Bool.not_eq_true'] at hrem
    rcases hc with ⟨rc, hrc, hmrc⟩; rcases hv with ⟨rv, hrv, hmrv⟩
    rw [hcc.1, hcc.2] at hrc; rw [hcv.1, hcv.2] at hrv
    simp only [Int.cast_zero, zero_mul, zero_add] at hrc hrv
    have hrc_eq : rc * t + rv = 0 := by
      have : u * (rc * t + rv) = 0 := by
        linear_combination heq - t * hrc - hrv
      exact (mul_eq_zero.mp this).resolve_left hu_ne
    have hrc_ne : rc ≠ 0 := fun h0 => by
      rw [h0] at hmrc; exact Bool.noConfusion (hrem.symm.trans (memIv_has0 hmrc))
    have ht_eq : t = (-rv) / rc := (eq_div_iff hrc_ne).mpr (by linarith)
    have hd := memIv_idiv (memIv_ineg hmrv) hmrc hrem
    rw [← ht_eq] at hd
    exact memIv_inter ht hd
  · exact ⟨cur, rfl, ht⟩
  · -- cc has r0=r1=0, cv does not, has0 (c*cur + v) = false -> impossible since c*t + v = 0!
    simp only [Bool.not_eq_true'] at hcv0
    have hm := memIv_iadd (memIv_imul (memUS_toIv ha hIu hc) ht) (memUS_toIv ha hIu hv)
    rw [heq] at hm
    exact absurd (hcv0.symm.trans (memIv_has0 hm)) (by decide)
  · exact ⟨cur, rfl, ht⟩
  · simp only [Bool.not_eq_true'] at hci
    have hci_m := memUS_toIv ha hIu hc
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0] at hci_m; exact Bool.noConfusion (hci.symm.trans (memIv_has0 hci_m))
    have ht_eq : t = (-v) / c := by field_simp [hc_ne]; linarith
    have hd := memIv_idiv (memIv_ineg (memUS_toIv ha hIu hv)) hci_m hci
    rw [← ht_eq] at hd
    exact memIv_inter ht hd
  · exact ⟨cur, rfl, ht⟩

end OMA.E1082SymPent

namespace OMA.E1082SymPent

private lemma getDsReg_sound {a b u t1 t2 : ℝ} {ctx : RegCtx} {It1 It2 : Iv}
    (hctx : RegCtxOk a b u ctx) (ht1 : memIv t1 It1) (ht2 : memIv t2 It2) (v : Nat) :
    memIv (evalVal a b t1 t2 v) (getDsReg ctx It1 It2 v) := by
  match v with
  | 0 => exact hctx.ha
  | 1 => exact hctx.hb
  | 2 => exact hctx.hc
  | 3 => exact ht1
  | _ + 4 => exact ht2

private lemma evalRegW_sound {a b u t1 t2 : ℝ} {ctx : RegCtx} {w : Word}
    (hu_ne : u ≠ 0) (hctx : RegCtxOk a b u ctx) (hw : ValidWord a b t1 t2 w) :
    ∃ r : Iv × Iv, evalRegW ctx w = some r ∧ memIv t1 r.1 ∧ memIv t2 r.2 := by
  have ht1_01 : memIv t1 iv01 := memIv_iv01 hw.ht0 (le_trans hw.ht12 hw.ht1)
  have ht2_01 : memIv t2 iv01 := memIv_iv01 (le_trans hw.ht0 hw.ht12) hw.ht1
  have h1a := stepUS_sound (acc := (U0, U0, U0)) (t1 := t1) (t2 := t2) (v := w.w0)
    (memUS_U0 a u) (memUS_U0 a u) (memUS_U0 a u) hctx.hw1_0 hctx.hp10_a hctx.hp10_b hctx.hp10_c
  rcases h1a with ⟨a0, b0, c0, ha0, hb0, hc0, heq0, hn30, hn40⟩
  have h1b := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w1) ha0 hb0 hc0
    hctx.hw1_1 hctx.hp11_a hctx.hp11_b hctx.hp11_c
  rcases h1b with ⟨a1, b1, c1, ha1, hb1, hc1, heq1, hn31, hn41⟩
  have h1c := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w2) ha1 hb1 hc1
    hctx.hw1_2 hctx.hp12_a hctx.hp12_b hctx.hp12_c
  rcases h1c with ⟨a2, b2, c2, ha2, hb2, hc2, heq2, hn32, hn42⟩
  have h1d := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w3) ha2 hb2 hc2
    hctx.hw1_3 hctx.hp13_a hctx.hp13_b hctx.hp13_c
  rcases h1d with ⟨x1, y1, z1, hx1, hy1, hz1, heq1_all, hn33, hn43⟩
  have hLin1_eq : x1 * t1 + y1 * t2 + z1 = 0 := by
    have h0 := hw.hLin1; linear_combination heq1_all + heq2 + heq1 + heq0 + h0
  have h2a := stepUS_sound (acc := (U0, U0, ctx.w2_c)) (t1 := t1) (t2 := t2) (v := w.w0)
    (memUS_U0 a u) (memUS_U0 a u) hctx.hw2_c hctx.hw2_03 hctx.hp203_a hctx.hp203_b hctx.hp203_c
  rcases h2a with ⟨p0, q0, r0, hp0, hq0, hr0, h2eq0, h2n30, h2n40⟩
  have h2b := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w1) hp0 hq0 hr0
    hctx.hw2_12 hctx.hp212_a hctx.hp212_b hctx.hp212_c
  rcases h2b with ⟨p1, q1, r1, hp1, hq1, hr1, h2eq1, h2n31, h2n41⟩
  have h2c := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w2) hp1 hq1 hr1
    hctx.hw2_12 hctx.hp212_a hctx.hp212_b hctx.hp212_c
  rcases h2c with ⟨p2, q2, r2, hp2, hq2, hr2, h2eq2, h2n32, h2n42⟩
  have h2d := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w3) hp2 hq2 hr2
    hctx.hw2_03 hctx.hp203_a hctx.hp203_b hctx.hp203_c
  rcases h2d with ⟨p3, q3, r3, hp3, hq3, hr3, h2eq3, h2n33, h2n43⟩
  have h2e := stepUS_sound (t1 := t1) (t2 := t2) (v := w.w4) hp3 hq3 hr3
    hctx.hw2_4 hctx.hp24_a hctx.hp24_b hctx.hp24_c
  rcases h2e with ⟨x2, y2, z2, hx2, hy2, hz2, h2eq_all, h2n34, h2n44⟩
  have hLin2_eq : x2 * t1 + y2 * t2 + z2 = 0 := by
    have h0 := hw.hLin2; linear_combination h2eq_all + h2eq3 + h2eq2 + h2eq1 + h2eq0 + h0
  have hpost : ∀ (It1 It2 : Iv), memIv t1 It1 → memIv t2 It2 →
      let d0 := getDsReg ctx It1 It2 w.w0
      let d1 := getDsReg ctx It1 It2 w.w1
      let d2 := getDsReg ctx It1 It2 w.w2
      let d3 := getDsReg ctx It1 It2 w.w3
      let d4 := getDsReg ctx It1 It2 w.w4
      let lhs := isq (isub (isub (iadd d0 d3) (iadd d1 d2)) ctx.Ia)
      let rhs := imul ctx.a4ma (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))
      has0 (isub lhs rhs) = true ∧
      has0 (igram014 ctx.c4b ctx.c2b d0 d1 d4) = true ∧
      has0 (igram014 ctx.c4b ctx.c2b d3 d2 d4) = true := by
    intro It1 It2 hIt1 hIt2
    have hd0 := getDsReg_sound hctx hIt1 hIt2 w.w0
    have hd1 := getDsReg_sound hctx hIt1 hIt2 w.w1
    have hd2 := getDsReg_sound hctx hIt1 hIt2 w.w2
    have hd3 := getDsReg_sound hctx hIt1 hIt2 w.w3
    have hd4 := getDsReg_sound hctx hIt1 hIt2 w.w4
    refine ⟨memIv_has0 ?_, memIv_has0 ?_, memIv_has0 ?_⟩
    · have hl := memIv_isq (memIv_isub (memIv_isub (memIv_iadd hd0 hd3) (memIv_iadd hd1 hd2)) hctx.ha)
      have hr := memIv_imul hctx.ha4ma (memIv_isub (memIv_isub (memIv_iadd2 (memIv_iadd hd1 hd2)) memIv_iv1) (memIv_isq (memIv_isub hd1 hd2)))
      have hdiff := memIv_isub hl hr
      have hzero : (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3 - (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2) - a) ^ 2
          - a * (4 - a) * (2 * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2) - 1
            - (evalVal a b t1 t2 w.w1 - evalVal a b t1 t2 w.w2) ^ 2) = 0 := by
        linear_combination hw.hQuad3
      rw [hzero] at hdiff; exact hdiff
    · have hg := memIv_igram014 hctx.hc4b hctx.hc2b hd0 hd1 hd4
      rw [hw.hE014] at hg; exact hg
    · have hg := memIv_igram014 hctx.hc4b hctx.hc2b hd3 hd2 hd4
      rw [hw.hE324] at hg; exact hg
  unfold evalRegW
  simp only [forceIv_eq, forceUS_eq]
  set u1 := (w.w0 == 3 || w.w1 == 3 || w.w2 == 3 || w.w3 == 3 || w.w4 == 3)
  set u2 := (w.w0 == 4 || w.w1 == 4 || w.w2 == 4 || w.w3 == 4 || w.w4 == 4)
  have hnu1 : u1 = false → x1 = 0 ∧ x2 = 0 := by
    intro h; dsimp [u1] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by rw [hn33 h.1.2, hn32 h.1.1.2, hn31 h.1.1.1.2, hn30 h.1.1.1.1],
           by rw [h2n34 h.2, h2n33 h.1.2, h2n32 h.1.1.2, h2n31 h.1.1.1.2, h2n30 h.1.1.1.1]⟩
  have hnu2 : u2 = false → y1 = 0 ∧ y2 = 0 := by
    intro h; dsimp [u2] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by rw [hn43 h.1.2 hw.hw3, hn42 h.1.1.2 hw.hw2, hn41 h.1.1.1.2 hw.hw1, hn40 h.1.1.1.1 hw.hw0],
           by rw [h2n44 h.2 hw.hw4, h2n43 h.1.2 hw.hw3, h2n42 h.1.1.2 hw.hw2, h2n41 h.1.1.1.2 hw.hw1, h2n40 h.1.1.1.1 hw.hw0]⟩
  generalize hc1_def : stepUS (stepUS (stepUS (stepUS (U0, U0, U0) ctx.w1_0 ctx.p10_a ctx.p10_b ctx.p10_c w.w0) ctx.w1_1 ctx.p11_a ctx.p11_b ctx.p11_c w.w1) ctx.w1_2 ctx.p12_a ctx.p12_b ctx.p12_c w.w2) ctx.w1_3 ctx.p13_a ctx.p13_b ctx.p13_c w.w3 = c1 at hx1 hy1 hz1 ⊢
  generalize hc2_def : stepUS (stepUS (stepUS (stepUS (stepUS (U0, U0, ctx.w2_c) ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w0) ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w1) ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w2) ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w3) ctx.w2_4 ctx.p24_a ctx.p24_b ctx.p24_c w.w4 = c2 at hx2 hy2 hz2 ⊢
  clear hc1_def hc2_def
  by_cases hu1 : u1 = true <;> by_cases hu2 : u2 = true
  · simp only [hu1, hu2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hdet := memUS_usub (memUS_umul hctx.hu hctx.ha hctx.hIu hx1 hy2) (memUS_umul hctx.hu hctx.ha hctx.hIu hy1 hx2)
    have hN1 := memUS_usub (memUS_umul hctx.hu hctx.ha hctx.hIu hy1 hz2) (memUS_umul hctx.hu hctx.ha hctx.hIu hy2 hz1)
    have hN2 := memUS_usub (memUS_umul hctx.hu hctx.ha hctx.hIu hx2 hz1) (memUS_umul hctx.hu hctx.ha hctx.hIu hx1 hz2)
    have hC1 : (x1 * y2 - y1 * x2) * t1 = y1 * z2 - y2 * z1 := by
      linear_combination y2 * hLin1_eq - y1 * hLin2_eq
    have hC2 : (x1 * y2 - y1 * x2) * t2 = x2 * z1 - x1 * z2 := by
      linear_combination -x2 * hLin1_eq + x1 * hLin2_eq
    have hbranch : ∀ (detU N1U N2U : USplit),
        memUS a u (x1 * y2 - y1 * x2) detU →
        memUS a u (y1 * z2 - y2 * z1) N1U →
        memUS a u (x2 * z1 - x1 * z2) N2U →
        ∃ It1 It2,
          (if ieq detU.r0 0 && ieq detU.r1 0 then
            let t1o :=
              if !(ieq N1U.r0 0 && ieq N1U.r1 0) then
                match inter (uToIv ctx.Ia ctx.Iu N1U) (imul (uToIv ctx.Ia ctx.Iu detU) iv01) with
                | none => none | some _ => some iv01
              else if !has0 detU.rem then inter iv01 (idiv N1U.rem detU.rem)
              else some iv01
            let t2o :=
              if !(ieq N2U.r0 0 && ieq N2U.r1 0) then
                match inter (uToIv ctx.Ia ctx.Iu N2U) (imul (uToIv ctx.Ia ctx.Iu detU) iv01) with
                | none => none | some _ => some iv01
              else if !has0 detU.rem then inter iv01 (idiv N2U.rem detU.rem)
              else some iv01
            match t1o, t2o with
            | some t1, some t2 => some (t1, t2)
            | _, _ => none
          else
            if !has0 (uToIv ctx.Ia ctx.Iu detU) then
              match inter iv01 (idiv (uToIv ctx.Ia ctx.Iu N1U) (uToIv ctx.Ia ctx.Iu detU)),
                    inter iv01 (idiv (uToIv ctx.Ia ctx.Iu N2U) (uToIv ctx.Ia ctx.Iu detU)) with
              | some t1, some t2 => some (t1, t2)
              | _, _ => none
            else
              match inter (uToIv ctx.Ia ctx.Iu N1U) (imul (uToIv ctx.Ia ctx.Iu detU) iv01),
                    inter (uToIv ctx.Ia ctx.Iu N2U) (imul (uToIv ctx.Ia ctx.Iu detU) iv01) with
              | some _, some _ => some (iv01, iv01)
              | _, _ => none) = some (It1, It2) ∧ memIv t1 It1 ∧ memIv t2 It2 := by
      intro detU N1U N2U hd h1 h2
      by_cases hdetz : (ieq detU.r0 0 && ieq detU.r1 0) = true
      · rw [if_pos hdetz]
        rw [Bool.and_eq_true, ieq_iff, ieq_iff] at hdetz
        have hsolve_one : ∀ (tv : ℝ) (NU : USplit) (htv01 : memIv tv iv01)
            (hNU : memUS a u ((x1 * y2 - y1 * x2) * tv) NU),
            ∃ It, (if !(ieq NU.r0 0 && ieq NU.r1 0) then
                match inter (uToIv ctx.Ia ctx.Iu NU) (imul (uToIv ctx.Ia ctx.Iu detU) iv01) with
                | none => none | some _ => some iv01
              else if !has0 detU.rem then inter iv01 (idiv NU.rem detU.rem)
              else some iv01) = some It ∧ memIv tv It := by
          intro tv NU htv01 hNU
          by_cases hnz : (ieq NU.r0 0 && ieq NU.r1 0) = true
          · rw [if_neg (by simp [hnz])]
            cases hrem : has0 detU.rem
            · rw [if_pos (by simp [hrem])]
              rw [Bool.and_eq_true, ieq_iff, ieq_iff] at hnz
              rcases hd with ⟨rd, hrd, hmrd⟩; rcases hNU with ⟨rN, hrN, hmrN⟩
              rw [hdetz.1, hdetz.2] at hrd; rw [hnz.1, hnz.2] at hrN
              simp only [Int.cast_zero, zero_mul, zero_add] at hrd hrN
              have hr_eq : rd * tv = rN := by
                have : u * (rd * tv - rN) = 0 := by linear_combination hrN - tv * hrd
                have := (mul_eq_zero.mp this).resolve_left hu_ne
                linarith
              have hrd_ne : rd ≠ 0 := fun h0 => by
                rw [h0] at hmrd; exact Bool.noConfusion (hrem.symm.trans (memIv_has0 hmrd))
              have htv_eq : tv = rN / rd := (eq_div_iff hrd_ne).mpr (by linarith)
              have hdiv := memIv_idiv hmrN hmrd hrem
              rw [← htv_eq] at hdiv
              exact memIv_inter htv01 hdiv
            · rw [if_neg (by simp [hrem])]
              exact ⟨iv01, rfl, htv01⟩
          · rw [if_pos (by simp [hnz])]
            have hm1 := memUS_toIv hctx.ha hctx.hIu hNU
            have hm2 := memIv_imul (memUS_toIv hctx.ha hctx.hIu hd) htv01
            obtain ⟨_, hi, _⟩ := memIv_inter hm1 hm2
            rw [hi]; exact ⟨iv01, rfl, htv01⟩
        obtain ⟨It1, hIt1_eq, hIt1⟩ := hsolve_one t1 N1U ht1_01 (by rw [hC1]; exact h1)
        obtain ⟨It2, hIt2_eq, hIt2⟩ := hsolve_one t2 N2U ht2_01 (by rw [hC2]; exact h2)
        dsimp only; rw [hIt1_eq, hIt2_eq]; exact ⟨It1, It2, rfl, hIt1, hIt2⟩
      · rw [if_neg hdetz]
        cases hdi0 : has0 (uToIv ctx.Ia ctx.Iu detU)
        · rw [if_pos (by simp [hdi0])]
          have hdi := memUS_toIv hctx.ha hctx.hIu hd
          have hdet_ne : x1 * y2 - y1 * x2 ≠ 0 := fun h0 => by
            rw [h0] at hdi; exact Bool.noConfusion (hdi0.symm.trans (memIv_has0 hdi))
          have ht1_eq : t1 = (y1 * z2 - y2 * z1) / (x1 * y2 - y1 * x2) := (eq_div_iff hdet_ne).mpr (by linarith)
          have ht2_eq : t2 = (x2 * z1 - x1 * z2) / (x1 * y2 - y1 * x2) := (eq_div_iff hdet_ne).mpr (by linarith)
          have hd1 := memIv_idiv (memUS_toIv hctx.ha hctx.hIu h1) hdi hdi0
          rw [← ht1_eq] at hd1
          have hd2 := memIv_idiv (memUS_toIv hctx.ha hctx.hIu h2) hdi hdi0
          rw [← ht2_eq] at hd2
          obtain ⟨It1, hIt1_eq, hIt1⟩ := memIv_inter ht1_01 hd1
          obtain ⟨It2, hIt2_eq, hIt2⟩ := memIv_inter ht2_01 hd2
          rw [hIt1_eq, hIt2_eq]; exact ⟨It1, It2, rfl, hIt1, hIt2⟩
        · rw [if_neg (by simp [hdi0])]
          have hdi := memUS_toIv hctx.ha hctx.hIu hd
          have hm1 := memIv_imul hdi ht1_01; rw [hC1] at hm1
          have hm2 := memIv_imul hdi ht2_01; rw [hC2] at hm2
          obtain ⟨_, hi1, _⟩ := memIv_inter (memUS_toIv hctx.ha hctx.hIu h1) hm1
          obtain ⟨_, hi2, _⟩ := memIv_inter (memUS_toIv hctx.ha hctx.hIu h2) hm2
          rw [hi1, hi2]; exact ⟨iv01, iv01, rfl, ht1_01, ht2_01⟩
    obtain ⟨It1, It2, hpair_eq, hIt1, hIt2⟩ := hbranch _ _ _ hdet hN1 hN2
    rw [hpair_eq]; dsimp only
    have hnotlt : ilt It2.hi It1.lo = false := by
      cases h : ilt It2.hi It1.lo
      · rfl
      · rw [ilt_iff] at h; unfold memIv at hIt1 hIt2
        have hltR : (It2.hi : ℝ) < (It1.lo : ℝ) := by exact_mod_cast h
        nlinarith only [hw.ht12, S_pos_R, hIt1.1, hIt2.2, hltR]
    rw [hnotlt, if_neg (by decide : false ≠ true)]
    have hIt1' : memIv t1 ⟨It1.lo, imin It1.hi It2.hi⟩ := by
      unfold memIv at hIt1 hIt2 ⊢; dsimp only; rw [imin_eq, Int.cast_min]
      exact ⟨hIt1.1, le_min hIt1.2 (by nlinarith only [hw.ht12, S_pos_R, hIt2.2])⟩
    have hIt2' : memIv t2 ⟨imax It2.lo It1.lo, It2.hi⟩ := by
      unfold memIv at hIt1 hIt2 ⊢; dsimp only; rw [imax_eq, Int.cast_max]
      exact ⟨max_le hIt2.1 (by nlinarith only [hw.ht12, S_pos_R, hIt1.1]), hIt2.2⟩
    obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1' hIt2'
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hIt1', hIt2'⟩
  · have hu2f : u2 = false := Bool.eq_false_iff.mpr hu2
    obtain ⟨hy1z, hy2z⟩ := hnu2 hu2f
    have hL1 : x1 * t1 + z1 = 0 := by rw [hy1z, zero_mul, add_zero] at hLin1_eq; exact hLin1_eq
    have hL2 : x2 * t1 + z2 = 0 := by rw [hy2z, zero_mul, add_zero] at hLin2_eq; exact hLin2_eq
    simp only [hu1, hu2f, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨It1a, hIt1a_eq, hIt1a⟩ := solveReg1_sound hu_ne hctx.ha hctx.hIu hx1 hz1 ht1_01 hL1
    rw [hIt1a_eq]; dsimp only
    obtain ⟨It1, hIt1_eq, hIt1⟩ := solveReg1_sound hu_ne hctx.ha hctx.hIu hx2 hz2 hIt1a hL2
    rw [hIt1_eq]; dsimp only
    have hc1ok : has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c1.1) It1) (uToIv ctx.Ia ctx.Iu c1.2.2)) = true := by
      have hm := memIv_iadd (memIv_imul (memUS_toIv hctx.ha hctx.hIu hx1) hIt1) (memUS_toIv hctx.ha hctx.hIu hz1)
      rw [hL1] at hm; exact memIv_has0 hm
    have hc2ok : has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c2.1) It1) (uToIv ctx.Ia ctx.Iu c2.2.2)) = true := by
      have hm := memIv_iadd (memIv_imul (memUS_toIv hctx.ha hctx.hIu hx2) hIt1) (memUS_toIv hctx.ha hctx.hIu hz2)
      rw [hL2] at hm; exact memIv_has0 hm
    rw [hc1ok, hc2ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hIt2' : memIv t2 ⟨It1.lo, S⟩ := by
      unfold memIv at hIt1 ⊢; dsimp only
      exact ⟨by nlinarith only [hw.ht12, S_pos_R, hIt1.1], by nlinarith only [hw.ht1, S_pos_R]⟩
    obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1 hIt2'
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hIt1, hIt2'⟩
  · have hu1f : u1 = false := Bool.eq_false_iff.mpr hu1
    obtain ⟨hx1z, hx2z⟩ := hnu1 hu1f
    have hL1 : y1 * t2 + z1 = 0 := by rw [hx1z, zero_mul, zero_add] at hLin1_eq; exact hLin1_eq
    have hL2 : y2 * t2 + z2 = 0 := by rw [hx2z, zero_mul, zero_add] at hLin2_eq; exact hLin2_eq
    simp only [hu1f, hu2, Bool.not_false, Bool.not_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨It2a, hIt2a_eq, hIt2a⟩ := solveReg1_sound hu_ne hctx.ha hctx.hIu hy1 hz1 ht2_01 hL1
    rw [hIt2a_eq]; dsimp only
    obtain ⟨It2, hIt2_eq, hIt2⟩ := solveReg1_sound hu_ne hctx.ha hctx.hIu hy2 hz2 hIt2a hL2
    rw [hIt2_eq]; dsimp only
    have hc1ok : has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c1.2.1) It2) (uToIv ctx.Ia ctx.Iu c1.2.2)) = true := by
      have hm := memIv_iadd (memIv_imul (memUS_toIv hctx.ha hctx.hIu hy1) hIt2) (memUS_toIv hctx.ha hctx.hIu hz1)
      rw [hL1] at hm; exact memIv_has0 hm
    have hc2ok : has0 (iadd (imul (uToIv ctx.Ia ctx.Iu c2.2.1) It2) (uToIv ctx.Ia ctx.Iu c2.2.2)) = true := by
      have hm := memIv_iadd (memIv_imul (memUS_toIv hctx.ha hctx.hIu hy2) hIt2) (memUS_toIv hctx.ha hctx.hIu hz2)
      rw [hL2] at hm; exact memIv_has0 hm
    rw [hc1ok, hc2ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hIt1' : memIv t1 ⟨0, It2.hi⟩ := by
      unfold memIv at hIt2 ⊢; dsimp only; simp only [Int.cast_zero]
      exact ⟨by nlinarith only [hw.ht0, S_pos_R], by nlinarith only [hw.ht12, S_pos_R, hIt2.2]⟩
    obtain ⟨hq, he1, he2⟩ := hpost _ _ hIt1' hIt2
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hIt1', hIt2⟩
  · have hu1f : u1 = false := Bool.eq_false_iff.mpr hu1
    have hu2f : u2 = false := Bool.eq_false_iff.mpr hu2
    obtain ⟨hx1z, hx2z⟩ := hnu1 hu1f
    obtain ⟨hy1z, hy2z⟩ := hnu2 hu2f
    have hz1z : z1 = 0 := by rw [hx1z, hy1z] at hLin1_eq; linarith
    have hz2z : z2 = 0 := by rw [hx2z, hy2z] at hLin2_eq; linarith
    simp only [hu1f, hu2f, Bool.not_false, Bool.and_true, ↓reduceIte]
    rw [hz1z] at hz1; rw [hz2z] at hz2
    rw [memUS_uhas0 hu_ne hctx.ha hctx.hIu hz1, memUS_uhas0 hu_ne hctx.ha hctx.hIu hz2]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hq, he1, he2⟩ := hpost iv01 iv01 ht1_01 ht2_01
    simp only [hq, he1, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ht1_01, ht2_01⟩

private lemma checkRegIv_sound {S_off : Finset ℝ²} {a b t1 t2 : ℝ}
    (ha1 : a < 1) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hu_ne : a ^ 2 - 3 * a + 1 ≠ 0) (ht12 : t1 ≤ t2) {wordOf : ℝ² → Word}
    (hvalid : ∀ x ∈ S_off, ValidWord a b t1 t2 (wordOf x))
    (hcompat : ∀ x ∈ S_off, ∀ y ∈ S_off, x ≠ y → wordsCompat (wordOf x) (wordOf y) = true)
    (hcands : ∀ x ∈ S_off, wordOf x ∈ reflPairs ∨ wrev (wordOf x) ∈ reflPairs)
    {alo ahi blo bhi : Int} {cols : List Nat}
    (hok : checkRegIv reflPairs alo ahi blo bhi cols = true)
    (ha : memIv a ⟨alo, ahi⟩) (hb : memIv b ⟨blo, bhi⟩) :
    S_off.card ≤ 7 := by
  unfold checkRegIv at hok
  rw [mkRegCtx_eq] at hok
  simp only [forceList_eq, Bool.and_eq_true, ile_iff, ilt_iff] at hok
  obtain ⟨⟨⟨⟨⟨halo0, hahi1⟩, _⟩, _⟩, hden⟩, hcol⟩ := hok
  have hctx := mkRegCtx_ok ha1 hb1 hrel halo0 hahi1 hden ha hb
  apply card_le_seven_of_coloring ht12 hcompat hcol
  intro x hx
  rcases hcands x hx with hmem | hmem
  · obtain ⟨r, hr, ht1, ht2⟩ := evalRegW_sound hu_ne hctx (hvalid x hx)
    have hmin := (foldr_survs_mem hmem hr).1
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmin
    exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact ht1, by rw [heq]; exact ht2⟩
  · obtain ⟨r, hr, ht1, ht2⟩ := evalRegW_sound hu_ne hctx (hvalid x hx).rev
    have hmin := (foldr_survs_mem hmem hr).2
    rw [wrev_wrev] at hmin
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmin
    exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact ht1, by rw [heq]; exact ht2⟩

end OMA.E1082SymPent

namespace OMA.E1082SymPent

/- ### Part 7: YSplit3 (y = 1 - b -> 0 Taylor blow-up) and soundness -/

structure Q where
  num : Int
  den : Int

def forceQ {α : Type} (q : Q) (k : Q → α) : α :=
  match q with
  | ⟨n, d⟩ => forceInt n fun n' => forceInt d fun d' => k ⟨n', d'⟩

@[simp] private lemma forceQ_eq {α : Type} (q : Q) (k : Q → α) : forceQ q k = k q := by
  cases q; simp [forceQ]

def q0 : Q := ⟨0, 1⟩
def q1 : Q := ⟨1, 1⟩
def q2 : Q := ⟨2, 1⟩
def q3 : Q := ⟨3, 1⟩
def q4 : Q := ⟨4, 1⟩
def qm1 : Q := ⟨-1, 1⟩
def q1_3 : Q := ⟨1, 3⟩

def qnorm (n d : Int) : Q :=
  if ieq n 0 then q0
  else
    let g := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
    if ieq g 1 then ⟨n, d⟩ else ⟨Int.ediv n g, Int.ediv d g⟩

def qadd (a b : Q) : Q :=
  if ieq a.num 0 then b
  else if ieq b.num 0 then a
  else if ieq a.den b.den then qnorm (Int.add a.num b.num) a.den
  else qnorm (Int.add (Int.mul a.num b.den) (Int.mul b.num a.den)) (Int.mul a.den b.den)

def qsub (a b : Q) : Q :=
  if ieq b.num 0 then a
  else if ieq a.num 0 then ⟨Int.neg b.num, b.den⟩
  else if ieq a.den b.den then qnorm (Int.sub a.num b.num) a.den
  else qnorm (Int.sub (Int.mul a.num b.den) (Int.mul b.num a.den)) (Int.mul a.den b.den)

def qneg (a : Q) : Q := ⟨Int.neg a.num, a.den⟩

def qmul (a b : Q) : Q :=
  if ieq a.num 0 || ieq b.num 0 then q0
  else qnorm (Int.mul a.num b.num) (Int.mul a.den b.den)

def qdiv (a b : Q) : Q :=
  if ieq a.num 0 then q0
  else if ilt 0 b.num then qnorm (Int.mul a.num b.den) (Int.mul a.den b.num)
  else qnorm (Int.neg (Int.mul a.num b.den)) (Int.mul a.den (Int.neg b.num))

def qToIv (q : Q) : Iv :=
  if ieq q.num 0 then iv0
  else if ieq q.den 1 then ic q.num
  else ⟨fdiv (Int.mul q.num S) q.den, cdiv (Int.mul q.num S) q.den⟩

private def qOk (q : Q) : Prop := 0 < q.den
private noncomputable def qVal (q : Q) : ℝ := (q.num : ℝ) / (q.den : ℝ)

private lemma qnorm_ok {n d : Int} (hd : 0 < d) : qOk (qnorm n d) := by
  unfold qnorm qOk
  split_ifs with h0
  · decide
  · dsimp only
    split_ifs with hg
    · exact hd
    · dsimp only
      have hgpos : 0 < Nat.gcd n.natAbs d.natAbs :=
        Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (ne_of_gt hd))
      have hgle : Nat.gcd n.natAbs d.natAbs ≤ d.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hd)) (Nat.gcd_dvd_right _ _)
      have hd_eq : (d.natAbs : Int) = d := Int.natAbs_of_nonneg (le_of_lt hd)
      have hle : (Nat.gcd n.natAbs d.natAbs : Int) ≤ d := by rw [← hd_eq]; exact_mod_cast hgle
      have hgposI : (0 : Int) < (Nat.gcd n.natAbs d.natAbs : Int) := by exact_mod_cast hgpos
      have hdiv : 1 ≤ Int.ediv d (Int.ofNat (Nat.gcd n.natAbs d.natAbs)) :=
        Int.le_ediv_of_mul_le hgposI (by simpa using hle)
      omega

private lemma qnorm_val' {n d : Int} (hd : 0 < d) : qVal (qnorm n d) = (n : ℝ) / (d : ℝ) := by
  unfold qnorm qVal
  split_ifs with h0
  · rw [ieq_iff] at h0; subst h0; simp [q0]
  · dsimp only
    split_ifs with hg
    · rfl
    · dsimp only
      set g : Int := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
      have hgpos : 0 < g := by
        dsimp [g]; exact_mod_cast Nat.gcd_pos_of_pos_right n.natAbs (Int.natAbs_pos.mpr (ne_of_gt hd))
      have hn_eq : Int.ediv n g * g = n := Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      have hd_eq : Int.ediv d g * g = d := Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
      have hnR : ((Int.ediv n g : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      have hdR : ((Int.ediv d g : Int) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hgpos
      have hdR0 : (d : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      have hdg0 : ((Int.ediv d g : Int) : ℝ) ≠ 0 := fun h => hdR0 (by rw [← hdR, h, zero_mul])
      rw [div_eq_div_iff hdg0 hdR0]
      apply mul_right_cancel₀ hgR
      calc ((Int.ediv n g : Int) : ℝ) * (d : ℝ) * (g : ℝ)
          = (((Int.ediv n g : Int) : ℝ) * (g : ℝ)) * (d : ℝ) := by ring
        _ = (n : ℝ) * (d : ℝ) := by rw [hnR]
        _ = (n : ℝ) * (((Int.ediv d g : Int) : ℝ) * (g : ℝ)) := by rw [hdR]
        _ = (n : ℝ) * ((Int.ediv d g : Int) : ℝ) * (g : ℝ) := by ring

private lemma qadd_ok {a b : Q} (ha : qOk a) (hb : qOk b) : qOk (qadd a b) := by
  unfold qadd; split_ifs with h1 h2 h3
  · exact hb
  · exact ha
  · exact qnorm_ok ha
  · exact qnorm_ok (mul_pos ha hb)

private lemma qadd_val {a b : Q} (ha : qOk a) (hb : qOk b) :
    qVal (qadd a b) = qVal a + qVal b := by
  unfold qadd; split_ifs with h1 h2 h3
  · rw [ieq_iff] at h1; unfold qVal; rw [h1]; simp
  · rw [ieq_iff] at h2; unfold qVal; rw [h2]; simp
  · rw [ieq_iff] at h3; simp only [int_add_eq]; rw [qnorm_val' ha]; unfold qVal
    simp only [Int.cast_add, h3]; rw [add_div]
  · simp only [int_add_eq, int_mul_eq]; rw [qnorm_val' (mul_pos ha hb)]; unfold qVal
    simp only [Int.cast_add, Int.cast_mul]
    have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
    have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    field_simp [ha0, hb0]

private lemma qsub_ok {a b : Q} (ha : qOk a) (hb : qOk b) : qOk (qsub a b) := by
  unfold qsub; split_ifs with h1 h2 h3
  · exact ha
  · exact hb
  · exact qnorm_ok ha
  · exact qnorm_ok (mul_pos ha hb)

private lemma qsub_val {a b : Q} (ha : qOk a) (hb : qOk b) :
    qVal (qsub a b) = qVal a - qVal b := by
  unfold qsub; split_ifs with h1 h2 h3
  · rw [ieq_iff] at h1; unfold qVal; rw [h1]; simp
  · rw [ieq_iff] at h2; unfold qVal; rw [h2]; simp [int_neg_eq, neg_div]
  · rw [ieq_iff] at h3; simp only [int_sub_eq]; rw [qnorm_val' ha]; unfold qVal
    simp only [Int.cast_sub, h3]; rw [sub_div]
  · simp only [int_sub_eq, int_mul_eq]; rw [qnorm_val' (mul_pos ha hb)]; unfold qVal
    simp only [Int.cast_sub, Int.cast_mul]
    have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
    have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    field_simp [ha0, hb0]

private lemma qneg_ok {a : Q} (ha : qOk a) : qOk (qneg a) := ha
private lemma qneg_val (a : Q) : qVal (qneg a) = -qVal a := by
  unfold qneg qVal; simp [int_neg_eq, neg_div]

private lemma qmul_ok {a b : Q} (ha : qOk a) (hb : qOk b) : qOk (qmul a b) := by
  unfold qmul; split_ifs
  · exact show (0 : Int) < 1 by decide
  · exact qnorm_ok (mul_pos ha hb)

private lemma qmul_val {a b : Q} (ha : qOk a) (hb : qOk b) :
    qVal (qmul a b) = qVal a * qVal b := by
  unfold qmul; split_ifs with h0
  · rw [Bool.or_eq_true, ieq_iff, ieq_iff] at h0
    unfold qVal q0; rcases h0 with h | h <;> simp [h]
  · simp only [int_mul_eq]; rw [qnorm_val' (mul_pos ha hb)]; unfold qVal
    simp only [Int.cast_mul]; ring

private lemma qdiv_ok {a b : Q} (ha : qOk a) (hb : qOk b) (hbn : b.num ≠ 0) :
    qOk (qdiv a b) := by
  unfold qdiv; split_ifs with h1 h2
  · exact show (0 : Int) < 1 by decide
  · rw [ilt_iff] at h2; exact qnorm_ok (mul_pos ha h2)
  · have hneg : 0 < -b.num := by
      have : ¬(0 < b.num) := fun h => h2 ((ilt_iff 0 b.num).mpr h)
      omega
    exact qnorm_ok (mul_pos ha hneg)

private lemma qdiv_val {a b : Q} (ha : qOk a) (hb : qOk b) (hbn : b.num ≠ 0) :
    qVal (qdiv a b) = qVal a / qVal b := by
  unfold qdiv; split_ifs with h1 h2
  · rw [ieq_iff] at h1; unfold qVal q0; simp [h1]
  · rw [ilt_iff] at h2
    simp only [int_mul_eq]; rw [qnorm_val' (mul_pos ha h2)]; unfold qVal
    simp only [Int.cast_mul]
    have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
    have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    have hbn0 : (b.num : ℝ) ≠ 0 := by exact_mod_cast hbn
    field_simp [ha0, hb0, hbn0]
  · have hneg : 0 < -b.num := by
      have : ¬(0 < b.num) := fun h => h2 ((ilt_iff 0 b.num).mpr h)
      omega
    simp only [int_mul_eq, int_neg_eq]; rw [qnorm_val' (mul_pos ha hneg)]; unfold qVal
    simp only [Int.cast_mul, Int.cast_neg]
    have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
    have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    have hbn0 : (b.num : ℝ) ≠ 0 := by exact_mod_cast hbn
    field_simp [ha0, hb0, hbn0]

private lemma memIv_qToIv {q : Q} (hq : qOk q) : memIv (qVal q) (qToIv q) := by
  unfold qToIv
  split_ifs with h0 h1
  · rw [ieq_iff] at h0; unfold qVal; rw [h0]; simp [memIv_iv0]
  · rw [ieq_iff] at h1; unfold qVal; rw [h1]; simp [memIv_ic]
  · unfold memIv qVal; dsimp only; simp only [int_mul_eq]
    have hdR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hq
    have hfd := fdiv_le_R (a := q.num * S) hq
    have hcd := le_cdiv_R (a := q.num * S) hq
    simp only [Int.cast_mul] at hfd hcd
    have hqS : (q.num : ℝ) / (q.den : ℝ) * (S : ℝ) * (q.den : ℝ) = (q.num : ℝ) * (S : ℝ) := by
      field_simp [ne_of_gt hdR]
    constructor
    · exact le_of_mul_le_mul_right (calc
        ((fdiv (q.num * S) q.den : Int) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (S : ℝ) := hfd
        _ = (q.num : ℝ) / (q.den : ℝ) * (S : ℝ) * (q.den : ℝ) := hqS.symm) hdR
    · exact le_of_mul_le_mul_right (calc
        (q.num : ℝ) / (q.den : ℝ) * (S : ℝ) * (q.den : ℝ) = (q.num : ℝ) * (S : ℝ) := hqS
        _ ≤ ((cdiv (q.num * S) q.den : Int) : ℝ) * (q.den : ℝ) := hcd) hdR

structure YS where
  c0 : Q
  c1 : Q
  c2 : Q
  rem : Iv

def forceYS {α : Type} (x : YS) (k : YS → α) : α :=
  match x with
  | ⟨c0, c1, c2, rem⟩ =>
    forceQ c0 fun c0' => forceQ c1 fun c1' => forceQ c2 fun c2' => forceIv rem fun rem' =>
    k ⟨c0', c1', c2', rem'⟩

@[simp] private lemma forceYS_eq {α : Type} (x : YS) (k : YS → α) : forceYS x k = k x := by
  cases x; simp [forceYS]

def Y0 : YS := ⟨q0, q0, q0, iv0⟩
def Y1 : YS := ⟨q1, q0, q0, iv0⟩
def Y2 : YS := ⟨q2, q0, q0, iv0⟩
def Y3 : YS := ⟨q3, q0, q0, iv0⟩
def Y4 : YS := ⟨q4, q0, q0, iv0⟩

def yToIv (Iy Iy2 Iy3 : Iv) (x : YS) : Iv :=
  iadd (iadd (qToIv x.c0) (imul (qToIv x.c1) Iy))
       (iadd (imul (qToIv x.c2) Iy2) (imul Iy3 x.rem))

def yDivYk (Iy Iy2 Iy3 : Iv) (k : Nat) (x : YS) : Iv :=
  match k with
  | 0 => yToIv Iy Iy2 Iy3 x
  | 1 => iadd (qToIv x.c1) (iadd (imul (qToIv x.c2) Iy) (imul Iy2 x.rem))
  | 2 => iadd (qToIv x.c2) (imul Iy x.rem)
  | _ => x.rem

def yLeadPow (x : YS) : Nat :=
  if !ieq x.c0.num 0 then 0
  else if !ieq x.c1.num 0 then 1
  else if !ieq x.c2.num 0 then 2
  else 3

def yadd (x y : YS) : YS := ⟨qadd x.c0 y.c0, qadd x.c1 y.c1, qadd x.c2 y.c2, iadd x.rem y.rem⟩
def ysub (x y : YS) : YS := ⟨qsub x.c0 y.c0, qsub x.c1 y.c1, qsub x.c2 y.c2, isub x.rem y.rem⟩
def yneg (x : YS) : YS := ⟨qneg x.c0, qneg x.c1, qneg x.c2, ineg x.rem⟩

def ymul (Iy Iy2 Iy3 : Iv) (x y : YS) : YS :=
  let c0 := qmul x.c0 y.c0
  let c1 := qadd (qmul x.c0 y.c1) (qmul x.c1 y.c0)
  let c2 := qadd (qadd (qmul x.c0 y.c2) (qmul x.c1 y.c1)) (qmul x.c2 y.c0)
  let c3 := qToIv (qadd (qmul x.c1 y.c2) (qmul x.c2 y.c1))
  let c4 := qToIv (qmul x.c2 y.c2)
  let xv := iadd (iadd (qToIv x.c0) (imul (qToIv x.c1) Iy)) (imul (qToIv x.c2) Iy2)
  let yv := iadd (iadd (qToIv y.c0) (imul (qToIv y.c1) Iy)) (imul (qToIv y.c2) Iy2)
  let rem := iadd (iadd c3 (imul c4 Iy)) (iadd (iadd (imul xv y.rem) (imul yv x.rem)) (imul Iy3 (imul x.rem y.rem)))
  ⟨c0, c1, c2, rem⟩

def yhas0 (Iy Iy2 Iy3 : Iv) (x : YS) : Bool := has0 (yDivYk Iy Iy2 Iy3 (yLeadPow x) x)

def ysolveLin (Iy Iy2 Iy3 : Iv) (A B : YS) (cur : Iv) : Option Iv :=
  let k := min (yLeadPow A) (yLeadPow B)
  forceIv (yDivYk Iy Iy2 Iy3 k A) fun Ai =>
  forceIv (yDivYk Iy Iy2 Iy3 k B) fun Bi =>
  if !has0 Ai then inter cur (idiv Bi Ai)
  else match inter Bi (imul Ai cur) with
  | none => none
  | some _ => some cur

def ysolveToYS (Iy Iy2 Iy3 : Iv) (A B : YS) : Option YS :=
  if yLeadPow A != 0 then none
  else
    forceIv (yToIv Iy Iy2 Iy3 A) fun Ai =>
    if has0 Ai then none
    else
      let t0 := qdiv B.c0 A.c0
      let t1 := qdiv (qsub B.c1 (qmul A.c1 t0)) A.c0
      let t2 := qdiv (qsub (qsub B.c2 (qmul A.c1 t1)) (qmul A.c2 t0)) A.c0
      let diff := ysub B (ymul Iy Iy2 Iy3 A ⟨t0, t1, t2, iv0⟩)
      some ⟨t0, t1, t2, idiv diff.rem Ai⟩

def ygram014 (Iy Iy2 Iy3 : Iv) (Yb4m Y2mb d0 d1 d4 : YS) : YS :=
  forceYS (ysub (yadd Y1 d0) d1) fun u1 =>
  forceYS (ysub (yadd Y1 d0) d4) fun u4 =>
  let t1 := ymul Iy Iy2 Iy3 Yb4m d0
  let t2 := ymul Iy Iy2 Iy3 Y2mb (ymul Iy Iy2 Iy3 u1 u4)
  ysub (yadd t1 t2) (yadd (ymul Iy Iy2 Iy3 u1 u1) (ymul Iy Iy2 Iy3 u4 u4))

private def memYS (y : ℝ) (v : ℝ) (x : YS) : Prop :=
  qOk x.c0 ∧ qOk x.c1 ∧ qOk x.c2 ∧
  ∃ r : ℝ, v = qVal x.c0 + qVal x.c1 * y + qVal x.c2 * y ^ 2 + y ^ 3 * r ∧ memIv r x.rem

private lemma memYS_Y0 (y : ℝ) : memYS y 0 Y0 :=
  ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [Y0, qVal, q0], memIv_iv0⟩
private lemma memYS_Y1 (y : ℝ) : memYS y 1 Y1 :=
  ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [Y1, qVal, q0, q1], memIv_iv0⟩
private lemma memYS_Y2 (y : ℝ) : memYS y 2 Y2 :=
  ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [Y2, qVal, q0, q2], memIv_iv0⟩
private lemma memYS_Y3 (y : ℝ) : memYS y 3 Y3 :=
  ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [Y3, qVal, q0, q3], memIv_iv0⟩
private lemma memYS_Y4 (y : ℝ) : memYS y 4 Y4 :=
  ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [Y4, qVal, q0, q4], memIv_iv0⟩

private lemma memYS_yadd {y v1 v2 : ℝ} {x z : YS} (hx : memYS y v1 x) (hz : memYS y v2 z) :
    memYS y (v1 + v2) (yadd x z) := by
  rcases hx with ⟨h0, h1, h2, r1, hr1, hm1⟩
  rcases hz with ⟨g0, g1, g2, r2, hr2, hm2⟩
  refine ⟨qadd_ok h0 g0, qadd_ok h1 g1, qadd_ok h2 g2, r1 + r2, ?_, memIv_iadd hm1 hm2⟩
  unfold yadd; dsimp only; rw [qadd_val h0 g0, qadd_val h1 g1, qadd_val h2 g2, hr1, hr2]; ring

private lemma memYS_ysub {y v1 v2 : ℝ} {x z : YS} (hx : memYS y v1 x) (hz : memYS y v2 z) :
    memYS y (v1 - v2) (ysub x z) := by
  rcases hx with ⟨h0, h1, h2, r1, hr1, hm1⟩
  rcases hz with ⟨g0, g1, g2, r2, hr2, hm2⟩
  refine ⟨qsub_ok h0 g0, qsub_ok h1 g1, qsub_ok h2 g2, r1 - r2, ?_, memIv_isub hm1 hm2⟩
  unfold ysub; dsimp only; rw [qsub_val h0 g0, qsub_val h1 g1, qsub_val h2 g2, hr1, hr2]; ring

private lemma memYS_yneg {y v : ℝ} {x : YS} (hx : memYS y v x) : memYS y (-v) (yneg x) := by
  rcases hx with ⟨h0, h1, h2, r, hr, hm⟩
  refine ⟨qneg_ok h0, qneg_ok h1, qneg_ok h2, -r, ?_, memIv_ineg hm⟩
  unfold yneg; dsimp only; rw [qneg_val, qneg_val, qneg_val, hr]; ring

private lemma memYS_ymul {y v1 v2 : ℝ} {Iy Iy2 Iy3 : Iv} {x z : YS}
    (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hx : memYS y v1 x) (hz : memYS y v2 z) :
    memYS y (v1 * v2) (ymul Iy Iy2 Iy3 x z) := by
  rcases hx with ⟨h0, h1, h2, r1, hr1, hm1⟩
  rcases hz with ⟨g0, g1, g2, r2, hr2, hm2⟩
  have hc0ok := qmul_ok h0 g0
  have hc1ok := qadd_ok (qmul_ok h0 g1) (qmul_ok h1 g0)
  have hc2ok := qadd_ok (qadd_ok (qmul_ok h0 g2) (qmul_ok h1 g1)) (qmul_ok h2 g0)
  have hc3ok := qadd_ok (qmul_ok h1 g2) (qmul_ok h2 g1)
  have hc4ok := qmul_ok h2 g2
  have hxv := memIv_iadd (memIv_iadd (memIv_qToIv h0) (memIv_imul (memIv_qToIv h1) hy)) (memIv_imul (memIv_qToIv h2) hy2)
  have hyv := memIv_iadd (memIv_iadd (memIv_qToIv g0) (memIv_imul (memIv_qToIv g1) hy)) (memIv_imul (memIv_qToIv g2) hy2)
  have hrem := memIv_iadd
    (memIv_iadd (memIv_qToIv hc3ok) (memIv_imul (memIv_qToIv hc4ok) hy))
    (memIv_iadd (memIv_iadd (memIv_imul hxv hm2) (memIv_imul hyv hm1)) (memIv_imul hy3 (memIv_imul hm1 hm2)))
  refine ⟨hc0ok, hc1ok, hc2ok, _, ?_, hrem⟩
  unfold ymul; dsimp only
  rw [qmul_val h0 g0, qadd_val (qmul_ok h0 g1) (qmul_ok h1 g0), qmul_val h0 g1, qmul_val h1 g0,
      qadd_val (qadd_ok (qmul_ok h0 g2) (qmul_ok h1 g1)) (qmul_ok h2 g0),
      qadd_val (qmul_ok h0 g2) (qmul_ok h1 g1), qmul_val h0 g2, qmul_val h1 g1, qmul_val h2 g0,
      qadd_val (qmul_ok h1 g2) (qmul_ok h2 g1), qmul_val h1 g2, qmul_val h2 g1, qmul_val h2 g2,
      hr1, hr2]
  ring

private lemma memYS_toIv {y v : ℝ} {Iy Iy2 Iy3 : Iv} {x : YS}
    (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hx : memYS y v x) : memIv v (yToIv Iy Iy2 Iy3 x) := by
  rcases hx with ⟨h0, h1, h2, r, hr, hm⟩
  unfold yToIv; rw [hr]
  have := memIv_iadd (memIv_iadd (memIv_qToIv h0) (memIv_imul (memIv_qToIv h1) hy))
    (memIv_iadd (memIv_imul (memIv_qToIv h2) hy2) (memIv_imul hy3 hm))
  convert this using 1; ring

private lemma memYS_divYk {y v : ℝ} {Iy Iy2 Iy3 : Iv} {x : YS} {k : Nat}
    (hy0 : 0 < y) (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hx : memYS y v x) (hk : k ≤ yLeadPow x) :
    memIv (v / y ^ k) (yDivYk Iy Iy2 Iy3 k x) := by
  have hlead : (k ≥ 1 → qVal x.c0 = 0) ∧ (k ≥ 2 → qVal x.c1 = 0) ∧ (k ≥ 3 → qVal x.c2 = 0) := by
    have hnot : ∀ n : Int, ¬((!ieq n 0) = true) → n = 0 := fun n h =>
      (ieq_iff n 0).mp (by cases hc : ieq n 0 with | false => exact absurd (by simp [hc]) h | true => rfl)
    unfold yLeadPow at hk
    split_ifs at hk with h0 h1 h2
    · refine ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    · refine ⟨fun _ => by simp [qVal, hnot _ h0], fun h => by omega, fun h => by omega⟩
    · refine ⟨fun _ => by simp [qVal, hnot _ h0], fun _ => by simp [qVal, hnot _ h1], fun h => by omega⟩
    · refine ⟨fun _ => by simp [qVal, hnot _ h0], fun _ => by simp [qVal, hnot _ h1], fun _ => by simp [qVal, hnot _ h2]⟩
  have hy_ne : y ≠ 0 := ne_of_gt hy0
  rcases hx with ⟨h0, h1, h2, r, hr, hm⟩
  match k with
  | 0 =>
    simp only [pow_zero, div_one, yDivYk]
    exact memYS_toIv hy hy2 hy3 ⟨h0, h1, h2, r, hr, hm⟩
  | 1 =>
    simp only [pow_one, yDivYk]
    have hc0 : qVal x.c0 = 0 := hlead.1 (by omega)
    have hval : v / y = qVal x.c1 + (qVal x.c2 * y + y ^ 2 * r) := by
      rw [hr, hc0]; field_simp [hy_ne]; ring
    rw [hval]
    exact memIv_iadd (memIv_qToIv h1) (memIv_iadd (memIv_imul (memIv_qToIv h2) hy) (memIv_imul hy2 hm))
  | 2 =>
    simp only [yDivYk]
    have hc0 : qVal x.c0 = 0 := hlead.1 (by omega)
    have hc1 : qVal x.c1 = 0 := hlead.2.1 (by omega)
    have hval : v / y ^ 2 = qVal x.c2 + y * r := by
      rw [hr, hc0, hc1]; field_simp [hy_ne]; ring
    rw [hval]
    exact memIv_iadd (memIv_qToIv h2) (memIv_imul hy hm)
  | m + 3 =>
    have hle3 : yLeadPow x ≤ 3 := by unfold yLeadPow; split_ifs <;> omega
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [zero_add, yDivYk]
    have hc0 : qVal x.c0 = 0 := hlead.1 (by omega)
    have hc1 : qVal x.c1 = 0 := hlead.2.1 (by omega)
    have hc2 : qVal x.c2 = 0 := hlead.2.2 (by omega)
    have hval : v / y ^ 3 = r := by
      rw [hr, hc0, hc1, hc2]; simp only [zero_mul, zero_add]; field_simp [hy_ne]
    rw [hval]; exact hm

private lemma memYS_yhas0 {y : ℝ} {Iy Iy2 Iy3 : Iv} {x : YS}
    (hy0 : 0 < y) (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hx : memYS y 0 x) : yhas0 Iy Iy2 Iy3 x = true := by
  unfold yhas0
  have hd := memYS_divYk (k := yLeadPow x) hy0 hy hy2 hy3 hx (le_refl _)
  rw [zero_div] at hd
  exact memIv_has0 hd

private lemma ysolveLin_sound {y aV bV t : ℝ} {Iy Iy2 Iy3 cur : Iv} {A B : YS}
    (hy0 : 0 < y) (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hA : memYS y aV A) (hB : memYS y bV B) (ht : memIv t cur) (heq : aV * t = bV) :
    ∃ cur', ysolveLin Iy Iy2 Iy3 A B cur = some cur' ∧ memIv t cur' := by
  unfold ysolveLin; simp only [forceIv_eq]
  set k := min (yLeadPow A) (yLeadPow B)
  have hAi := memYS_divYk (k := k) hy0 hy hy2 hy3 hA (min_le_left _ _)
  have hBi := memYS_divYk (k := k) hy0 hy hy2 hy3 hB (min_le_right _ _)
  have hkeq : (aV / y ^ k) * t = bV / y ^ k := by rw [← mul_div_right_comm, heq]
  cases h0 : has0 (yDivYk Iy Iy2 Iy3 k A)
  · simp only [Bool.not_false, ↓reduceIte]
    have ha_ne : aV / y ^ k ≠ 0 := fun hz => by
      rw [hz] at hAi; exact Bool.noConfusion (h0.symm.trans (memIv_has0 hAi))
    have ht_eq : t = (bV / y ^ k) / (aV / y ^ k) := (eq_div_iff ha_ne).mpr (by linarith)
    have hdiv := memIv_idiv hBi hAi h0
    rw [← ht_eq] at hdiv
    exact memIv_inter ht hdiv
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hm := memIv_imul hAi ht; rw [hkeq] at hm
    obtain ⟨_, hi, _⟩ := memIv_inter hBi hm
    rw [hi]; exact ⟨cur, rfl, ht⟩

private lemma ysolveToYS_sound {y aV bV t : ℝ} {Iy Iy2 Iy3 : Iv} {A B : YS}
    (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hA : memYS y aV A) (hB : memYS y bV B) (heq : aV * t = bV)
    {Yt : YS} (hres : ysolveToYS Iy Iy2 Iy3 A B = some Yt) :
    memYS y t Yt := by
  unfold ysolveToYS at hres; simp only [forceIv_eq] at hres
  split_ifs at hres with hlp h0
  simp only [Option.some.injEq] at hres
  have hlp0 : yLeadPow A = 0 := by simpa using hlp
  have hAc0_ne : A.c0.num ≠ 0 := by
    unfold yLeadPow at hlp0
    split_ifs at hlp0 with h
    intro hz; rw [(ieq_iff _ _).mpr hz] at h; exact Bool.noConfusion h
  have hAok0 : qOk A.c0 := hA.1
  have hAok1 : qOk A.c1 := hA.2.1
  have hAok2 : qOk A.c2 := hA.2.2.1
  have hBok0 : qOk B.c0 := hB.1
  have hBok1 : qOk B.c1 := hB.2.1
  have hBok2 : qOk B.c2 := hB.2.2.1
  have hAc0_val_ne : qVal A.c0 ≠ 0 := div_ne_zero (by exact_mod_cast hAc0_ne) (by exact_mod_cast ne_of_gt hAok0)
  set t0 := qdiv B.c0 A.c0
  set t1 := qdiv (qsub B.c1 (qmul A.c1 t0)) A.c0
  set t2 := qdiv (qsub (qsub B.c2 (qmul A.c1 t1)) (qmul A.c2 t0)) A.c0
  have ht0ok : qOk t0 := qdiv_ok hBok0 hAok0 hAc0_ne
  have ht1ok : qOk t1 := qdiv_ok (qsub_ok hBok1 (qmul_ok hAok1 ht0ok)) hAok0 hAc0_ne
  have ht2ok : qOk t2 := qdiv_ok (qsub_ok (qsub_ok hBok2 (qmul_ok hAok1 ht1ok)) (qmul_ok hAok2 ht0ok)) hAok0 hAc0_ne
  have ht0v : qVal t0 = qVal B.c0 / qVal A.c0 := qdiv_val hBok0 hAok0 hAc0_ne
  have ht1v : qVal t1 = (qVal B.c1 - qVal A.c1 * qVal t0) / qVal A.c0 := by
    rw [qdiv_val (qsub_ok hBok1 (qmul_ok hAok1 ht0ok)) hAok0 hAc0_ne,
        qsub_val hBok1 (qmul_ok hAok1 ht0ok), qmul_val hAok1 ht0ok]
  have ht2v : qVal t2 = (qVal B.c2 - qVal A.c1 * qVal t1 - qVal A.c2 * qVal t0) / qVal A.c0 := by
    rw [qdiv_val (qsub_ok (qsub_ok hBok2 (qmul_ok hAok1 ht1ok)) (qmul_ok hAok2 ht0ok)) hAok0 hAc0_ne,
        qsub_val (qsub_ok hBok2 (qmul_ok hAok1 ht1ok)) (qmul_ok hAok2 ht0ok),
        qsub_val hBok2 (qmul_ok hAok1 ht1ok), qmul_val hAok1 ht1ok, qmul_val hAok2 ht0ok]
  set poly := qVal t0 + qVal t1 * y + qVal t2 * y ^ 2
  have hpoly : memYS y poly ⟨t0, t1, t2, iv0⟩ := ⟨ht0ok, ht1ok, ht2ok, 0, by simp [poly], memIv_iv0⟩
  have hdiff := memYS_ysub hB (memYS_ymul hy hy2 hy3 hA hpoly)
  rcases hdiff with ⟨hd0, hd1, hd2, rdiff, hrdiff, hmrdiff⟩
  have hc0z : qVal (ysub B (ymul Iy Iy2 Iy3 A ⟨t0, t1, t2, iv0⟩)).c0 = 0 := by
    unfold ysub ymul; dsimp only
    rw [qsub_val hBok0 (qmul_ok hAok0 ht0ok), qmul_val hAok0 ht0ok, ht0v]
    field_simp [hAc0_val_ne]; ring
  have hc1z : qVal (ysub B (ymul Iy Iy2 Iy3 A ⟨t0, t1, t2, iv0⟩)).c1 = 0 := by
    unfold ysub ymul; dsimp only
    rw [qsub_val hBok1 (qadd_ok (qmul_ok hAok0 ht1ok) (qmul_ok hAok1 ht0ok)),
        qadd_val (qmul_ok hAok0 ht1ok) (qmul_ok hAok1 ht0ok),
        qmul_val hAok0 ht1ok, qmul_val hAok1 ht0ok, ht1v]
    field_simp [hAc0_val_ne]; ring
  have hc2z : qVal (ysub B (ymul Iy Iy2 Iy3 A ⟨t0, t1, t2, iv0⟩)).c2 = 0 := by
    unfold ysub ymul; dsimp only
    rw [qsub_val hBok2 (qadd_ok (qadd_ok (qmul_ok hAok0 ht2ok) (qmul_ok hAok1 ht1ok)) (qmul_ok hAok2 ht0ok)),
        qadd_val (qadd_ok (qmul_ok hAok0 ht2ok) (qmul_ok hAok1 ht1ok)) (qmul_ok hAok2 ht0ok),
        qadd_val (qmul_ok hAok0 ht2ok) (qmul_ok hAok1 ht1ok),
        qmul_val hAok0 ht2ok, qmul_val hAok1 ht1ok, qmul_val hAok2 ht0ok, ht2v]
    field_simp [hAc0_val_ne]; ring
  have hAi := memYS_toIv hy hy2 hy3 hA
  have h0f : has0 (yToIv Iy Iy2 Iy3 A) = false := Bool.eq_false_iff.mpr h0
  have ha_ne : aV ≠ 0 := fun hz => by
    rw [hz] at hAi; exact Bool.noConfusion (h0f.symm.trans (memIv_has0 hAi))
  have hdiv := memIv_idiv hmrdiff hAi h0f
  rw [← hres]
  refine ⟨ht0ok, ht1ok, ht2ok, rdiff / aV, ?_, hdiv⟩
  dsimp only
  have hmul_eq : aV * (t - poly) = y ^ 3 * rdiff := by
    rw [hc0z, hc1z, hc2z] at hrdiff
    linear_combination heq + hrdiff
  have ht_sub : t - poly = y ^ 3 * (rdiff / aV) := by
    apply mul_left_cancel₀ ha_ne
    calc aV * (t - poly) = y ^ 3 * rdiff := hmul_eq
      _ = aV * (y ^ 3 * (rdiff / aV)) := by field_simp [ha_ne]
  dsimp [poly] at ht_sub; linarith

private lemma memYS_ygram014 {y b d0 d1 d4 : ℝ} {Iy Iy2 Iy3 : Iv} {Yb4m Y2mb Yd0 Yd1 Yd4 : YS}
    (hy : memIv y Iy) (hy2 : memIv (y ^ 2) Iy2) (hy3 : memIv (y ^ 3) Iy3)
    (hb4 : memYS y (4 * b - b ^ 2) Yb4m) (h2b : memYS y (2 - b) Y2mb)
    (h0 : memYS y d0 Yd0) (h1 : memYS y d1 Yd1) (h4 : memYS y d4 Yd4) :
    memYS y ((4 * b - b ^ 2) * d0 + (2 - b) * (1 + d0 - d1) * (1 + d0 - d4)
      - (1 + d0 - d1) ^ 2 - (1 + d0 - d4) ^ 2) (ygram014 Iy Iy2 Iy3 Yb4m Y2mb Yd0 Yd1 Yd4) := by
  unfold ygram014; simp only [forceYS_eq]
  have hu1 := memYS_ysub (memYS_yadd (memYS_Y1 y) h0) h1
  have hu4 := memYS_ysub (memYS_yadd (memYS_Y1 y) h0) h4
  have ht1 := memYS_ymul hy hy2 hy3 hb4 h0
  have ht2 := memYS_ymul hy hy2 hy3 h2b (memYS_ymul hy hy2 hy3 hu1 hu4)
  have hres := memYS_ysub (memYS_yadd ht1 ht2)
    (memYS_yadd (memYS_ymul hy hy2 hy3 hu1 hu1) (memYS_ymul hy hy2 hy3 hu4 hu4))
  convert hres using 1; ring

structure YsCtx where
  Iy : Iv
  Iy2 : Iv
  Iy3 : Iv
  Ia : Iv
  Ib : Iv
  Ic : Iv
  Ir : Iv
  Ya : YS
  Yb : YS
  Yc : YS
  Yr : YS
  Yy : YS
  Yb4m : YS
  Y2mb : YS
  Y3ma : YS
  Y4ma : YS
  Y1my : YS
  w1_0 : YS
  w1_1 : YS
  w1_2 : YS
  w1_3 : YS
  p10_a : YS
  p10_b : YS
  p10_c : YS
  p11_a : YS
  p11_b : YS
  p11_c : YS
  p12_a : YS
  p12_b : YS
  p12_c : YS
  p13_a : YS
  p13_b : YS
  p13_c : YS
  w2_03 : YS
  w2_12 : YS
  w2_4 : YS
  w2_c : YS
  p203_a : YS
  p203_b : YS
  p203_c : YS
  p212_a : YS
  p212_b : YS
  p212_c : YS
  p24_a : YS
  p24_b : YS
  p24_c : YS

def mkYsCtx {α : Type} (ylo yhi alo ahi : Int) (k : YsCtx → α) : α :=
  let Iy : Iv := ⟨ylo, yhi⟩
  let Ia : Iv := ⟨alo, ahi⟩
  let Ib : Iv := ⟨Int.sub S yhi, Int.sub S ylo⟩
  forceIv (isq Iy) fun Iy2 =>
  forceIv (imul Iy2 Iy) fun Iy3 =>
  forceIv (isq (isub iv1 Ia)) fun Ic =>
  forceIv (idiv iv1 (imul (isub iv3 Ia) (isub iv1 Iy))) fun Iq =>
  forceIv (idiv (iadd iv3 (imul Iq (imul Iy (isub iv1 Iy)))) (imul iv3 (imul (isub iv3 Ia) (isub iv1 Iy)))) fun Iq1 =>
  forceIv (idiv (iadd iv1 (imul Iq (idiv (isub iv1 Iy2) iv3))) (imul (isub iv3 Ia) (isub iv1 Iy))) fun Ir3 =>
  let Ya : YS := ⟨q0, q0, q1_3, Iq1⟩
  let Yb : YS := ⟨q1, qm1, q0, iv0⟩
  forceYS (ymul Iy Iy2 Iy3 (ysub Y1 Ya) (ysub Y1 Ya)) fun Yc =>
  let Yr : YS := ⟨q0, q1_3, q1_3, Ir3⟩
  let Yy : YS := ⟨q0, q1, q0, iv0⟩
  forceIv (yToIv Iy Iy2 Iy3 Yr) fun Ir =>
  forceYS (ysub (ymul Iy Iy2 Iy3 Y4 Yb) (ymul Iy Iy2 Iy3 Yb Yb)) fun Yb4m =>
  forceYS (ysub Y2 Yb) fun Y2mb =>
  forceYS (ysub Y3 Ya) fun Y3ma =>
  forceYS (ysub Y4 Ya) fun Y4ma =>
  let Y1my : YS := ⟨q1, qm1, q0, iv0⟩
  let oma := ysub Y1 Ya
  let w1_0 := yneg Y1
  let w1_1 := yneg oma
  let w1_2 := oma
  let w1_3 := Y1
  forceYS (ymul Iy Iy2 Iy3 w1_0 Ya) fun p10_a =>
  forceYS (ymul Iy Iy2 Iy3 w1_0 Yb) fun p10_b =>
  forceYS (ymul Iy Iy2 Iy3 w1_0 Yc) fun p10_c =>
  forceYS (ymul Iy Iy2 Iy3 w1_1 Ya) fun p11_a =>
  forceYS (ymul Iy Iy2 Iy3 w1_1 Yb) fun p11_b =>
  forceYS (ymul Iy Iy2 Iy3 w1_1 Yc) fun p11_c =>
  forceYS (ymul Iy Iy2 Iy3 w1_2 Ya) fun p12_a =>
  forceYS (ymul Iy Iy2 Iy3 w1_2 Yb) fun p12_b =>
  forceYS (ymul Iy Iy2 Iy3 w1_2 Yc) fun p12_c =>
  forceYS (ymul Iy Iy2 Iy3 w1_3 Ya) fun p13_a =>
  forceYS (ymul Iy Iy2 Iy3 w1_3 Yb) fun p13_b =>
  forceYS (ymul Iy Iy2 Iy3 w1_3 Yc) fun p13_c =>
  forceYS (ysub Y2 Yr) fun w2_03 =>
  forceYS (yneg (yadd Y2 (ymul Iy Iy2 Iy3 Yr Y3ma))) fun w2_12 =>
  forceYS (ymul Iy Iy2 Iy3 Y2 (ymul Iy Iy2 Iy3 Yr Y4ma)) fun w2_4 =>
  forceYS (ymul Iy Iy2 Iy3 Y2 (ysub Yr Yy)) fun w2_c =>
  forceYS (ymul Iy Iy2 Iy3 w2_03 Ya) fun p203_a =>
  forceYS (ymul Iy Iy2 Iy3 w2_03 Yb) fun p203_b =>
  forceYS (ymul Iy Iy2 Iy3 w2_03 Yc) fun p203_c =>
  forceYS (ymul Iy Iy2 Iy3 w2_12 Ya) fun p212_a =>
  forceYS (ymul Iy Iy2 Iy3 w2_12 Yb) fun p212_b =>
  forceYS (ymul Iy Iy2 Iy3 w2_12 Yc) fun p212_c =>
  forceYS (ymul Iy Iy2 Iy3 w2_4 Ya) fun p24_a =>
  forceYS (ymul Iy Iy2 Iy3 w2_4 Yb) fun p24_b =>
  forceYS (ymul Iy Iy2 Iy3 w2_4 Yc) fun p24_c =>
  k ⟨Iy, Iy2, Iy3, Ia, Ib, Ic, Ir, Ya, Yb, Yc, Yr, Yy, Yb4m, Y2mb, Y3ma, Y4ma, Y1my,
     w1_0, w1_1, w1_2, w1_3, p10_a, p10_b, p10_c, p11_a, p11_b, p11_c,
     p12_a, p12_b, p12_c, p13_a, p13_b, p13_c,
     w2_03, w2_12, w2_4, w2_c, p203_a, p203_b, p203_c, p212_a, p212_b, p212_c, p24_a, p24_b, p24_c⟩

private lemma mkYsCtx_eq {α : Type} (ylo yhi alo ahi : Int) (k : YsCtx → α) :
    mkYsCtx ylo yhi alo ahi k = k (mkYsCtx ylo yhi alo ahi id) := by
  unfold mkYsCtx; simp only [forceIv_eq, forceYS_eq, id_eq]

def stepYS (acc : YS × YS × YS) (wt pa pb pc : YS) (v : Nat) : YS × YS × YS :=
  match v with
  | 0 => (acc.1, acc.2.1, yadd acc.2.2 pa)
  | 1 => (acc.1, acc.2.1, yadd acc.2.2 pb)
  | 2 => (acc.1, acc.2.1, yadd acc.2.2 pc)
  | 3 => (yadd acc.1 wt, acc.2.1, acc.2.2)
  | _ => (acc.1, yadd acc.2.1 wt, acc.2.2)

def getDsYs (ctx : YsCtx) (t1 t2 : Iv) (v : Nat) : Iv :=
  match v with
  | 0 => ctx.Ia
  | 1 => ctx.Ib
  | 2 => ctx.Ic
  | 3 => t1
  | _ => t2

def getYsOpt (ctx : YsCtx) (Yt1 Yt2 : Option YS) (v : Nat) : Option YS :=
  match v with
  | 0 => some ctx.Ya
  | 1 => some ctx.Yb
  | 2 => some ctx.Yc
  | 3 => Yt1
  | _ => Yt2

def evalYsW (ctx : YsCtx) (w : Word) : Option (Iv × Iv) :=
  let Iy := ctx.Iy; let Iy2 := ctx.Iy2; let Iy3 := ctx.Iy3
  let u1 := w.w0 == 3 || w.w1 == 3 || w.w2 == 3 || w.w3 == 3 || w.w4 == 3
  let u2 := w.w0 == 4 || w.w1 == 4 || w.w2 == 4 || w.w3 == 4 || w.w4 == 4
  let c1 :=
    stepYS
      (stepYS
        (stepYS
          (stepYS (Y0, Y0, Y0) ctx.w1_0 ctx.p10_a ctx.p10_b ctx.p10_c w.w0)
          ctx.w1_1 ctx.p11_a ctx.p11_b ctx.p11_c w.w1)
        ctx.w1_2 ctx.p12_a ctx.p12_b ctx.p12_c w.w2)
      ctx.w1_3 ctx.p13_a ctx.p13_b ctx.p13_c w.w3
  let c2 :=
    stepYS
      (stepYS
        (stepYS
          (stepYS
            (stepYS (Y0, Y0, ctx.w2_c) ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w0)
            ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w1)
          ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w2)
        ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w3)
      ctx.w2_4 ctx.p24_a ctx.p24_b ctx.p24_c w.w4
  forceYS c1.1 fun c1_0 =>
  forceYS c1.2.1 fun c1_1 =>
  forceYS c1.2.2 fun c1_2 =>
  forceYS c2.1 fun c2_0 =>
  forceYS c2.2.1 fun c2_1 =>
  forceYS c2.2.2 fun c2_2 =>
  let post (t1 t2 : Iv) (Yt1 Yt2 : Option YS) : Option (Iv × Iv) :=
    forceIv t1 fun t1 =>
    forceIv t2 fun t2 =>
    let y0 := getYsOpt ctx Yt1 Yt2 w.w0
    let y1 := getYsOpt ctx Yt1 Yt2 w.w1
    let y2 := getYsOpt ctx Yt1 Yt2 w.w2
    let y3 := getYsOpt ctx Yt1 Yt2 w.w3
    let y4 := getYsOpt ctx Yt1 Yt2 w.w4
    let ok014 := match y0, y1, y4 with
      | some a0, some a1, some a4 => yhas0 Iy Iy2 Iy3 (ygram014 Iy Iy2 Iy3 ctx.Yb4m ctx.Y2mb a0 a1 a4)
      | _, _, _ => true
    if !ok014 then none
    else
      let ok324 := match y3, y2, y4 with
        | some a3, some a2, some a4 => yhas0 Iy Iy2 Iy3 (ygram014 Iy Iy2 Iy3 ctx.Yb4m ctx.Y2mb a3 a2 a4)
        | _, _, _ => true
      if !ok324 then none
      else
        let okQ := match y0, y1, y2, y3, y4 with
          | some a0, some a1, some a2, some a3, some a4 =>
            forceYS (ymul Iy Iy2 Iy3 ctx.Y3ma ctx.Y1my) fun Y3m1m =>
            forceYS (yadd (ysub (yadd (yadd a0 a3) (ymul Iy Iy2 Iy3 ctx.Y3ma (yadd a1 a2)))
                                (yadd (ymul Iy Iy2 Iy3 Y2 (ymul Iy Iy2 Iy3 ctx.Y4ma a4)) Y2))
                          (ymul Iy Iy2 Iy3 Y2 (ymul Iy Iy2 Iy3 Y3m1m (ysub Y1 ctx.Yr)))) fun N =>
            let lhs := ymul Iy Iy2 Iy3 N N
            let rhs := ymul Iy Iy2 Iy3 Y4 (ymul Iy Iy2 Iy3 Y3m1m (ymul Iy Iy2 Iy3 ctx.Y4ma
              (ysub (ysub (ymul Iy Iy2 Iy3 Y2 (yadd a1 a2)) Y1)
                    (ymul Iy Iy2 Iy3 (ysub a1 a2) (ysub a1 a2)))))
            yhas0 Iy Iy2 Iy3 (ysub lhs rhs)
          | _, _, _, _, _ =>
            let d0 := getDsYs ctx t1 t2 w.w0
            let d1 := getDsYs ctx t1 t2 w.w1
            let d2 := getDsYs ctx t1 t2 w.w2
            let d3 := getDsYs ctx t1 t2 w.w3
            let d4 := getDsYs ctx t1 t2 w.w4
            forceIv (imul (isub iv3 ctx.Ia) (isub iv1 Iy)) fun I3m1m =>
            let N := iadd (isub (iadd (iadd d0 d3) (imul (isub iv3 ctx.Ia) (iadd d1 d2)))
                                (iadd (iadd2 (imul (isub iv4 ctx.Ia) d4)) iv2))
                          (iadd2 (imul I3m1m (isub iv1 ctx.Ir)))
            let lhs := isq N
            let rhs := imul iv4 (imul I3m1m (imul (isub iv4 ctx.Ia)
              (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))))
            has0 (isub lhs rhs)
        if !okQ then none else some (t1, t2)
  if !u1 && !u2 then
    if !yhas0 Iy Iy2 Iy3 c1_2 || !yhas0 Iy Iy2 Iy3 c2_2 then none
    else post iv01 iv01 none none
  else if u1 && !u2 then
    match ysolveLin Iy Iy2 Iy3 c1_0 (yneg c1_2) iv01 with
    | none => none
    | some t1a =>
      match ysolveLin Iy Iy2 Iy3 c2_0 (yneg c2_2) t1a with
      | none => none
      | some t1b =>
        let Yt1 := match ysolveToYS Iy Iy2 Iy3 c1_0 (yneg c1_2) with
          | some y => some y
          | none => ysolveToYS Iy Iy2 Iy3 c2_0 (yneg c2_2)
        match Yt1 with
        | none => post t1b ⟨t1b.lo, S⟩ none none
        | some yt =>
          forceYS yt fun yt =>
          if !yhas0 Iy Iy2 Iy3 (yadd (ymul Iy Iy2 Iy3 c1_0 yt) c1_2) ||
             !yhas0 Iy Iy2 Iy3 (yadd (ymul Iy Iy2 Iy3 c2_0 yt) c2_2) then none
          else match inter t1b (yToIv Iy Iy2 Iy3 yt) with
          | none => none
          | some t1 => post t1 ⟨t1.lo, S⟩ (some yt) none
  else if u2 && !u1 then
    match ysolveLin Iy Iy2 Iy3 c1_1 (yneg c1_2) iv01 with
    | none => none
    | some t2a =>
      match ysolveLin Iy Iy2 Iy3 c2_1 (yneg c2_2) t2a with
      | none => none
      | some t2b =>
        let Yt2 := match ysolveToYS Iy Iy2 Iy3 c1_1 (yneg c1_2) with
          | some y => some y
          | none => ysolveToYS Iy Iy2 Iy3 c2_1 (yneg c2_2)
        match Yt2 with
        | none => post ⟨0, t2b.hi⟩ t2b none none
        | some yt =>
          forceYS yt fun yt =>
          if !yhas0 Iy Iy2 Iy3 (yadd (ymul Iy Iy2 Iy3 c1_1 yt) c1_2) ||
             !yhas0 Iy Iy2 Iy3 (yadd (ymul Iy Iy2 Iy3 c2_1 yt) c2_2) then none
          else match inter t2b (yToIv Iy Iy2 Iy3 yt) with
          | none => none
          | some t2 => post ⟨0, t2.hi⟩ t2 none (some yt)
  else
    forceYS (ysub (ymul Iy Iy2 Iy3 c1_0 c2_1) (ymul Iy Iy2 Iy3 c1_1 c2_0)) fun det =>
    forceYS (ysub (ymul Iy Iy2 Iy3 c1_1 c2_2) (ymul Iy Iy2 Iy3 c2_1 c1_2)) fun N1 =>
    forceYS (ysub (ymul Iy Iy2 Iy3 c2_0 c1_2) (ymul Iy Iy2 Iy3 c1_0 c2_2)) fun N2 =>
    match ysolveLin Iy Iy2 Iy3 det N1 iv01, ysolveLin Iy Iy2 Iy3 det N2 iv01 with
    | some t1a, some t2a =>
      let Yt1 := ysolveToYS Iy Iy2 Iy3 det N1
      let Yt2 := ysolveToYS Iy Iy2 Iy3 det N2
      let t1o := match Yt1 with | none => some t1a | some y => inter t1a (yToIv Iy Iy2 Iy3 y)
      let t2o := match Yt2 with | none => some t2a | some y => inter t2a (yToIv Iy Iy2 Iy3 y)
      match t1o, t2o with
      | some t1, some t2 =>
        if ilt t2.hi t1.lo then none
        else post ⟨t1.lo, imin t1.hi t2.hi⟩ ⟨imax t2.lo t1.lo, t2.hi⟩ Yt1 Yt2
      | _, _ => none
    | _, _ => none

def checkYsIv (rp : List Word) (ylo yhi alo ahi : Int) (cols : List Nat) : Bool :=
  let Ia : Iv := ⟨alo, ahi⟩
  let Iy : Iv := ⟨ylo, yhi⟩
  let d1 := imul (isub iv3 Ia) (isub iv1 Iy)
  ilt 0 d1.lo && ilt 0 (imul iv3 d1).lo &&
  mkYsCtx ylo yhi alo ahi fun ctx =>
    forceList (rp.foldr (fun w acc =>
      match evalYsW ctx w with
      | none => acc
      | some r => (w, r) :: (wrev w, r) :: acc) []) fun survs =>
    checkColorAux survs cols

private structure YsCtxOk (a b : ℝ) (ctx : YsCtx) : Prop where
  hy : memIv (1 - b) ctx.Iy
  hy2 : memIv ((1 - b) ^ 2) ctx.Iy2
  hy3 : memIv ((1 - b) ^ 3) ctx.Iy3
  ha : memIv a ctx.Ia
  hb : memIv b ctx.Ib
  hc : memIv ((a - 1) ^ 2) ctx.Ic
  hr : memIv (a / (1 - b)) ctx.Ir
  hYa : memYS (1 - b) a ctx.Ya
  hYb : memYS (1 - b) b ctx.Yb
  hYc : memYS (1 - b) ((a - 1) ^ 2) ctx.Yc
  hYr : memYS (1 - b) (a / (1 - b)) ctx.Yr
  hYy : memYS (1 - b) (1 - b) ctx.Yy
  hYb4m : memYS (1 - b) (4 * b - b ^ 2) ctx.Yb4m
  hY2mb : memYS (1 - b) (2 - b) ctx.Y2mb
  hY3ma : memYS (1 - b) (3 - a) ctx.Y3ma
  hY4ma : memYS (1 - b) (4 - a) ctx.Y4ma
  hY1my : memYS (1 - b) (1 - (1 - b)) ctx.Y1my
  hw1_0 : memYS (1 - b) (-1) ctx.w1_0
  hw1_1 : memYS (1 - b) (-(1 - a)) ctx.w1_1
  hw1_2 : memYS (1 - b) (1 - a) ctx.w1_2
  hw1_3 : memYS (1 - b) 1 ctx.w1_3
  hp10_a : memYS (1 - b) ((-1) * a) ctx.p10_a
  hp10_b : memYS (1 - b) ((-1) * b) ctx.p10_b
  hp10_c : memYS (1 - b) ((-1) * (a - 1) ^ 2) ctx.p10_c
  hp11_a : memYS (1 - b) ((-(1 - a)) * a) ctx.p11_a
  hp11_b : memYS (1 - b) ((-(1 - a)) * b) ctx.p11_b
  hp11_c : memYS (1 - b) ((-(1 - a)) * (a - 1) ^ 2) ctx.p11_c
  hp12_a : memYS (1 - b) ((1 - a) * a) ctx.p12_a
  hp12_b : memYS (1 - b) ((1 - a) * b) ctx.p12_b
  hp12_c : memYS (1 - b) ((1 - a) * (a - 1) ^ 2) ctx.p12_c
  hp13_a : memYS (1 - b) (1 * a) ctx.p13_a
  hp13_b : memYS (1 - b) (1 * b) ctx.p13_b
  hp13_c : memYS (1 - b) (1 * (a - 1) ^ 2) ctx.p13_c
  hw2_03 : memYS (1 - b) (2 - a / (1 - b)) ctx.w2_03
  hw2_12 : memYS (1 - b) (-(2 + (a / (1 - b)) * (3 - a))) ctx.w2_12
  hw2_4 : memYS (1 - b) (2 * ((a / (1 - b)) * (4 - a))) ctx.w2_4
  hw2_c : memYS (1 - b) (2 * (a / (1 - b) - (1 - b))) ctx.w2_c
  hp203_a : memYS (1 - b) ((2 - a / (1 - b)) * a) ctx.p203_a
  hp203_b : memYS (1 - b) ((2 - a / (1 - b)) * b) ctx.p203_b
  hp203_c : memYS (1 - b) ((2 - a / (1 - b)) * (a - 1) ^ 2) ctx.p203_c
  hp212_a : memYS (1 - b) ((-(2 + (a / (1 - b)) * (3 - a))) * a) ctx.p212_a
  hp212_b : memYS (1 - b) ((-(2 + (a / (1 - b)) * (3 - a))) * b) ctx.p212_b
  hp212_c : memYS (1 - b) ((-(2 + (a / (1 - b)) * (3 - a))) * (a - 1) ^ 2) ctx.p212_c
  hp24_a : memYS (1 - b) ((2 * ((a / (1 - b)) * (4 - a))) * a) ctx.p24_a
  hp24_b : memYS (1 - b) ((2 * ((a / (1 - b)) * (4 - a))) * b) ctx.p24_b
  hp24_c : memYS (1 - b) ((2 * ((a / (1 - b)) * (4 - a))) * (a - 1) ^ 2) ctx.p24_c

private lemma mkYsCtx_ok {a b : ℝ} {ylo yhi alo ahi : Int}
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hd1 : 0 < (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)).lo)
    (hd2 : 0 < (imul iv3 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩))).lo)
    (hy : memIv (1 - b) ⟨ylo, yhi⟩) (ha : memIv a ⟨alo, ahi⟩) :
    YsCtxOk a b (mkYsCtx ylo yhi alo ahi id) := by
  set y := 1 - b
  set r := a / y
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have h1my : 1 - y = b := by dsimp [y]; ring
  have h3a_ne : 3 - a ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hden_ne : (3 - a) * (1 - y) ≠ 0 := by rw [h1my]; exact mul_ne_zero h3a_ne hb_ne
  have hy2_eq : y ^ 2 = a * (3 - a) * (1 - y) := by dsimp [y]; linear_combination hrel
  have hb : memIv b ⟨Int.sub S yhi, Int.sub S ylo⟩ := by
    unfold memIv at hy ⊢; dsimp only; simp only [int_sub_eq, Int.cast_sub]
    dsimp [y] at hy; constructor <;> linarith
  have hy2 := memIv_isq hy
  have hy3 : memIv (y ^ 3) (imul (isq ⟨ylo, yhi⟩) ⟨ylo, yhi⟩) := by
    convert memIv_imul hy2 hy using 1; ring
  have hc : memIv ((a - 1) ^ 2) (isq (isub iv1 ⟨alo, ahi⟩)) := by
    convert memIv_isq (memIv_isub memIv_iv1 ha) using 1; ring
  have h3a1y : memIv ((3 - a) * (1 - y)) (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)) :=
    memIv_imul (memIv_isub memIv_iv3 ha) (memIv_isub memIv_iv1 hy)
  set q := 1 / ((3 - a) * (1 - y))
  have hIq : memIv q (idiv iv1 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩))) :=
    memIv_idiv_pos memIv_iv1 h3a1y hd1
  have ha_q : a = q * y ^ 2 := by
    dsimp [q]; rw [one_div_mul_eq_div]; exact (eq_div_iff hden_ne).mpr (by linarith)
  set q1R := (3 + q * (y * (1 - y))) / (3 * ((3 - a) * (1 - y)))
  have hIq1 : memIv q1R (idiv (iadd iv3 (imul (idiv iv1 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)))
      (imul ⟨ylo, yhi⟩ (isub iv1 ⟨ylo, yhi⟩)))) (imul iv3 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)))) :=
    memIv_idiv_pos (memIv_iadd memIv_iv3 (memIv_imul hIq (memIv_imul hy (memIv_isub memIv_iv1 hy))))
      (memIv_imul memIv_iv3 h3a1y) hd2
  have hYa_clean : a = 1 / 3 * y ^ 2 + y ^ 3 * q1R := by
    dsimp [q1R]
    have h1y_ne : 1 - y ≠ 0 := by rw [h1my]; exact hb_ne
    apply mul_left_cancel₀ (show (3 * ((3 - a) * (1 - y))) ≠ 0 by exact mul_ne_zero (by norm_num) hden_ne)
    have h1 : 3 * ((3 - a) * (1 - y)) * (1 / 3 * y ^ 2 + y ^ 3 * ((3 + q * (y * (1 - y))) / (3 * ((3 - a) * (1 - y))))) =
        (3 - a) * (1 - y) * y ^ 2 + y ^ 3 * (3 + q * (y * (1 - y))) := by
      field_simp [h3a_ne, h1y_ne]
    rw [h1]
    linear_combination -3 * hy2_eq + y ^ 2 * (1 - y) * ha_q
  set r3R := (1 + q * ((1 - y ^ 2) / 3)) / ((3 - a) * (1 - y))
  have hIr3 : memIv r3R (idiv (iadd iv1 (imul (idiv iv1 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)))
      (idiv (isub iv1 (isq ⟨ylo, yhi⟩)) iv3))) (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩))) :=
    memIv_idiv_pos (memIv_iadd memIv_iv1 (memIv_imul hIq (memIv_idiv_pos (memIv_isub memIv_iv1 hy2) memIv_iv3 (by decide))))
      h3a1y hd1
  have hr_clean : r = 1 / 3 * y + 1 / 3 * y ^ 2 + y ^ 3 * r3R := by
    dsimp [r, r3R]
    have h1y_ne : 1 - y ≠ 0 := by rw [h1my]; exact hb_ne
    apply mul_left_cancel₀ (show y * ((3 - a) * (1 - y)) ≠ 0 by exact mul_ne_zero hy_ne hden_ne)
    have h1 : y * ((3 - a) * (1 - y)) * (a / y) = a * (3 - a) * (1 - y) := by field_simp [hy_ne]
    have h2 : y * ((3 - a) * (1 - y)) * (1 / 3 * y + 1 / 3 * y ^ 2 + y ^ 3 * ((1 + q * ((1 - y ^ 2) / 3)) / ((3 - a) * (1 - y)))) =
        y ^ 2 * (1 + y) * ((3 - a) * (1 - y)) / 3 + y ^ 4 * (1 + q * ((1 - y ^ 2) / 3)) := by
      field_simp [h3a_ne, h1y_ne]
    rw [h1, h2, ← hy2_eq]
    linear_combination (1 - y ^ 2) * y ^ 2 / 3 * ha_q
  have hYa' : memYS y a ⟨q0, q0, q1_3, idiv (iadd iv3 (imul (idiv iv1 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)))
      (imul ⟨ylo, yhi⟩ (isub iv1 ⟨ylo, yhi⟩)))) (imul iv3 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)))⟩ := by
    refine ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 3 by decide, q1R, ?_, hIq1⟩
    simp only [qVal, q0, q1_3, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div, zero_add, zero_mul]
    exact hYa_clean
  have hYb : memYS y b ⟨q1, qm1, q0, iv0⟩ :=
    ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [qVal, q1, qm1, q0, y], memIv_iv0⟩
  have hYc_raw := memYS_ymul hy hy2 hy3 (memYS_ysub (memYS_Y1 y) hYa') (memYS_ysub (memYS_Y1 y) hYa')
  have hYc := (show (1 - a) * (1 - a) = (a - 1) ^ 2 by ring) ▸ hYc_raw
  have hYr : memYS y r ⟨q0, q1_3, q1_3, idiv (iadd iv1 (imul (idiv iv1 (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩)))
      (idiv (isub iv1 (isq ⟨ylo, yhi⟩)) iv3))) (imul (isub iv3 ⟨alo, ahi⟩) (isub iv1 ⟨ylo, yhi⟩))⟩ := by
    refine ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 3 by decide, show (0 : Int) < 3 by decide, r3R, ?_, hIr3⟩
    simp only [qVal, q0, q1_3, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div, zero_add]
    exact hr_clean
  have hYy : memYS y y ⟨q0, q1, q0, iv0⟩ :=
    ⟨show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, show (0 : Int) < 1 by decide, 0, by simp [qVal, q0, q1], memIv_iv0⟩
  have hYb4m_raw := memYS_ysub (memYS_ymul hy hy2 hy3 (memYS_Y4 y) hYb) (memYS_ymul hy hy2 hy3 hYb hYb)
  have hYb4m := (show 4 * b - b * b = 4 * b - b ^ 2 by ring) ▸ hYb4m_raw
  have hY2mb := memYS_ysub (memYS_Y2 y) hYb
  have hY3ma := memYS_ysub (memYS_Y3 y) hYa'
  have hY4ma := memYS_ysub (memYS_Y4 y) hYa'
  have hY1my : memYS y (1 - y) ⟨q1, qm1, q0, iv0⟩ := by rw [h1my]; exact hYb
  have homa := memYS_ysub (memYS_Y1 y) hYa'
  have hw1_0 := memYS_yneg (memYS_Y1 y)
  have hw1_1 := memYS_yneg homa
  have hw1_2 := homa
  have hw1_3 := memYS_Y1 y
  have hw2_03 := memYS_ysub (memYS_Y2 y) hYr
  have hw2_12 := memYS_yneg (memYS_yadd (memYS_Y2 y) (memYS_ymul hy hy2 hy3 hYr hY3ma))
  have hw2_4 := memYS_ymul hy hy2 hy3 (memYS_Y2 y) (memYS_ymul hy hy2 hy3 hYr hY4ma)
  have hw2_c := memYS_ymul hy hy2 hy3 (memYS_Y2 y) (memYS_ysub hYr hYy)
  unfold mkYsCtx; simp only [forceIv_eq, forceYS_eq, id_eq]
  exact
    { hy := hy, hy2 := hy2, hy3 := hy3, ha := ha, hb := hb, hc := hc
      hr := memYS_toIv hy hy2 hy3 hYr
      hYa := hYa', hYb := hYb, hYc := hYc, hYr := hYr, hYy := hYy
      hYb4m := hYb4m, hY2mb := hY2mb, hY3ma := hY3ma, hY4ma := hY4ma, hY1my := hY1my
      hw1_0 := hw1_0, hw1_1 := hw1_1, hw1_2 := hw1_2, hw1_3 := hw1_3
      hp10_a := memYS_ymul hy hy2 hy3 hw1_0 hYa', hp10_b := memYS_ymul hy hy2 hy3 hw1_0 hYb, hp10_c := memYS_ymul hy hy2 hy3 hw1_0 hYc
      hp11_a := memYS_ymul hy hy2 hy3 hw1_1 hYa', hp11_b := memYS_ymul hy hy2 hy3 hw1_1 hYb, hp11_c := memYS_ymul hy hy2 hy3 hw1_1 hYc
      hp12_a := memYS_ymul hy hy2 hy3 hw1_2 hYa', hp12_b := memYS_ymul hy hy2 hy3 hw1_2 hYb, hp12_c := memYS_ymul hy hy2 hy3 hw1_2 hYc
      hp13_a := memYS_ymul hy hy2 hy3 hw1_3 hYa', hp13_b := memYS_ymul hy hy2 hy3 hw1_3 hYb, hp13_c := memYS_ymul hy hy2 hy3 hw1_3 hYc
      hw2_03 := hw2_03, hw2_12 := hw2_12, hw2_4 := hw2_4, hw2_c := hw2_c
      hp203_a := memYS_ymul hy hy2 hy3 hw2_03 hYa', hp203_b := memYS_ymul hy hy2 hy3 hw2_03 hYb, hp203_c := memYS_ymul hy hy2 hy3 hw2_03 hYc
      hp212_a := memYS_ymul hy hy2 hy3 hw2_12 hYa', hp212_b := memYS_ymul hy hy2 hy3 hw2_12 hYb, hp212_c := memYS_ymul hy hy2 hy3 hw2_12 hYc
      hp24_a := memYS_ymul hy hy2 hy3 hw2_4 hYa', hp24_b := memYS_ymul hy hy2 hy3 hw2_4 hYb, hp24_c := memYS_ymul hy hy2 hy3 hw2_4 hYc }

private lemma stepYS_sound {a b t1 t2 r0 r1 r2 wtR : ℝ}
    {acc : YS × YS × YS} {wt pa pb pc : YS} {v : Nat}
    (h0 : memYS (1 - b) r0 acc.1) (h1 : memYS (1 - b) r1 acc.2.1) (h2 : memYS (1 - b) r2 acc.2.2)
    (hwt : memYS (1 - b) wtR wt) (hpa : memYS (1 - b) (wtR * a) pa) (hpb : memYS (1 - b) (wtR * b) pb)
    (hpc : memYS (1 - b) (wtR * (a - 1) ^ 2) pc) :
    ∃ r0' r1' r2' : ℝ,
      memYS (1 - b) r0' (stepYS acc wt pa pb pc v).1 ∧
      memYS (1 - b) r1' (stepYS acc wt pa pb pc v).2.1 ∧
      memYS (1 - b) r2' (stepYS acc wt pa pb pc v).2.2 ∧
      (r0' * t1 + r1' * t2 + r2' = r0 * t1 + r1 * t2 + r2 + wtR * evalVal a b t1 t2 v) ∧
      (v ≠ 3 → r0' = r0) ∧ (v ≠ 4 → v < 5 → r1' = r1) := by
  match v with
  | 0 => exact ⟨r0, r1, r2 + wtR * a, h0, h1, memYS_yadd h2 hpa, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 1 => exact ⟨r0, r1, r2 + wtR * b, h0, h1, memYS_yadd h2 hpb, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 2 => exact ⟨r0, r1, r2 + wtR * (a - 1) ^ 2, h0, h1, memYS_yadd h2 hpc, by simp [evalVal]; ring, fun _ => rfl, fun _ _ => rfl⟩
  | 3 => exact ⟨r0 + wtR, r1, r2, memYS_yadd h0 hwt, h1, h2, by simp [evalVal]; ring, fun h => absurd rfl h, fun _ _ => rfl⟩
  | k + 4 =>
    refine ⟨r0, r1 + wtR, r2, h0, memYS_yadd h1 hwt, h2, by simp [evalVal]; ring, fun _ => rfl, fun h4 h5 => by omega⟩

private lemma getDsYs_sound {a b t1 t2 : ℝ} {ctx : YsCtx} {It1 It2 : Iv}
    (hctx : YsCtxOk a b ctx) (ht1 : memIv t1 It1) (ht2 : memIv t2 It2) (v : Nat) :
    memIv (evalVal a b t1 t2 v) (getDsYs ctx It1 It2 v) := by
  match v with
  | 0 => exact hctx.ha
  | 1 => exact hctx.hb
  | 2 => exact hctx.hc
  | 3 => exact ht1
  | _ + 4 => exact ht2

private lemma getYsOpt_sound {a b t1 t2 : ℝ} {ctx : YsCtx} {Yt1 Yt2 : Option YS}
    (hctx : YsCtxOk a b ctx)
    (ht1 : ∀ y, Yt1 = some y → memYS (1 - b) t1 y)
    (ht2 : ∀ y, Yt2 = some y → memYS (1 - b) t2 y) (v : Nat) :
    ∀ y, getYsOpt ctx Yt1 Yt2 v = some y → memYS (1 - b) (evalVal a b t1 t2 v) y := by
  match v with
  | 0 => intro y hy; simp [getYsOpt] at hy; subst hy; exact hctx.hYa
  | 1 => intro y hy; simp [getYsOpt] at hy; subst hy; exact hctx.hYb
  | 2 => intro y hy; simp [getYsOpt] at hy; subst hy; exact hctx.hYc
  | 3 => intro y hy; exact ht1 y hy
  | _ + 4 => intro y hy; exact ht2 y hy

private lemma ys_quadN_eq {a b d0 d1 d2 d3 d4 : ℝ}
    (ha0 : 0 < a) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hLin2 : 2 * a * (4 - a) * d4 - (a + 2 * b - 2) * (d0 + d3)
      - (2 - 2 * b + 3 * a - a ^ 2) * (d1 + d2) + 2 * (a + 2 * b - 1 - b ^ 2) = 0)
    (hQuad3 : (d0 + d3 - d1 - d2 - a) ^ 2
      - a * (4 - a) * (2 * (d1 + d2) - 1 - (d1 - d2) ^ 2) = 0) :
    let y := 1 - b
    let r := a / y
    let N := (d0 + d3 + (3 - a) * (d1 + d2) - (2 * ((4 - a) * d4) + 2)) + 2 * (((3 - a) * (1 - y)) * (1 - r))
    N * N - 4 * (((3 - a) * (1 - y)) * ((4 - a) * (2 * (d1 + d2) - 1 - (d1 - d2) * (d1 - d2)))) = 0 := by
  intro y r N
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha0
  have hry : r * y = a := div_mul_cancel₀ a hy_ne
  have hy2 : y ^ 2 = a * (3 - a) * (1 - y) := by dsimp [y]; linear_combination hrel
  have hyN : y * N = 2 * (3 - a) * (1 - y) * (d0 + d3 - d1 - d2 - a) := by
    apply mul_left_cancel₀ ha_ne
    have hL2y : a * (d0 + d3) + a * (3 - a) * (d1 + d2) - 2 * a * (4 - a) * d4 =
        2 * y * (d0 + d3) - 2 * y * (d1 + d2) + 2 * (a - y ^ 2) := by
      dsimp [y]; linear_combination -hLin2
    have h1 : a * (y * N) = y * (a * (d0 + d3) + a * (3 - a) * (d1 + d2) - 2 * a * (4 - a) * d4 - 2 * a)
        + 2 * (a * (3 - a) * (1 - y)) * (y - r * y) := by dsimp [N]; ring
    rw [h1, hL2y, hry, ← hy2]
    linear_combination 2 * (d0 + d3 - d1 - d2 - a) * hy2
  apply mul_left_cancel₀ (pow_ne_zero 2 hy_ne)
  have hsq : y ^ 2 * (N * N) = (y * N) ^ 2 := by ring
  rw [mul_sub, mul_zero, hsq, hyN]
  linear_combination 4 * (3 - a) ^ 2 * (1 - y) ^ 2 * hQuad3
    - 4 * (3 - a) * (1 - y) * (4 - a) * (2 * (d1 + d2) - 1 - (d1 - d2) ^ 2) * hy2

private lemma evalYsW_sound {a b t1 t2 : ℝ} {ctx : YsCtx} {w : Word}
    (ha0 : 0 < a) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hctx : YsCtxOk a b ctx) (hw : ValidWord a b t1 t2 w) :
    ∃ r : Iv × Iv, evalYsW ctx w = some r ∧ memIv t1 r.1 ∧ memIv t2 r.2 := by
  set y := 1 - b
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy_ne : y ≠ 0 := ne_of_gt hy0
  have ht1_01 : memIv t1 iv01 := memIv_iv01 hw.ht0 (le_trans hw.ht12 hw.ht1)
  have ht2_01 : memIv t2 iv01 := memIv_iv01 (le_trans hw.ht0 hw.ht12) hw.ht1
  -- Lin1 chain
  have h1a := stepYS_sound (acc := (Y0, Y0, Y0)) (t1 := t1) (t2 := t2) (v := w.w0)
    (memYS_Y0 y) (memYS_Y0 y) (memYS_Y0 y) hctx.hw1_0 hctx.hp10_a hctx.hp10_b hctx.hp10_c
  rcases h1a with ⟨a0, b0, c0, ha0', hb0', hc0', heq0, hn30, hn40⟩
  have h1b := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w1) ha0' hb0' hc0'
    hctx.hw1_1 hctx.hp11_a hctx.hp11_b hctx.hp11_c
  rcases h1b with ⟨a1, b1, c1', ha1', hb1', hc1', heq1, hn31, hn41⟩
  have h1c := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w2) ha1' hb1' hc1'
    hctx.hw1_2 hctx.hp12_a hctx.hp12_b hctx.hp12_c
  rcases h1c with ⟨a2, b2, c2', ha2', hb2', hc2', heq2, hn32, hn42⟩
  have h1d := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w3) ha2' hb2' hc2'
    hctx.hw1_3 hctx.hp13_a hctx.hp13_b hctx.hp13_c
  rcases h1d with ⟨x1, y1, z1, hx1, hy1, hz1, heq1_all, hn33, hn43⟩
  have hLin1_eq : x1 * t1 + y1 * t2 + z1 = 0 := by
    have h0 := hw.hLin1; linear_combination heq1_all + heq2 + heq1 + heq0 + h0
  -- Lin2 / y chain
  have h2a := stepYS_sound (acc := (Y0, Y0, ctx.w2_c)) (t1 := t1) (t2 := t2) (v := w.w0)
    (memYS_Y0 y) (memYS_Y0 y) hctx.hw2_c hctx.hw2_03 hctx.hp203_a hctx.hp203_b hctx.hp203_c
  rcases h2a with ⟨p0, q0', r0, hp0, hq0', hr0, h2eq0, h2n30, h2n40⟩
  have h2b := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w1) hp0 hq0' hr0
    hctx.hw2_12 hctx.hp212_a hctx.hp212_b hctx.hp212_c
  rcases h2b with ⟨p1, q1', r1, hp1, hq1', hr1, h2eq1, h2n31, h2n41⟩
  have h2c := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w2) hp1 hq1' hr1
    hctx.hw2_12 hctx.hp212_a hctx.hp212_b hctx.hp212_c
  rcases h2c with ⟨p2, q2', r2, hp2, hq2', hr2, h2eq2, h2n32, h2n42⟩
  have h2d := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w3) hp2 hq2' hr2
    hctx.hw2_03 hctx.hp203_a hctx.hp203_b hctx.hp203_c
  rcases h2d with ⟨p3, q3', r3, hp3, hq3', hr3, h2eq3, h2n33, h2n43⟩
  have h2e := stepYS_sound (t1 := t1) (t2 := t2) (v := w.w4) hp3 hq3' hr3
    hctx.hw2_4 hctx.hp24_a hctx.hp24_b hctx.hp24_c
  rcases h2e with ⟨x2, y2, z2, hx2, hy2', hz2, h2eq_all, h2n34, h2n44⟩
  have hLin2_eq : x2 * t1 + y2 * t2 + z2 = 0 := by
    apply mul_left_cancel₀ hy_ne
    have hry : (a / y) * y = a := div_mul_cancel₀ a hy_ne
    have hsum : x2 * t1 + y2 * t2 + z2 =
        2 * (a / y - y) + (2 - a / y) * (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3)
        - (2 + (a / y) * (3 - a)) * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2)
        + 2 * ((a / y) * (4 - a)) * evalVal a b t1 t2 w.w4 := by
      linear_combination h2eq_all + h2eq3 + h2eq2 + h2eq1 + h2eq0
    rw [hsum, mul_zero]
    have hL2 := hw.hLin2
    have heq : y * (2 * (a / y - y) + (2 - a / y) * (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3)
        - (2 + (a / y) * (3 - a)) * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2)
        + 2 * ((a / y) * (4 - a)) * evalVal a b t1 t2 w.w4) =
        2 * a * (4 - a) * evalVal a b t1 t2 w.w4
        - (a + 2 * b - 2) * (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3)
        - (2 - 2 * b + 3 * a - a ^ 2) * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2)
        + 2 * (a + 2 * b - 1 - b ^ 2) := by
      have : a / y * y = a := hry
      dsimp [y] at this ⊢
      linear_combination (2 - (evalVal a b t1 t2 w.w0 + evalVal a b t1 t2 w.w3)
        - (3 - a) * (evalVal a b t1 t2 w.w1 + evalVal a b t1 t2 w.w2)
        + 2 * (4 - a) * evalVal a b t1 t2 w.w4) * this
    rw [heq]; exact hL2
  have hQN := ys_quadN_eq ha0 hb1 hrel hw.hLin2 hw.hQuad3
  -- Helper for post
  have hpost : ∀ (It1 It2 : Iv) (Yt1 Yt2 : Option YS),
      memIv t1 It1 → memIv t2 It2 →
      (∀ u, Yt1 = some u → memYS y t1 u) →
      (∀ u, Yt2 = some u → memYS y t2 u) →
      let y0 := getYsOpt ctx Yt1 Yt2 w.w0
      let y1 := getYsOpt ctx Yt1 Yt2 w.w1
      let y2 := getYsOpt ctx Yt1 Yt2 w.w2
      let y3 := getYsOpt ctx Yt1 Yt2 w.w3
      let y4 := getYsOpt ctx Yt1 Yt2 w.w4
      (match y0, y1, y4 with
        | some a0, some a1, some a4 => yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (ygram014 ctx.Iy ctx.Iy2 ctx.Iy3 ctx.Yb4m ctx.Y2mb a0 a1 a4)
        | _, _, _ => true) = true ∧
      (match y3, y2, y4 with
        | some a3, some a2, some a4 => yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (ygram014 ctx.Iy ctx.Iy2 ctx.Iy3 ctx.Yb4m ctx.Y2mb a3 a2 a4)
        | _, _, _ => true) = true ∧
      (match y0, y1, y2, y3, y4 with
        | some a0, some a1, some a2, some a3, some a4 =>
          let Y3m1m := ymul ctx.Iy ctx.Iy2 ctx.Iy3 ctx.Y3ma ctx.Y1my
          let N := yadd (ysub (yadd (yadd a0 a3) (ymul ctx.Iy ctx.Iy2 ctx.Iy3 ctx.Y3ma (yadd a1 a2)))
                              (yadd (ymul ctx.Iy ctx.Iy2 ctx.Iy3 Y2 (ymul ctx.Iy ctx.Iy2 ctx.Iy3 ctx.Y4ma a4)) Y2))
                        (ymul ctx.Iy ctx.Iy2 ctx.Iy3 Y2 (ymul ctx.Iy ctx.Iy2 ctx.Iy3 Y3m1m (ysub Y1 ctx.Yr)))
          let lhs := ymul ctx.Iy ctx.Iy2 ctx.Iy3 N N
          let rhs := ymul ctx.Iy ctx.Iy2 ctx.Iy3 Y4 (ymul ctx.Iy ctx.Iy2 ctx.Iy3 Y3m1m (ymul ctx.Iy ctx.Iy2 ctx.Iy3 ctx.Y4ma
            (ysub (ysub (ymul ctx.Iy ctx.Iy2 ctx.Iy3 Y2 (yadd a1 a2)) Y1)
                  (ymul ctx.Iy ctx.Iy2 ctx.Iy3 (ysub a1 a2) (ysub a1 a2)))))
          yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (ysub lhs rhs)
        | _, _, _, _, _ =>
          let d0 := getDsYs ctx It1 It2 w.w0
          let d1 := getDsYs ctx It1 It2 w.w1
          let d2 := getDsYs ctx It1 It2 w.w2
          let d3 := getDsYs ctx It1 It2 w.w3
          let d4 := getDsYs ctx It1 It2 w.w4
          let I3m1m := imul (isub iv3 ctx.Ia) (isub iv1 ctx.Iy)
          let N := iadd (isub (iadd (iadd d0 d3) (imul (isub iv3 ctx.Ia) (iadd d1 d2)))
                              (iadd (iadd2 (imul (isub iv4 ctx.Ia) d4)) iv2))
                        (iadd2 (imul I3m1m (isub iv1 ctx.Ir)))
          let lhs := isq N
          let rhs := imul iv4 (imul I3m1m (imul (isub iv4 ctx.Ia)
            (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))))
          has0 (isub lhs rhs)) = true := by
    intro It1 It2 Yt1 Yt2 hIt1 hIt2 hYt1 hYt2
    have hg := getYsOpt_sound hctx hYt1 hYt2
    refine ⟨?_, ?_, ?_⟩
    · cases hy0' : getYsOpt ctx Yt1 Yt2 w.w0 with
      | none => rfl
      | some a0 => cases hy1' : getYsOpt ctx Yt1 Yt2 w.w1 with
        | none => rfl
        | some a1 => cases hy4' : getYsOpt ctx Yt1 Yt2 w.w4 with
          | none => rfl
          | some a4 =>
            have hgr := memYS_ygram014 hctx.hy hctx.hy2 hctx.hy3 hctx.hYb4m hctx.hY2mb
              (hg w.w0 a0 hy0') (hg w.w1 a1 hy1') (hg w.w4 a4 hy4')
            rw [hw.hE014] at hgr
            exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hgr
    · cases hy3' : getYsOpt ctx Yt1 Yt2 w.w3 with
      | none => rfl
      | some a3 => cases hy2' : getYsOpt ctx Yt1 Yt2 w.w2 with
        | none => rfl
        | some a2 => cases hy4' : getYsOpt ctx Yt1 Yt2 w.w4 with
          | none => rfl
          | some a4 =>
            have hgr := memYS_ygram014 hctx.hy hctx.hy2 hctx.hy3 hctx.hYb4m hctx.hY2mb
              (hg w.w3 a3 hy3') (hg w.w2 a2 hy2') (hg w.w4 a4 hy4')
            rw [hw.hE324] at hgr
            exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hgr
    · have hfallback :
          let d0 := getDsYs ctx It1 It2 w.w0
          let d1 := getDsYs ctx It1 It2 w.w1
          let d2 := getDsYs ctx It1 It2 w.w2
          let d3 := getDsYs ctx It1 It2 w.w3
          let d4 := getDsYs ctx It1 It2 w.w4
          let I3m1m := imul (isub iv3 ctx.Ia) (isub iv1 ctx.Iy)
          let N := iadd (isub (iadd (iadd d0 d3) (imul (isub iv3 ctx.Ia) (iadd d1 d2)))
                              (iadd (iadd2 (imul (isub iv4 ctx.Ia) d4)) iv2))
                        (iadd2 (imul I3m1m (isub iv1 ctx.Ir)))
          let lhs := isq N
          let rhs := imul iv4 (imul I3m1m (imul (isub iv4 ctx.Ia)
            (isub (isub (iadd2 (iadd d1 d2)) iv1) (isq (isub d1 d2)))))
          has0 (isub lhs rhs) = true := by
        have hd0 := getDsYs_sound hctx hIt1 hIt2 w.w0
        have hd1 := getDsYs_sound hctx hIt1 hIt2 w.w1
        have hd2 := getDsYs_sound hctx hIt1 hIt2 w.w2
        have hd3 := getDsYs_sound hctx hIt1 hIt2 w.w3
        have hd4 := getDsYs_sound hctx hIt1 hIt2 w.w4
        have hI3m1m := memIv_imul (memIv_isub memIv_iv3 hctx.ha) (memIv_isub memIv_iv1 hctx.hy)
        have hN := memIv_iadd
          (memIv_isub (memIv_iadd (memIv_iadd hd0 hd3) (memIv_imul (memIv_isub memIv_iv3 hctx.ha) (memIv_iadd hd1 hd2)))
            (memIv_iadd (memIv_iadd2 (memIv_imul (memIv_isub memIv_iv4 hctx.ha) hd4)) memIv_iv2))
          (memIv_iadd2 (memIv_imul hI3m1m (memIv_isub memIv_iv1 hctx.hr)))
        have hl := memIv_isq hN
        have hr := memIv_imul memIv_iv4 (memIv_imul hI3m1m (memIv_imul (memIv_isub memIv_iv4 hctx.ha)
          (memIv_isub (memIv_isub (memIv_iadd2 (memIv_iadd hd1 hd2)) memIv_iv1) (memIv_isq (memIv_isub hd1 hd2)))))
        have hdiff := memIv_isub hl hr
        have hdiff0 : memIv 0 (isub (isq (iadd (isub (iadd (iadd (getDsYs ctx It1 It2 w.w0) (getDsYs ctx It1 It2 w.w3))
          (imul (isub iv3 ctx.Ia) (iadd (getDsYs ctx It1 It2 w.w1) (getDsYs ctx It1 It2 w.w2))))
          (iadd (iadd2 (imul (isub iv4 ctx.Ia) (getDsYs ctx It1 It2 w.w4))) iv2))
          (iadd2 (imul (imul (isub iv3 ctx.Ia) (isub iv1 ctx.Iy)) (isub iv1 ctx.Ir)))))
          (imul iv4 (imul (imul (isub iv3 ctx.Ia) (isub iv1 ctx.Iy)) (imul (isub iv4 ctx.Ia)
            (isub (isub (iadd2 (iadd (getDsYs ctx It1 It2 w.w1) (getDsYs ctx It1 It2 w.w2))) iv1)
              (isq (isub (getDsYs ctx It1 It2 w.w1) (getDsYs ctx It1 It2 w.w2)))))))) := by
          convert hdiff using 1; linear_combination -hQN
        exact memIv_has0 hdiff0
      cases hy0' : getYsOpt ctx Yt1 Yt2 w.w0 with
      | none => exact hfallback
      | some a0 => cases hy1' : getYsOpt ctx Yt1 Yt2 w.w1 with
        | none => exact hfallback
        | some a1 => cases hy2' : getYsOpt ctx Yt1 Yt2 w.w2 with
          | none => exact hfallback
          | some a2 => cases hy3' : getYsOpt ctx Yt1 Yt2 w.w3 with
            | none => exact hfallback
            | some a3 => cases hy4' : getYsOpt ctx Yt1 Yt2 w.w4 with
              | none => exact hfallback
              | some a4 =>
                have h3m1m := memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hctx.hY3ma hctx.hY1my
                have hN := memYS_yadd
                  (memYS_ysub (memYS_yadd (memYS_yadd (hg w.w0 a0 hy0') (hg w.w3 a3 hy3'))
                    (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hctx.hY3ma (memYS_yadd (hg w.w1 a1 hy1') (hg w.w2 a2 hy2'))))
                    (memYS_yadd (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 (memYS_Y2 y)
                      (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hctx.hY4ma (hg w.w4 a4 hy4'))) (memYS_Y2 y)))
                  (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 (memYS_Y2 y)
                    (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 h3m1m (memYS_ysub (memYS_Y1 y) hctx.hYr)))
                have hl := memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hN hN
                have hr := memYS_ymul hctx.hy hctx.hy2 hctx.hy3 (memYS_Y4 y)
                  (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 h3m1m (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hctx.hY4ma
                    (memYS_ysub (memYS_ysub (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 (memYS_Y2 y)
                      (memYS_yadd (hg w.w1 a1 hy1') (hg w.w2 a2 hy2'))) (memYS_Y1 y))
                      (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 (memYS_ysub (hg w.w1 a1 hy1') (hg w.w2 a2 hy2'))
                        (memYS_ysub (hg w.w1 a1 hy1') (hg w.w2 a2 hy2'))))))
                have hdiff := memYS_ysub hl hr
                rw [hQN] at hdiff
                exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hdiff
  -- Now walk through the 4 branches of evalYsW
  unfold evalYsW
  simp only [forceIv_eq, forceYS_eq]
  set u1 := (w.w0 == 3 || w.w1 == 3 || w.w2 == 3 || w.w3 == 3 || w.w4 == 3)
  set u2 := (w.w0 == 4 || w.w1 == 4 || w.w2 == 4 || w.w3 == 4 || w.w4 == 4)
  have hnu1 : u1 = false → x1 = 0 ∧ x2 = 0 := by
    intro h; dsimp [u1] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by rw [hn33 h.1.2, hn32 h.1.1.2, hn31 h.1.1.1.2, hn30 h.1.1.1.1],
           by rw [h2n34 h.2, h2n33 h.1.2, h2n32 h.1.1.2, h2n31 h.1.1.1.2, h2n30 h.1.1.1.1]⟩
  have hnu2 : u2 = false → y1 = 0 ∧ y2 = 0 := by
    intro h; dsimp [u2] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by rw [hn43 h.1.2 hw.hw3, hn42 h.1.1.2 hw.hw2, hn41 h.1.1.1.2 hw.hw1, hn40 h.1.1.1.1 hw.hw0],
           by rw [h2n44 h.2 hw.hw4, h2n43 h.1.2 hw.hw3, h2n42 h.1.1.2 hw.hw2, h2n41 h.1.1.1.2 hw.hw1, h2n40 h.1.1.1.1 hw.hw0]⟩
  generalize hc1_def : stepYS (stepYS (stepYS (stepYS (Y0, Y0, Y0) ctx.w1_0 ctx.p10_a ctx.p10_b ctx.p10_c w.w0) ctx.w1_1 ctx.p11_a ctx.p11_b ctx.p11_c w.w1) ctx.w1_2 ctx.p12_a ctx.p12_b ctx.p12_c w.w2) ctx.w1_3 ctx.p13_a ctx.p13_b ctx.p13_c w.w3 = c1 at hx1 hy1 hz1 ⊢
  generalize hc2_def : stepYS (stepYS (stepYS (stepYS (stepYS (Y0, Y0, ctx.w2_c) ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w0) ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w1) ctx.w2_12 ctx.p212_a ctx.p212_b ctx.p212_c w.w2) ctx.w2_03 ctx.p203_a ctx.p203_b ctx.p203_c w.w3) ctx.w2_4 ctx.p24_a ctx.p24_b ctx.p24_c w.w4 = c2 at hx2 hy2' hz2 ⊢
  clear hc1_def hc2_def
  by_cases hu1 : u1 = true <;> by_cases hu2 : u2 = true
  · simp only [hu1, hu2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hdet := memYS_ysub (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hx1 hy2') (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hy1 hx2)
    have hN1 := memYS_ysub (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hy1 hz2) (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hy2' hz1)
    have hN2 := memYS_ysub (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hx2 hz1) (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hx1 hz2)
    have hC1 : (x1 * y2 - y1 * x2) * t1 = y1 * z2 - y2 * z1 := by linear_combination y2 * hLin1_eq - y1 * hLin2_eq
    have hC2 : (x1 * y2 - y1 * x2) * t2 = x2 * z1 - x1 * z2 := by linear_combination -x2 * hLin1_eq + x1 * hLin2_eq
    generalize hdet_def : ysub (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c1.1 c2.2.1) (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c1.2.1 c2.1) = det at hdet ⊢
    generalize hN1_def : ysub (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c1.2.1 c2.2.2) (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c2.2.1 c1.2.2) = N1 at hN1 ⊢
    generalize hN2_def : ysub (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c2.1 c1.2.2) (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c1.1 c2.2.2) = N2 at hN2 ⊢
    clear hdet_def hN1_def hN2_def
    obtain ⟨It1a, hIt1a_eq, hIt1a⟩ := ysolveLin_sound hy0 hctx.hy hctx.hy2 hctx.hy3 hdet hN1 ht1_01 hC1
    obtain ⟨It2a, hIt2a_eq, hIt2a⟩ := ysolveLin_sound hy0 hctx.hy hctx.hy2 hctx.hy3 hdet hN2 ht2_01 hC2
    rw [hIt1a_eq, hIt2a_eq]; dsimp only
    have hYt1 : ∀ u, ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 det N1 = some u → memYS y t1 u :=
      fun u hu => ysolveToYS_sound hctx.hy hctx.hy2 hctx.hy3 hdet hN1 hC1 hu
    have hYt2 : ∀ u, ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 det N2 = some u → memYS y t2 u :=
      fun u hu => ysolveToYS_sound hctx.hy hctx.hy2 hctx.hy3 hdet hN2 hC2 hu
    have ht1o : ∃ It1, (match ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 det N1 with
        | none => some It1a | some y => inter It1a (yToIv ctx.Iy ctx.Iy2 ctx.Iy3 y)) = some It1 ∧ memIv t1 It1 := by
      cases h : ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 det N1 with
      | none => exact ⟨It1a, rfl, hIt1a⟩
      | some u => exact memIv_inter hIt1a (memYS_toIv hctx.hy hctx.hy2 hctx.hy3 (hYt1 u h))
    have ht2o : ∃ It2, (match ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 det N2 with
        | none => some It2a | some y => inter It2a (yToIv ctx.Iy ctx.Iy2 ctx.Iy3 y)) = some It2 ∧ memIv t2 It2 := by
      cases h : ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 det N2 with
      | none => exact ⟨It2a, rfl, hIt2a⟩
      | some u => exact memIv_inter hIt2a (memYS_toIv hctx.hy hctx.hy2 hctx.hy3 (hYt2 u h))
    obtain ⟨It1, hIt1_eq, hIt1⟩ := ht1o
    obtain ⟨It2, hIt2_eq, hIt2⟩ := ht2o
    rw [hIt1_eq, hIt2_eq]; dsimp only
    have hnotlt : ilt It2.hi It1.lo = false := by
      cases h : ilt It2.hi It1.lo
      · rfl
      · rw [ilt_iff] at h; unfold memIv at hIt1 hIt2
        have hltR : (It2.hi : ℝ) < (It1.lo : ℝ) := by exact_mod_cast h
        nlinarith only [hw.ht12, S_pos_R, hIt1.1, hIt2.2, hltR]
    rw [hnotlt, if_neg (by decide : false ≠ true)]
    have hIt1' : memIv t1 ⟨It1.lo, imin It1.hi It2.hi⟩ := by
      unfold memIv at hIt1 hIt2 ⊢; dsimp only; rw [imin_eq, Int.cast_min]
      exact ⟨hIt1.1, le_min hIt1.2 (by nlinarith only [hw.ht12, S_pos_R, hIt2.2])⟩
    have hIt2' : memIv t2 ⟨imax It2.lo It1.lo, It2.hi⟩ := by
      unfold memIv at hIt1 hIt2 ⊢; dsimp only; rw [imax_eq, Int.cast_max]
      exact ⟨max_le hIt2.1 (by nlinarith only [hw.ht12, S_pos_R, hIt1.1]), hIt2.2⟩
    obtain ⟨h1, h2, h3⟩ := hpost _ _ _ _ hIt1' hIt2' hYt1 hYt2
    simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hIt1', hIt2'⟩
  · have hu2f : u2 = false := Bool.eq_false_iff.mpr hu2
    obtain ⟨hy1z, hy2z⟩ := hnu2 hu2f
    have hL1 : x1 * t1 = -z1 := by rw [hy1z, zero_mul, add_zero] at hLin1_eq; linarith
    have hL2 : x2 * t1 = -z2 := by rw [hy2z, zero_mul, add_zero] at hLin2_eq; linarith
    simp only [hu1, hu2f, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨It1a, hIt1a_eq, hIt1a⟩ := ysolveLin_sound hy0 hctx.hy hctx.hy2 hctx.hy3 hx1 (memYS_yneg hz1) ht1_01 hL1
    rw [hIt1a_eq]; dsimp only
    obtain ⟨It1b, hIt1b_eq, hIt1b⟩ := ysolveLin_sound hy0 hctx.hy hctx.hy2 hctx.hy3 hx2 (memYS_yneg hz2) hIt1a hL2
    rw [hIt1b_eq]; dsimp only
    have hYt1_all : ∀ u, (match ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c1.1 (yneg c1.2.2) with
        | some y => some y | none => ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c2.1 (yneg c2.2.2)) = some u →
        memYS y t1 u := by
      intro u hu
      cases h1 : ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c1.1 (yneg c1.2.2) with
      | some v =>
        rw [h1] at hu; injection hu with huv; subst huv
        exact ysolveToYS_sound hctx.hy hctx.hy2 hctx.hy3 hx1 (memYS_yneg hz1) hL1 h1
      | none =>
        rw [h1] at hu
        exact ysolveToYS_sound hctx.hy hctx.hy2 hctx.hy3 hx2 (memYS_yneg hz2) hL2 hu
    cases hyt : (match ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c1.1 (yneg c1.2.2) with
        | some y => some y | none => ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c2.1 (yneg c2.2.2)) with
    | none =>
      have hIt2' : memIv t2 ⟨It1b.lo, S⟩ := by
        unfold memIv at hIt1b ⊢; dsimp only
        exact ⟨by nlinarith only [hw.ht12, S_pos_R, hIt1b.1], by nlinarith only [hw.ht1, S_pos_R]⟩
      obtain ⟨h1, h2, h3⟩ := hpost _ _ none none hIt1b hIt2' (by simp) (by simp)
      simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hIt1b, hIt2'⟩
    | some yt =>
      have hytm := hYt1_all yt hyt
      have hc1z : x1 * t1 + z1 = 0 := by linarith
      have hc2z : x2 * t1 + z2 = 0 := by linarith
      have hc1ok : yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (yadd (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c1.1 yt) c1.2.2) = true := by
        have hm := memYS_yadd (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hx1 hytm) hz1
        rw [hc1z] at hm; exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hm
      have hc2ok : yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (yadd (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c2.1 yt) c2.2.2) = true := by
        have hm := memYS_yadd (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hx2 hytm) hz2
        rw [hc2z] at hm; exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hm
      dsimp only; rw [hc1ok, hc2ok]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨It1, hIt1_eq, hIt1⟩ := memIv_inter hIt1b (memYS_toIv hctx.hy hctx.hy2 hctx.hy3 hytm)
      rw [hIt1_eq]; dsimp only
      have hIt2' : memIv t2 ⟨It1.lo, S⟩ := by
        unfold memIv at hIt1 ⊢; dsimp only
        exact ⟨by nlinarith only [hw.ht12, S_pos_R, hIt1.1], by nlinarith only [hw.ht1, S_pos_R]⟩
      obtain ⟨h1, h2, h3⟩ := hpost _ _ (some yt) none hIt1 hIt2' (by intro u hu; injection hu with e; subst e; exact hytm) (by simp)
      simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hIt1, hIt2'⟩
  · have hu1f : u1 = false := Bool.eq_false_iff.mpr hu1
    obtain ⟨hx1z, hx2z⟩ := hnu1 hu1f
    have hL1 : y1 * t2 = -z1 := by rw [hx1z, zero_mul, zero_add] at hLin1_eq; linarith
    have hL2 : y2 * t2 = -z2 := by rw [hx2z, zero_mul, zero_add] at hLin2_eq; linarith
    simp only [hu1f, hu2, Bool.not_false, Bool.not_true, Bool.and_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨It2a, hIt2a_eq, hIt2a⟩ := ysolveLin_sound hy0 hctx.hy hctx.hy2 hctx.hy3 hy1 (memYS_yneg hz1) ht2_01 hL1
    rw [hIt2a_eq]; dsimp only
    obtain ⟨It2b, hIt2b_eq, hIt2b⟩ := ysolveLin_sound hy0 hctx.hy hctx.hy2 hctx.hy3 hy2' (memYS_yneg hz2) hIt2a hL2
    rw [hIt2b_eq]; dsimp only
    have hYt2_all : ∀ u, (match ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c1.2.1 (yneg c1.2.2) with
        | some y => some y | none => ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c2.2.1 (yneg c2.2.2)) = some u →
        memYS y t2 u := by
      intro u hu
      cases h1 : ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c1.2.1 (yneg c1.2.2) with
      | some v =>
        rw [h1] at hu; injection hu with huv; subst huv
        exact ysolveToYS_sound hctx.hy hctx.hy2 hctx.hy3 hy1 (memYS_yneg hz1) hL1 h1
      | none =>
        rw [h1] at hu
        exact ysolveToYS_sound hctx.hy hctx.hy2 hctx.hy3 hy2' (memYS_yneg hz2) hL2 hu
    cases hyt : (match ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c1.2.1 (yneg c1.2.2) with
        | some y => some y | none => ysolveToYS ctx.Iy ctx.Iy2 ctx.Iy3 c2.2.1 (yneg c2.2.2)) with
    | none =>
      have hIt1' : memIv t1 ⟨0, It2b.hi⟩ := by
        unfold memIv at hIt2b ⊢; dsimp only; simp only [Int.cast_zero]
        exact ⟨by nlinarith only [hw.ht0, S_pos_R], by nlinarith only [hw.ht12, S_pos_R, hIt2b.2]⟩
      obtain ⟨h1, h2, h3⟩ := hpost _ _ none none hIt1' hIt2b (by simp) (by simp)
      simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hIt1', hIt2b⟩
    | some yt =>
      have hytm := hYt2_all yt hyt
      have hc1z : y1 * t2 + z1 = 0 := by linarith
      have hc2z : y2 * t2 + z2 = 0 := by linarith
      have hc1ok : yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (yadd (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c1.2.1 yt) c1.2.2) = true := by
        have hm := memYS_yadd (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hy1 hytm) hz1
        rw [hc1z] at hm; exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hm
      have hc2ok : yhas0 ctx.Iy ctx.Iy2 ctx.Iy3 (yadd (ymul ctx.Iy ctx.Iy2 ctx.Iy3 c2.2.1 yt) c2.2.2) = true := by
        have hm := memYS_yadd (memYS_ymul hctx.hy hctx.hy2 hctx.hy3 hy2' hytm) hz2
        rw [hc2z] at hm; exact memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hm
      dsimp only; rw [hc1ok, hc2ok]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨It2, hIt2_eq, hIt2⟩ := memIv_inter hIt2b (memYS_toIv hctx.hy hctx.hy2 hctx.hy3 hytm)
      rw [hIt2_eq]; dsimp only
      have hIt1' : memIv t1 ⟨0, It2.hi⟩ := by
        unfold memIv at hIt2 ⊢; dsimp only; simp only [Int.cast_zero]
        exact ⟨by nlinarith only [hw.ht0, S_pos_R], by nlinarith only [hw.ht12, S_pos_R, hIt2.2]⟩
      obtain ⟨h1, h2, h3⟩ := hpost _ _ none (some yt) hIt1' hIt2 (by simp) (by intro u hu; injection hu with e; subst e; exact hytm)
      simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hIt1', hIt2⟩
  · have hu1f : u1 = false := Bool.eq_false_iff.mpr hu1
    have hu2f : u2 = false := Bool.eq_false_iff.mpr hu2
    obtain ⟨hx1z, hx2z⟩ := hnu1 hu1f
    obtain ⟨hy1z, hy2z⟩ := hnu2 hu2f
    have hz1z : z1 = 0 := by rw [hx1z, hy1z] at hLin1_eq; linarith
    have hz2z : z2 = 0 := by rw [hx2z, hy2z] at hLin2_eq; linarith
    simp only [hu1f, hu2f, Bool.not_false, Bool.and_true, ↓reduceIte]
    rw [hz1z] at hz1; rw [hz2z] at hz2
    rw [memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hz1, memYS_yhas0 hy0 hctx.hy hctx.hy2 hctx.hy3 hz2]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := hpost iv01 iv01 none none ht1_01 ht2_01 (by simp) (by simp)
    simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ht1_01, ht2_01⟩

private lemma checkYsIv_sound {S_off : Finset ℝ²} {a b t1 t2 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hrel : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (ht12 : t1 ≤ t2) {wordOf : ℝ² → Word}
    (hvalid : ∀ x ∈ S_off, ValidWord a b t1 t2 (wordOf x))
    (hcompat : ∀ x ∈ S_off, ∀ y ∈ S_off, x ≠ y → wordsCompat (wordOf x) (wordOf y) = true)
    (hcands : ∀ x ∈ S_off, wordOf x ∈ reflPairs ∨ wrev (wordOf x) ∈ reflPairs)
    {ylo yhi alo ahi : Int} {cols : List Nat}
    (hok : checkYsIv reflPairs ylo yhi alo ahi cols = true)
    (hy : memIv (1 - b) ⟨ylo, yhi⟩) (ha : memIv a ⟨alo, ahi⟩) :
    S_off.card ≤ 7 := by
  unfold checkYsIv at hok
  rw [mkYsCtx_eq] at hok
  simp only [forceList_eq, Bool.and_eq_true, ilt_iff] at hok
  obtain ⟨⟨hd1, hd2⟩, hcol⟩ := hok
  have hctx := mkYsCtx_ok ha1 hb0 hb1 hrel hd1 hd2 hy ha
  apply card_le_seven_of_coloring ht12 hcompat hcol
  intro x hx
  rcases hcands x hx with hmem | hmem
  · obtain ⟨r, hr, ht1, ht2⟩ := evalYsW_sound ha0 hb1 hrel hctx (hvalid x hx)
    have hmin := (foldr_survs_mem hmem hr).1
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmin
    exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact ht1, by rw [heq]; exact ht2⟩
  · obtain ⟨r, hr, ht1, ht2⟩ := evalYsW_sound ha0 hb1 hrel hctx (hvalid x hx).rev
    have hmin := (foldr_survs_mem hmem hr).2
    rw [wrev_wrev] at hmin
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmin
    exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact ht1, by rw [heq]; exact ht2⟩

/- ### Part 8: Main theorem assembly (skeleton with placeholder certificates) -/

private lemma exists_extra_two {D : Finset ℝ} {a b c : ℝ}
    (hcard : D.card ≤ 5) (hD01 : ∀ d ∈ D, 0 < d ∧ d < 1)
    (haD : a ∈ D) (hbD : b ∈ D) (hcD : c ∈ D)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ t1 ≤ t2 ∧ t2 ≤ 1 ∧
      ∀ d ∈ D, d = a ∨ d = b ∨ d = c ∨ d = t1 ∨ d = t2 := by
  set E := ((D.erase a).erase b).erase c
  have hEcard : E.card ≤ 2 := by
    have h1 : (D.erase a).card = D.card - 1 := Finset.card_erase_of_mem haD
    have hb1 : b ∈ D.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbD⟩
    have h2 : ((D.erase a).erase b).card = (D.erase a).card - 1 := Finset.card_erase_of_mem hb1
    have hc2 : c ∈ (D.erase a).erase b := Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hcD⟩⟩
    have h3 : E.card = ((D.erase a).erase b).card - 1 := Finset.card_erase_of_mem hc2
    omega
  have hEsub : ∀ x ∈ E, x ∈ D := fun x hx =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have hcase : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · refine ⟨0, 0, le_refl _, le_refl _, by norm_num, ?_⟩
    intro d hd
    by_cases hda : d = a; · exact Or.inl hda
    by_cases hdb : d = b; · exact Or.inr (Or.inl hdb)
    by_cases hdc : d = c; · exact Or.inr (Or.inr (Or.inl hdc))
    have hdE : d ∈ E := Finset.mem_erase.mpr ⟨hdc, Finset.mem_erase.mpr ⟨hdb, Finset.mem_erase.mpr ⟨hda, hd⟩⟩⟩
    rw [Finset.card_eq_zero.mp h0] at hdE; exact absurd hdE (Finset.notMem_empty _)
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have huD : u ∈ D := hEsub u (by rw [hu]; simp)
    refine ⟨u, u, le_of_lt (hD01 u huD).1, le_refl _, le_of_lt (hD01 u huD).2, ?_⟩
    intro d hd
    by_cases hda : d = a; · exact Or.inl hda
    by_cases hdb : d = b; · exact Or.inr (Or.inl hdb)
    by_cases hdc : d = c; · exact Or.inr (Or.inr (Or.inl hdc))
    have hdE : d ∈ E := Finset.mem_erase.mpr ⟨hdc, Finset.mem_erase.mpr ⟨hdb, Finset.mem_erase.mpr ⟨hda, hd⟩⟩⟩
    rw [hu, Finset.mem_singleton] at hdE
    exact Or.inr (Or.inr (Or.inr (Or.inl hdE)))
  · obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp h2
    have huD : u ∈ D := hEsub u (by rw [huv]; simp)
    have hvD : v ∈ D := hEsub v (by rw [huv]; simp)
    refine ⟨min u v, max u v, le_min (le_of_lt (hD01 u huD).1) (le_of_lt (hD01 v hvD).1),
      min_le_max, max_le (le_of_lt (hD01 u huD).2) (le_of_lt (hD01 v hvD).2), ?_⟩
    intro d hd
    by_cases hda : d = a; · exact Or.inl hda
    by_cases hdb : d = b; · exact Or.inr (Or.inl hdb)
    by_cases hdc : d = c; · exact Or.inr (Or.inr (Or.inl hdc))
    have hdE : d ∈ E := Finset.mem_erase.mpr ⟨hdc, Finset.mem_erase.mpr ⟨hdb, Finset.mem_erase.mpr ⟨hda, hd⟩⟩⟩
    rw [huv, Finset.mem_insert, Finset.mem_singleton] at hdE
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      rcases hdE with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [min_eq_right hle, max_eq_left hle]
      rcases hdE with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/- ### Certificate data and kernel-verified checks -/

private def ysCols0 : List Nat := [4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 3, 2, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 4, 5, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 5, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 5, 4, 5, 4, 5, 4, 2, 3, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 3, 2, 3, 2]
set_option maxHeartbeats 4000000 in
private theorem ok_ys0 : forceList reflPairs (fun rp => checkYsIv rp 0 65536 0 1458 ysCols0) = true := by decide +kernel
private def ysCols1 : List Nat := [2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1]
set_option maxHeartbeats 4000000 in
private theorem ok_ys1 : forceList reflPairs (fun rp => checkYsIv rp 65536 131072 1457 6254 ysCols1) = true := by decide +kernel
private def ysCols2 : List Nat := [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 2, 3, 4, 5, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 3, 2, 1, 0, 4, 5, 2, 3, 3, 2, 5, 4]
set_option maxHeartbeats 4000000 in
private theorem ok_ys2 : forceList reflPairs (fun rp => checkYsIv rp 131072 262144 6253 29402 ysCols2) = true := by decide +kernel
private def regCols0 : List Nat := [0, 1, 3, 2, 2, 3, 2, 3, 2, 3, 1, 0, 2, 3, 3, 2, 2, 3, 3, 2, 0, 1, 1, 0, 0, 1, 3, 2, 2, 3, 2, 3, 1, 0, 2, 3, 3, 2, 1, 0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1]
set_option maxHeartbeats 4000000 in
private theorem ok_reg0 : forceList reflPairs (fun rp => checkRegIv rp 387973 391905 403855 405408 regCols0) = true := by decide +kernel
private def regCols1 : List Nat := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1]
set_option maxHeartbeats 4000000 in
private theorem ok_reg1 : forceList reflPairs (fun rp => checkRegIv rp 391905 395837 402322 403856 regCols1) = true := by decide +kernel
private def regCols2 : List Nat := [1, 0, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 3, 2, 0, 1, 1, 0, 0, 1, 0, 1, 3, 2, 0, 1, 3, 2, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 3, 2, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 1, 0, 3, 2, 0, 1, 1, 0, 0, 1, 3, 2, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1, 1, 0, 0, 1, 2, 3, 1, 0, 3, 2, 0, 1, 3, 2, 0, 1, 0, 1, 3, 2, 0, 1, 1, 0, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 3, 2, 3, 2, 1, 0, 3, 2, 3, 2, 3, 2, 1, 0]
set_option maxHeartbeats 4000000 in
private theorem ok_reg2 : forceList reflPairs (fun rp => checkRegIv rp 395837 403701 399311 402323 regCols2) = true := by decide +kernel
private def regCols3 : List Nat := [3, 2, 0, 1, 1, 0, 2, 3, 1, 0, 2, 3, 2, 3, 3, 2, 2, 3, 3, 2, 1, 0, 1, 0, 1, 0, 0, 1, 2, 3, 1, 0, 2, 3, 1, 0, 3, 2, 2, 3, 3, 2, 2, 3, 0, 1, 1, 0, 1, 0, 3, 2, 1, 0, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 3, 2, 1, 0, 1, 0, 1, 0, 2, 3, 1, 0, 0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 1, 0, 1, 0, 2, 3, 3, 2, 1, 0, 2, 3, 1, 0, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 2, 3, 1, 0, 2, 3, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
set_option maxHeartbeats 4000000 in
private theorem ok_reg3 : forceList reflPairs (fun rp => checkRegIv rp 403701 411565 396372 399312 regCols3) = true := by decide +kernel
private def regCols4 : List Nat := [3, 2, 0, 1, 2, 3, 2, 3, 2, 3, 3, 2, 2, 3, 3, 2, 1, 0, 1, 0, 1, 0, 0, 1, 2, 3, 1, 0, 2, 3, 1, 0, 3, 2, 2, 3, 3, 2, 2, 3, 0, 1, 1, 0, 1, 0, 3, 2, 1, 0, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 3, 2, 1, 0, 1, 0, 1, 0, 2, 3, 1, 0, 0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 1, 0, 1, 0, 2, 3, 3, 2, 1, 0, 2, 3, 1, 0, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 2, 3, 1, 0, 2, 3, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
set_option maxHeartbeats 4000000 in
private theorem ok_reg4 : forceList reflPairs (fun rp => checkRegIv rp 411565 419430 393502 396373 regCols4) = true := by decide +kernel
private def tree_p1a : PlainTree := PlainTree.split 63107 690627 (PlainTree.split 44660 736653 (PlainTree.prune 35437 765005 (PlainTree.split 30825 781130 (PlainTree.prune 28519 789807 (PlainTree.split 27366 794322 (PlainTree.prune 26790 796624 (PlainTree.split 26502 797788 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 0, 1])) (PlainTree.leaf [0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 4, 5, 2, 3, 0, 1, 3, 2, 3, 2, 2, 3, 0, 1, 3, 2, 4, 5, 1, 0, 0, 1, 1, 0, 4, 5, 4, 5, 2, 3, 2, 3, 0, 1, 0, 1])) (PlainTree.prune 27942 792051 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 4, 5, 2, 3, 0, 1, 3, 2, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 4, 5, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]))) (PlainTree.split 29672 785412 (PlainTree.prune 29095 787597 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1])) (PlainTree.prune 30248 783259 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 1, 0, 2, 3, 0, 1, 0, 1])))) (PlainTree.prune 33131 772877 (PlainTree.split 31978 776953 (PlainTree.prune 31401 779031 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 1, 0, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.prune 32554 774905 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]))) (PlainTree.split 34284 768896 (PlainTree.prune 33707 770877 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.prune 34860 766941 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]))))) (PlainTree.split 40048 750261 (PlainTree.prune 37742 757479 (PlainTree.split 36589 761203 (PlainTree.prune 36013 763093 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.prune 37165 759332 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]))) (PlainTree.prune 38895 753833 (PlainTree.split 38318 755648 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1])) (PlainTree.split 39471 752039 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1])))) (PlainTree.prune 42354 743326 (PlainTree.split 41201 746760 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 5, 4, 2, 3, 2, 3, 1, 0, 1, 0, 4, 5, 3, 2, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 2, 3, 1, 0, 0, 1, 5, 4, 3, 2, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0])) (PlainTree.split 43507 739959 (PlainTree.leaf [1, 0, 1, 0, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 5, 3, 2, 2, 3, 0, 1, 0, 1, 5, 4, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 1, 0, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [1, 0, 1, 0, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 5, 2, 3, 2, 3, 0, 1, 0, 1, 5, 4, 3, 2, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]))))) (PlainTree.prune 53883 712193 (PlainTree.split 49271 724011 (PlainTree.prune 46965 730222 (PlainTree.split 45812 733410 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 4, 5, 2, 3, 0, 1, 3, 2, 3, 2, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 5, 4, 0, 1, 0, 1, 3, 2, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 3, 2, 3, 2, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1])) (PlainTree.split 48118 727090 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 3, 2, 3, 2, 2, 3, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 3, 2, 3, 2, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]))) (PlainTree.prune 51577 718006 (PlainTree.split 50424 720984 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 3, 2, 5, 4, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 3, 2, 3, 2, 3, 2, 0, 1, 4, 5, 2, 3, 1, 0, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 3, 2, 3, 2, 1, 0, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1])) (PlainTree.split 52730 715076 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 3, 2, 3, 2, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])))) (PlainTree.split 58495 701094 (PlainTree.prune 56189 706559 (PlainTree.split 55036 709354 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.split 57342 703806 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]))) (PlainTree.prune 60801 695786 (PlainTree.split 59648 698421 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 4, 5, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 5, 4, 3, 2, 2, 3, 1, 0, 0, 1, 4, 5, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 3, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0]))))) (PlainTree.prune 81553 653835 (PlainTree.split 72330 671321 (PlainTree.prune 67718 680724 (PlainTree.prune 65412 685610 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 2, 3, 1, 0, 0, 1, 5, 4, 3, 2, 3, 2, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0]) (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 2, 3, 1, 0, 0, 1, 5, 4, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0])) (PlainTree.prune 70024 675963 (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 2, 3, 1, 0, 0, 1, 5, 4, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 2, 3, 1, 0, 0, 1, 5, 4, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1]))) (PlainTree.prune 76941 662374 (PlainTree.split 74635 666795 (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 4, 5, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 3, 2, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 5, 3, 2, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 1, 0, 1, 0, 3, 2, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.split 79247 658056 (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 0, 1, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 0, 1, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 4, 5, 3, 2, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1])))) (PlainTree.split 90776 637853 (PlainTree.prune 86164 645674 (PlainTree.split 83858 649711 (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 4, 5, 3, 2, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 3, 2, 1, 0, 1, 0, 3, 2, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.prune 88470 641722 (PlainTree.leaf [2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 3, 2, 1, 0, 1, 0, 3, 2, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 3, 2, 1, 0, 1, 0, 3, 2, 4, 5, 1, 0, 1, 0, 0, 1, 0, 1]))) (PlainTree.prune 95388 630349 (PlainTree.prune 93082 634063 (PlainTree.leaf [4, 5, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 1, 0, 4, 5, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 3, 2, 2, 3, 2, 3, 3, 2, 1, 0, 0, 1, 2, 3])) (PlainTree.prune 97694 626708 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 3, 2, 2, 3, 2, 3, 3, 2, 1, 0, 0, 1, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 1, 0, 4, 5, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 0, 1, 1, 0, 2, 3])))))
set_option maxHeartbeats 6000000 in
private theorem ok_p1a : forceList reflPairs (fun rp => checkPlainTree tree_p1a 26214 100000 623136 798960 rp) = true := by decide +kernel
private def tree_p1b : PlainTree := PlainTree.split 150000 559091 (PlainTree.prune 125000 588306 (PlainTree.split 112500 604896 (PlainTree.prune 106250 613791 (PlainTree.split 103125 618404 (PlainTree.prune 101562 620756 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3])) (PlainTree.leaf [3, 2, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 5, 4, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 1, 0, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 4, 5, 4, 5, 3, 2, 2, 3, 2, 3, 3, 2, 0, 1, 0, 1, 1, 0, 2, 3])) (PlainTree.prune 109375 609290 (PlainTree.leaf [3, 2, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 5, 4, 4, 5, 2, 3, 2, 3, 3, 2, 1, 0, 1, 0, 0, 1, 2, 3]) (PlainTree.leaf [0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 3, 2, 4, 5, 1, 0, 1, 0, 3, 2, 1, 0, 1, 0, 0, 1, 0, 1]))) (PlainTree.prune 118750 596412 (PlainTree.prune 115625 600605 (PlainTree.leaf [2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3, 0, 1, 0, 1, 4, 5, 3, 2, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 2, 3, 3, 2, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3, 0, 1, 4, 5, 3, 2, 0, 1, 1, 0, 0, 1])) (PlainTree.prune 121875 592314 (PlainTree.leaf [2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 0, 1, 4, 5, 3, 2, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 0, 1, 4, 5, 3, 2, 0, 1, 1, 0, 0, 1])))) (PlainTree.split 137500 573105 (PlainTree.prune 131250 580545 (PlainTree.prune 128125 584384 (PlainTree.leaf [2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 2, 3, 0, 1, 4, 5, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 1, 0, 0, 1])) (PlainTree.prune 134375 576786 (PlainTree.leaf [2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 1, 0, 0, 1]))) (PlainTree.prune 143750 565960 (PlainTree.prune 140625 569497 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 1, 0, 4, 5]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 0, 1, 1, 0, 1, 0, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3])) (PlainTree.split 146875 562493 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 1, 0, 1, 0, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 1, 0, 1, 0, 4, 5, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3]))))) (PlainTree.prune 175000 534022 (PlainTree.split 162500 546107 (PlainTree.prune 156250 552479 (PlainTree.split 153125 555754 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 1, 0, 1, 0, 4, 5, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 4, 5])) (PlainTree.split 159375 549264 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 4, 5]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 4, 5]))) (PlainTree.prune 168750 539959 (PlainTree.split 165625 543006 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3])) (PlainTree.prune 171875 536965 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3])))) (PlainTree.prune 187500 522732 (PlainTree.prune 181250 528284 (PlainTree.prune 178125 531129 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3])) (PlainTree.prune 184375 525485 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 3, 2, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0, 2, 3]))) (PlainTree.prune 193750 517357 (PlainTree.prune 190625 520023 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 2, 3])) (PlainTree.prune 196875 514733 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 0, 1])))))
set_option maxHeartbeats 6000000 in
private theorem ok_p1b : forceList reflPairs (fun rp => checkPlainTree tree_p1b 100000 200000 512149 623137 rp) = true := by decide +kernel
private def tree_p1c : PlainTree := PlainTree.split 250000 475572 (PlainTree.prune 225000 492822 (PlainTree.prune 212500 502200 (PlainTree.prune 206250 507100 (PlainTree.prune 203125 509605 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 0, 1])) (PlainTree.prune 209375 504632 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0, 2, 3]))) (PlainTree.prune 218750 497443 (PlainTree.prune 215625 499804 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3, 0, 1, 2, 3])) (PlainTree.prune 221875 495116 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 0, 1, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3])))) (PlainTree.prune 237500 483961 (PlainTree.prune 231250 488330 (PlainTree.prune 228125 490560 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 2, 3, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 3, 2, 3])) (PlainTree.prune 234375 486131 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 2, 3]))) (PlainTree.prune 243750 479710 (PlainTree.prune 240625 481822 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1])) (PlainTree.prune 246875 477627 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]))))) (PlainTree.prune 275000 460050 (PlainTree.prune 262500 467613 (PlainTree.prune 256250 471541 (PlainTree.prune 253125 473543 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [4, 5, 2, 3, 2, 3, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1])) (PlainTree.prune 259375 469565 (PlainTree.leaf [0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1]))) (PlainTree.prune 268750 463784 (PlainTree.prune 265625 465687 (PlainTree.leaf [2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 3, 2, 3, 2, 1, 0, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 3, 2, 3, 2, 0, 1])) (PlainTree.prune 271875 461906 (PlainTree.leaf [2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 3, 2, 3, 2, 1, 0, 1, 0]) (PlainTree.leaf [4, 5, 4, 5, 2, 3, 0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 3, 2, 3, 2, 1, 0, 1, 0])))) (PlainTree.prune 287500 452851 (PlainTree.prune 281250 456407 (PlainTree.prune 278125 458217 (PlainTree.leaf [4, 5, 4, 5, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 4, 5, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 3, 2, 3])) (PlainTree.prune 284375 454618 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3]))) (PlainTree.prune 293750 449379 (PlainTree.prune 290625 451105 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3])) (PlainTree.prune 296875 447674 (PlainTree.leaf [2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3])))))
set_option maxHeartbeats 6000000 in
private theorem ok_p1c : forceList reflPairs (fun rp => checkPlainTree tree_p1c 200000 300000 445989 512150 rp) = true := by decide +kernel
private def tree_p1d : PlainTree := PlainTree.split 343986 424180 (PlainTree.prune 321993 434659 (PlainTree.prune 310996 440211 (PlainTree.prune 305498 443071 (PlainTree.prune 302749 444522 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3]) (PlainTree.leaf [2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 4, 5, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1])) (PlainTree.prune 308247 441633 (PlainTree.leaf [0, 1, 0, 1, 3, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 0, 1, 2, 3, 2, 3]) (PlainTree.leaf [0, 1, 3, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3]))) (PlainTree.prune 316494 437408 (PlainTree.prune 313745 438802 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 1, 0, 2, 3, 1, 0])) (PlainTree.prune 319243 436027 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 3, 2, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 3, 2, 1, 0])))) (PlainTree.prune 332989 429319 (PlainTree.prune 327491 431963 (PlainTree.leaf [5, 4, 0, 1, 0, 1, 1, 0, 1, 0, 5, 4, 0, 1, 0, 1, 5, 4, 5, 4, 1, 0, 2, 3, 2, 3, 4, 5, 0, 1, 4, 5, 1, 0, 4, 5, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 4, 5, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 1, 0]) (PlainTree.prune 330240 430635 (PlainTree.leaf [4, 5, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 0, 1, 2, 3, 0, 1]))) (PlainTree.prune 338487 426726 (PlainTree.prune 335738 428016 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 4, 5, 0, 1, 2, 3, 0, 1])) (PlainTree.split 341236 425447 (PlainTree.leaf [1, 0, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 1, 0, 1, 0, 2, 3, 1, 0, 4, 5, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [2, 3, 1, 0, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 1, 0, 1, 0, 2, 3, 2, 3, 1, 0, 3, 2, 0, 1, 4, 5, 0, 1, 1, 0]))))) (PlainTree.prune 365979 414457 (PlainTree.prune 354982 419229 (PlainTree.prune 349484 421682 (PlainTree.split 346735 422925 (PlainTree.prune 345360 423551 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1])) (PlainTree.leaf [3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 3, 2, 0, 1, 3, 2, 3, 2, 0, 1, 0, 1, 2, 3, 3, 2, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0, 4, 5, 1, 0, 0, 1])) (PlainTree.split 352233 420450 (PlainTree.leaf [3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 1, 0, 4, 5, 1, 0, 0, 1, 4, 5, 3, 2, 3, 2, 0, 1, 3, 2, 3, 2, 1, 0, 2, 3, 0, 1, 1, 0, 2, 3, 3, 2, 2, 3, 1, 0, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 1, 0]) (PlainTree.prune 353607 419839 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1])))) (PlainTree.prune 360480 416822 (PlainTree.split 357731 418020 (PlainTree.leaf [1, 0, 0, 1, 4, 5, 3, 2, 0, 1, 1, 0, 3, 2, 1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 3, 2, 1, 0, 1, 0, 0, 1, 3, 2, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 2, 3, 3, 2]) (PlainTree.prune 359105 417420 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1]))) (PlainTree.split 363229 415634 (PlainTree.prune 361854 416227 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 2, 3, 2, 3, 4, 5, 1, 0, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1])) (PlainTree.prune 364604 415044 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1]))))) (PlainTree.prune 376976 409852 (PlainTree.prune 371477 412134 (PlainTree.split 368728 413290 (PlainTree.leaf [0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 3, 2, 3, 2, 4, 5, 3, 2, 3, 2, 0, 1, 4, 5, 2, 3, 2, 3, 2, 3]) (PlainTree.prune 370102 412711 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0]))) (PlainTree.leaf [5, 4, 5, 4, 2, 3, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 2, 3, 4, 5, 2, 3, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 5, 4, 5, 4, 0, 1, 0, 1, 3, 2, 3, 2, 3, 2])) (PlainTree.prune 382474 407610 (PlainTree.split 379725 408726 (PlainTree.leaf [0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 3, 2, 2, 3, 2, 3, 1, 0, 3, 2, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 1, 0, 2, 3, 3, 2, 1, 0, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 1, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 2, 3]) (PlainTree.leaf [4, 5, 4, 5, 2, 3, 3, 2, 5, 4, 2, 3, 5, 4, 3, 2, 3, 2, 4, 5, 4, 5, 2, 3, 3, 2, 3, 2, 5, 4, 2, 3, 5, 4, 3, 2, 3, 2, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 2, 3, 3, 2, 5, 4, 2, 3, 5, 4, 3, 2, 2, 3, 5, 4, 2, 3, 5, 4, 0, 1, 2, 3, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 3, 2, 3, 2, 3, 2])) (PlainTree.split 385223 406504 (PlainTree.leaf [5, 4, 5, 4, 2, 3, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 2, 3, 4, 5, 2, 3, 4, 5, 0, 1, 2, 3, 0, 1, 5, 4, 5, 4, 0, 1, 0, 1, 3, 2, 3, 2, 3, 2]) (PlainTree.leaf [5, 4, 5, 4, 3, 2, 2, 3, 4, 5, 3, 2, 4, 5, 2, 3, 2, 3, 0, 1, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 3, 2, 2, 3, 2, 3, 4, 5, 3, 2, 4, 5, 2, 3, 2, 3, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 3, 2, 2, 3, 2, 3, 4, 5, 3, 2, 4, 5, 2, 3, 3, 2, 4, 5, 3, 2, 4, 5, 0, 1, 3, 2, 0, 1, 5, 4, 5, 4, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3])))))
set_option maxHeartbeats 6000000 in
private theorem ok_p1d : forceList reflPairs (fun rp => checkPlainTree tree_p1d 300000 387973 405407 445990 rp) = true := by decide +kernel
private def tree_p2a : PlainTree := PlainTree.split 559715 351756 (PlainTree.split 489572 370621 (PlainTree.split 454501 381488 (PlainTree.prune 436965 387341 (PlainTree.prune 428197 390381 (PlainTree.prune 423813 391932 (PlainTree.split 421621 392714 (PlainTree.split 420525 393108 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1])) (PlainTree.leaf [0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 3, 2, 1, 0, 3, 2, 4, 5, 3, 2, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3])) (PlainTree.leaf [5, 4, 5, 4, 2, 3, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 3, 2, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 2, 3, 3, 2, 4, 5, 2, 3, 4, 5, 3, 2, 2, 3, 4, 5, 2, 3, 4, 5, 0, 1, 2, 3, 0, 1, 5, 4, 5, 4, 0, 1, 0, 1, 3, 2, 3, 2, 3, 2])) (PlainTree.prune 432581 388851 (PlainTree.leaf [3, 2, 3, 2, 0, 1, 1, 0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0, 3, 2, 3, 2, 0, 1, 1, 0, 1, 0, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 0, 1, 1, 0, 2, 3, 0, 1, 2, 3, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 3, 2, 3, 2, 4, 5, 3, 2, 1, 0, 1, 0, 1, 0]) (PlainTree.leaf [0, 1, 3, 2, 1, 0, 1, 0, 2, 3, 1, 0, 3, 2, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 2, 3, 1, 0, 3, 2, 2, 3, 3, 2, 1, 0, 3, 2, 1, 0, 4, 5, 3, 2, 1, 0, 0, 1, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 2, 3]))) (PlainTree.prune 445733 384377 (PlainTree.prune 441349 385849 (PlainTree.leaf [2, 3, 0, 1, 3, 2, 4, 5, 3, 2, 3, 2, 1, 0, 3, 2, 0, 1, 4, 5, 3, 2, 3, 2, 1, 0, 1, 0, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 0, 1, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 0, 1, 1, 0, 0, 1, 0, 1, 3, 2, 0, 1, 4, 5, 0, 1, 3, 2, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 1, 0]) (PlainTree.split 443541 385111 (PlainTree.leaf [2, 3, 0, 1, 1, 0, 4, 5, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3]) (PlainTree.leaf [0, 1, 2, 3, 2, 3, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3]))) (PlainTree.prune 450117 382923 (PlainTree.split 447925 383648 (PlainTree.leaf [0, 1, 2, 3, 2, 3, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 2, 3, 4, 5, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1])) (PlainTree.prune 452309 382203 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 0, 1, 0, 1, 0, 1]))))) (PlainTree.prune 472036 375921 (PlainTree.prune 463268 378670 (PlainTree.split 458884 380070 (PlainTree.prune 456692 380777 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1])) (PlainTree.leaf [2, 3, 3, 2, 1, 0, 3, 2, 0, 1, 1, 0, 2, 3, 2, 3, 4, 5, 2, 3, 3, 2, 3, 2, 1, 0, 0, 1, 2, 3, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0])) (PlainTree.prune 467652 377287 (PlainTree.prune 465460 377976 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1])) (PlainTree.prune 469844 376602 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1])))) (PlainTree.prune 480804 373239 (PlainTree.split 476420 374572 (PlainTree.prune 474228 375244 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1])) (PlainTree.prune 478612 373903 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]))) (PlainTree.split 485188 371922 (PlainTree.leaf [2, 3, 3, 2, 0, 1, 3, 2, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 3, 2, 0, 1, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 1, 0, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 3, 2, 0, 1, 2, 3, 2, 3, 1, 0]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 1, 0, 0, 1, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 2, 3, 0, 1, 1, 0]))))) (PlainTree.split 524643 360752 (PlainTree.prune 507107 365570 (PlainTree.split 498339 368066 (PlainTree.prune 493955 369336 (PlainTree.leaf [0, 1, 2, 3, 1, 0, 2, 3, 0, 1, 0, 1, 4, 5, 1, 0, 1, 0, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 1, 0, 2, 3, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0])) (PlainTree.prune 502723 366811 (PlainTree.leaf [2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 4, 5, 2, 3, 2, 3, 2, 3, 0, 1, 4, 5, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1]))) (PlainTree.prune 515875 363133 (PlainTree.prune 511491 364344 (PlainTree.prune 509299 364956 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3])) (PlainTree.prune 513683 363737 (PlainTree.leaf [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3]) (PlainTree.leaf [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3]))) (PlainTree.prune 520259 361935 (PlainTree.prune 518067 362532 (PlainTree.leaf [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1])) (PlainTree.prune 522451 361342 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3]))))) (PlainTree.prune 542179 356152 (PlainTree.prune 533411 358425 (PlainTree.prune 529027 359582 (PlainTree.split 526835 360165 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1])) (PlainTree.split 531219 359002 (PlainTree.leaf [2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1]))) (PlainTree.prune 537795 357282 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 2, 3, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 4, 5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 4, 5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0]))) (PlainTree.prune 550947 353929 (PlainTree.split 546563 355034 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 2, 3, 2, 3, 0, 1, 3, 2, 2, 3, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 2, 3, 3, 2, 3, 2, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 2, 3, 1, 0])) (PlainTree.split 555331 352837 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 4, 5, 1, 0, 1, 0, 1, 0, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 3, 2, 0, 1, 2, 3, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 4, 5, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 4, 5, 1, 0, 1, 0, 1, 0, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1])))))) (PlainTree.split 629857 335997 (PlainTree.prune 594786 343533 (PlainTree.split 577250 347554 (PlainTree.prune 568482 349632 (PlainTree.split 564098 350688 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 4, 5, 1, 0, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 4, 5, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 1, 0, 2, 3, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 1, 0, 0, 1, 0, 1, 0, 1, 2, 3, 1, 0])) (PlainTree.split 572866 348587 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 1, 0]))) (PlainTree.prune 586018 345521 (PlainTree.split 581634 346532 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 1, 0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 1, 0])) (PlainTree.prune 590402 344522 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1])))) (PlainTree.prune 612321 339684 (PlainTree.prune 603553 341588 (PlainTree.split 599169 342555 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 2, 3, 2, 3, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 1, 0, 1, 0, 2, 3, 0, 1, 0, 1])) (PlainTree.prune 607937 340631 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 2, 3, 0, 1]))) (PlainTree.prune 621089 337820 (PlainTree.split 616705 338747 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1])) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 1, 0, 1, 0, 1, 0, 2, 3, 1, 0, 1, 0, 1, 0, 4, 5, 0, 1, 3, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 0, 1, 2, 3])))) (PlainTree.prune 664928 329075 (PlainTree.prune 647392 332463 (PlainTree.prune 638624 334211 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 3, 2, 3, 2, 0, 1, 3, 2, 3, 2, 0, 1, 4, 5, 0, 1, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 2, 3, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 3, 2, 0, 1, 4, 5, 0, 1, 1, 0, 2, 3, 2, 3, 0, 1, 2, 3, 4, 5, 4, 5, 2, 3, 0, 1])) (PlainTree.prune 656160 330751 (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 5, 4, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 4, 5, 2, 3, 4, 5, 2, 3, 0, 1]) (PlainTree.prune 660544 329909 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1])))) (PlainTree.prune 682464 325825 (PlainTree.prune 673696 327433 (PlainTree.prune 669312 328250 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1])) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 2, 3, 0, 1, 4, 5, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1])) (PlainTree.prune 691232 324250 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1])))))
set_option maxHeartbeats 6000000 in
private theorem ok_p2a : forceList reflPairs (fun rp => checkPlainTree tree_p2a 419430 700000 322707 393503 rp) = true := by decide +kernel
private def tree_p2b : PlainTree := PlainTree.split 874288 297700 (PlainTree.split 787144 308961 (PlainTree.prune 743572 315489 (PlainTree.prune 721786 319007 (PlainTree.prune 710893 320834 (PlainTree.prune 705446 321765 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 0, 1])) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 4, 5, 4, 5, 4, 5, 2, 3, 1, 0, 1, 0, 0, 1, 0, 1, 2, 3])) (PlainTree.prune 732679 317226 (PlainTree.leaf [0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 4, 5, 4, 5, 4, 5, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 2, 3]) (PlainTree.leaf [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1]))) (PlainTree.prune 765358 312144 (PlainTree.split 754465 313796 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1])) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 4, 5, 4, 5, 4, 5, 0, 1, 4, 5, 3, 2, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 3, 2, 0, 1]))) (PlainTree.prune 830716 303052 (PlainTree.prune 808930 305933 (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 4, 5, 4, 5, 0, 1, 4, 5, 4, 5, 4, 5, 0, 1, 3, 2, 3, 2, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [2, 3, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 2, 3, 2, 3, 2, 3, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1])) (PlainTree.prune 852502 300309 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1])))) (PlainTree.split 961432 288476 (PlainTree.prune 917860 292856 (PlainTree.prune 896074 295218 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 0, 1, 1, 0]) (PlainTree.leaf [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 1, 0])) (PlainTree.prune 939646 290611 (PlainTree.leaf [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1]) (PlainTree.leaf [0, 1, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 1, 0, 0, 1]))) (PlainTree.prune 1005004 284523 (PlainTree.split 983218 286448 (PlainTree.leaf [4, 5, 0, 1, 2, 3, 0, 1, 4, 5, 1, 0, 4, 5, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 4, 5, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 2, 0, 1, 1, 0, 0, 1]) (PlainTree.leaf [3, 2, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 4, 5, 4, 5, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1])) (PlainTree.split 1026790 282696 (PlainTree.leaf [2, 3, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 4, 5, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5]) (PlainTree.leaf [2, 3, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 4, 5, 2, 3, 0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 4, 5, 2, 3, 2, 3, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5, 4, 5]))))
set_option maxHeartbeats 6000000 in
private theorem ok_p2b : forceList reflPairs (fun rp => checkPlainTree tree_p2b 700000 1048576 280965 322708 rp) = true := by decide +kernel

private lemma main_sym_pent :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro A S_set hNT hSA p hpA hpS hp s hs a b ha0 ha1 hb0 hb1 hab hac hbc hdist D hDcard hD01 hSD haD hbD hcD
  have hsd : ∀ i j : Fin 5,
      (if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else if j = i + 2 then (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i else (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) j)
      = s * dsq (p i) (p j) := by
    intro i j; rw [dsq_eq]; exact hdist i j
  have hdata : SymPentData p s a b :=
    { hs := hs, ha0 := ha0, ha1 := ha1, hb0 := hb0, hb1 := hb1
      d01 := by simpa using (hsd 0 1).symm
      d12 := by simpa using (hsd 1 2).symm
      d23 := by simpa using (hsd 2 3).symm
      d34 := by simpa using (hsd 3 4).symm
      d40 := by simpa using (hsd 4 0).symm
      d02 := by simpa using (hsd 0 2).symm
      d13 := by simpa using (hsd 1 3).symm
      d24 := by simpa using (hsd 2 4).symm
      d30 := by simpa using (hsd 3 0).symm
      d41 := by simpa using (hsd 4 1).symm }
  have hrel := symPent_hrel hdata
  have hu_ne : a ^ 2 - 3 * a + 1 ≠ 0 := by intro h; apply hac; linear_combination -h
  set S_on := S_set.filter (fun x => s * dsq (p 0) x = s * dsq (p 3) x)
  set S_off := S_set.filter (fun x => s * dsq (p 0) x ≠ s * dsq (p 3) x)
  have hcard_split : S_set.card = S_on.card + S_off.card := by
    simpa [S_on, S_off] using (Finset.card_filter_add_card_filter_not
      (s := S_set) (p := fun x => s * dsq (p 0) x = s * dsq (p 3) x)).symm
  have hSon_le : S_on.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact bisector_at_most_one hNT hSA hpA hpS hp hdata 3 hx'.1 hy'.1 hxy
      (by simpa using hx'.2.symm) (by simpa using hy'.2.symm)
  obtain ⟨t1, t2, ht0, ht12, ht1, hDcover⟩ := exists_extra_two hDcard hD01 haD hbD hcD hab hac hbc
  have hex_code : ∀ x ∈ S_set, ∀ i : Fin 5, ∃ k : Nat, k < 5 ∧ s * dsq (p i) x = evalVal a b t1 t2 k := by
    intro x hx i
    have hm : s * dsq (p i) x ∈ D := by rw [dsq_eq]; exact hSD x hx i
    rcases hDcover _ hm with h | h | h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
  classical
  let codeOf (x : ℝ²) (i : Fin 5) : Nat :=
    if hx : x ∈ S_set then (hex_code x hx i).choose else 0
  have hcode_lt : ∀ x ∈ S_set, ∀ i : Fin 5, codeOf x i < 5 := by
    intro x hx i; dsimp [codeOf]; rw [dif_pos hx]; exact (hex_code x hx i).choose_spec.1
  have hcode_val : ∀ x ∈ S_set, ∀ i : Fin 5, s * dsq (p i) x = evalVal a b t1 t2 (codeOf x i) := by
    intro x hx i; dsimp [codeOf]; rw [dif_pos hx]; exact (hex_code x hx i).choose_spec.2
  let wordOf (x : ℝ²) : Word := ⟨codeOf x 0, codeOf x 1, codeOf x 2, codeOf x 3, codeOf x 4⟩
  have hvalid : ∀ x ∈ S_off, ValidWord a b t1 t2 (wordOf x) := by
    intro x hx
    have hxS : x ∈ S_set := (Finset.mem_filter.mp hx).1
    have h0 := hcode_val x hxS 0
    have h1 := hcode_val x hxS 1
    have h2 := hcode_val x hxS 2
    have h3 := hcode_val x hxS 3
    have h4 := hcode_val x hxS 4
    exact
      { ht0 := ht0, ht12 := ht12, ht1 := ht1
        hw0 := hcode_lt x hxS 0, hw1 := hcode_lt x hxS 1, hw2 := hcode_lt x hxS 2
        hw3 := hcode_lt x hxS 3, hw4 := hcode_lt x hxS 4
        hLin1 := by dsimp [wordOf]; rw [← h0, ← h1, ← h2, ← h3]; exact symPent_lin1 hdata x
        hLin2 := by dsimp [wordOf]; rw [← h0, ← h1, ← h2, ← h3, ← h4]; exact symPent_lin2 hdata x
        hQuad3 := by dsimp [wordOf]; rw [← h0, ← h1, ← h2, ← h3]; exact symPent_quad3 hdata x
        hE014 := by dsimp [wordOf]; rw [← h0, ← h1, ← h4]; exact symPent_E014 hdata x
        hE324 := by dsimp [wordOf]; rw [← h2, ← h3, ← h4]; exact symPent_E324 hdata x }
  have hcands : ∀ x ∈ S_off, wordOf x ∈ reflPairs ∨ wrev (wordOf x) ∈ reflPairs := by
    intro x hx
    have hxS : x ∈ S_set := (Finset.mem_filter.mp hx).1
    have hne03 : s * dsq (p 0) x ≠ s * dsq (p 3) x := (Finset.mem_filter.mp hx).2
    have hl1 := symPent_lin1 hdata x
    dsimp only at hl1
    have h0 := hcode_val x hxS 0
    have h1 := hcode_val x hxS 1
    have h2 := hcode_val x hxS 2
    have h3 := hcode_val x hxS 3
    apply mem_reflPairs_or_wrev (wordOf x) (hcode_lt x hxS 0) (hcode_lt x hxS 1)
      (hcode_lt x hxS 2) (hcode_lt x hxS 3) (hcode_lt x hxS 4)
    · intro h; apply hne03; dsimp [wordOf] at h; rw [h0, h3, h]
    · intro h; apply hne03; dsimp [wordOf] at h
      have h12 : s * dsq (p 1) x = s * dsq (p 2) x := by rw [h1, h2, h]
      rw [h12, sub_self, mul_zero, sub_zero] at hl1; linarith
    · rintro ⟨ha', hb'⟩; apply hne03; dsimp [wordOf] at ha' hb'
      have e1 : s * dsq (p 0) x = s * dsq (p 1) x := by rw [h0, h1, ha']
      have e2 : s * dsq (p 3) x = s * dsq (p 2) x := by rw [h3, h2, hb']
      have : (2 - a) * (s * dsq (p 3) x - s * dsq (p 0) x) = 0 := by linear_combination hl1 - (1 - a) * (e1 - e2)
      have := (mul_eq_zero.mp this).resolve_left (by linarith)
      linarith
    · rintro ⟨ha', hb'⟩; apply hne03; dsimp [wordOf] at ha' hb'
      have e1 : s * dsq (p 0) x = s * dsq (p 2) x := by rw [h0, h2, ha']
      have e2 : s * dsq (p 3) x = s * dsq (p 1) x := by rw [h3, h1, hb']
      have : a * (s * dsq (p 3) x - s * dsq (p 0) x) = 0 := by linear_combination hl1 + (1 - a) * (e1 - e2)
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt ha0)
      linarith
  have hcompat : ∀ x ∈ S_off, ∀ y ∈ S_off, x ≠ y → wordsCompat (wordOf x) (wordOf y) = true := by
    intro x hx y hy hxy
    have hxS : x ∈ S_set := (Finset.mem_filter.mp hx).1
    have hyS : y ∈ S_set := (Finset.mem_filter.mp hy).1
    have hham := hamming_le_two hNT hpA hp hs hxy
    have hbi := fun i => bisector_at_most_one hNT hSA hpA hpS hp hdata i hxS hyS hxy
    have heqs_le : (if codeOf x 0 == codeOf y 0 then 1 else 0) +
        (if codeOf x 1 == codeOf y 1 then 1 else 0) +
        (if codeOf x 2 == codeOf y 2 then 1 else 0) +
        (if codeOf x 3 == codeOf y 3 then 1 else 0) +
        (if codeOf x 4 == codeOf y 4 then 1 else 0) ≤ 2 := by
      have hcard_eq : (Finset.univ.filter (fun k : Fin 5 => codeOf x k = codeOf y k)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card ?_) hham
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ k, by rw [hcode_val x hxS k, hcode_val y hyS k, hk.2]⟩
      have hsum : (Finset.univ.filter (fun k : Fin 5 => codeOf x k = codeOf y k)).card =
          ∑ k : Fin 5, if codeOf x k = codeOf y k then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hsum, Fin.sum_univ_five] at hcard_eq
      simpa using hcard_eq
    unfold wordsCompat; dsimp only [wordOf]
    have hnb3 : Nat.ble 3 ((if codeOf x 0 == codeOf y 0 then 1 else 0) +
        (if codeOf x 1 == codeOf y 1 then 1 else 0) +
        (if codeOf x 2 == codeOf y 2 then 1 else 0) +
        (if codeOf x 3 == codeOf y 3 then 1 else 0) +
        (if codeOf x 4 == codeOf y 4 then 1 else 0)) = false := by
      cases h : Nat.ble 3 _
      · rfl
      · rw [Nat.ble_eq] at h; omega
    rw [hnb3, if_neg (by decide : false ≠ true)]
    have hbi_code : ∀ i : Fin 5, (codeOf x i == codeOf x (i + 2) && codeOf y i == codeOf y (i + 2)) = false := by
      intro i
      cases h : (codeOf x i == codeOf x (i + 2) && codeOf y i == codeOf y (i + 2))
      · rfl
      · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        exfalso; exact hbi i (by rw [hcode_val x hxS i, hcode_val x hxS (i + 2), h.1])
          (by rw [hcode_val y hyS i, hcode_val y hyS (i + 2), h.2])
    have hb0 := hbi_code 0; have hb1 := hbi_code 1; have hb2 := hbi_code 2
    have hb3 := hbi_code 3; have hb4 := hbi_code 4
    simp only [Fin.reduceAdd] at hb0 hb1 hb2 hb3 hb4
    rw [hb0, hb1, hb2, hb3, hb4]; decide
  have hSoff_le : S_off.card ≤ 7 := by
    have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
    have hrunPlain : ∀ (t : PlainTree) (alo ahi blo bhi : Int),
        checkPlainTree t alo ahi blo bhi reflPairs = true →
        0 ≤ alo → ahi ≤ S → 0 ≤ blo → blo ≤ S → 0 ≤ bhi → bhi ≤ S →
        0 ≤ P_sign ahi blo → P_sign alo bhi ≤ 0 →
        (alo : ℝ) ≤ a * (S : ℝ) → a * (S : ℝ) ≤ (ahi : ℝ) → S_off.card ≤ 7 := by
      intro t alo ahi blo bhi hok halo0 hahi1 hblo0 hblo1 hbhi0 hbhi1 hP1 hP2 hal hah
      exact checkPlainTree_sound ha0 ha1 hb0 hb1 hrel ht12 hvalid hcompat t alo ahi blo bhi reflPairs hok ⟨hal, hah⟩
        ⟨curve_blo_le ha0 ha1 hb0 hb1 hrel hah hahi1 hblo0 hblo1 hP1,
         curve_le_bhi ha0 ha1 hb0 hb1 hrel hal halo0 hbhi0 hbhi1 hP2⟩ hcands
    have hrunReg : ∀ (alo ahi blo bhi : Int) (cols : List Nat),
        checkRegIv reflPairs alo ahi blo bhi cols = true →
        0 ≤ alo → ahi ≤ S → 0 ≤ blo → blo ≤ S → 0 ≤ bhi → bhi ≤ S →
        0 ≤ P_sign ahi blo → P_sign alo bhi ≤ 0 →
        (alo : ℝ) ≤ a * (S : ℝ) → a * (S : ℝ) ≤ (ahi : ℝ) → S_off.card ≤ 7 := by
      intro alo ahi blo bhi cols hok halo0 hahi1 hblo0 hblo1 hbhi0 hbhi1 hP1 hP2 hal hah
      exact checkRegIv_sound ha1 hb1 hrel hu_ne ht12 hvalid hcompat hcands hok ⟨hal, hah⟩
        ⟨curve_blo_le ha0 ha1 hb0 hb1 hrel hah hahi1 hblo0 hblo1 hP1,
         curve_le_bhi ha0 ha1 hb0 hb1 hrel hal halo0 hbhi0 hbhi1 hP2⟩
    have hrunYs : ∀ (ylo yhi alo ahi : Int) (cols : List Nat),
        checkYsIv reflPairs ylo yhi alo ahi cols = true →
        0 ≤ alo → alo ≤ S → 0 ≤ ahi → ahi ≤ S → 0 ≤ ylo → ylo ≤ yhi → yhi ≤ S →
        0 ≤ P_sign alo (S - ylo) → P_sign ahi (S - yhi) ≤ 0 →
        (ylo : ℝ) ≤ (1 - b) * (S : ℝ) → (1 - b) * (S : ℝ) ≤ (yhi : ℝ) → S_off.card ≤ 7 := by
      intro ylo yhi alo ahi cols hok halo0 halo1 hahi0 hahi1 hylo0 hylh hyhi1 hP1 hP2 hyl hyh
      have hb_lo : ((S - yhi : Int) : ℝ) ≤ b * (S : ℝ) := by simp only [Int.cast_sub]; linarith
      have hb_hi : b * (S : ℝ) ≤ ((S - ylo : Int) : ℝ) := by simp only [Int.cast_sub]; linarith
      exact checkYsIv_sound ha0 ha1 hb0 hb1 hrel ht12 hvalid hcompat hcands hok ⟨hyl, hyh⟩
        ⟨curve_alo_le_of_b ha0 ha1 hb0 hb1 hrel hb_hi halo0 halo1 (by omega) (by omega) hP1,
         curve_le_ahi_of_b ha0 ha1 hb0 hb1 hrel hb_lo hahi0 hahi1 (by omega) (by omega) hP2⟩
    by_cases h_ys : a * (S : ℝ) ≤ (26214 : Int)
    · have hb_ge : ((S - 262144 : Int) : ℝ) ≤ b * (S : ℝ) :=
        curve_blo_le ha0 ha1 hb0 hb1 hrel h_ys (by decide) (by decide) (by decide) (by decide)
      have hy_le : (1 - b) * (S : ℝ) ≤ ((262144 : Int) : ℝ) := by simp only [Int.cast_sub] at hb_ge; linarith
      have hy_ge0 : ((0 : Int) : ℝ) ≤ (1 - b) * (S : ℝ) := by simp only [Int.cast_zero]; nlinarith [hb1, hSR]
      by_cases hy1 : (1 - b) * (S : ℝ) ≤ ((65536 : Int) : ℝ)
      · exact hrunYs 0 65536 0 1458 ysCols0 (by simpa only [forceList_eq] using ok_ys0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy_ge0 hy1
      · by_cases hy2 : (1 - b) * (S : ℝ) ≤ ((131072 : Int) : ℝ)
        · exact hrunYs 65536 131072 1457 6254 ysCols1 (by simpa only [forceList_eq] using ok_ys1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge hy1) hy2
        · exact hrunYs 131072 262144 6253 29402 ysCols2 (by simpa only [forceList_eq] using ok_ys2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge hy2) hy_le
    · by_cases h_c0 : a * (S : ℝ) ≤ ((100000 : Int) : ℝ)
      · exact hrunPlain tree_p1a 26214 100000 623136 798960 (by simpa only [forceList_eq] using ok_p1a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_ys) h_c0
      · by_cases h_c1 : a * (S : ℝ) ≤ ((200000 : Int) : ℝ)
        · exact hrunPlain tree_p1b 100000 200000 512149 623137 (by simpa only [forceList_eq] using ok_p1b) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c0) h_c1
        · by_cases h_c2 : a * (S : ℝ) ≤ ((300000 : Int) : ℝ)
          · exact hrunPlain tree_p1c 200000 300000 445989 512150 (by simpa only [forceList_eq] using ok_p1c) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c1) h_c2
          · by_cases h_c3 : a * (S : ℝ) ≤ ((387973 : Int) : ℝ)
            · exact hrunPlain tree_p1d 300000 387973 405407 445990 (by simpa only [forceList_eq] using ok_p1d) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c2) h_c3
            · by_cases h_c4 : a * (S : ℝ) ≤ ((391905 : Int) : ℝ)
              · exact hrunReg 387973 391905 403855 405408 regCols0 (by simpa only [forceList_eq] using ok_reg0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c3) h_c4
              · by_cases h_c5 : a * (S : ℝ) ≤ ((395837 : Int) : ℝ)
                · exact hrunReg 391905 395837 402322 403856 regCols1 (by simpa only [forceList_eq] using ok_reg1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c4) h_c5
                · by_cases h_c6 : a * (S : ℝ) ≤ ((403701 : Int) : ℝ)
                  · exact hrunReg 395837 403701 399311 402323 regCols2 (by simpa only [forceList_eq] using ok_reg2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c5) h_c6
                  · by_cases h_c7 : a * (S : ℝ) ≤ ((411565 : Int) : ℝ)
                    · exact hrunReg 403701 411565 396372 399312 regCols3 (by simpa only [forceList_eq] using ok_reg3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c6) h_c7
                    · by_cases h_c8 : a * (S : ℝ) ≤ ((419430 : Int) : ℝ)
                      · exact hrunReg 411565 419430 393502 396373 regCols4 (by simpa only [forceList_eq] using ok_reg4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c7) h_c8
                      · by_cases h_c9 : a * (S : ℝ) ≤ ((700000 : Int) : ℝ)
                        · exact hrunPlain tree_p2a 419430 700000 322707 393503 (by simpa only [forceList_eq] using ok_p2a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c8) h_c9
                        · have ha_leS : a * (S : ℝ) ≤ ((S : Int) : ℝ) := by nlinarith [ha1, hSR]
                          exact hrunPlain tree_p2b 700000 1048576 280965 322708 (by simpa only [forceList_eq] using ok_p2b) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (le_of_not_ge h_c9) ha_leS
  omega

end OMA.E1082SymPent

theorem OMA.solution :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 :=
  OMA.E1082SymPent.main_sym_pent

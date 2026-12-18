import OMAStatements.S_arxiv_2604_04026
import Mathlib

open Real
private def F (x y z : ℝ) := (x+y-z)^2-4*x*y
private lemma ends (x u b c M : ℝ) (hx : 0 ≤ x) (hu : x ≤ u) (h : c ≤ M) (h' : u^2+b*u+c ≤ M) : x^2+b*x+c ≤ M := by
  by_cases hb : 0 ≤ x+b
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) hb, mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u by linarith)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hb)]
private lemma posbox (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hX : x ≤ s) (hY : y ≤ s) (hZ : z ≤ s) : F x y z ≤ s^2 := by
  unfold F
  rcases le_total x y with h|h
  · by_cases hh : z ≤ y
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hx, mul_nonneg hz (sub_nonneg.mpr hh), mul_nonneg hx hz, mul_self_le_mul_self hy hY]
    · nlinarith [mul_nonneg hy (sub_nonneg.mpr (le_of_not_ge hh)), mul_nonneg hx (show 0 ≤ z-x by linarith), mul_nonneg hx hy, mul_self_le_mul_self hz hZ]
  · by_cases hh : z ≤ x
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hy, mul_nonneg hz (sub_nonneg.mpr hh), mul_nonneg hy hz, mul_self_le_mul_self hx hX]
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr (le_of_not_ge hh)), mul_nonneg hy (show 0 ≤ z-y by linarith), mul_nonneg hx hy, mul_self_le_mul_self hz hZ]
private lemma both (t x y q : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hb : q ≤ 4*t^2-2*x^2-2*y^2) : F ((t+x)^2) ((t+y)^2) (-q) ≤ 1024*t^4/27 := by
  let Q := 4*t^2-2*x^2-2*y^2
  have hQ : q ≤ Q := hb
  have he : F ((t+x)^2) ((t+y)^2) (-q) ≤ F ((t+x)^2) ((t+y)^2) (-Q) := by
    unfold F
    have := sq_le_sq' (show -((t+x)^2+(t+y)^2- -Q) ≤ (t+x)^2+(t+y)^2- -q by nlinarith [sq_nonneg (t+x), sq_nonneg (t+y)]) (show (t+x)^2+(t+y)^2- -q ≤ (t+x)^2+(t+y)^2- -Q by linarith)
    linarith
  apply he.trans
  unfold F Q
  have hh : 0 ≤ 4*t^2-(x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  nlinarith [mul_nonneg hh (sq_nonneg (x-y)), mul_nonneg (mul_nonneg ht (show 0 ≤ 10*t+3*(x+y) by linarith)) (sq_nonneg (3*(x+y)-2*t))]

private lemma single (t x b c q : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ t) (he : b^2+x^2=t^2) (hq : q ≤ (b+c)^2) : (t+x)^2+q ≤ 6*t^2 := by
  nlinarith [mul_self_le_mul_self (show 0 ≤ b+c by linarith) (show b+c ≤ b+t by linarith), sq_nonneg (x-b), sq_nonneg (t-x-b)]

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026.main := by
  intro s hs a x y u v z ha hx hy hu hv hz
  rcases ha with ⟨ha,hA⟩; rcases hx with ⟨hx,hX⟩; rcases hy with ⟨hy,hY⟩
  rcases hu with ⟨hu,hU⟩; rcases hv with ⟨hv,hV⟩; rcases hz with ⟨hz,hZ⟩
  let t := √s
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2=s := Real.sq_sqrt hs.le
  have hU' : u ≤ (t+x)^2 := hU.trans (by apply pow_le_pow_left₀ <;> (try dsimp [t]) <;> linarith)
  have hV' : v ≤ (t+y)^2 := hV.trans (by apply pow_le_pow_left₀ <;> (try dsimp [t]) <;> linarith)
  change 0 ≤ _ - F u v z
  by_cases h : 0 ≤ z
  · have aux (i j : ℝ) (hi : 0 ≤ i+j) (hj : i+j ≤ t+t) : (i+j)^2 ≤ 4*s := by nlinarith [mul_self_le_mul_self hi hj]
    have := posbox u v z (4*s) hu hv h (hU.trans (aux a x (by linarith) (by change a+x ≤ √s+√s; linarith))) (hV.trans (aux a y (by linarith) (by change a+y ≤ √s+√s; linarith))) (hZ.trans (aux x y (by linarith) (by change x+y ≤ √s+√s; linarith)))
    nlinarith [sq_nonneg s]
  · let b := √(s-x^2); let c := √(s-y^2)
    have hb : 0 ≤ b := sqrt_nonneg _
    have hc : 0 ≤ c := sqrt_nonneg _
    have eb : b^2+x^2=t^2 := by dsimp [b]; rw [Real.sq_sqrt] <;> nlinarith [mul_self_le_mul_self hx hX]
    have ec : c^2+y^2=t^2 := by dsimp [c]; rw [Real.sq_sqrt] <;> nlinarith [mul_self_le_mul_self hy hY]
    have hq : -z ≤ (b+c)^2 := by change -((b+c)^2) ≤ z at hz; linarith
    have H := both t x y (-z) ht hx hy (by linarith) (by nlinarith [sq_nonneg (b-c)])
    simp only [neg_neg] at H
    have B := single t x b c (-z) ht hx hb hc (by nlinarith) eb hq
    have C := single t y c b (-z) ht hy hc hb (by nlinarith) ec (by simpa [add_comm] using hq)
    have sqb (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 6*t^2) : w^2 ≤ 1024*t^4/27 := by nlinarith [mul_self_le_mul_self hw hw', sq_nonneg (t^2)]
    have B' := sqb _ (show 0 ≤ (t+x)^2+ -z by nlinarith [sq_nonneg (t+x)]) B
    have C' := sqb _ (show 0 ≤ (t+y)^2+ -z by nlinarith [sq_nonneg (t+y)]) C
    have Z' := sqb (-z) (by linarith) (by nlinarith [sq_nonneg (t+x)])
    let M := 1024*t^4/27
    have row (w : ℝ) (hl : F w 0 z ≤ M) (hr : F w ((t+y)^2) z ≤ M) : F w v z ≤ M := by
      unfold F at *
      convert ends v ((t+y)^2) (-2*w-2*z) ((w-z)^2) M hv hV' (by linarith) (by linarith) using 1 <;> ring
    have L := row 0 (by unfold F M; nlinarith) (by unfold F M; nlinarith)
    have R := row ((t+x)^2) (by unfold F M; nlinarith) H
    unfold F at L R ⊢
    have E := ends u ((t+x)^2) (-2*v-2*z) ((v-z)^2) M hu hU' (by linarith) (by linarith)
    dsimp [M] at E
    rw [← ht2]; nlinarith

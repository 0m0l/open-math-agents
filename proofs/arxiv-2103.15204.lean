import OMAStatements.S_arxiv_2103_15204
import Mathlib

private noncomputable def c (x : ℝ) := Real.cosh x / Real.sinh x

private noncomputable def A (q : ℝ) := (1+q)^2/q

private noncomputable def f (a x : ℝ) := a / 2 * (c x + √((c x)^2 - 4/a))

private lemma a4 {q : ℝ} (hq : 0 < q) : 4 ≤ A q := by
  unfold A; apply (le_div_iff₀ hq).2; nlinarith [sq_nonneg (1-q)]

private lemma rew {q x : ℝ} (hq : 0 < q) : f (A q) x = (1+q)^2/(2*q)*(Real.cosh x/Real.sinh x + √((Real.cosh x/Real.sinh x)^2-4*q/(1+q)^2)) := by
  unfold f A c; congr 1 <;> ring_nf <;> simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  grind

private lemma cform {x : ℝ} (hx : 0 < x) : c x = 1 + 2/(Real.exp (2*x)-1) := by
  have h := Real.exp_pos x
  have h' : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [c, Real.cosh_eq, Real.sinh_eq, two_mul, Real.exp_add, Real.exp_neg]
  have hn : Real.exp x ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg (Real.exp x-1)]
  field_simp <;> ring_nf <;> field_simp [hn, show -1 + Real.exp x ^ 2 ≠ 0 by linarith] <;> ring

private lemma cone {x : ℝ} (hx : 0 < x) : 1 < c x := by
  rw [cform hx]; have := Real.one_lt_exp_iff.mpr (show 0 < 2*x by positivity); linarith [div_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr this)]

private lemma cup {x : ℝ} (hx : 0 < x) : c x < 1 + 1/x := by
  rw [cform hx]; have h := Real.add_one_lt_exp (show 2*x ≠ 0 by positivity)
  have hp : 0 < Real.exp (2*x)-1 := by linarith
  apply add_lt_add_right; apply (div_lt_div_iff₀ hp hx).2; linarith

private lemma canti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : c y ≤ c x := by
  rw [cform hx, cform (hx.trans_le h)]; gcongr; exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

private lemma rad {a x : ℝ} (ha : 4 ≤ a) (hx : 0 < x) : 0 < (c x)^2 - 4/a := by
  have := cone hx
  have : 4/a ≤ 1 := (div_le_one (by linarith)).2 ha
  nlinarith [sq_nonneg (c x-1)]

private lemma fanti {a x y : ℝ} (ha : 4 ≤ a) (hx : 0 < x) (h : x ≤ y) : f a y ≤ f a x := by
  have hc := canti hx h
  have := cone (hx.trans_le h)
  unfold f; gcongr

private lemma fmono {a b x : ℝ} (ha : 4 ≤ a) (hab : a < b) (hx : 0 < x) : f a x < f b x := by
  have hc := cone hx
  have hp : 0 < c x + √((c x)^2-4/a) := by positivity
  unfold f
  apply mul_lt_mul_of_pos_of_nonneg' (by linarith : a/2 < b/2) _ hp (by linarith)
  gcongr

private lemma fend {a : ℝ} (ha : 4 ≤ a) : f a a < a := by
  have h := cup (show 0 < a by linarith)
  have i : 1/a ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hs := Real.sq_sqrt (rad ha (by linarith : 0 < a)).le
  have ht : √((c a)^2-4/a) < 2-c a := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ √((c a)^2-4/a)+(2-c a) by linarith [Real.sqrt_nonneg ((c a)^2-4/a)]), show 4/a = 4*(1/a) by ring]
  unfold f; nlinarith [mul_pos (show 0 < a by linarith) (show 0 < 2-c a-√((c a)^2-4/a) by linarith)]

private lemma existsF {a : ℝ} (ha : 4 ≤ a) : ∃ x, 0 < x ∧ x = f a x := by
  have hc := cone (show 0 < a/2 by linarith)
  have low : 0 ≤ f a (a/2) - a/2 := by
    unfold f; nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hc), mul_nonneg (show 0 ≤ a by linarith) (Real.sqrt_nonneg ((c (a/2))^2-4/a))]
  have cont : ContinuousOn (fun x => f a x - x) (Set.Icc (a/2) a) := by
    intro x hx
    have hp : 0 < x := by have := hx.1; linarith
    have hn := (Real.sinh_pos_iff.mpr hp).ne'
    apply ContinuousAt.continuousWithinAt
    unfold f c; fun_prop (disch := assumption)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show a/2 ≤ a by linarith) cont (show (0:ℝ) ∈ Set.Icc (f a a-a) (f a (a/2)-a/2) from ⟨by linarith [fend ha],low⟩)
  exact ⟨x,by have := hx.1; linarith,by change f a x - x = 0 at he; linarith⟩

private lemma orderF {a b x y : ℝ} (ha : 4 ≤ a) (hab : a < b) (hx : 0 < x) (hy : 0 < y) (ex : x = f a x) (ey : y = f b y) : x < y := by
  by_contra! hh
  linarith [fmono ha hab hx, fanti (ha.trans hab.le) hy hh]

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15204.main := by
  refine ⟨?_,?_,?_⟩
  · intro q hq; simpa only [rew hq] using existsF (a4 hq)
  · intro p q x y hp hpq hx hy ex ey
    have hq := hp.trans hpq
    rw [← rew hp] at ex; rw [← rew hq] at ey
    constructor
    · intro h; apply orderF (a4 hq) _ hy hx ey ex
      unfold A; apply (div_lt_div_iff₀ hq hp).2
      nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < 1-p*q by nlinarith [mul_lt_mul_of_pos_right hpq hq, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ q by positivity)])]
    · intro h; apply orderF (a4 hp) _ hx hy ex ey
      unfold A; apply (div_lt_div_iff₀ hp hq).2
      nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < p*q-1 by nlinarith [mul_lt_mul_of_pos_left hpq hp, sq_nonneg (p-1)])]
  · intro q x hq hx ex
    let a := A q
    have ha : 4 ≤ a := a4 hq
    have he : x = f a x := ex.trans (rew hq).symm
    have hc := cone hx
    have hr := Real.sqrt_pos.2 (rad ha hx)
    have h1 : a/2 < a/2*c x := by nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hc)]
    have h2 : a/2*c x < x := by unfold f at he; nlinarith [mul_pos (show 0 < a by linarith) hr]
    have h3 : x < a := by by_contra! hh; linarith [fanti ha (show 0 < a by linarith) hh, fend ha]
    have hs := Real.sq_sqrt (rad ha hx).le
    have h4 : a-2 < x := by
      have hroot : 1-4/a ≤ √((c x)^2-4/a) := by
        by_contra! hh
        have hh' := mul_self_lt_mul_self (Real.sqrt_nonneg _) hh
        have hi : 4/a ≤ 1 := (div_le_one (by linarith)).2 ha
        nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 4/a by exact div_nonneg (by norm_num) (by linarith)), sq_nonneg (c x-1)]
      unfold f at he
      have hi : a*(4/a)=4 := by field_simp [show a ≠ 0 by linarith]
      nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr hroot), mul_pos (show 0 < a by linarith) (sub_pos.mpr hc)]
    have k : (1+q)^2/(2*q) = a/2 := by dsimp [a,A]; ring
    have j : q+1/q = a-2 := by dsimp [a,A]; field_simp; ring
    rw [k,j]; exact ⟨h1,h2,h3,h4⟩

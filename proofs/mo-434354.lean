import OMAStatements.S_mo_434354
import Mathlib
open OMA.S_mo_434354

theorem OMA.solution : type_of% @OMA.S_mo_434354.main := by
  classical
  intro n hn a b ha hab v w x y hx hy o hox hoy
  have hb : 0 < b := ha.trans hab
  let p (i : Fin n) : V n →ₗ[ℝ] ℝ := LinearMap.proj i
  have distinguish (f : V n →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 < M)
      (bound : ∀ z ∈ innerCube a, |f z| ≤ M) (outside : M < f x) : f x = f y := by
    have sep (u s : V n) (hu : Reports a b u o) (hs : Reports a b s o)
        (hbig : M < f u) (hlt : f s < f u) : False := by
      let c := b / f u
      have hpos : 0 < f u := hM.trans hbig
      have hc : 0 < c := div_pos hb hpos
      have he : c * f u = b := div_mul_cancel₀ _ hpos.ne'
      let T : V n →ₗ[ℝ] V n := LinearMap.pi (fun _ => c • f)
      have fit : ∀ z ∈ innerCube a, T z ∈ cell b := by
        intro z hz i
        change -b ≤ c * f z ∧ c * f z < b
        have h := abs_le.mp (bound z hz)
        constructor <;> nlinarith [mul_pos hc (sub_pos.mpr hbig), mul_nonneg hc.le (sub_nonneg.mpr h.2), mul_nonneg hc.le (sub_nonneg.mpr h.1)]
      obtain ⟨k,hk,hku⟩ := (hu T).1 fit
      obtain ⟨l,hl,hls⟩ := (hs T).1 fit
      have hh : k = l := Option.some.inj (hk.symm.trans hl)
      subst l
      let i : Fin n := ⟨0,hn⟩
      have up := (hku i).2
      have low := (hls i).1
      change c * f u - 2*b*(k i : ℝ) < b at up
      change -b ≤ c * f s - 2*b*(k i : ℝ) at low
      have hkpos : 0 < (k i : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le h]
      have hki : 0 < k i := by exact_mod_cast hkpos
      have hk1 : (1:ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by omega)
      nlinarith [mul_lt_mul_of_pos_left hlt hc, mul_nonneg hb.le (sub_nonneg.mpr hk1)]
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact (sep y x hoy hox (outside.trans h) h).elim
    · exact h
    · exact (sep x y hox hoy outside h).elim
  have hnot := hx.2
  change ¬ ∀ i, |x i| ≤ a at hnot
  push_neg at hnot
  obtain ⟨i, hi⟩ := hnot
  let g := if 0 ≤ x i then p i else -(p i)
  have gx : g x = |x i| := by
    by_cases h : 0 ≤ x i
    · simp [g,p,h,abs_of_nonneg h]
    · simp [g,p,h,abs_of_neg (lt_of_not_ge h)]
  have gb : ∀ z ∈ innerCube a, |g z| ≤ a := by
    intro z hz
    by_cases h : 0 ≤ x i <;> simpa [g,h,p] using hz i
  have eqg := distinguish g a ha gb (gx ▸ hi)
  funext j
  let e := (g x - a) / (2*(a + |x j| + 1))
  have hden : 0 < 2*(a + |x j| + 1) := by positivity
  have he : 0 < e := div_pos (sub_pos.mpr (gx ▸ hi)) hden
  have ee : e * (2*(a + |x j| + 1)) = g x - a := div_mul_cancel₀ _ hden.ne'
  let f := g + e • p j
  have hf (z : V n) : f z = g z + e*z j := rfl
  have eqf := distinguish f (a + e*a) (by positivity) (by
    intro z hz
    rw [hf]
    calc _ ≤ |g z| + |e*z j| := abs_add_le ..
         _ ≤ _ := by rw [abs_mul, abs_of_pos he]; exact add_le_add (gb z hz) (mul_le_mul_of_nonneg_left (hz j) he.le)) (by
    rw [hf]; nlinarith [mul_nonneg he.le (abs_nonneg (x j)), mul_nonneg he.le (show 0 ≤ |x j| + x j by linarith [neg_abs_le (x j)]), mul_pos he ha])
  rw [hf,hf,eqg] at eqf
  have hh : x j = y j := by nlinarith [mul_eq_zero.mp (show e*(x j-y j)=0 by linarith) |>.resolve_left he.ne']
  change (v j : ℝ) = (w j : ℝ) at hh
  exact_mod_cast hh

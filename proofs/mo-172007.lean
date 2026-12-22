import OMAStatements.S_mo_172007
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set OMA.S_mo_172007

theorem OMA.solution : type_of% @OMA.S_mo_172007.main := by
  constructor
  · intro x
    have ax : HasDerivAt a (2*x) x := by
      simpa [a] using! (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id' x).fun_pow 2)
    have h : 0 < a x := by unfold a; positivity
    refine ⟨?_,?_,?_⟩
    · convert! (hasDerivAt_const x (1:ℝ)).fun_div ax h.ne' using 1
      unfold slope
      field_simp
      ring
    · convert! ((hasDerivAt_id' x).const_mul (-2)).fun_div (ax.fun_pow 3) (pow_ne_zero _ h.ne') using 1
      norm_num
      unfold a
      field_simp
      ring
    · rw [le_div_iff₀ (by positivity : 0 < a x ^ 4)]
      have h' : a x ≤ (a x)^4 :=
        le_self_pow₀ (by unfold a; nlinarith) (by decide)
      unfold a at *
      linarith
  · intro S _ ν _ U P strip bounded flux v hv costs
    have pos (p) (hp : p ∈ costs) : 0 < p := by
      obtain ⟨D,hD,area,rfl⟩ := hp
      obtain ⟨R,hR,bd⟩ := bounded D hD
      have hb : 0 < R*a R := by unfold a; positivity
      have q := flux D hD _ hb (by
        intro z hz
        apply mul_le_mul (bd z hz) _ (by unfold a; positivity) hR.le
        unfold a
        nlinarith [sq_abs z.1,pow_le_pow_left₀ (abs_nonneg _) (bd z hz) 2])
      rw [area] at q
      exact pos_of_mul_pos_right (hv.trans_le q) hb.le
    have near (ε : ℝ) (he : 0 < ε) : ∃ p ∈ costs, p < ε := by
      let l := 2/ε
      have hl : 0 < l := by unfold l; positivity
      have small (y : ℝ) (hy : l ≤ y) : w y < ε/2 := by
        unfold w a
        rw [div_lt_iff₀ (by positivity : 0 < 1+y^2)]
        have h : 2 ≤ y*ε := (div_le_iff₀ he).mp hy
        nlinarith [mul_pos (show 0 < 1+y^2-y by nlinarith [sq_nonneg (y-1)]) he]
      obtain ⟨hD,hP⟩ := strip l (l+v) (by linarith)
      refine ⟨_,⟨_,hD,?_,hP⟩,by linarith [small l le_rfl,small (l+v) (by linarith)]⟩
      simp [measureReal_prod_prod,Real.volume_real_Ioo,hv.le]
    obtain ⟨p,hp,_⟩ := near 1 one_pos
    have low : 0 ∈ lowerBounds costs := fun y hy => (pos y hy).le
    refine ⟨le_antisymm ?_ (le_csInf ⟨p,hp⟩ low),fun h => (lt_irrefl _) (pos 0 h)⟩
    by_contra! h
    obtain ⟨q,hq,lt⟩ := near _ h
    exact (not_lt_of_ge (csInf_le ⟨0,low⟩ hq)) lt

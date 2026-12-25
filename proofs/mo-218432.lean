import OMAStatements.S_mo_218432

/-!
Source: https://mathoverflow.net/questions/218432
Credit: @Kay0k1

Generic irreducibility in the GL2 unramified Iwahori model, not the
general smooth representation theorem. In the induced affine Hecke
module with basis v,Tv, T satisfies (T+1)(T-q)=0 and X is the first
Bernstein generator, with Xv=av and XTv=bTv-(q-1)bv. We classify
reducibility by invariant lines (all proper nonzero subspaces in
dimension two). The exceptional divisors are precisely a=qb or b=qa.
The equivalence of categories with the Iwahori block is not formalized.
-/

open OMA.S_mo_218432


theorem OMA.solution : type_of% @OMA.S_mo_218432.main := by
  intro q a b hq _ _
  constructor
  · rintro ⟨x,y,t,s,hn,h₁,h₂,h₃,h₄⟩
    have hy : y ≠ 0 := by
      intro he
      have hx : x = 0 := by simpa [he] using h₂
      exact hn.elim (fun h => h hx) (fun h => h he)
    have hs := mul_right_cancel₀ hy h₄
    subst s
    have split : (x-y)*(x+q*y) = 0 := by
      linear_combination x * h₂ - y * h₁
    rcases mul_eq_zero.mp split with eq | eq
    · left
      rw [sub_eq_zero.mp eq] at h₃
      apply mul_right_cancel₀ hy
      linear_combination h₃
    · right
      rw [show x = -(q*y) by linear_combination eq] at h₃
      apply mul_right_cancel₀ hy
      linear_combination h₃
  · rintro (e|e)
    · exact ⟨1,1,q,b,Or.inr one_ne_zero, by ring, by ring,
        by rw [e]; ring, by ring⟩
    · exact ⟨-q,1,-1,b,Or.inr one_ne_zero, by ring, by ring,
        by rw [e]; ring, by ring⟩

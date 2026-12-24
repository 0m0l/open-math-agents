import OMAStatements.S_mo_286194

/-!
Source: https://mathoverflow.net/questions/286194
Credit: @Kay0k1

Rank-one model of reduction: the unit moment level in C² for the
scalar circle action maps onto the unit sphere (the SU(2) coadjoint orbit)
by the Hopf quadratic map. Fibers are exactly circle orbits, and its
Jacobian multiplies horizontal squared lengths by four. This identifies
the quotient and metric scale in coordinates, not a construction on T*G
or a proof of integrability for general compact groups.
-/

open OMA.S_mo_286194

theorem OMA.solution : type_of% @OMA.S_mo_286194.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    constructor
    · intro S
      by_cases hz : z = 1
      · subst z
        have hx : x = 0 := by nlinarith [sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg x]
        exact ⟨1,0,0,0,by norm_num,by norm_num [Hopf,hx,hy]⟩
      have hz' : z < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg x, sq_nonneg y]) hz
      let c := Real.sqrt ((1-z)/2)
      have cp : 0 < c := Real.sqrt_pos.2 (by linarith)
      have cs : c^2 = (1-z)/2 := Real.sq_sqrt (by linarith)
      have t : (x/(2*c))^2 + (y/(2*c))^2 = (1+z)/2 := by
        field_simp
        <;> nlinarith [congrArg (fun t : ℝ => t*(1+z)) cs]
      refine ⟨x/(2*c),y/(2*c),c,0,by linarith, ?_⟩
      simp only [Hopf, Prod.mk.injEq]
      exact ⟨by field_simp <;> ring, by field_simp <;> ring, by linarith⟩
    · rintro ⟨a,b,c,d,N,H⟩
      simp only [Hopf, Prod.mk.injEq] at H
      rw [← H.1, ← H.2.1, ← H.2.2]
      linear_combination (a^2+b^2+c^2+d^2+1)*N
  · intro a b c d e f g h A B
    constructor
    · intro H
      simp only [Hopf, Prod.mk.injEq] at H
      have X : a*c+b*d = e*g+f*h := by linarith [H.1]
      have Y : b*c-a*d = f*g-e*h := by linarith [H.2.1]
      have Z : a^2+b^2 = e^2+f^2 := by linarith [H.2.2]
      have W : c^2+d^2 = g^2+h^2 := by linarith [H.2.2]
      let u := a*e+b*f+c*g+d*h
      let v := a*f-b*e+c*h-d*g
      have E : e = u*a-v*b := by
        dsimp [u,v]
        linear_combination -e*Z - g*X + h*Y - e*B
      have F : f = u*b+v*a := by
        dsimp [u,v]
        linear_combination -f*Z - h*X - g*Y - f*B
      have G : g = u*c-v*d := by
        dsimp [u,v]
        linear_combination -g*W - e*X - f*Y - g*B
      have L : h = u*d+v*c := by
        dsimp [u,v]
        linear_combination -h*W - f*X + e*Y - h*B
      refine ⟨u,v,?_,E,F,G,L⟩
      have R : (u*a-v*b)^2+(u*b+v*a)^2+(u*c-v*d)^2+(u*d+v*c)^2 = 1 := by
        rw [← E, ← F, ← G, ← L, B]
      linear_combination R - (u^2+v^2)*A
    · rintro ⟨u,v,N,rfl,rfl,rfl,rfl⟩
      simp only [Hopf, Prod.mk.injEq]
      refine ⟨?_,?_,?_⟩
      · linear_combination -2*(a*c+b*d)*N
      · linear_combination -2*(b*c-a*d)*N
      · linear_combination -(a^2+b^2-c^2-d^2)*N
  · intro a b c d e f g h A _ V
    linear_combination 4*(e^2+f^2+g^2+h^2)*A - 4*(a*f-b*e+c*h-d*g)*V

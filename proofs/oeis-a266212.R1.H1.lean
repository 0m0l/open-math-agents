import OMAReductions.R_oeis_a266212_R1

private theorem conic {C D u v : ℤ} (hc : 0 < C) (ns : ¬ IsSquare C)
    (hu : 0 < u) (hv : 0 ≤ v) (e : u^2-C*v^2=D) (N : ℕ) :
    ∃ x t : ℤ, N < x ∧ N ≤ t ∧ x^2-C*t^2=D := by
  obtain ⟨p,hp,hq⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hc ns
  induction N with
  | zero => exact ⟨u,v,by simpa,by simpa,e⟩
  | succ N ih =>
    obtain ⟨x,t,hx,ht,f⟩ := ih
    have xpos : 0 < x := by omega
    have tpos : 0 ≤ t := by omega
    have ppos : 0 < p.x := by omega
    refine ⟨p.x*x+C*p.y*t,p.y*x+p.x*t,?_,?_,?_⟩
    · have h : x < p.x*x := lt_mul_of_one_lt_left xpos hp
      have hh : 0 ≤ C*p.y*t := by positivity
      omega
    · have h : 0 < p.y*x := by positivity
      have hh : t ≤ p.x*t := le_mul_of_one_le_left tpos hp.le
      omega
    · calc
        _ = (p.x^2-C*p.y^2)*(x^2-C*t^2) := by ring
        _ = D := by rw [p.prop,f,one_mul]

private theorem identityPell {x t A B C D : ℤ}
    (h : x^2-C*t^2=D) (a : 3*A-2*B=C^2) (b : 3*A^2-B^2=2*C*D) :
    x^4-(t^2+A)^3+(t*(t^2+B))^2=D^2-A^3 := by
  have eq : x^2 = C*t^2+D := by linarith
  rw [show x^4=(x^2)^2 by ring,eq]
  linear_combination -t^4*a - t^2*b

theorem OMA.solution : OMA.R_oeis_a266212_R1.H1 := by
  rintro m ⟨A,B,C,D,u,v,hc,ns,hu,hv,e,a,b,rfl⟩ N
  obtain ⟨x,t,hx,ht,f⟩ := conic hc ns hu hv e (N+A.natAbs+B.natAbs+1)
  have tp : 0 < t := by omega
  have ts : t ≤ t^2 := by nlinarith
  have ya : 0 < t^2+A := by omega
  have zb : 0 < t*(t^2+B) := mul_pos tp (by omega)
  exact ⟨x,t^2+A,t*(t^2+B),by omega,ya,zb,by omega,identityPell f a b⟩

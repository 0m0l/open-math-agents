import OMAReductions.R_oeis_a301858_R1

/-! Integral rotations for the composite case of A301858. -/
namespace OMA.R_oeis_a301858_R1_H2_R1

open Quaternion

private theorem round_coord (x k : ℤ) (hk : 0 < k) :
    ∃ t : ℤ, 4*(x-k*t)^2 ≤ k^2 ∧
      (4*(x-k*t)^2 = k^2 → 2*(x-k*t) = -k) := by
  let t := (2*x+k)/(2*k)
  have hlo := Int.emod_nonneg (2*x+k) (by omega : 2*k≠0)
  have hhi := Int.emod_lt_of_pos (2*x+k) (by omega : 0<2*k)
  have h := Int.emod_add_mul_ediv (2*x+k) (2*k)
  change _ + 2*k*t = _ at h
  have h₁ : 0 ≤ k+2*(x-k*t) := by linarith
  have h₂ : 0 < k-2*(x-k*t) := by linarith
  refine ⟨t,?_,?_⟩
  · nlinarith [mul_nonneg h₁ h₂.le]
  intro he
  by_contra hne
  have h₃ : 0 < k+2*(x-k*t) := by omega
  nlinarith [mul_pos h₃ h₂]

/-- The sole obstruction to strict rounding in dimension four occurs at
four simultaneous half-integers. In that case the squared length is a
multiple of the square of the denominator. -/
private theorem round_norm (h : ℍ[ℤ]) (k : ℤ) (hk : 0 < k) :
    ∃ l : ℍ[ℤ], normSq (h-k • l) < k^2 ∨ (k^2 ∣ normSq h ∧ k%2=0) := by
  obtain ⟨a,ha,ea⟩ := round_coord h.re k hk
  obtain ⟨b,hb,eb⟩ := round_coord h.imI k hk
  obtain ⟨c,hc,ec⟩ := round_coord h.imJ k hk
  obtain ⟨d,hd,ed⟩ := round_coord h.imK k hk
  refine ⟨⟨a,b,c,d⟩,?_⟩
  rw [normSq_def',normSq_def']
  change (h.re-k*a)^2+(h.imI-k*b)^2+(h.imJ-k*c)^2+(h.imK-k*d)^2 < k^2 ∨ _
  by_cases lt : (h.re-k*a)^2+(h.imI-k*b)^2+(h.imJ-k*c)^2+(h.imK-k*d)^2 < k^2
  · exact Or.inl lt
  specialize ea (by omega)
  specialize eb (by omega)
  specialize ec (by omega)
  specialize ed (by omega)
  right
  refine ⟨?_,by omega⟩
  refine ⟨a^2-a+(b^2-b)+(c^2-c)+(d^2-d)+1,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination (2*h.re+2*k*a-k)*ea + (2*h.imI+2*k*b-k)*eb +
    (2*h.imJ+2*k*c-k)*ec + (2*h.imK+2*k*d-k)*ed

private theorem minus_multiple (h l : ℍ[ℤ]) (k : ℤ) (hk : k ∣ normSq h) :
    k ∣ normSq (h-k • l) := by
  obtain ⟨s,hs⟩ := hk
  refine ⟨s+k*normSq l-2*(h*star l).re,?_⟩
  rw [sub_eq_add_neg,normSq_add,normSq_neg,normSq_smul,hs]
  simp only [star_neg,Quaternion.star_smul,mul_neg,mul_smul_comm,re_neg,re_smul,smul_eq_mul]
  ring


private theorem norm_descent {q : ℕ} (hp : q.Prime) (b : ℍ[ℤ]) (k : ℕ)
    (hk : 0 < k) (hlt : k < q) (h z : ℍ[ℤ])
    (hm : normSq h = (k:ℤ)*q) (he : h*b = (q:ℤ) • z) :
    ∃ g y : ℍ[ℤ], normSq g = q ∧ g*b = (q:ℤ) • y := by
  induction k using Nat.strong_induction_on generalizing h z with
  | h k ih =>
    by_cases h1 : k=1
    · exact ⟨h,z,by simpa [h1] using hm,he⟩
    have hq : 0 < (q:ℤ) := by exact_mod_cast hp.pos
    have hki : 0 < (k:ℤ) := by omega
    have nd : ¬ (k:ℤ)^2 ∣ normSq h := by
      rintro ⟨l,hl⟩
      rw [hm,sq,mul_assoc] at hl
      have d : (k:ℤ) ∣ q := ⟨l,mul_left_cancel₀ hki.ne' hl⟩
      rcases (Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp d) with e|e <;> omega
    obtain ⟨l,hl⟩ := round_norm h k hki
    have hr := hl.resolve_right (fun e => nd e.1)
    let r := h-(k:ℤ) • l
    have hr0 : 0 < normSq r := by
      refine lt_of_le_of_ne normSq_nonneg ?_
      intro hv
      have eq := sub_eq_zero.mp (normSq_eq_zero.mp hv.symm : h-(k:ℤ) • l=0)
      exact nd ⟨normSq l,by rw [eq,normSq_smul]⟩
    let g := (Quaternion.coe (q:ℤ)) - star l*h
    have hg : g*b = (q:ℤ) • (b-star l*z) := by
      unfold g
      rw [sub_mul,mul_assoc,he,mul_smul_comm,coe_mul_eq_smul,smul_sub]
    have gr : star r*h=(k:ℤ) • g := by
      unfold r g
      rw [star_sub,Quaternion.star_smul,sub_mul,star_mul_self,hm,Quaternion.coe_mul,
        coe_mul_eq_smul,smul_mul_assoc,smul_sub]
    have hd : (q:ℤ) ∣ normSq (star l*h) := by
      rw [map_mul,hm]
      exact ⟨normSq (star l)*k,by ring⟩
    have hgdiv : (q:ℤ) ∣ normSq g := by
      rw [← normSq_neg]
      unfold g
      rw [neg_sub, ← mul_one ((Quaternion.coe (q:ℤ))),coe_mul_eq_smul]
      exact minus_multiple _ _ _ hd
    obtain ⟨j,hj⟩ := hgdiv
    have hjr : normSq r = (k:ℤ)*j := by
      have eq := congrArg normSq gr
      rw [map_mul,normSq_star,hm,normSq_smul,hj] at eq
      apply mul_right_cancel₀ (mul_pos hki hq).ne'
      rw [eq]
      ring
    change normSq r < _ at hr
    rw [hjr] at hr0 hr
    have hj0 := pos_of_mul_pos_right hr0 hki.le
    rw [sq] at hr
    have hjlt := (mul_lt_mul_iff_right₀ hki).mp hr
    lift j to ℕ using hj0.le
    exact ih j (by omega) (by omega) (by omega) g (b-star l*z)
      (by rw [hj,mul_comm]) hg


/-- Lift an isotropic quaternion modulo q to a right factor of norm q.
The real component being a unit modulo q rules out the zero remainder. -/
private theorem divisor {q : ℕ} (hp : q.Prime) (ho : q%2=1)
    (b : ℍ[ℤ]) (hb : (q:ℤ) ∣ normSq b) (hu : ¬ (q:ℤ) ∣ b.re) :
    ∃ g y : ℍ[ℤ], normSq g = q ∧ g*b = (q:ℤ) • y := by
  have hq : 0 < (q:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨l,hl⟩ := round_norm (star b) q hq
  have lt := hl.resolve_right (fun he => by omega)
  let r := star b - (q:ℤ) • l
  have pos : 0 < normSq r := by
    refine lt_of_le_of_ne normSq_nonneg ?_
    intro hv
    have ee := sub_eq_zero.mp (normSq_eq_zero.mp hv.symm : star b - (q:ℤ) • l=0)
    have er := congrArg QuaternionAlgebra.re ee
    rw [re_star,re_smul,smul_eq_mul] at er
    exact hu ⟨l.re,er⟩
  have hr : (q:ℤ) ∣ normSq r := minus_multiple _ _ _ (by rw [normSq_star]; exact hb)
  obtain ⟨k,hk⟩ := hr
  change normSq r < _ at lt
  rw [hk] at pos lt
  have hk0 := pos_of_mul_pos_right pos hq.le
  rw [sq] at lt
  have hkq := (mul_lt_mul_iff_right₀ hq).mp lt
  lift k to ℕ using hk0.le
  obtain ⟨u,hu⟩ := hb
  apply norm_descent hp b k (by omega) (by omega) r (Quaternion.coe u - l*b)
    (by rw [hk,mul_comm])
  unfold r
  rw [sub_mul,star_mul_self,hu,Quaternion.coe_mul,coe_mul_eq_smul,smul_mul_assoc,smul_sub]


private theorem odd_product {x y : ℤ} (hx : x%2=1) (hy : y%2=1) : (x*y)%2=1 := by
  rw [Int.mul_emod,hx,hy]
  decide

set_option maxHeartbeats 800000 in
/-- Rotate the plane vector (x,y,0) by g. Its first two numerators are odd.
The third one is controlled by the last row of the rotation matrix. -/
private theorem rotate {x y m t d k : ℤ} (hx : x%2=1) (hy : y%2=1)
    (hn : x^2+y^2=2*m) (hd : d≠0)
    (g w : ℍ[ℤ]) (hg : normSq g=d*k) (ho : normSq g%2=1)
    (he : g*(@id ℍ[ℤ] ⟨t,x,y,0⟩) = d • w)
    (hz : (g.imI*g.imK-g.re*g.imJ)*x + (g.imJ*g.imK+g.re*g.imI)*y ≠ 0) :
    ∃ a b c : ℤ, a≠0 ∧ b≠0 ∧ c≠0 ∧ 2*(k^2*m)=a^2+b^2+c^2 := by
  let s := w*star g
  have hh : g*(@id ℍ[ℤ] ⟨t,x,y,0⟩)*star g = d • s := by rw [he,smul_mul_assoc]
  have e₁ : d*s.imI = normSq g*x + 2*((g.imI*g.imJ-g.re*g.imK)*y -
      (g.imJ^2+g.imK^2)*x) := by
    rw [← smul_eq_mul, ← imI_smul, ← hh, normSq_def']
    simp only [imI_mul,imJ_mul,imK_mul,re_mul,imI_star,imJ_star,imK_star,re_star]
    dsimp only [id]
    ring
  have e₂ : d*s.imJ = normSq g*y + 2*((g.imI*g.imJ+g.re*g.imK)*x -
      (g.imI^2+g.imK^2)*y) := by
    rw [← smul_eq_mul, ← imJ_smul, ← hh, normSq_def']
    simp only [imI_mul,imJ_mul,imK_mul,re_mul,imI_star,imJ_star,imK_star,re_star]
    dsimp only [id]
    ring
  have e₃ : d*s.imK = 2*((g.imI*g.imK-g.re*g.imJ)*x +
      (g.imJ*g.imK+g.re*g.imI)*y) := by
    rw [← smul_eq_mul, ← imK_smul, ← hh]
    simp only [imI_mul,imJ_mul,imK_mul,re_mul,imI_star,imJ_star,imK_star,re_star]
    dsimp only [id]
    ring
  refine ⟨s.imI,s.imJ,s.imK,?_,?_,?_,?_⟩
  · intro e
    rw [e,mul_zero] at e₁
    have h := odd_product ho hx
    omega
  · intro e
    rw [e,mul_zero] at e₂
    have h := odd_product ho hy
    omega
  · intro e
    rw [e,mul_zero] at e₃
    exact hz (by omega)
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    calc
      _ = normSq g ^ 2 * (x^2+y^2) := by rw [hn,hg]; ring
      _ = (d*s.imI)^2+(d*s.imJ)^2+(d*s.imK)^2 := by
        rw [e₁,e₂,e₃,normSq_def']
        ring
      _ = _ := by ring


private theorem mixed {q t x y : ℤ} (g w : ℍ[ℤ]) (hg : normSq g=q)
    (he : g*(@id ℍ[ℤ] ⟨t,x,y,0⟩) = q • w) (hq : q≠0) (ht : ¬ q ∣ t^2) :
    (g.re^2+g.imK^2)*(g.imI^2+g.imJ^2) ≠ 0 := by
  rw [normSq_def'] at hg
  intro hh
  apply ht
  rcases mul_eq_zero.mp hh with ha|hb
  · have a : g.re=0 := by nlinarith [sq_nonneg g.imK]
    have d : g.imK=0 := by nlinarith [sq_nonneg g.re]
    have u := congrArg QuaternionAlgebra.imI he
    have v := congrArg QuaternionAlgebra.imJ he
    rw [imI_mul,imI_smul,smul_eq_mul,a,d] at u
    rw [imJ_mul,imJ_smul,smul_eq_mul,a,d] at v
    simp [id] at u v
    simp [a,d] at hg
    refine ⟨w.imI^2+w.imJ^2,?_⟩
    apply mul_left_cancel₀ hq
    calc
      _ = (g.imI*t)^2+(g.imJ*t)^2 := by rw [← hg]; ring
      _ = _ := by rw [u,v]; ring
  · have b : g.imI=0 := by nlinarith [sq_nonneg g.imJ]
    have c : g.imJ=0 := by nlinarith [sq_nonneg g.imI]
    have u := congrArg QuaternionAlgebra.re he
    have v := congrArg QuaternionAlgebra.imK he
    rw [re_mul,re_smul,smul_eq_mul,b,c] at u
    rw [imK_mul,imK_smul,smul_eq_mul,b,c] at v
    simp [id] at u v
    simp [b,c] at hg
    refine ⟨w.re^2+w.imK^2,?_⟩
    apply mul_left_cancel₀ hq
    calc
      _ = (g.re*t)^2+(g.imK*t)^2 := by rw [← hg]; ring
      _ = _ := by rw [u,v]; ring


private theorem small_row {x y u v D : ℤ} (hd : Squarefree D) (hxy : x^2+y^2=D)
    (hp : u^2+v^2≠0) (hl : u^2+v^2 < D) : u*x+v*y ≠ 0 := by
  intro h
  have eq : (u*y-v*x)^2 = D*(u^2+v^2) := by
    rw [← hxy]
    linear_combination -(u*x+v*y)*h
  have hdiv : D ∣ u*y-v*x :=
    (hd.dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,eq⟩
  obtain ⟨s,hs⟩ := hdiv
  have hpos : 0 < u^2+v^2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
  have hz : D≠0 := by omega
  apply (not_le.mpr hl)
  apply Int.le_of_dvd hpos
  refine ⟨s^2,?_⟩
  apply mul_left_cancel₀ hz
  rw [← eq,hs]
  ring

private theorem plane {n : ℕ} (ho : n%2=1) (hs : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) :
    ∃ x y : ℤ, x%2=1 ∧ y%2=1 ∧ x^2+y^2=2*n := by
  obtain ⟨u,v,hu⟩ := hs
  have sq2 (z : ℤ) : z^2%2=z%2 := by
    rw [sq, Int.mul_emod]
    have h : z%2=0 ∨ z%2=1 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  have hu' := sq2 u
  have hv' := sq2 v
  exact ⟨u+v,u-v,by omega,by omega,by rw [hu]; ring⟩

/-- A short odd prime at which -2n is a nonzero square suffices. -/
theorem short_prime {n q : ℕ} (hn : Squarefree n) (ho : n%2=1)
    (hs : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) (hp : q.Prime) (hodd : q%2=1)
    (hl : q^2<8*n) (t : ℤ) (ht : ¬ (q:ℤ) ∣ t^2) (hd : (q:ℤ) ∣ t^2+2*n) :
    ∃ a b c : ℤ, a≠0 ∧ b≠0 ∧ c≠0 ∧ 2*(n:ℤ)=a^2+b^2+c^2 := by
  have hq : (q:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have h2 : Squarefree (2*n) := (Nat.squarefree_mul
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))).mpr ⟨(Nat.prime_iff.mp Nat.prime_two).squarefree,hn⟩
  have hf : Squarefree (2*(n:ℤ)) := by exact_mod_cast (Int.squarefree_natCast.mpr h2)
  obtain ⟨x,y,hx,hy,he⟩ := plane ho hs
  let b : ℍ[ℤ] := ⟨t,x,y,0⟩
  have hb : (q:ℤ) ∣ normSq b := by
    rw [normSq_def']
    change (q:ℤ) ∣ t^2+x^2+y^2+(0:ℤ)^2
    simpa only [add_assoc, zero_pow (by decide : 2≠0), add_zero, he] using
      (show (q:ℤ) ∣ t^2+(x^2+y^2) by rw [he]; exact hd)
  have hu : ¬ (q:ℤ) ∣ b.re := fun h => ht (dvd_pow h (by decide : 2≠0))
  obtain ⟨g,w,hg,hw⟩ := divisor hp hodd b hb hu
  have hm := mixed (x:=x) (y:=y) g w hg hw hq ht
  have prod : (g.imI*g.imK-g.re*g.imJ)^2+(g.imJ*g.imK+g.re*g.imI)^2 =
      (g.re^2+g.imK^2)*(g.imI^2+g.imJ^2) := by ring
  have hlt : (g.re^2+g.imK^2)*(g.imI^2+g.imJ^2) < 2*(n:ℤ) := by
    have sq : (q:ℤ)^2 < 8*n := by exact_mod_cast hl
    rw [← hg,normSq_def'] at sq
    nlinarith only [sq,sq_nonneg (g.re^2+g.imK^2-(g.imI^2+g.imJ^2))]
  have h := rotate (m:=n) (t:=t) (k:=1) hx hy he hq g w (by simpa using hg)
    (by omega) hw (small_row hf he (prod.trans_ne hm) (prod.trans_lt hlt))
  simpa only [one_pow,one_mul] using h


private theorem cancel_sq {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hs : ∃ u v : ℤ, ((p^2*m:ℕ):ℤ)=u^2+v^2) :
    ∃ u v : ℤ, (m:ℤ)=u^2+v^2 := by
  obtain ⟨u,v,hu⟩ := hs
  have r : p^2*m=u.natAbs^2+v.natAbs^2 := by
    apply Int.natCast_inj.mp
    simp only [Nat.cast_add,Nat.cast_pow,Int.natAbs_sq]
    exact hu
  have h : ∃ a b : ℕ, m=a^2+b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq4
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    have hmem : q ∈ (p^2*m).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_left m (p^2)) (by positivity) hq
    have h1 := Nat.eq_sq_add_sq_iff.mp ⟨_,_,r⟩ q hmem hq4
    rw [padicValNat.mul (by positivity) hm.ne',padicValNat.pow] at h1
    rw [even_iff_two_dvd] at h1 ⊢
    omega
  obtain ⟨a,b,he⟩ := h
  exact ⟨a,b,by exact_mod_cast he⟩

private theorem two_axes {p : ℕ} (hp : p.Prime) :
    ∃ g : ℍ[ℤ], normSq g=p ∧ (g.re^2+g.imK^2)*(g.imI^2+g.imJ^2) ≠ 0 := by
  obtain ⟨i,j,l,r,e⟩ := hp.sum_four_squares
  have ns (z : ℕ) (hz : z^2=p) : False := by
    have d : z ∣ p := hz ▸ dvd_pow_self z (by decide : 2≠0)
    have := hp.two_le
    rcases (Nat.dvd_prime hp).mp d with h|h <;> nlinarith
  by_contra h
  push Not at h
  have aux (a b c d : ℕ) (he : a^2+b^2+c^2+d^2=p) :
      (a=0 ∧ d=0) ∨ (b=0 ∧ c=0) := by
    let g : ℍ[ℤ] := ⟨a,b,c,d⟩
    have hg : normSq g=p := by
      rw [normSq_def']
      change (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p
      exact_mod_cast he
    have eq : (a^2+d^2)*(b^2+c^2)=0 := by
      have e' : ((a:ℤ)^2+(d:ℤ)^2)*((b:ℤ)^2+(c:ℤ)^2)=0 := h g hg
      exact_mod_cast e'
    simpa using eq
  have h₁ := aux i j l r e
  have h₂ := aux i r l j (by linarith)
  rcases h₁ with ⟨h₁,h₂'⟩|⟨h₁,h₂'⟩ <;> rcases h₂ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    simp only [h₁,h₂',h₃,h₄,zero_pow (by decide : 2≠0),add_zero,zero_add] at e <;>
    exact ns _ e

/-- Every odd sum of two squares with a repeated prime factor works. -/
theorem repeated {n : ℕ} (hf : ¬ Squarefree n) (ho : n%2=1)
    (hs : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) :
    ∃ a b c : ℤ, a≠0 ∧ b≠0 ∧ c≠0 ∧ 2*(n:ℤ)=a^2+b^2+c^2 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨p,hp,hpm⟩ := hf
  rw [← sq] at hpm
  obtain ⟨m,rfl⟩ := hpm
  have hmo : m%2=1 := by
    by_contra bad
    obtain ⟨j,hj⟩ : 2 ∣ m := by omega
    rw [hj,← mul_assoc,mul_comm (p^2),mul_assoc] at ho
    omega
  have hpo : p%2=1 := by
    by_contra bad
    have h2 : 2 ∣ p := by omega
    have h3 := dvd_mul_of_dvd_left (dvd_pow h2 (by decide : 2≠0)) m
    omega
  obtain ⟨x,y,hx,hy,hn⟩ := plane hmo (cancel_sq hp.pos (by omega) hs)
  obtain ⟨g,hg,hm⟩ := two_axes hp
  let u := g.imI*g.imK-g.re*g.imJ
  let v := g.imJ*g.imK+g.re*g.imI
  have good : u*x+v*y≠0 ∨ u*x+v*(-y)≠0 := by
    by_contra! bad
    have hux : u*x=0 := by linarith
    have hvy : v*y=0 := by linarith
    have hu := (mul_eq_zero.mp hux).resolve_right (by omega)
    have hv := (mul_eq_zero.mp hvy).resolve_right (by omega)
    apply hm
    calc
      _ = u^2+v^2 := by unfold u v; ring
      _ = 0 := by rw [hu,hv]; ring
  have pick : ∃ y' : ℤ, y'%2=1 ∧ x^2+y'^2=2*m ∧ u*x+v*y'≠0 := by
    rcases good with h|h
    · exact ⟨y,hy,hn,h⟩
    · exact ⟨-y,by omega,by rw [neg_sq]; exact hn,h⟩
  obtain ⟨y',hy',hn',hh⟩ := pick
  push_cast
  exact rotate (m:=m) (k:=p) (d:=1) (t:=0) hx hy' hn' one_ne_zero g _
    (by simpa using hg) (by omega) (one_smul _ _).symm hh


/-- A composite value t²+2n below 8n supplies a short prime by taking
its least prime factor, provided that t is coprime to 2n. -/
theorem composite_value {n t : ℕ} (hn : Squarefree n) (ho : n%2=1)
    (hs : ∃ u v : ℤ, (n:ℤ)=u^2+v^2) (hc : t.Coprime (2*n))
    (hl : t^2<6*n) (bad : ¬ (t^2+2*n).Prime) :
    ∃ a b c : ℤ, a≠0 ∧ b≠0 ∧ c≠0 ∧ 2*(n:ℤ)=a^2+b^2+c^2 := by
  let q := (t^2+2*n).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : q ∣ t^2+2*n := Nat.minFac_dvd _
  have ht : ¬ q ∣ t^2 := by
    intro h
    have d := (Nat.dvd_add_iff_right h).mpr hq
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow h) d)
  have hu : q%2=1 := by
    rcases hp.eq_two_or_odd' with h|h
    · exact False.elim (ht ((Nat.dvd_add_iff_left (show q ∣ 2*n by rw [h]; simp)).mpr hq))
    · exact Nat.odd_iff.mp h
  have hlt : q^2<8*n := lt_of_le_of_lt (Nat.minFac_sq_le_self (by omega) bad) (by omega)
  exact short_prime hn ho hs hp hu hlt t (by exact_mod_cast ht) (by exact_mod_cast hq)


/-- Semiprimes surviving every coprime test up to 19. -/
def H1 : Prop := ∀ n : ℕ, 65 < n → n%12=5 → Squarefree n →
    (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ n=p*r) →
    (∃ u v : ℤ, (n:ℤ)=u^2+v^2) →
    (∀ t : ℕ, t≤19 → t.Coprime (2*n) → (t^2+2*n).Prime) →
    ∃ t : ℕ, t^2 < 6*n ∧ t.Coprime (2*n) ∧ ¬ (t^2+2*n).Prime

/-- Squarefree composites with at least three prime factors surviving the same tests. -/
def H2 : Prop := ∀ n : ℕ, 65 < n → n%12=5 → Squarefree n → ¬ n.Prime →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ n=p*r) →
    (∃ u v : ℤ, (n:ℤ)=u^2+v^2) →
    (∀ t : ℕ, t≤19 → t.Coprime (2*n) → (t^2+2*n).Prime) →
    ∃ t : ℕ, t^2 < 6*n ∧ t.Coprime (2*n) ∧ ¬ (t^2+2*n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a301858_R1.H2 := by
  intro h₁ h₂ n hp _ hn hm hs
  have ho : n%2=1 := by omega
  by_cases hf : Squarefree n
  · by_cases early : ∀ t : ℕ, t≤19 → t.Coprime (2*n) → (t^2+2*n).Prime
    · have h : ∃ t : ℕ, t^2 < 6*n ∧ t.Coprime (2*n) ∧ ¬ (t^2+2*n).Prime := by
        by_cases h : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ n=p*r
        · exact h₁ n hn hm hf h hs early
        · exact h₂ n hn hm hf hp h hs early
      obtain ⟨t,ht,hc,hb⟩ := h
      exact composite_value hf ho hs hc ht hb
    push Not at early
    obtain ⟨t,ht,hc,hb⟩ := early
    exact composite_value hf ho hs hc (by nlinarith) hb
  exact repeated hf ho hs


end OMA.R_oeis_a301858_R1_H2_R1

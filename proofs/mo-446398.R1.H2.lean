import OMAReductions.R_mo_446398_R1

-- Credit: @vavo
-- The normal form calculation follows @pankajarm's proof of mo-446398.
-- For local recovery we divide by a single coordinate chosen at the limit.

open OMA.S_mo_446398 Filter Topology

private theorem normal {x y : V} (h : springer x y) :
    ∃ k, x = vec x.e x.f x.a 1 0 ∧ y.t = 0 ∧ y.d = 0 ∧
      y.b = -k*x.f ∧ y.c = k*x.e ∧ k*x.a = 0 ∧ x.e*y.f = x.f*y.e := by
  obtain ⟨-, -, hy, ⟨-, -, hz, -⟩, dx, k, dy⟩ := h
  simp [D,zeroV] at dx
  obtain ⟨hd,ht,hc,hb⟩ := dx
  simp only [D,sm,V.mk.injEq,ht,mul_zero] at dy
  obtain ⟨yd,ka,-,-,-,yc,yb⟩ := dy
  rw [ht] at hz
  unfold sqZero at hy
  rw [yd,yc,neg_eq_iff_eq_neg.mp yb] at hy
  have yt : y.t = 0 := by
    apply pow_eq_zero_iff (n := 2) (by decide) |>.mp
    linear_combination (hy + k * hz - y.t * ka) / 3
  refine ⟨k,?_,yt,yd,?_,yc,?_,?_⟩
  · cases x
    simp_all only [vec,one_mul,neg_zero,zero_mul]
  · linear_combination -yb
  · linear_combination -ka - 2 * yt
  · rw [yt] at hz
    linear_combination -hz

private theorem swapPlane (x y : V) : plane x y = plane y x := by
  ext z
  constructor <;> rintro ⟨u,v,rfl⟩ <;> exact ⟨v,u,by simp [lin,add_comm]⟩

private theorem shear (x y z : V) (s : ℂ) (h : x = lin s 1 y z) :
    plane x y = plane y z := by
  rw [h]
  ext w
  constructor
  · rintro ⟨u,v,rfl⟩
    refine ⟨u*s+v,u,?_⟩
    simp only [lin,V.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  · rintro ⟨u,v,rfl⟩
    refine ⟨v,u-v*s,?_⟩
    simp only [lin,V.mk.injEq]
    repeat' apply And.intro
    all_goals ring

private theorem recover {x y : V} {m n a b l r : ℂ} (hf : frame x y)
    (hm : nz m n) (h : x = vec m n a 1 0) (g : y = vec m n (b+r*a) r l)
    (hl : l*a = 0) :
    atlas m n a 1 b l ∧ (line x,plane x y) = flag m n a 1 b l := by
  have hb : nz b l := by
    by_cases bl : l = 0
    · left
      intro bz
      apply hf.2 r
      rw [g,h,bl,bz]
      simp [vec,sm]
    exact Or.inr bl
  refine ⟨⟨hm,Or.inr one_ne_zero,hb,mul_eq_zero.mp hl⟩,?_⟩
  let q := vec m n b 0 l
  have eq : y = lin r 1 x q := by rw [g,h]; simp [q,vec,lin,add_comm]
  have ea : x = lin (a/b) 1 q (vec m n 0 1 0) := by
    rw [h]
    rcases mul_eq_zero.mp hl with e|e
    · have bn := hb.resolve_right (not_not.mpr e)
      simp [q,vec,lin,e,bn]
    · simp [q,vec,lin,e]
  unfold flag
  rw [swapPlane x y,shear _ _ _ _ eq,shear _ _ _ _ ea,swapPlane q,h]

private theorem firste {x y : V} (h : springer x y) (hn : x.e ≠ 0) :
    atlas x.e x.f x.a 1 (y.a-y.e/x.e*x.a) (y.c/x.e) ∧
    (line x,plane x y) = flag x.e x.f x.a 1 (y.a-y.e/x.e*x.a) (y.c/x.e) := by
  obtain ⟨k,hx,ht,hd,hb,hc,hk,he⟩ := normal h
  rw [hc,mul_div_cancel_right₀ _ hn]
  apply recover (r := y.e/x.e) h.1 (Or.inl hn) hx _ hk
  have eq : y.f = y.e/x.e*x.f := by
    field_simp
    linear_combination he
  clear hx
  cases y
  simp_all only [vec,sub_add_cancel,div_mul_cancel₀ _ hn]

private theorem firstf {x y : V} (h : springer x y) (hn : x.f ≠ 0) :
    atlas x.e x.f x.a 1 (y.a-y.f/x.f*x.a) (-y.b/x.f) ∧
    (line x,plane x y) = flag x.e x.f x.a 1 (y.a-y.f/x.f*x.a) (-y.b/x.f) := by
  obtain ⟨k,hx,ht,hd,hb,hc,hk,he⟩ := normal h
  rw [hb, neg_mul, neg_neg,mul_div_cancel_right₀ _ hn]
  apply recover (r := y.f/x.f) h.1 (Or.inr hn) hx _ hk
  have eq : y.e = y.f/x.f*x.e := by
    field_simp
    linear_combination -he
  clear hx
  cases y
  simp_all only [vec,sub_add_cancel,div_mul_cancel₀ _ hn]


private theorem second {x y : V} {m n r : ℂ} (hm : nz m n)
    (ha : x.a ≠ 0) (bn : x.a-r*y.a ≠ 0)
    (xx : x = vec m n x.a r 0) (yy : y = vec m n y.a 1 0) :
    atlas m n x.a r (x.a-r*y.a) 0 ∧
    (line x,plane x y) = flag m n x.a r (x.a-r*y.a) 0 := by
  let q := vec m n (x.a-r*y.a) 0 0
  have eq : x = lin r 1 y q := xx.trans (by
    unfold q
    conv => rhs; arg 3; rw [yy]
    simp [vec,lin])
  have ey : y = lin (y.a/(x.a-r*y.a)) 1 q (vec m n 0 1 0) :=
    yy.trans (by simp [lin,vec,q,bn])
  refine ⟨⟨hm,Or.inl ha,Or.inl bn,Or.inl rfl⟩,Prod.ext (congrArg line xx) ?_⟩
  change plane x y = plane (vec m n 0 1 0) q
  rw [shear _ _ _ _ eq,shear _ _ _ _ ey,swapPlane q]

private theorem seconde {x y : V} (h : springer x y) (hn : y.e ≠ 0) (ha : x.a ≠ 0)
    (bn : x.a - x.e/y.e*y.a ≠ 0) :
    atlas y.e y.f x.a (x.e/y.e) (x.a-x.e/y.e*y.a) 0 ∧
    (line x,plane x y) = flag y.e y.f x.a (x.e/y.e) (x.a-x.e/y.e*y.a) 0 := by
  obtain ⟨k,hx,ht,hd,hb,hc,hk,he⟩ := normal h
  have kz := (mul_eq_zero.mp hk).resolve_right ha
  have eq : x.f = x.e/y.e*y.f := by
    field_simp
    linear_combination -he
  let r := x.e/y.e
  have xx : x = vec y.e y.f x.a r 0 := hx.trans (by simp [vec,r,hn,eq])
  have yy : y = vec y.e y.f y.a 1 0 := by
    clear hx xx
    cases y
    simp_all only [vec,neg_zero,zero_mul,one_mul]
  exact second (Or.inl hn) ha bn xx yy

private theorem secondf {x y : V} (h : springer x y) (hn : y.f ≠ 0) (ha : x.a ≠ 0)
    (bn : x.a - x.f/y.f*y.a ≠ 0) :
    atlas y.e y.f x.a (x.f/y.f) (x.a-x.f/y.f*y.a) 0 ∧
    (line x,plane x y) = flag y.e y.f x.a (x.f/y.f) (x.a-x.f/y.f*y.a) 0 := by
  obtain ⟨k,hx,ht,hd,hb,hc,hk,he⟩ := normal h
  have kz := (mul_eq_zero.mp hk).resolve_right ha
  have eq : x.e = x.f/y.f*y.e := by
    field_simp
    linear_combination he
  let r := x.f/y.f
  have xx : x = vec y.e y.f x.a r 0 := hx.trans (by simp [vec,r,hn,eq])
  have yy : y = vec y.e y.f y.a 1 0 := by
    clear hx xx
    cases y
    simp_all only [vec,neg_zero,zero_mul,one_mul]
  exact second (Or.inr hn) ha bn xx yy

theorem OMA.solution : OMA.R_mo_446398_R1.H2 := by
  intro x y h X Y hx hy he
  obtain ⟨-,xa,-,-,-,xe,xf⟩ := hx
  obtain ⟨-,ya,yb,yc,-,ye,yf⟩ := hy
  by_cases hxe : x.e = 0
  case neg =>
    obtain ⟨atx,eq⟩ := firste h hxe
    refine ⟨_,_,_,_,_,_,atx,eq,_,_,_,_,_,_,xe,xf,xa,tendsto_const_nhds,
      ya.sub ((ye.div xe hxe).mul xa),yc.div xe hxe,?_⟩
    filter_upwards [he, xe.eventually_ne hxe] with i hi hn using firste hi hn
  by_cases hxf : x.f = 0
  case neg =>
    obtain ⟨atx,eq⟩ := firstf h hxf
    refine ⟨_,_,_,_,_,_,atx,eq,_,_,_,_,_,_,xe,xf,xa,tendsto_const_nhds,
      ya.sub ((yf.div xf hxf).mul xa),yb.neg.div xf hxf,?_⟩
    filter_upwards [he, xf.eventually_ne hxf] with i hi hn using firstf hi hn
  obtain ⟨k,hx,ht,hd,hb,hc,-⟩ := normal h
  have ha : x.a ≠ 0 := by
    intro az
    exact h.1.1 (hx.trans (by simp [vec,zeroV,az,hxe,hxf]))
  have hny : nz y.e y.f := by
    by_contra hn
    simp [nz] at hn
    apply h.1.2 (y.a/x.a)
    conv => rhs; arg 2; rw [hx]
    clear hx
    cases y
    simp_all [sm,vec]
  rcases hny with hye|hyf
  · have hn := hye
    have rt := xe.div ye hn
    have bt := xa.sub (rt.mul ya)
    have bn : x.a - x.e/y.e*y.a ≠ 0 := by simpa [hxe] using ha
    obtain ⟨atx,eq⟩ := seconde h hn ha bn
    refine ⟨_,_,_,_,_,_,atx,eq,_,_,_,_,_,_,ye,yf,xa,rt,bt,tendsto_const_nhds,?_⟩
    filter_upwards [he,ye.eventually_ne hn,xa.eventually_ne ha,bt.eventually_ne bn]
      with i hi hi' hai hbi using seconde hi hi' hai hbi
  · have hn := hyf
    have rt := xf.div yf hn
    have bt := xa.sub (rt.mul ya)
    have bn : x.a - x.f/y.f*y.a ≠ 0 := by simpa [hxf] using ha
    obtain ⟨atx,eq⟩ := secondf h hn ha bn
    refine ⟨_,_,_,_,_,_,atx,eq,_,_,_,_,_,_,ye,yf,xa,rt,bt,tendsto_const_nhds,?_⟩
    filter_upwards [he,yf.eventually_ne hn,xa.eventually_ne ha,bt.eventually_ne bn]
      with i hi hi' hai hbi using secondf hi hi' hai hbi

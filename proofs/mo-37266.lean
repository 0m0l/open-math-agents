import OMAStatements.S_mo_37266

-- Source: Ben, https://mathoverflow.net/questions/37266 (CC BY-SA). Credit @thomasharvey94.
open OMA.S_mo_37266
theorem OMA.solution : type_of% @OMA.S_mo_37266.main :=
⟨fun f s hs hf lo T x => by
  classical
  obtain ⟨p,hp,hm⟩ := s.exists_max_image (val · x) hs
  by_contra bad
  have gap : val p x<f x := (lo p hp x).lt_of_ne fun e => bad ⟨p,hp,e.symm⟩
  obtain ⟨u,hux,hu⟩ := hf x
  obtain ⟨y,hy,hg⟩ : ∃ y,skeleton s y ∧ val u x-val p x ≤ val u y-val p y :=
    if h : val u x-val p x ≤ val u (2*x.1,0)-val p (2*x.1,0) then ⟨_,Or.inr (Or.inl rfl),h⟩
    else ⟨(0,2*x.2),Or.inl rfl,by simp [val] at h ⊢;linarith⟩
  obtain ⟨v,hv,hyv⟩ := T y hy
  have mv r t : val r (mix x y t)=(1-t)*val r x+t*val r y := by simp [val,mix];ring
  let a r := val p x-val r x
  let b r := val r y-val p y
  let τ r := a r/(a r+b r)
  obtain ⟨q,hq,hmin⟩ := (s.filter (val p y<val · y)).exists_min_image τ
    ⟨v,Finset.mem_filter.2 ⟨hv,by linarith [hu y]⟩⟩
  obtain ⟨hq,hpyq⟩ := Finset.mem_filter.1 hq
  have D r (hr : r ∈ s) (h' : val p y<val r y) : 0<a r+b r := by linarith [hm r hr]
  have dq := D q hq hpyq
  have h0 : 0 ≤ τ q := div_nonneg (sub_nonneg.2 (hm q hq)) dq.le
  have h1 : τ q ≤ 1 := (div_le_iff₀ dq).2 (by linarith)
  have eq : τ q*(a q+b q)=a q := div_mul_cancel₀ _ dq.ne'
  obtain ⟨j,hj,hjv⟩ := T (mix x y (τ q)) (Or.inr (Or.inr ⟨p,hp,q,hq,
    by rintro rfl;exact hpyq.false,by rw [mv,mv];dsimp [a,b] at eq;linarith⟩))
  have e : f (mix x y (τ q)) ≤ val p (mix x y (τ q)) := by
    rw [hjv,mv,mv]
    by_cases h' : val p y<val j y
    · have := (le_div_iff₀ (D j hj h')).1 (hmin j (Finset.mem_filter.2 ⟨hj,h'⟩))
      dsimp [a,b] at this;linarith
    · nlinarith [hm j hj]
  have := hu (mix x y (τ q))
  rw [mv] at e this
  nlinarith,
fun f x h k hh hk fx fy p hp => by
  let z := sx x h
  have C r (hr : touches f r (sy z k)) : val r z=f z ∧ val r x=f x := by
    have := hr.1;have := hr.2 z;have := hr.2 (sy z (2*k))
    have := hr.2 x;have := hr.2 (sx x (2*h))
    dsimp [flatY,flatX,val,sy,sx,z] at *;exact ⟨by linarith,by linarith⟩
  obtain ⟨hpz,hpx⟩ := C p hp
  refine ⟨⟨hpx,hp.2⟩,fun q hq => ?_⟩
  obtain ⟨hqz,hqx⟩ := C q hq
  have hp1 := hp.1;have hq1 := hq.1
  obtain ⟨pa,pb,pc⟩ := p;obtain ⟨qa,qb,qc⟩ := q
  dsimp [val,sx,sy,z] at hpz hqz hpx hqx hp1 hq1
  have ea : pa=qa := by nlinarith
  have eb : pb=qb := by nlinarith
  subst ea eb;congr;linarith⟩

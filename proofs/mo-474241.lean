import OMAStatements.S_mo_474241
open Real OMA.S_mo_474241 Set
theorem OMA.solution:type_of% @OMA.S_mo_474241.main:=by
 intro L
 let t:=min 1 (exp L)/4
 let a:=t+1/2
 let w:=1-a^2-t^2
 let m:=4/3*a*t
 have ht:0<t:=by positivity
 have hs:t≤1/4:=by dsimp [t];linarith [min_le_left 1 (exp L)]
 have he:4*t≤exp L:=by dsimp [t];linarith [min_le_right 1 (exp L)]
 have ha:0<a:=by dsimp [a];positivity
 have hw:0<w:=by dsimp [w,a];nlinarith
 have hm:0< m:=by dsimp [m];positivity
 have hz:1-2*m=4/3*w:=by dsimp [m,w,a];ring
 have hzp:0<1-2*m:=by rw [hz];positivity
 have hu:0<a^2:=by positivity
 have hv:0<t^2:=by positivity
 have T{x y c:ℝ}(hx:0≤x)(hy:0<y)(hc:0<c):y*log (y/c)+(1+log (y/c))*(x-y)≤x*log (x/c):=by
  rcases hx.eq_or_lt with rfl|h;nlinarith
  have:=mul_le_mul_of_nonneg_right (self_sub_one_le_mul_log (div_nonneg hx hy.le)) hy.le
  rw [sub_mul,mul_right_comm,div_mul_cancel₀ _ hy.ne',one_mul,log_div h.ne' hy.ne'] at this
  rw [log_div hy.ne' hc.ne',log_div h.ne' hc.ne'];linarith
 refine ⟨a^2,t^2,w,m,hu,hv,hw,by dsimp [w];ring,⟨hm.le,by linarith⟩,?_,?_,?_⟩
 · intro r hr
   have h1:log (m/a^2)+log (m/t^2)=2*log ((1-2*m)/w):=by
    rw [←log_mul (by positivity) (by positivity),show m/a^2*(m/t^2)=(4/3:ℝ)^2 by dsimp [m];field_simp,log_pow,hz,mul_div_cancel_right₀ _ hw.ne'];norm_num
   have:=congrArg ((r-m)*·) h1
   unfold kl
   linarith only [T hr.1 hm hu,T hr.1 hm hv,T (by linarith [hr.2]:0≤1-2*r) hzp hw,this]
 · have hn:(a+t)^2/2+w=7/8:=by dsimp [w,a];ring
   constructor
   · refine ⟨2*(a+t)^2/7,⟨by positivity,by nlinarith⟩,?_⟩
     have h2:1-2*(2*(a+t)^2/7)=8*w/7:=by linarith
     simp only [hell,sqrt_sq ha.le,sqrt_sq ht.le,h2]
     rw [show 2*(a+t)^2/7=(a+t)^2*(2/7) by ring,show 8*w/7=(2*√w)^2*(2/7) by rw [mul_pow,sq_sqrt hw.le];ring,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq (by positivity),sqrt_sq (by positivity)]
     have h3:√(2/7:ℝ)=4/7*√(7/8):=by rw [show (2/7:ℝ)=(4/7)^2*(7/8) by norm_num,sqrt_mul (by positivity),sqrt_sq (by positivity)]
     rw [h3];ring_nf;rw [sq_sqrt hw.le];nlinarith [hn,sqrt_nonneg (7/8:ℝ)]
   · rintro _ ⟨r,hr,rfl⟩
     simp only [hell,sqrt_sq ha.le,sqrt_sq ht.le]
     have:((a+t)*√r+√w*√(1-2*r))^2≤7/8:=by
      nlinarith [sq_nonneg ((a+t)*√(1-2*r)-2*√w*√r),sq_sqrt hr.1,sq_sqrt (show 0≤1-2*r by linarith [hr.2]),sq_sqrt hw.le]
     linarith [le_sqrt_of_sq_le this]
 · exact (log_lt_iff_lt_exp (by positivity)).2 <| (div_lt_iff₀ hu).2 <| by dsimp [m];linarith [mul_lt_mul_of_pos_right (show 4/3*t<exp L*a by dsimp [a];nlinarith [exp_pos L]) ha]

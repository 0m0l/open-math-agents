import OMAStatements.S_mo_151174
import Mathlib

/-!
In wall coordinates the normal component reverses. Conservation of
angular momentum about the contact and reversal of contact velocity
give two linear equations for outgoing tangential velocity and spin.
Opposite flights in a two-impact cycle take equal time. For the solid
ball, integer numerators propagate with denominator seven per collision.
Reduction modulo seven shows that the spin numerator stays prime to
seven whenever consecutive walls are different.
-/

noncomputable section
namespace OMA.S_mo_151174.Proof

theorem vel_ext {u v : Vel} (x : u.x=v.x) (y : u.y=v.y) (w : u.spin=v.spin) : u=v := by
  cases u; cases v; simp_all

theorem frame_inv (s : Wall) (v : Vel) : frame s (fromFrame s v)=v := by
  cases s <;> cases v <;> simp [frame,fromFrame,tang,normal]

theorem inv_frame (s : Wall) (v : Vel) : fromFrame s (frame s v)=v := by
  cases s <;> cases v <;> simp [frame,fromFrame,tang,normal]

theorem energy_frame (s : Wall) (u : Vel) (a : ℝ) : energy a (frame s u) = energy a u := by
  cases s <;> simp [frame,tang,normal,energy] <;> ring

theorem unique_impact {a : ℝ} (ha : 0<a) (s : Wall) (u v : Vel) :
    law a s u v ↔ v=impact a s u := by
  have hn : 1+a ≠ 0 := by linarith
  constructor
  · rintro ⟨hN,hS,hA⟩
    apply (Function.LeftInverse.injective (f:=frame s) (g:=fromFrame s) (inv_frame s))
    rw [impact,frame_inv]
    apply vel_ext
    · change tang s v.x v.y = _ / (1+a)
      apply (eq_div_iff hn).2
      dsimp [frame]; linear_combination a*hS-hA
    · exact hN
    · change _ = _ / (1+a)
      apply (eq_div_iff hn).2
      dsimp [frame]; linear_combination hS+hA
  · rintro rfl
    have e := frame_inv s (localImpact a (frame s u))
    change frame s (impact a s u) = _ at e
    have hn' := congrArg Vel.y e
    have ht := congrArg Vel.x e
    have hw := congrArg Vel.spin e
    change normal s _ _ = -normal s _ _ at hn'
    change tang s _ _ = ((1-a)*tang s u.x u.y-2*a*u.spin)/(1+a) at ht
    change (impact a s u).spin = (-2*tang s u.x u.y+(a-1)*u.spin)/(1+a) at hw
    refine ⟨hn',?_,?_⟩ <;> rw [ht,hw] <;> field_simp <;> ring

theorem energy_impact {a : ℝ} (ha : 0<a) (s : Wall) (u : Vel) :
    energy a (impact a s u) = energy a u := by
  rw [← energy_frame s (impact a s u),impact,frame_inv,← energy_frame s u]
  generalize frame s u = v
  have hn : 1+a ≠ 0 := by linarith
  dsimp [energy,localImpact]; field_simp; ring

theorem involution {a : ℝ} (ha : 0<a) (s : Wall) (u : Vel) :
    impact a s (impact a s u)=u := by
  symm
  apply (unique_impact ha s _ _).mp
  obtain ⟨n,t,w⟩ := (unique_impact ha s u _).mpr rfl
  exact ⟨by linarith, by linarith,w.symm⟩

theorem reversal_iff {a : ℝ} (ha : 0<a) (s : Wall) (u : Vel) :
    impact a s u=rev u ↔ tang s u.x u.y=a*u.spin := by
  rw [eq_comm,← unique_impact ha]
  have hn : normal s (rev u).x (rev u).y = -normal s u.x u.y := by cases s <;> simp [normal,rev]
  have ht : tang s (rev u).x (rev u).y = -tang s u.x u.y := by cases s <;> simp [tang,rev]
  unfold law
  rw [ht]
  change (_ ∧ -tang s u.x u.y + -u.spin = _ ∧ a*(-u.spin)-(-tang s u.x u.y)=_) ↔ _
  constructor
  · intro h; linarith [h.2.2]
  · intro h; exact ⟨hn,by ring,by linarith⟩
end OMA.S_mo_151174.Proof
end

noncomputable section
namespace OMA.S_mo_151174.Proof

theorem wall_unique {s k : Wall} {x y : ℝ} (h : onWall s x y) (h' : onWall k x y) : s=k := by
  cases s <;> cases k <;> simp_all [onWall] <;> grind

theorem wall_outside {s : Wall} {x y : ℝ} (h : onWall s x y) : ¬ inside x y := by
  cases s <;> simp_all [onWall,inside] <;> grind

theorem wall_normal {s k : Wall} {x y z w : ℝ} (h : onWall s x y) (h' : onWall k z w)
    (hne : s ≠ k) : normal s x y < normal s z w := by
  cases s <;> cases k <;> simp_all [onWall,normal] <;> grind

theorem interpolate {x y a b r : ℝ} {s k : Wall} (hs : onWall s x y) (hk : onWall k a b)
    (hne : s ≠ k) (hr : 0<r) (hr' : r<1) :
    inside ((1-r)*x+r*a) ((1-r)*y+r*b) := by
  have cmp (c d : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
      (hz : 0<c ∨ 0<d) (ho : c<1 ∨ d<1) : 0<(1-r)*c+r*d ∧ (1-r)*c+r*d<1 := by
    constructor
    · rcases hz with h|h
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg hr.le hd)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hc) (mul_pos hr h)
    · rcases ho with h|h
      · nlinarith [mul_pos (sub_pos.mpr hr') (sub_pos.mpr h),mul_nonneg hr.le (sub_nonneg.mpr hd')]
      · nlinarith [mul_pos hr (sub_pos.mpr h),mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr hc')]
  have bounds : (0≤x ∧ x≤1 ∧ 0≤a ∧ a≤1 ∧ (0<x ∨ 0<a) ∧ (x<1 ∨ a<1)) ∧
      (0≤y ∧ y≤1 ∧ 0≤b ∧ b≤1 ∧ (0<y ∨ 0<b) ∧ (y<1 ∨ b<1)) := by
    cases s <;> cases k <;> simp_all [onWall] <;> grind
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,⟨k1,k2,k3,k4,k5,k6⟩⟩ := bounds
  exact ⟨(cmp x a h1 h2 h3 h4 h5 h6).1,(cmp x a h1 h2 h3 h4 h5 h6).2,
    cmp y b k1 k2 k3 k4 k5 k6⟩

theorem interior_flight {a t : ℝ} {P Q : Hit} (h : flight a P Q t) {s : ℝ} (hs : 0<s) (hst : s<t) :
    inside (P.x+s*Q.v.x) (P.y+s*Q.v.y) := by
  obtain ⟨hp,hq,hn,_,ht,hx,hy⟩ := h
  have H := interpolate hp hq hn (div_pos hs ht) ((div_lt_one ht).mpr hst)
  have ex : (1-s/t)*P.x+s/t*Q.x = P.x+s*Q.v.x := by rw [hx]; field_simp; ring
  have ey : (1-s/t)*P.y+s/t*Q.y = P.y+s*Q.v.y := by rw [hy]; field_simp; ring
  rwa [ex,ey] at H

theorem unique_flight {a t u : ℝ} {P Q R : Hit} (h : flight a P Q t) (k : flight a P R u) :
    t=u ∧ Q=R := by
  have v : Q.v=R.v := h.2.2.2.1.trans k.2.2.2.1.symm
  have notLt {s t : ℝ} {Q R : Hit} (h : flight a P Q s) (k : flight a P R t)
      (v : Q.v=R.v) : ¬ s<t := by
    intro ht
    have H := interior_flight k h.2.2.2.2.1 ht
    rw [← v,← h.2.2.2.2.2.1,← h.2.2.2.2.2.2] at H
    exact wall_outside h.2.1 H
  have e : t=u := le_antisymm (le_of_not_gt (notLt k h v.symm)) (le_of_not_gt (notLt h k v))
  have x : Q.x=R.x := by rw [h.2.2.2.2.2.1,k.2.2.2.2.2.1,v,e]
  have y : Q.y=R.y := by rw [h.2.2.2.2.2.2,k.2.2.2.2.2.2,v,e]
  have s := wall_unique (x ▸ y ▸ h.2.1) k.2.1
  cases Q; cases R; simp_all
end OMA.S_mo_151174.Proof
end

noncomputable section
namespace OMA.S_mo_151174.Proof

theorem normal_line (s : Wall) (x y vx vy t : ℝ) :
    normal s (x+t*vx) (y+t*vy) = normal s x y+t*normal s vx vy := by
  cases s <;> simp [normal] <;> ring

theorem tang_neg (s : Wall) (x y : ℝ) : tang s (-x) (-y) = -tang s x y := by
  cases s <;> simp [tang]

theorem rev_rev (v : Vel) : rev (rev v) = v := by cases v; simp [rev]

theorem two_classify {a : ℝ} (ha : 0<a) (P Q : Hit) :
    (step a P Q ∧ step a Q P) ↔
      onWall P.wall P.x P.y ∧ onWall Q.wall Q.x Q.y ∧ P.wall ≠ Q.wall ∧
      Q.v = rev P.v ∧ tang P.wall P.v.x P.v.y = a*P.v.spin ∧
      tang Q.wall P.v.x P.v.y = a*P.v.spin ∧
      ∃ t : ℝ, 0<t ∧ P.x=Q.x+t*P.v.x ∧ P.y=Q.y+t*P.v.y := by
  constructor
  · rintro ⟨⟨t,h⟩,⟨u,k⟩⟩
    obtain ⟨hp,hq,hn,hv,ht,hx,hy⟩ := h
    obtain ⟨_,_,_,kv,hu,kx,ky⟩ := k
    have hl := (unique_impact ha P.wall P.v Q.v).2 hv
    have kl := (unique_impact ha Q.wall Q.v P.v).2 kv
    have qn := wall_normal hp hq hn
    have e1 : normal P.wall Q.x Q.y=normal P.wall P.x P.y+t*normal P.wall Q.v.x Q.v.y := by
      conv_lhs => rw [hx,hy]
      exact normal_line _ _ _ _ _ _
    have e2 : normal P.wall P.x P.y=normal P.wall Q.x Q.y+u*normal P.wall P.v.x P.v.y := by
      conv_lhs => rw [kx,ky]
      exact normal_line _ _ _ _ _ _
    have nz : normal P.wall Q.v.x Q.v.y ≠ 0 := by intro hh; rw [hh,mul_zero,add_zero] at e1; linarith
    have eq : t=u := by
      apply mul_right_cancel₀ nz
      linarith only [e1,e2,show u*normal P.wall Q.v.x Q.v.y = -(u*normal P.wall P.v.x P.v.y) by rw [hl.1]; ring]
    subst u
    have rx : Q.v.x = -P.v.x := by
      apply mul_left_cancel₀ ht.ne' (a:=t); linarith
    have ry : Q.v.y = -P.v.y := by
      apply mul_left_cancel₀ ht.ne' (a:=t); linarith
    have rp : tang P.wall Q.v.x Q.v.y= -tang P.wall P.v.x P.v.y := by rw [rx,ry,tang_neg]
    have rs : Q.v.spin = -P.v.spin := by linarith [hl.2.1,rp]
    have revEq : Q.v=rev P.v := vel_ext rx ry rs
    have pC := (reversal_iff ha P.wall P.v).1 (hv.symm.trans revEq)
    have qC := (reversal_iff ha Q.wall Q.v).1 (kv.symm.trans (by simp [revEq,rev_rev]))
    rw [rx,ry,tang_neg,rs] at qC
    exact ⟨hp,hq,hn,revEq,pC,by linarith, t,ht,kx,ky⟩
  · rintro ⟨hp,hq,hn,hv,ht,hq',t,hpos,hx,hy⟩
    have pI := (reversal_iff ha P.wall P.v).2 ht
    have qI : impact a Q.wall Q.v=rev Q.v := (reversal_iff ha Q.wall Q.v).2 (by
      rw [hv]; change tang _ (-_) (-_) = _ * (-_); rw [tang_neg,hq']; ring)
    refine ⟨⟨t,hp,hq,hn,hv.trans pI.symm,hpos,?_,?_⟩,
      ⟨t,hq,hp,hn.symm,by rw [qI,hv,rev_rev],hpos,hx,hy⟩⟩
    · rw [hv]; change _ = _ + t*(-P.v.x); linarith
    · rw [hv]; change _ = _ + t*(-P.v.y); linarith
end OMA.S_mo_151174.Proof
end

noncomputable section
namespace OMA.S_mo_151174.Proof

theorem period_two_shapes {a : ℝ} (ha : 0<a) {P Q : Hit} (cycle : step a P Q ∧ step a Q P) :
    (Q.wall=opposite P.wall → P.v.spin=0 ∧ tang P.wall P.v.x P.v.y=0) ∧
    (Q.wall≠opposite P.wall → |P.v.x|=|P.v.y|) := by
  obtain ⟨_,_,hn,_,hp,hq,_⟩ := (two_classify ha P Q).mp cycle
  have tangEq := hp.trans hq.symm
  constructor
  · intro h
    rw [h] at tangEq
    have e : tang (opposite P.wall) P.v.x P.v.y = -tang P.wall P.v.x P.v.y := by
      cases P.wall <;> simp [opposite,tang]
    rw [e] at tangEq
    have t : tang P.wall P.v.x P.v.y=0 := by linarith
    have := hp.symm.trans t
    exact ⟨(mul_eq_zero.mp this).resolve_left ha.ne',t⟩
  · intro h
    clear hp hq cycle
    cases hs : P.wall <;> cases ht : Q.wall <;>
      simp only [hs,ht,opposite,tang] at tangEq hn h <;>
      first | contradiction | (apply abs_eq_abs.mpr; left; linarith) | (apply abs_eq_abs.mpr; right; linarith)

theorem adjacent_cycle {a z : ℝ} (ha : 0<a) (hz : 0<z) (hz' : z<1) :
    step a (adjacentA a z) (adjacentB a z) ∧ step a (adjacentB a z) (adjacentA a z) := by
  apply (two_classify ha _ _).mpr
  dsimp [adjacentA,adjacentB,onWall,tang,rev]
  refine ⟨⟨rfl,hz,hz'⟩,⟨rfl,by linarith,by linarith⟩,by decide,?_,?_,?_,1-z,by linarith,by ring,by ring⟩
  · apply vel_ext <;> simp [div_eq_mul_inv]
  all_goals field_simp

theorem axial_cycle {a z : ℝ} (ha : 0<a) (hz : 0<z) (hz' : z<1) :
    step a (axialA z) (axialB z) ∧ step a (axialB z) (axialA z) := by
  apply (two_classify ha _ _).mpr
  refine ⟨⟨rfl,hz,hz'⟩,⟨rfl,hz,hz'⟩,by change Wall.bottom ≠ Wall.top; decide,?_,?_,?_,1,by norm_num,?_,?_⟩ <;>
    norm_num [axialA,axialB,rev,tang]

theorem diamond_all {a : ℝ} (ha : 0<a) (i : ℕ) :
    flight a (diamond i) (diamond (i+1)) (1/2) ∧ diamond (i+4)=diamond i := by
  have hn : 1+a≠0 := by linarith
  have h : i%4<4 := Nat.mod_lt _ (by decide)
  have eq : (i+1)%4=(i%4+1)%4 := by omega
  constructor
  · unfold flight diamond
    rw [eq]
    generalize i%4 = k at h ⊢
    interval_cases k <;> norm_num [onWall,impact,fromFrame,frame,tang,normal,localImpact] <;>
      repeat' constructor <;> first | decide | (field_simp <;> ring)
  · simp [diamond,Nat.add_mod]
end OMA.S_mo_151174.Proof
end

noncomputable section
namespace OMA.S_mo_151174.Proof

def numerator (s : Wall) (u : IntVel) : IntVel :=
  match s with
  | .bottom => ⟨3*u.x-4*u.spin, -7*u.y, -10*u.x-3*u.spin⟩
  | .right => ⟨-7*u.x, 3*u.y-4*u.spin,-10*u.y-3*u.spin⟩
  | .top => ⟨3*u.x+4*u.spin, -7*u.y, 10*u.x-3*u.spin⟩
  | .left => ⟨-7*u.x, 3*u.y+4*u.spin, 10*u.y-3*u.spin⟩

def codes (s : ℕ → Wall) (u : IntVel) : ℕ → IntVel
  | 0 => u
  | n+1 => numerator (s n) (codes s u n)

theorem modulo_seven (s t : Wall) (hst : s≠t) (u : IntVel) (h : ¬7 ∣ contact s u) :
    (¬7 ∣ (numerator s u).spin) ∧ (¬7 ∣ contact t (numerator s u)) := by
  cases s <;> cases t <;> simp_all [numerator,contact] <;> omega

theorem decoded_step (s : Wall) (n : ℕ) (u : IntVel) :
    impact (2/5) s (decoded n u) = decoded (n+1) (numerator s u) := by
  apply vel_ext <;> cases s <;>
    simp [impact,frame,fromFrame,localImpact,decoded,numerator,tang,normal,pow_succ] <;> ring

theorem vel_codes (h : ℕ → Hit) (u : IntVel) (start : (h 0).v=decoded 0 u)
    {k : ℕ} (st : ∀ i, i<k → step (2/5) (h i) (h (i+1))) :
    ∀ i, i≤k → (h i).v=decoded i (codes (fun j => (h j).wall) u i) := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro hle
    obtain ⟨t,fl⟩ := st i (by omega)
    rw [fl.2.2.2.1, ih (by omega),decoded_step,codes]

theorem spin_primitive (s : ℕ → Wall) (u : IntVel) (h : ¬7 ∣ contact (s 0) u)
    {k : ℕ} (walls : ∀ i, i<k → s i ≠ s (i+1)) :
    ∀ i, i≤k → (¬7 ∣ contact (s i) (codes s u i)) ∧ ((0 < i) → ¬ (7 ∣ (codes s u i).spin)) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨h,by omega⟩
  | succ i ih =>
    intro hi
    have H := modulo_seven _ _ (walls i (by omega)) _ (ih (by omega)).1
    exact ⟨H.2, fun _ => H.1⟩

theorem different_spins {i j : ℕ} (h : i<j) (a b : IntVel) (hb : ¬7 ∣ b.spin) :
    (decoded i a).spin ≠ (decoded j b).spin := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  intro eq
  have H := (div_eq_div_iff (by positivity : (7:ℝ)^i≠0) (by positivity : (7:ℝ)^(i+1+d)≠0)).mp eq
  rw [pow_add,pow_succ] at H
  have hh : (b.spin:ℝ) = a.spin*(7^d)*7 := by
    apply mul_right_cancel₀ (by positivity : (7:ℝ)^i≠0)
    linear_combination -H
  have hz : b.spin=a.spin*(7:ℤ)^d*7 := by exact_mod_cast hh
  exact hb ⟨a.spin*7^d,by rw [hz]; ring⟩

theorem no_repeat {k : ℕ} (h : ℕ → Hit) (u : IntVel) (start : (h 0).v=decoded 0 u)
    (contact0 : ¬7 ∣ contact (h 0).wall u) (st : ∀ i, i<k → step (2/5) (h i) (h (i+1))) :
    ∀ i j, i<j → j≤k → (h i).v.spin ≠ (h j).v.spin := by
  let s := fun i => (h i).wall
  have walls (i : ℕ) (hi : i<k) : s i ≠ s (i+1) := by
    obtain ⟨t,fl⟩ := st i hi; exact fl.2.2.1
  intro i j hij hj
  rw [vel_codes h u start st i (by omega),vel_codes h u start st j hj]
  exact different_spins hij _ _ ((spin_primitive s u contact0 walls j hj).2 (by omega))
end OMA.S_mo_151174.Proof
end

noncomputable section
namespace OMA.S_mo_151174.Proof

theorem six_flights (k : ℕ) (hk : k<6) :
    flight (2/5) (exampleHit k) (exampleHit (k+1)) (exampleTime k) := by
  interval_cases k <;> norm_num [flight,exampleTime,exampleHit,onWall,impact,fromFrame,
    localImpact,frame,tang,normal] <;> decide

theorem determined_trace (h : ℕ → Hit) (start : h 0=exampleHit 0)
    (steps : ∀ i, i<6 → step (2/5) (h i) (h (i+1))) :
    ∀ i, i≤6 → h i = exampleHit i := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro hle
    obtain ⟨t,ht⟩ := steps i (by omega)
    rw [ih (by omega)] at ht
    exact (unique_flight ht (six_flights i (by omega))).2

theorem no_six (h : ℕ → Hit) (start : h 0=exampleHit 0)
    (steps : ∀ i, i<6 → step (2/5) (h i) (h (i+1))) :
    (h 6).x=231798/604895 ∧ (h 6).v.spin= -1300/117649 ∧ h 6 ≠ h 0 := by
  rw [determined_trace h start steps 6 le_rfl,start]
  refine ⟨rfl,rfl,?_⟩
  intro he
  have := congrArg Hit.x he
  norm_num [exampleHit] at this
end OMA.S_mo_151174.Proof
end

open OMA.S_mo_151174 OMA.S_mo_151174.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_151174.main := by
  refine ⟨?_,six_flights,no_six,fun _ h u => no_repeat h u,?_⟩
  · intro a ha
    exact ⟨unique_impact ha,fun s u => ⟨energy_impact ha s u,involution ha s u⟩,
      fun _ _ _ h _ => interior_flight h, fun _ _ _ _ _ => unique_flight,
      two_classify ha,fun _ _ => period_two_shapes ha,
      fun _ hz h => ⟨adjacent_cycle ha hz h,axial_cycle ha hz h⟩,diamond_all ha⟩
  · intro k h start st
    apply no_repeat h (⟨1,-1,0⟩ : IntVel) _ _ st
    · rw [start]; apply vel_ext <;> norm_num [exampleHit, decoded]
    · rw [start]; norm_num [exampleHit,contact]

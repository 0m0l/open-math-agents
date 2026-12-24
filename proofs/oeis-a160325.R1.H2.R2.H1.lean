import OMAReductions.R_oeis_a160325_R1_H2_R2

-- Step oeis-a160325.R1.H2.R2.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A160325
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/reductions/oeis-a160325.R1.H2.R2.lean

/-!
# Moving the pentagonal coordinate into the required half-plane

For F = x² + 3y² + 24z², suppose there is no representation with
u congruent to 2 modulo 3 and u + 3v at least -1. Every integral
isometry landing at first coordinate 1 modulo 3 must then have
first coordinate plus three times the second strictly positive.

We certify exclusions of residue classes by positive combinations
of these linear forms. Only a few classes survive successive lifts.
Paired isometries on those classes force arbitrarily high divisibility
of a coordinate. The resulting axes contradict parity.
-/

namespace PentaCone

private abbrev V := ℤ × ℤ × ℤ
private abbrev Frame := ℤ × V × V × V
private abbrev Rule := List (ℤ × Frame)

private def form (v : V) := v.1^2+3*v.2.1^2+24*v.2.2^2
private def scale (r : ℤ) (v : V) : V := (r*v.1,r*v.2.1,r*v.2.2)
private def plus (v w : V) : V := (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)
private def dot (v w : V) := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2
private def reduceV (m : ℤ) (v : V) : V := (v.1%m,v.2.1%m,v.2.2%m)
private def Near (m : ℤ) (u v : V) :=
  u.1 ≡ v.1 [ZMOD m] ∧ u.2.1 ≡ v.2.1 [ZMOD m] ∧ u.2.2 ≡ v.2.2 [ZMOD m]

private def Missing (N : ℤ) : Prop :=
  ¬∃ u v w : ℤ, u^2+3*v^2+24*w^2=N ∧ u%3=2 ∧ -1 ≤ u+3*v

private def Active (p n : ℤ) :=
  if p=5 then (n%p==2 || n%p==3) else (n%p==3 || n%p==5 || n%p==6)

private def valid (M : Frame) : Bool :=
  let (d,(a,b,c),(e,f,g),(i,j,k)) := M
  decide (0 < d ∧ a^2+3*e^2+24*i^2=d^2 ∧ b^2+3*f^2+24*j^2=3*d^2 ∧
    c^2+3*g^2+24*k^2=24*d^2 ∧ a*b+3*e*f+24*i*j=0 ∧
    a*c+3*e*g+24*i*k=0 ∧ b*c+3*f*g+24*j*k=0)

private def fits (m : ℤ) (r : V) (M : Frame) : Bool :=
  let (d,A,B,C) := M
  decide (d ∣ m ∧ 3*d ∣ m*A.1 ∧ 3*d ∣ m*A.2.1 ∧ 3*d ∣ m*A.2.2 ∧
    3*d ∣ dot A r-d ∧ d ∣ dot B r ∧ d ∣ dot C r)

private def normal (p P T : ℤ) (v : V) : Bool :=
  decide (v.1%T=1 ∧ (v.1%P=1 ∨ (v.1%p=0 ∧
    (v.2.1%P=1 ∨ (v.2.1%p=0 ∧ v.2.2%P=1)))))

private def total : Rule → V
  | [] => (0,0,0)
  | (k,M)::l => plus (scale k (plus M.2.1 (scale 3 M.2.2.1))) (total l)

private def rejects (m : ℤ) (r : V) (c : Rule) : Bool :=
  let a := total c
  !c.isEmpty && (c.all fun e => fits m r e.2 && decide (0<e.1) && valid e.2) &&
    decide (a.1 ≤ 0 ∧ a.2.1 ≤ 0 ∧ a.2.2 ≤ 0)

private theorem move {d : ℤ} {A B C : V} (v : V)
    (iso : valid (d,A,B,C) = true) {x y z : ℤ}
    (ex : dot A v=d*x) (ey : dot B v=d*y) (ez : dot C v=d*z) :
    x^2+3*y^2+24*z^2=form v := by
  rcases A with ⟨a,b,c⟩
  rcases B with ⟨e,f,g⟩
  rcases C with ⟨i,j,k⟩
  simp only [valid,decide_eq_true_eq] at iso
  obtain ⟨hd,h₁,h₂,h₃,h₄,h₅,h₆⟩ := iso
  apply mul_left_cancel₀ (show d^2 ≠ 0 by positivity)
  calc
    _ = (d*x)^2+3*(d*y)^2+24*(d*z)^2 := by ring
    _ = _ := by
      rw [←ex,←ey,←ez]
      dsimp only [form,dot]
      linear_combination v.1^2*h₁+v.2.1^2*h₂+v.2.2^2*h₃+
        2*v.1*v.2.1*h₄+2*v.1*v.2.2*h₅+2*v.2.1*v.2.2*h₆

private theorem transfer {m s d : ℤ} {r v : V} (near : Near m v (scale s r))
    (A : V) (a : d ∣ m*A.1) (b : d ∣ m*A.2.1) (c : d ∣ m*A.2.2) :
    d ∣ dot A v-s*dot A r := by
  obtain ⟨u,hu⟩ := near.1.symm.dvd
  obtain ⟨w,hw⟩ := near.2.1.symm.dvd
  obtain ⟨t,ht⟩ := near.2.2.symm.dvd
  obtain ⟨j,ja⟩ := a
  obtain ⟨k,kb⟩ := b
  obtain ⟨l,lc⟩ := c
  refine ⟨j*u+k*w+l*t,?_⟩
  dsimp [dot,scale] at *
  linear_combination A.1*hu+A.2.1*hw+A.2.2*ht+u*ja+w*kb+t*lc

private theorem forbid {m s : ℤ} {v r : V}
    (bad : Missing (form v)) (near : Near m v (scale s r)) (sg : s%3=1)
    (M : Frame) (iso : valid M=true) (hr : fits m r M=true) :
    0 < dot (plus M.2.1 (scale 3 M.2.2.1)) v := by
  rcases M with ⟨d,A,B,C⟩
  have pos : 0<d := by simp only [valid,decide_eq_true_eq] at iso;exact iso.1
  simp only [fits,decide_eq_true_eq] at hr
  obtain ⟨dv,ha,hb,hc,ar,br,cr⟩ := hr
  have lift (U : V) (e : d ∣ dot U r) : d ∣ dot U v := by
    have t := transfer near U (dvd_mul_of_dvd_left dv _)
      (dvd_mul_of_dvd_left dv _) (dvd_mul_of_dvd_left dv _)
    exact (dvd_sub_left (dvd_mul_of_dvd_right e s)).mp t
  have sr : (3:ℤ) ∣ s-1 := by omega
  have ad : 3*d ∣ dot A v-d := by
    rw [show dot A v-d=(dot A v-s*dot A r)+s*(dot A r-d)+(s-1)*d by ring]
    exact dvd_add (dvd_add (transfer near A ha hb hc) (dvd_mul_of_dvd_right ar _))
      (mul_dvd_mul sr (dvd_refl d))
  obtain ⟨q,eq⟩ := ad
  obtain ⟨y,ey⟩ := lift _ br
  obtain ⟨z,ez⟩ := lift _ cr
  have ex : dot A v=d*(3*q+1) := by linear_combination eq
  have n := move v iso ex ey ez
  have good : 0 < (3*q+1)+3*y := by
    by_contra! h
    apply bad
    exact ⟨-(3*q+1),-y,z,by simpa only [neg_sq] using n,by omega,by omega⟩
  have f : dot (plus A (scale 3 B)) v=dot A v+3*dot B v := by dsimp [dot,plus,scale];ring
  dsimp only
  rw [f,ex,ey,show d*(3*q+1)+3*(d*y)=d*((3*q+1)+3*y) by ring]
  exact mul_pos pos good

private theorem eliminate {m s : ℤ} {v r : V} (bad : Missing (form v))
    (near : Near m v (scale s r)) (sg : s%3=1) (hx : 0≤v.1) (hy : 0≤v.2.1) (hz : 0≤v.2.2)
    (c : Rule) (h : rejects m r c = true) : False := by
  simp only [rejects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have one (l : Rule)
      (ok : ∀ e ∈ l, (fits m r e.2=true ∧ 0<e.1) ∧ valid e.2=true) :
      0 ≤ dot (total l) v ∧ ((!l.isEmpty)=true → 0 < dot (total l) v) := by
    induction l with
    | nil => simp [total,dot]
    | cons e t ih =>
      obtain ⟨⟨fit,ep⟩,iso⟩ := ok e List.mem_cons_self
      have pos := forbid bad near sg e.2 iso fit
      have nn := (ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))).1
      have e' : dot (total (e::t)) v =
          e.1 * dot (plus e.2.2.1 (scale 3 e.2.2.2.1)) v + dot (total t) v := by
        rcases e with ⟨i,M⟩
        dsimp [total,dot,scale,plus]
        ring
      rw [e']
      exact ⟨by positivity,fun _ => add_pos_of_pos_of_nonneg (mul_pos ep pos) nn⟩
  have pos := (one c h.1.2).2 h.1.1
  have non : dot (total c) v ≤ 0 :=
    add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h.2.1 hx)
      (mul_nonpos_of_nonpos_of_nonneg h.2.2.1 hy)) (mul_nonpos_of_nonpos_of_nonneg h.2.2.2 hz)
  exact pos.not_ge non

private theorem active_mul {p a b : ℤ} (hp : p=5 ∨ p=7)
    (h : Active p (a^2*b)=true) : Active p b=true := by
  have table : ∀ i : ℕ, i < 7 → ∀ j : ℕ, j < 7 →
      Active p ((i:ℤ)^2*(j:ℤ)) = true → Active p j=true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have g : 0<p := by omega
  have red (v : ℤ) : ((v%p).toNat:ℤ)=v%p := Int.toNat_of_nonneg (Int.emod_nonneg _ g.ne')
  have lt (v : ℤ) : (v%p).toNat < 7 := by have := Int.emod_lt_of_pos v g;omega
  have cut := table _ (lt a) _ (lt b)
  rw [red,red] at cut
  have e := ((Int.mod_modEq a p).pow 2).mul (Int.mod_modEq b p)
  unfold Active at cut h ⊢
  rw [show ((a%p)^2*(b%p))%p=a^2*b%p from e,Int.emod_emod] at cut
  exact cut h

private theorem norm_near {p m s : ℤ} {v r : V}
    (hp : p=5 ∨ p=7) (pm : p ∣ m) (h : Near m v (scale s r))
    (non : Active p (form v)=true) : Active p (form r)=true := by
  have eq : form v ≡ s^2*form r [ZMOD p] := by
    have t := (((h.1.of_dvd pm).pow 2).add
      (((h.2.1.of_dvd pm).pow 2).mul_left 3)).add (((h.2.2.of_dvd pm).pow 2).mul_left 24)
    change form v ≡ form (scale s r) [ZMOD p] at t
    rwa [show form (scale s r)=s^2*form r by dsimp [scale,form];ring] at t
  apply active_mul (a:=s) hp
  unfold Active at *
  rw [← show form v%p=(s^2*form r)%p from eq]
  exact non

private theorem atLevel {b p P T : ℤ} {w : V}
    (pp : 1<P) (tt : 1<T) (pP : p ∣ P) (pb : P ∣ b) (tb : T ∣ b)
    (po : P ∣ p^3) (to' : T ∣ 27)
    (h : normal p (p^3) 27 w=true) :
    normal p P T (reduceV b w)=true := by
  have pk := pP.trans pb
  have shift {x m t : ℤ} (l : 1 < m) (d : m ∣ t) (e : x%t=1) : x%m=1 := by
    rw [←Int.emod_emod_of_dvd x d,e,Int.emod_eq_of_lt (by decide) l]
  simp only [normal,reduceV,decide_eq_true_eq,Int.emod_emod_of_dvd _ pb,
    Int.emod_emod_of_dvd _ tb,Int.emod_emod_of_dvd _ pk] at h ⊢
  exact ⟨shift tt to' h.1,h.2.imp (shift pp po) fun w =>
    ⟨w.1,w.2.imp (shift pp po) fun t => ⟨t.1,shift pp po t.2⟩⟩⟩

private theorem extension (x b : ℤ) (f : ℕ) (hb : 0 < b) (hf : 0 < f) :
    ∃ j : ℕ, j < f ∧ x%(b*f)=x%b+b*j := by
  let y := x%(b*f)
  have y0 : 0 ≤ y := Int.emod_nonneg _ (by positivity)
  have yt : y < b*(f:ℤ) := Int.emod_lt_of_pos _ (by positivity)
  have e : 0 ≤ y/b := Int.ediv_nonneg y0 hb.le
  have t : y/b < (f:ℤ) := (Int.ediv_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  refine ⟨(y/b).toNat,by omega,?_⟩
  have H := Int.emod_add_mul_ediv y b
  have res : y%b=x%b := Int.emod_emod_of_dvd x (dvd_mul_right _ _)
  rw [Int.toNat_of_nonneg e,←res,H]

private structure Case (p s : ℤ) (v w : V) : Prop where
  prime : p=5 ∨ p=7
  bad : Missing (form v)
  hx : 0 ≤ v.1
  hy : 0 ≤ v.2.1
  hz : 0 ≤ v.2.2
  sg : s%3=1
  near : Near (27*p^3) v (scale s w)
  act : Active p (form v)=true
  can : normal p (p^3) 27 w=true

private def refineAt (p P T b : ℤ) (f : ℕ) (c : List Rule) (next : List V)
    (r : V) (i j k : ℕ) : Bool :=
  let q := (r.1+b*i,r.2.1+b*j,r.2.2+b*k)
  !(normal p P T q && Active p (form q)) ||
    (next.contains q || c.any (rejects (b*f) q))

private theorem refineLevel {p s : ℤ} {v w : V} (H : Case p s v w)
    (P T b : ℤ) (f : ℕ)
    (bounds : 0<b ∧ 0<f ∧ 1<P ∧ 1<T ∧ p ∣ P ∧ P ∣ b*f ∧ T ∣ b*f ∧
      P ∣ p^3 ∧ T ∣ 27 ∧ b*f ∣ 27*p^3)
    (c : List Rule) (next prior : List V) (old : reduceV b w ∈ prior)
    (checked : ∀ r ∈ prior, ∀ i < f, ∀ j < f, ∀ k < f,
      refineAt p P T b f c next r i j k=true) :
    reduceV (b*f) w ∈ next := by
  obtain ⟨hb,hf,pp,tt,pr,pm,tm,po,to',md⟩ := bounds
  have near : Near (b*f) v (scale s (reduceV (b*f) w)) := by
    exact ⟨(H.near.1.of_dvd md).trans ((Int.mod_modEq _ _).symm.mul_left s),
      (H.near.2.1.of_dvd md).trans ((Int.mod_modEq _ _).symm.mul_left s),
      (H.near.2.2.of_dvd md).trans ((Int.mod_modEq _ _).symm.mul_left s)⟩
  have ready := atLevel pp tt pr pm tm po to' H.can
  have act := norm_near H.prime (pr.trans pm) near H.act
  obtain ⟨i,hi,a⟩ := extension w.1 b f hb hf
  obtain ⟨j,hj,d⟩ := extension w.2.1 b f hb hf
  obtain ⟨k,hk,e⟩ := extension w.2.2 b f hb hf
  have ok := checked _ old i hi j hj k hk
  simp only [refineAt,reduceV,←a,←d,←e] at ok
  change (!(normal p P T (reduceV (b*f) w) && Active p (form (reduceV (b*f) w))) ||
    (next.contains (reduceV (b*f) w) || c.any (rejects (b*f) (reduceV (b*f) w)))) = true at ok
  rw [ready,act,Bool.and_true,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with h|h
  · exact List.contains_iff_mem.mp h
  · obtain ⟨cut,_,hu⟩ := List.any_eq_true.mp h
    exact (eliminate H.bad near H.sg H.hx H.hy H.hz cut hu).elim

private theorem invert {s p : ℤ} (hp : p=5 ∨ p=7)
    (s3 : s%3=1) (sp : s%p≠0) :
    ∃ g : ℤ, g*s ≡ 1 [ZMOD 27*p^3] := by
  have cp (q : ℤ) (hq : q.natAbs.Prime) (h : s%q≠0) : IsCoprime s q := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs_gcd_natAbs]
    change s.natAbs.Coprime q.natAbs
    exact (hq.coprime_iff_not_dvd.mpr
      (fun d => h (Int.emod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mp d)))).symm
  have c3 := cp 3 (by decide) (by omega)
  have c := cp p (by rcases hp with rfl|rfl <;> decide) sp
  have cp' : IsCoprime s (27*p^3) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact c3.pow_right.mul_right c.pow_right
  obtain ⟨a,b,h⟩ := cp'
  exact ⟨a,Int.modEq_iff_dvd.mpr ⟨b,by linear_combination -h⟩⟩

private theorem choose {p x y z : ℤ} (hp : p=5 ∨ p=7) (h : x%3=1)
    (a : Active p (form (x,y,z))=true) :
    ∃ s g : ℤ, s%3=1 ∧ g*s ≡ 1 [ZMOD 27*p^3] ∧
      normal p (p^3) 27 (scale g (x,y,z))=true := by
  let t := if x%p=0 then (if y%p=0 then z else y) else x
  have tpos : t%p≠0 := by
    unfold t
    split
    · next h₁ =>
      split
      · next h₂ =>
        intro h₃
        have dv : p ∣ form (x,y,z) := by
          have d := Int.dvd_of_emod_eq_zero h₁
          have e := Int.dvd_of_emod_eq_zero h₂
          have f := Int.dvd_of_emod_eq_zero h₃
          exact dvd_add (dvd_add (dvd_pow d (by decide : 2≠0))
            (dvd_mul_of_dvd_right (dvd_pow e (by decide : 2≠0)) 3))
            (dvd_mul_of_dvd_right (dvd_pow f (by decide : 2≠0)) 24)
        unfold Active at a
        rw [Int.emod_eq_zero_of_dvd dv] at a
        split at a <;> contradiction
      · assumption
    · assumption
  obtain ⟨u,v,e⟩ : IsCoprime (p^3) (27:ℤ) := by
    rcases hp with rfl|rfl <;> decide +kernel
  let s := u*p^3*x+v*27*t
  have sx : s ≡ x [ZMOD 27] :=
    Int.modEq_iff_dvd.mpr ⟨v*(x-t),by unfold s;linear_combination -x*e⟩
  have st : s ≡ t [ZMOD p^3] :=
    Int.modEq_iff_dvd.mpr ⟨u*(t-x),by unfold s;linear_combination -t*e⟩
  have sp : p ∣ p^3 := dvd_pow_self _ (by decide)
  have pp : 1 < p^3 := by rcases hp with rfl|rfl <;> decide
  have h₃ : s%3=1 := (show s%3=x%3 from sx.of_dvd (by decide : (3:ℤ) ∣ 27)).trans h
  have hₚ : s%p≠0 := (show s%p=t%p from st.of_dvd sp).trans_ne tpos
  obtain ⟨g,d⟩ := invert hp h₃ hₚ
  have x₀ : g*x%27=1 := (show g*x%27=1%27 from (sx.symm.mul_left g).trans (d.of_dvd (dvd_mul_right _ _))).trans
    (Int.emod_eq_of_lt (by decide) (by decide))
  have t₀ : g*t%(p^3)=1 := (show g*t%(p^3)=1%(p^3) from (st.symm.mul_left g).trans (d.of_dvd (dvd_mul_left _ _))).trans
    (Int.emod_eq_of_lt (by decide) pp)
  refine ⟨s,g,h₃,d,?_⟩
  unfold normal
  rw [decide_eq_true_eq]
  dsimp only [scale]
  refine ⟨x₀,?_⟩
  unfold t at t₀
  split at t₀
  · next hx =>
    have xz := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hx) g)
    right
    refine ⟨xz,?_⟩
    split at t₀
    · next hy =>
      have yz := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hy) g)
      exact Or.inr ⟨yz,t₀⟩
    · exact Or.inl t₀
  · exact Or.inl t₀

private theorem beginCase {p x y z : ℤ} (hp : p=5 ∨ p=7)
    (bad : Missing (form (x,y,z))) (hx : x%3=1)
    (hy : 0≤y) (hz : 0≤z) (hn : Active p (form (x,y,z))=true) :
    ∃ s w, Case p s (x,y,z) w := by
  have xp : 0 ≤ x := by
    by_contra! he
    exact bad ⟨-x,y,z,by simp [form],by omega,by omega⟩
  obtain ⟨s,g,sg,H,can⟩ := choose hp hx hn
  have near (i : ℤ) : i ≡ s*(g*i) [ZMOD 27*p^3] := by
    simpa only [one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using H.symm.mul_right i
  exact ⟨s,scale g (x,y,z),hp,bad,xp,hy,hz,sg,⟨near _,near _,near _⟩,hn,can⟩

private def survivors5L0 : List V := [(1,0,2),(1,0,8),(1,1,14),(1,3,5),(1,4,9),(1,5,7),(1,6,14),(1,9,14),(1,11,9),(1,12,5),(1,14,14),(10,6,11),(10,6,14)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates5L0 : List Rule :=
    [[(1,(15,(-3,-24,-24),(0,5,-40),(3,-1,-1)))],
    [(1,(15,(3,-24,-24),(-8,-1,-16),(1,2,-13)))],
    [(1,(15,(-3,-24,24),(0,-5,-40),(3,-1,1)))],
    [(1,(15,(9,12,-48),(-4,-7,-32),(2,-4,1)))],
    [(1,(5,(-1,0,-24),(0,-5,0),(1,0,-1)))],
    [(6,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(15,(-3,24,-24),(0,-5,-40),(3,1,-1)))],
    [(6,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(15,(9,-12,-48),(-4,7,-32),(2,4,1)))],
    [(1,(15,(-9,12,-48),(-4,-13,-8),(2,-1,-11)))],
    [(7,(1,(1,0,0),(0,-1,0),(0,0,-1))),(2,(3,(3,0,0),(0,1,-8),(0,1,1))),(1,(15,(-3,0,72),(-8,5,-8),(1,5,1)))],
    [(3,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(15,(3,24,-24),(-8,1,-16),(1,-2,-13)))],
    [(3,(3,(3,0,0),(0,1,-8),(0,1,1))),(1,(15,(3,-24,24),(-8,-1,16),(1,2,13)))],
    [(4,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(15,(-3,24,24),(0,5,-40),(3,1,1)))],
    [(1,(15,(-3,0,72),(-8,-5,-8),(1,-5,1))),(1,(15,(9,-12,48),(4,-7,-32),(2,4,-1)))],
    [(2,(3,(3,0,0),(0,-1,-8),(0,1,-1))),(1,(15,(-3,0,72),(-8,-5,-8),(1,-5,1)))],
    [(3,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(15,(-3,24,-24),(0,-5,-40),(3,1,-1)))],
    [(3,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(15,(-9,-12,-48),(-4,13,-8),(2,1,-11)))],
    [(3,(3,(3,0,0),(0,-1,-8),(0,1,-1))),(1,(15,(-9,12,48),(-4,-13,8),(2,-1,11)))],
    [(2,(15,(3,-24,24),(-8,-1,16),(1,2,13))),(1,(15,(9,-12,-48),(-4,7,-32),(2,4,1)))],
    [(6,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(15,(-3,0,72),(-8,-5,-8),(1,-5,1))),(1,(15,(9,12,48),(4,7,-32),(2,-4,-1)))],
    [(1,(15,(-9,-12,48),(-4,13,8),(2,1,11))),(3,(15,(-9,-12,-48),(4,-13,8),(2,1,-11)))],
    [(6,(1,(1,0,0),(0,-1,0),(0,0,-1))),(3,(3,(3,0,0),(0,-1,-8),(0,1,-1))),(1,(15,(3,24,24),(-8,1,16),(1,-2,13)))],
    [(1,(15,(3,-24,24),(-8,-1,16),(1,2,13))),(1,(15,(-9,-12,-48),(-4,13,-8),(2,1,-11)))],
    [(9,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(15,(3,24,-24),(-8,1,-16),(1,-2,-13)))],
    [(1,(15,(-9,12,48),(-4,-13,8),(2,-1,11))),(1,(15,(3,24,-24),(-8,1,-16),(1,-2,-13)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass5L0 : ∀ r ∈ [(0,0,0)], ∀ i < 15, ∀ j < 15, ∀ k < 15,
    refineAt 5 5 3 1 15 certificates5L0 survivors5L0 r i j k = true := by
  rw [List.forall_mem_cons]
  constructor
  all_goals decide +kernel

private theorem level5L0 {s : ℤ} {v w : V} (h : Case 5 s v w) :
    reduceV 15 w ∈ survivors5L0 := by
  exact refineLevel h 5 3 1 15 (by decide +kernel) certificates5L0 survivors5L0
    [(0,0,0)] (by simp [reduceV]) pass5L0

private def survivors5L1 : List V := [(1,0,17),(1,0,23),(1,3,20),(1,19,39),(1,34,24),(1,6,29),(1,36,14),(1,9,14),(1,39,29),(1,42,20)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates5L1 : List Rule :=
    [[(1,(9,(3,-12,-24),(-4,1,-16),(1,2,-5)))],
    [(1,(45,(-21,12,-192),(-20,-25,40),(4,-13,-17)))],
    [(3,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(9,(3,12,-24),(-4,-1,-16),(-1,2,5)))],
    [(13,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(2,(45,(-21,-12,-192),(20,-25,-40),(4,13,-17)))],
    [(1,(45,(9,-72,72),(-16,-17,-88),(7,-1,-29)))],
    [(8,(15,(-9,-12,48),(4,-13,-8),(2,1,11))),(1,(45,(9,72,72),(-16,17,-88),(7,1,-29)))],
    [(1,(9,(3,12,-24),(-4,-1,-16),(-1,2,5))),(1,(15,(3,-24,24),(-8,-1,16),(1,2,13)))],
    [(1,(45,(-27,-60,48),(-12,5,-112),(6,-10,-19)))],
    [(33,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(45,(9,48,-168),(-24,17,8),(3,11,29)))],
    [(1,(45,(-9,-48,168),(0,-35,-80),(9,-2,7)))],
    [(2,(3,(3,0,0),(0,-1,8),(0,1,1))),(1,(9,(-3,-12,-24),(-4,5,-8),(1,1,-7)))],
    [(1,(45,(-21,60,-96),(-4,-25,-104),(8,5,-17)))],
    [(1,(9,(3,12,-24),(-4,-1,-16),(-1,2,5))),(3,(15,(-9,-12,48),(4,-13,-8),(2,1,11)))],
    [(1,(9,(-3,12,-24),(-4,-5,-8),(-1,1,7)))],
    [(17,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(45,(-21,-60,-96),(-4,25,-104),(8,-5,-17)))],
    [(6,(3,(3,0,0),(0,1,-8),(0,1,1))),(1,(45,(9,-48,168),(-24,-17,-8),(3,-11,-29)))],
    [(1,(45,(-9,48,-168),(0,-35,-80),(9,2,-7)))],
    [(7,(15,(9,-12,48),(4,-7,-32),(2,4,-1))),(2,(45,(-9,72,72),(-24,-13,32),(3,-4,41)))],
    [(3,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(9,(3,12,-24),(-4,-1,-16),(-1,2,5)))],
    [(3,(15,(-3,0,72),(-8,-5,-8),(1,-5,1))),(1,(45,(21,-60,96),(20,5,-80),(4,10,29)))],
    [(2,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(9,(-3,-12,-24),(-4,5,-8),(1,1,-7)))],
    [(13,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(2,(45,(-21,-12,-192),(20,-25,-40),(4,13,-17)))],
    [(3,(3,(3,0,0),(0,-1,-8),(0,1,-1))),(1,(9,(3,-12,24),(-4,1,16),(1,2,5)))],
    [(1,(45,(9,-48,-168),(-24,-17,8),(3,-11,29)))],
    [(12,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(45,(-27,60,48),(-12,-5,-112),(6,10,-19)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass5L1 : ∀ r ∈ survivors5L0, ∀ i < 3, ∀ j < 3, ∀ k < 3,
    refineAt 5 5 9 15 3 certificates5L1 survivors5L1 r i j k = true := by
  unfold survivors5L0
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level5L1 {s : ℤ} {v w : V} (h : Case 5 s v w) :
    reduceV 45 w ∈ survivors5L1 := by
  exact refineLevel h 5 9 15 3 (by decide +kernel) certificates5L1 survivors5L1
    survivors5L0 (level5L0 h) pass5L1

private def survivors5L2 : List V := [(1,0,197),(1,0,23),(1,0,113),(1,45,68),(1,45,203),(1,90,23),(1,180,68),(1,183,155),(1,42,155)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates5L2 : List Rule :=
    [[(1,(25,(7,-24,-96),(-8,-19,24),(4,-3,13)))],
    [(1,(25,(13,-36,-24),(-12,-11,-24),(-1,-3,23)))],
    [(7,(15,(9,12,48),(-4,-7,32),(2,-4,-1))),(2,(75,(27,24,-336),(-8,-71,-56),(14,-7,23)))],
    [(1,(75,(57,-36,-216),(-28,-31,-136),(-1,23,-37)))],
    [(19,(45,(21,12,192),(-4,-43,32),(8,-4,-19))),(3,(225,(117,324,-216),(-68,29,-536),(31,-43,-113)))],
    [(2170,(15,(9,12,48),(-4,-7,32),(2,-4,-1))),(147,(75,(-57,84,-24),(-20,-35,160),(7,16,49))),(620,(75,(27,-24,-336),(-8,71,-56),(14,7,23))),(399,(75,(27,-24,-336),(8,-71,56),(14,7,23)))],
    [(13,(45,(21,12,192),(-4,-43,32),(8,-4,-19))),(6,(75,(57,36,-216),(-28,31,-136),(-1,-23,-37)))],
    [(31,(25,(7,24,-96),(8,-19,-24),(4,3,13))),(7,(225,(-213,84,264),(-20,-215,160),(13,16,211)))],
    [(19,(25,(7,24,-96),(8,-19,-24),(4,3,13))),(7,(75,(-57,84,-24),(-20,-35,160),(7,16,49)))],
    [(1,(75,(-27,-24,-336),(-40,-5,80),(2,-26,11)))],
    [(11,(25,(7,-24,96),(-8,-19,-24),(4,-3,-13))),(1,(225,(63,-216,864),(8,-181,-376),(44,17,-43)))],
    [(1,(75,(-39,12,-312),(-20,-65,40),(11,-13,-37)))],
    [(9,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(1,(75,(-39,-12,-312),(20,-65,-40),(11,13,-37)))],
    [(12,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(1,(75,(-27,24,-336),(40,-5,-80),(2,26,11)))],
    [(3,(25,(7,-24,96),(-8,-19,-24),(4,-3,-13))),(1,(25,(19,-12,72),(4,-17,-48),(3,6,-11)))],
    [(9,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(2,(25,(19,12,-72),(-4,-17,-48),(3,-6,11)))],
    [(7,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(2,(75,(27,-24,-336),(8,-71,56),(14,7,23)))],
    [(1,(225,(-117,-36,-936),(-68,-169,256),(31,-52,-77)))],
    [(42,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(1,(225,(21,-372,-312),(44,67,-568),(43,-1,79)))],
    [(23,(15,(9,12,48),(-4,-7,32),(2,-4,-1))),(2,(225,(-129,-312,-192),(-56,107,-488),(32,-29,-139)))],
    [(11,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(1,(225,(33,-96,-1056),(32,-209,176),(44,22,17)))],
    [(1,(225,(-159,240,-384),(-80,-175,-80),(16,-10,-209)))],
    [(1,(75,(-39,60,-264),(-4,-65,-104),(13,5,-37)))],
    [(1,(225,(177,-240,-48),(-80,-175,-80),(-2,-10,223)))],
    [(1,(25,(-23,0,-48),(0,-25,0),(2,0,-23)))],
    [(1,(75,(-21,-120,-96),(-40,25,-40),(-4,-5,71)))],
    [(24,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(75,(-27,120,48),(-8,5,-208),(14,10,-11)))],
    [(69,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(225,(-177,240,48),(32,85,-568),(26,55,101)))],
    [(9,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(75,(-21,120,-96),(-40,-25,-40),(-4,5,71)))],
    [(26,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(225,(-159,-240,-384),(-80,175,-80),(16,10,-209)))],
    [(1,(225,(-129,312,-192),(-56,-107,-488),(32,29,-139)))],
    [(1,(75,(27,-120,-48),(-40,-25,-40),(2,5,-73)))],
    [(37,(15,(-3,0,72),(-8,-5,-8),(1,-5,1))),(1,(225,(81,360,-144),(56,-65,-544),(38,-20,113)))],
    [(3,(15,(-3,0,72),(-8,-5,-8),(1,-5,1))),(2,(25,(19,-12,72),(4,-17,-48),(3,6,-11)))],
    [(11,(15,(-3,0,72),(-8,-5,-8),(1,-5,1))),(2,(225,(63,-216,864),(8,-181,-376),(44,17,-43)))],
    [(4,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(75,(-27,24,-336),(-40,5,80),(2,26,11)))],
    [(69,(5,(-1,0,24),(0,-5,0),(1,0,1))),(1,(225,(-129,-312,-192),(-56,107,-488),(32,-29,-139)))],
    [(7,(15,(-9,-12,48),(4,-13,-8),(2,1,11))),(1,(75,(27,120,-48),(-40,25,-40),(2,-5,-73)))],
    [(21,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(2,(75,(27,24,-336),(-8,-71,-56),(14,-7,23)))],
    [(23,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(2,(75,(39,108,-72),(20,-35,-160),(11,-8,47)))],
    [(1,(225,(21,-228,-888),(-100,-125,200),(29,-47,113)))],
    [(28,(15,(3,-24,24),(-8,-1,16),(1,2,13))),(1,(225,(21,372,-312),(44,-67,-568),(43,1,79)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass5L2 : ∀ r ∈ survivors5L1, ∀ i < 5, ∀ j < 5, ∀ k < 5,
    refineAt 5 25 9 45 5 certificates5L2 survivors5L2 r i j k = true := by
  unfold survivors5L1
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level5L2 {s : ℤ} {v w : V} (h : Case 5 s v w) :
    reduceV 225 w ∈ survivors5L2 := by
  exact refineLevel h 25 9 45 5 (by decide +kernel) certificates5L2 survivors5L2
    survivors5L1 (level5L1 h) pass5L2

private def survivors5L3 : List V := [(1,0,422),(1,0,338)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates5L3 : List Rule :=
    [[(1,(135,(-69,-48,552),(-64,-23,-208),(-7,46,11)))],
    [(1,(27,(-21,24,-48),(-8,-23,-8),(-2,1,25)))],
    [(1,(675,(-33,-1164,264),(-292,-11,-1264),(91,-22,-503)))],
    [(52,(27,(21,24,48),(8,-5,-64),(-2,8,-11))),(3,(675,(33,-1164,-264),(-340,-55,920),(-67,11,-589)))],
    [(1,(135,(-123,-96,-24),(8,-19,-376),(11,-43,23)))],
    [(1,(27,(-9,-36,72),(-4,-13,-64),(5,-4,-1)))],
    [(1,(675,(-159,-132,-3192),(-220,-535,440),(109,-143,-83)))],
    [(16,(15,(3,-24,24),(-8,-1,16),(1,2,13))),(1,(135,(-123,96,-24),(8,19,-376),(11,43,23)))],
    [(21,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(1,(135,(-111,-132,-48),(-20,65,-320),(14,-32,-73)))],
    [(94,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(1,(675,(-159,132,-3192),(220,-535,-440),(109,143,-83)))],
    [(87,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(1,(675,(-147,96,-3216),(160,-605,-320),(122,104,-109)))],
    [(132,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(1,(675,(609,-228,-1272),(-164,-137,-1688),(13,229,-179)))],
    [(88,(15,(3,-24,24),(-8,-1,16),(1,2,13))),(1,(675,(609,228,-1272),(-164,137,-1688),(13,-229,-179)))],
    [(3,(9,(-3,12,24),(-4,-5,8),(-1,1,-7))),(1,(27,(21,-24,48),(8,5,-64),(2,8,11)))],
    [(1,(675,(-609,-228,1272),(-20,-565,-1040),(59,-122,503)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass5L3 : ∀ r ∈ survivors5L2, ∀ i < 3, ∀ j < 3, ∀ k < 3,
    refineAt 5 25 27 225 3 certificates5L3 survivors5L3 r i j k = true := by
  unfold survivors5L2
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level5L3 {s : ℤ} {v w : V} (h : Case 5 s v w) :
    reduceV 675 w ∈ survivors5L3 := by
  exact refineLevel h 25 27 225 3 (by decide +kernel) certificates5L3 survivors5L3
    survivors5L2 (level5L2 h) pass5L3

private def survivors7L0 : List V := [(1,0,2),(1,0,16),(1,0,19),(1,7,9),(1,9,7),(1,9,11),(1,12,7),(1,12,11),(1,14,9),(1,16,0),(7,15,1),(7,15,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates7L0 : List Rule :=
    [[(1,(21,(-3,12,-96),(-4,-19,-16),(4,-2,-5)))],
    [(1,(21,(3,-12,-96),(-12,-1,-8),(0,-7,7)))],
    [(1,(21,(-15,-24,24),(0,-7,-56),(3,-5,5)))],
    [(1,(7,(-5,0,-24),(0,-7,0),(1,0,-5)))],
    [(1,(21,(15,-24,-24),(-8,-11,-32),(1,4,-17)))],
    [(1,(3,(3,0,0),(0,1,-8),(0,1,1))),(1,(7,(-5,0,24),(0,-7,0),(1,0,5)))],
    [(1,(21,(-15,0,72),(-8,-7,-40),(1,-7,5)))],
    [(5,(3,(3,0,0),(0,-1,8),(0,1,1))),(1,(21,(3,12,-96),(-12,1,-8),(0,7,7)))],
    [(1,(21,(-15,-24,-24),(0,7,-56),(3,-5,-5)))],
    [(2,(7,(-5,0,24),(0,-7,0),(1,0,5))),(1,(21,(-15,0,72),(-8,7,-40),(1,7,5)))],
    [(1,(7,(1,-12,0),(-4,-1,0),(0,0,-7)))],
    [(5,(3,(3,0,0),(0,1,-8),(0,1,1))),(1,(21,(3,-12,96),(-12,-1,8),(0,-7,-7)))],
    [(1,(3,(3,0,0),(0,-1,-8),(0,1,-1))),(1,(7,(-5,0,24),(0,-7,0),(1,0,5)))],
    [(5,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(7,(1,12,0),(-4,1,0),(0,0,-7)))],
    [(5,(3,(3,0,0),(0,-1,-8),(0,1,-1))),(1,(21,(3,12,96),(-12,1,8),(0,7,-7)))],
    [(15,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(21,(-3,-12,-96),(-4,19,-16),(4,2,-5)))],
    [(7,(7,(-5,0,24),(0,-7,0),(1,0,5))),(1,(21,(3,36,0),(4,-1,-56),(4,-1,7)))],
    [(7,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(5,(21,(3,36,0),(-4,1,-56),(4,-1,-7)))],
    [(7,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(6,(21,(3,36,0),(-4,1,-56),(4,-1,-7)))],
    [(23,(21,(15,24,-24),(-8,11,-32),(1,-4,-17))),(19,(21,(-3,-12,96),(4,-19,-16),(4,2,5)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass7L0 : ∀ r ∈ [(0,0,0)], ∀ i < 21, ∀ j < 21, ∀ k < 21,
    refineAt 7 7 3 1 21 certificates7L0 survivors7L0 r i j k = true := by
  rw [List.forall_mem_cons]
  constructor
  all_goals decide +kernel

private theorem level7L0 {s : ℤ} {v w : V} (h : Case 7 s v w) :
    reduceV 21 w ∈ survivors7L0 := by
  exact refineLevel h 7 3 1 21 (by decide +kernel) certificates7L0 survivors7L0
    [(0,0,0)] (by simp [reduceV]) pass7L0

private def survivors7L1 : List V := [(1,0,44),(1,0,16),(1,0,37),(1,21,58),(1,42,58),(1,0,19),(1,9,28),(1,30,49),(1,33,49),(1,54,28),(1,16,0),(28,36,1),(28,57,22),(28,15,13),(28,36,55)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates7L1 : List Rule :=
    [[(1,(9,(3,-12,-24),(-4,1,-16),(1,2,-5)))],
    [(1,(63,(-51,-48,120),(8,-53,-88),(7,-7,49)))],
    [(25,(63,(-51,48,120),(-8,-53,88),(7,7,49))),(16,(63,(51,48,-120),(-16,1,-160),(5,-20,-13)))],
    [(1,(63,(-39,-12,240),(-28,-7,-112),(2,-22,-1)))],
    [(1,(9,(-3,12,-24),(-4,-5,-8),(-1,1,7)))],
    [(1,(63,(45,-72,72),(-16,-43,-104),(7,7,-49)))],
    [(8,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(63,(-39,12,-240),(28,-7,-112),(2,22,1)))],
    [(1,(63,(-51,48,-120),(-8,-53,-88),(7,7,-49)))],
    [(6,(63,(-39,-12,-240),(-28,-7,112),(2,-22,1))),(1,(63,(-39,-12,-240),(28,7,-112),(2,-22,1)))],
    [(190,(21,(-3,-12,96),(-4,19,16),(4,2,5))),(35,(63,(51,48,-120),(-16,1,-160),(5,-20,-13))),(53,(63,(39,-12,-240),(4,-61,40),(10,5,37)))],
    [(25,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(63,(51,48,-120),(-16,1,-160),(5,-20,-13)))],
    [(8,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(63,(-39,-12,-240),(28,7,-112),(2,-22,1)))],
    [(3,(9,(-3,-12,-24),(-4,5,-8),(1,1,-7))),(1,(21,(-3,12,96),(-4,-19,16),(4,-2,5)))],
    [(3,(9,(-3,-12,-24),(-4,5,-8),(1,1,-7))),(2,(9,(3,-12,24),(-4,1,16),(1,2,5)))],
    [(4,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(1,(63,(-39,-12,-240),(28,7,-112),(2,-22,1)))],
    [(27,(1,(1,0,0),(0,-1,0),(0,0,-1))),(6,(7,(-5,0,24),(0,-7,0),(1,0,5))),(1,(63,(-51,48,120),(8,53,-88),(7,7,49)))],
    [(1,(63,(-39,-84,-48),(4,7,-176),(10,-14,1)))],
    [(24,(7,(-5,0,24),(0,-7,0),(1,0,5))),(1,(63,(-39,84,-48),(4,-7,-176),(10,14,1)))],
    [(3,(7,(-5,0,24),(0,-7,0),(1,0,5))),(1,(9,(3,12,-24),(-4,-1,-16),(-1,2,5)))],
    [(72,(1,(1,0,0),(0,-1,0),(0,0,-1))),(3,(9,(-3,-12,24),(-4,5,8),(1,1,7))),(1,(63,(-51,48,120),(8,53,-88),(7,7,49)))],
    [(5,(9,(3,12,24),(-4,-1,16),(-1,2,-5))),(1,(63,(39,12,-240),(-4,-61,-40),(10,-5,37)))],
    [(25,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(6,(63,(51,-48,-120),(-16,-1,-160),(5,20,-13)))],
    [(4,(21,(15,-24,24),(8,11,-32),(1,4,17))),(3,(63,(-39,-12,-240),(-28,-7,112),(2,-22,1)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass7L1 : ∀ r ∈ survivors7L0, ∀ i < 3, ∀ j < 3, ∀ k < 3,
    refineAt 7 7 9 21 3 certificates7L1 survivors7L1 r i j k = true := by
  unfold survivors7L0
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level7L1 {s : ℤ} {v w : V} (h : Case 7 s v w) :
    reduceV 63 w ∈ survivors7L1 := by
  exact refineLevel h 7 9 21 3 (by decide +kernel) certificates7L1 survivors7L1
    survivors7L0 (level7L0 h) pass7L1

private def survivors7L2 : List V := [(1,0,44),(1,0,268),(1,0,331),(1,189,79),(1,252,79),(1,0,37),(1,147,184),(1,294,184),(1,0,334),(1,0,397),(1,189,145),(1,252,145),(1,387,28),(1,159,427),(1,54,28),(1,306,280),(1,331,0),(406,99,379),(154,393,202),(154,99,55),(280,99,307)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates7L2 : List Rule :=
    [[(1,(147,(15,-228,-312),(-20,59,-368),(29,10,-25)))],
    [(39,(63,(51,-48,-120),(-16,-1,-160),(5,20,-13))),(25,(147,(15,60,696),(-76,-59,80),(-13,46,-25)))],
    [(1,(441,(-375,-240,912),(-112,-7,-1120),(26,-148,-55)))],
    [(1,(441,(-135,-720,288),(-112,7,-1120),(76,-52,-185)))],
    [(1,(49,(-17,-72,96),(-24,5,-72),(-4,9,37)))],
    [(1,(147,(-3,-240,-240),(-80,19,-128),(10,16,-131)))],
    [(13,(63,(39,12,-240),(-4,-61,-40),(10,-5,37))),(5,(147,(15,-60,696),(-76,59,80),(-13,-46,-25)))],
    [(1,(49,(-5,-36,216),(-12,41,48),(9,6,13))),(1,(63,(39,12,-240),(-4,-61,-40),(10,-5,37)))],
    [(48,(49,(-17,72,96),(-24,-5,-72),(-4,-9,37))),(5,(441,(-435,-60,312),(28,-427,280),(11,37,425)))],
    [(17,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(147,(15,228,-312),(-20,-59,-368),(29,-10,-25)))],
    [(13,(49,(37,-36,-120),(12,-13,120),(5,15,1))),(5,(147,(-3,240,-240),(-80,-19,-128),(10,-16,-131)))],
    [(3,(63,(39,12,-240),(-4,-61,-40),(10,-5,37))),(5,(147,(-45,240,96),(-80,-47,40),(4,-5,145)))],
    [(39,(49,(37,-36,-120),(-12,13,-120),(5,15,1))),(20,(147,(15,60,696),(-76,-59,80),(-13,46,-25)))],
    [(1,(147,(-81,-12,-600),(-28,-133,112),(23,-22,-71)))],
    [(1,(147,(111,-108,-360),(-52,-107,-128),(-7,28,-119)))],
    [(50,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(147,(-99,-24,-528),(56,-77,-224),(10,44,-61)))],
    [(1,(441,(-243,-468,1224),(-124,-139,-1016),(61,-113,-55)))],
    [(13,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(147,(-81,12,-600),(28,-133,-112),(23,22,-71)))],
    [(20,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(49,(37,36,-120),(-12,-13,-120),(5,-15,1)))],
    [(25,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(147,(-99,24,-528),(56,77,-224),(10,-44,-61)))],
    [(18,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(147,(45,240,-96),(16,-29,-400),(28,-14,35)))],
    [(1,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(1,(49,(-17,72,96),(-24,-5,-72),(-4,-9,37)))],
    [(9,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(1,(147,(45,-240,-96),(16,29,-400),(28,14,35)))],
    [(1,(441,(-327,384,-960),(-128,-377,-160),(40,-20,-391)))],
    [(1,(441,(-237,-228,1704),(-148,-241,-752),(55,-122,53)))],
    [(9,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(1,(147,(45,240,-96),(16,-29,-400),(28,-14,35)))],
    [(13,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(2,(147,(-81,12,-600),(28,-133,-112),(23,22,-71)))],
    [(10,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(49,(37,36,-120),(-12,-13,-120),(5,-15,1)))],
    [(85,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(441,(393,-192,-816),(-64,185,-1088),(34,136,137)))],
    [(1,(441,(135,-720,-288),(-208,-83,-680),(44,43,-365)))],
    [(155,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(441,(-297,72,-1584),(136,-275,-712),(46,121,-163)))],
    [(170,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(441,(393,-192,-816),(-64,185,-1088),(34,136,137)))],
    [(50,(9,(3,12,24),(-4,-1,16),(-1,2,-5))),(3,(147,(-99,-24,-528),(56,-77,-224),(10,44,-61)))],
    [(85,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(441,(393,192,-816),(-64,-185,-1088),(34,-136,137)))],
    [(20,(9,(3,12,24),(-4,-1,16),(-1,2,-5))),(3,(441,(-327,-384,-960),(128,-377,160),(40,20,-391)))],
    [(23,(49,(-5,-36,216),(12,-41,-48),(9,6,13))),(3,(441,(-237,228,1704),(-148,241,-752),(55,122,53)))],
    [(13,(9,(3,12,24),(-4,-1,16),(-1,2,-5))),(1,(147,(-81,12,-600),(28,-133,-112),(23,22,-71)))],
    [(1,(147,(81,-12,-600),(-52,-103,-152),(17,-37,61)))],
    [(1,(441,(-435,-60,-312),(28,-427,-280),(11,37,-425)))],
    [(1,(147,(-45,-240,-96),(-80,47,-40),(4,5,-145)))],
    [(1,(49,(-5,36,-216),(-12,-41,-48),(9,-6,-13)))],
    [(1,(147,(15,60,-696),(-76,-59,-80),(-13,46,25)))],
    [(1,(441,(-9,-720,720),(-160,-109,-920),(70,-35,-259)))],
    [(178,(63,(51,-48,120),(-16,-1,160),(5,20,13))),(25,(441,(-375,240,-912),(112,-7,-1120),(26,148,55)))],
    [(1,(441,(45,-180,-2088),(-28,-427,280),(89,-13,55)))],
    [(3,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(5,(147,(-45,240,-96),(-80,-47,-40),(4,-5,-145)))],
    [(13,(49,(-17,-72,-96),(-24,5,72),(-4,9,-37))),(5,(49,(-17,-72,-96),(24,-5,-72),(-4,9,-37)))],
    [(5,(21,(15,24,24),(8,-11,-32),(1,-4,17))),(3,(49,(-17,-72,-96),(-24,5,72),(-4,9,-37)))],
    [(5,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(2,(49,(-5,-36,-216),(-12,41,-48),(9,6,-13)))],
    [(11,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(2,(147,(15,-228,312),(20,-59,-368),(29,10,25)))],
    [(11,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(147,(15,-228,312),(20,-59,-368),(29,10,25)))],
    [(1,(441,(-87,-408,-1776),(-248,89,128),(10,128,-247)))],
    [(68,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(441,(141,-60,-2040),(20,-437,136),(85,17,137)))],
    [(4,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(1,(49,(37,36,-120),(-12,-13,-120),(5,-15,1)))],
    [(9,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(5,(147,(-45,240,-96),(-80,-47,-40),(4,-5,-145)))],
    [(58,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(5,(441,(-87,408,-1776),(-248,-89,128),(10,-128,-247)))],
    [(317,(1,(1,0,0),(0,-1,0),(0,0,-1))),(1,(441,(-237,228,1704),(-148,241,-752),(55,122,53)))],
    [(34,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(1,(441,(393,-192,-816),(-64,185,-1088),(34,136,137)))],
    [(13,(21,(-3,-12,96),(-4,19,16),(4,2,5))),(2,(147,(-81,12,-600),(28,-133,-112),(23,22,-71)))],
    [(54,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(5,(147,(45,-240,-96),(16,29,-400),(28,14,35)))],
    [(10,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(1,(147,(-99,24,-528),(56,77,-224),(10,-44,-61)))],
    [(1,(441,(-297,-72,1584),(-136,-275,-712),(46,-121,163)))],
    [(1,(21,(15,24,-24),(-8,11,-32),(1,-4,-17))),(1,(49,(-17,-72,-96),(-24,5,72),(-4,9,-37)))],
    [(1,(441,(243,36,-1800),(-188,-193,-640),(-35,140,-91)))],
    [(89,(21,(15,24,-24),(-8,11,-32),(1,-4,-17))),(152,(49,(-5,-36,216),(-12,41,48),(9,6,13))),(57,(147,(141,24,-192),(-8,-115,-256),(8,-32,109)))],
    [(89,(21,(15,24,-24),(-8,11,-32),(1,-4,-17))),(152,(49,(-5,-36,-216),(-12,41,-48),(9,6,-13))),(57,(147,(141,24,192),(-8,-115,256),(8,-32,-109)))],
    [(31,(21,(15,24,-24),(-8,11,-32),(1,-4,-17))),(5,(147,(111,-108,360),(-52,-107,128),(-7,28,119)))],
    [(1,(441,(-237,444,-1320),(76,-241,-976),(71,94,-53)))],
    [(1715,(21,(15,24,-24),(-8,11,-32),(1,-4,-17))),(646,(49,(-5,-36,216),(12,-41,-48),(9,6,13))),(19,(441,(-375,240,912),(-112,7,-1120),(26,148,-55)))],
    [(3,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(1,(49,(-5,-36,-216),(-12,41,-48),(9,6,-13)))],
    [(11,(21,(-3,-12,96),(-4,19,16),(4,2,5))),(2,(147,(15,-228,312),(20,-59,-368),(29,10,25)))],
    [(24,(21,(-3,-12,96),(4,-19,-16),(4,2,5))),(1,(441,(-435,60,-312),(28,427,-280),(11,-37,-425)))],
    [(29,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(441,(-87,408,-1776),(-248,-89,128),(10,-128,-247)))],
    [(3,(49,(-5,-36,216),(12,-41,-48),(9,6,13))),(1,(147,(-45,240,-96),(-80,-47,-40),(4,-5,-145)))],
    [(76,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(441,(-135,720,-288),(112,7,-1120),(76,52,185)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass7L2 : ∀ r ∈ survivors7L1, ∀ i < 7, ∀ j < 7, ∀ k < 7,
    refineAt 7 49 9 63 7 certificates7L2 survivors7L2 r i j k = true := by
  unfold survivors7L1
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level7L2 {s : ℤ} {v w : V} (h : Case 7 s v w) :
    reduceV 441 w ∈ survivors7L2 := by
  exact refineLevel h 49 9 63 7 (by decide +kernel) certificates7L2 survivors7L2
    survivors7L1 (level7L1 h) pass7L2

private def survivors7L3 : List V := [(1,0,926),(1,0,1150),(1,0,331),(1,0,772),(1,441,1213),(1,882,1213),(1,189,961),(1,1134,961),(1,0,775),(1,0,397),(1,189,586),(1,1134,586),(1,331,0)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates7L3 : List Rule :=
    [[(1,(189,(117,-36,-720),(-76,-101,-256),(14,-56,77)))],
    [(1,(27,(-21,24,-48),(-8,-23,-8),(-2,1,25)))],
    [(1,(1323,(-825,-1788,-312),(-20,109,-3728),(211,-290,-95)))],
    [(200,(27,(-21,-24,-48),(-8,23,-8),(2,1,-25))),(3,(1323,(825,-1788,312),(-556,-737,1496),(77,133,1211)))],
    [(1,(27,(9,-36,72),(-4,-17,-56),(5,1,-11)))],
    [(1,(1323,(-921,156,-4632),(-364,-1043,1456),(145,-286,-769)))],
    [(1,(189,(-39,240,-600),(-40,-127,-344),(35,-7,-77)))],
    [(125,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(1323,(-921,-156,-4632),(364,-1043,-1456),(145,286,-769)))],
    [(494,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(1323,(-795,240,-5136),(560,-427,-2240),(-86,-440,155)))],
    [(494,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(1323,(-795,-240,-5136),(560,427,-2240),(-86,440,155)))],
    [(1,(27,(21,-24,-48),(-8,-5,-64),(2,8,-11)))],
    [(1,(189,(-75,-300,48),(-68,43,-400),(26,-22,-125)))],
    [(1,(1323,(-825,60,5064),(-596,-109,-2320),(13,-466,95)))],
    [(1,(1323,(-249,-2028,2760),(-476,-301,-2800),(205,-190,-673)))],
    [(1,(189,(-57,-312,-24),(-56,35,-448),(31,-16,-103)))],
    [(79,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(6,(1323,(-825,-60,5064),(-596,109,-2320),(13,466,95)))],
    [(1,(1323,(-501,264,-5952),(-392,-1127,392),(208,-239,-505)))],
    [(31,(27,(21,24,-48),(-8,5,-64),(-2,8,11))),(5,(189,(117,-36,720),(-76,-101,256),(14,-56,-77)))],
    [(11,(27,(-21,-24,48),(-8,23,8),(2,1,25))),(3,(147,(99,-24,-528),(8,-143,88),(22,11,95)))],
    [(1,(1323,(825,-1788,-312),(-556,-737,-1496),(77,133,-1211)))],
    [(1,(1323,(-249,-1164,-5448),(-532,-707,1792),(187,-316,335)))],
    [(10,(27,(-21,24,48),(-8,-23,8),(-2,1,-25))),(3,(49,(37,-36,120),(12,-13,-120),(5,15,-1)))],
    [(10,(27,(-21,24,48),(-8,-23,8),(-2,1,-25))),(3,(49,(37,36,120),(12,13,-120),(5,-15,-1)))],
    [(199,(27,(-21,-24,48),(8,-23,-8),(2,1,25))),(1,(1323,(-501,-264,-5952),(-392,1127,392),(208,239,-505)))],
    [(5,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(3,(27,(21,24,-48),(-8,5,-64),(-2,8,11)))],
    [(92,(9,(3,12,24),(-4,-1,16),(-1,2,-5))),(1,(1323,(825,-60,-5064),(-164,-1279,-520),(203,-119,805)))],
    [(1,(1323,(-411,1632,-4080),(-544,-811,-1280),(170,-160,-923)))],
    [(46,(21,(-3,-12,96),(-4,19,16),(4,2,5))),(1,(1323,(825,-60,-5064),(-164,-1279,-520),(203,-119,805)))],
    [(1,(189,(75,-300,48),(-92,-73,-200),(-14,-7,175)))],
    [(1,(1323,(519,-2076,1032),(-428,-493,-2768),(197,94,-865)))],
    [(130,(27,(-21,-24,48),(8,-23,-8),(2,1,25))),(1,(1323,(-519,2076,1032),(-668,-415,-1384),(-77,-133,1211)))],
    [(6,(147,(141,24,192),(-8,-115,256),(8,-32,-109))),(5,(189,(-75,300,48),(-68,-43,-400),(26,22,-125)))],
    [(146,(27,(-21,-24,48),(-8,23,8),(2,1,25))),(3,(1323,(825,60,-5064),(164,-1279,520),(203,119,805)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass7L3 : ∀ r ∈ survivors7L2, ∀ i < 3, ∀ j < 3, ∀ k < 3,
    refineAt 7 49 27 441 3 certificates7L3 survivors7L3 r i j k = true := by
  unfold survivors7L2
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level7L3 {s : ℤ} {v w : V} (h : Case 7 s v w) :
    reduceV 1323 w ∈ survivors7L3 := by
  exact refineLevel h 49 27 441 3 (by decide +kernel) certificates7L3 survivors7L3
    survivors7L2 (level7L2 h) pass7L3

private def survivors7L4 : List V := [(1,0,926),(1,0,6946),(1,0,772),(1,3087,3859),(1,6174,3859),(1,0,8335),(1,6946,0)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 10000 in
private def certificates7L4 : List Rule :=
    [[(1,(343,(-107,-120,-1560),(-160,-157,360),(-35,105,-7)))],
    [(1,(3087,(-1335,-4668,3408),(236,-953,-8224),(562,-412,769)))],
    [(1,(343,(-65,-540,624),(-84,-91,-840),(62,-39,-115)))],
    [(1,(343,(-305,180,576),(-84,-91,-840),(-12,-111,125)))],
    [(1,(1029,(387,-132,-4656),(-268,-911,-328),(170,-167,377)))],
    [(1,(1029,(513,-1392,1896),(-296,-631,-1784),(149,43,-715)))],
    [(1,(1029,(-321,360,-4680),(-440,-683,304),(125,-262,-367)))],
    [(26,(63,(51,-48,-120),(-16,-1,-160),(5,20,-13))),(5,(343,(181,-192,1320),(-136,131,600),(35,105,7)))],
    [(1,(3087,(-2211,3216,-5352),(-1112,-2405,-536),(-197,193,2881)))],
    [(1101,(49,(37,36,-120),(-12,-13,-120),(5,-15,1))),(10,(9261,(1065,-480,45048),(-5032,-2993,2600),(-601,3097,605)))],
    [(88,(63,(39,12,-240),(-4,-61,-40),(10,-5,37))),(15,(1029,(-195,1620,1872),(-580,-221,80),(-22,130,-955)))],
    [(123,(49,(37,36,-120),(-12,-13,-120),(5,-15,1))),(5,(9261,(-6135,7320,-26952),(-4000,-4111,12920),(-73,2525,5885)))],
    [(1,(1029,(-579,1140,-2640),(100,-547,-2416),(170,202,-197)))],
    [(1,(343,(-299,216,552),(-96,-253,-456),(-5,69,-281)))],
    [(1,(1029,(-927,-768,264),(248,-919,-488),(25,-47,1013)))],
    [(1,(3087,(2013,-3120,7320),(-760,-2501,-3512),(395,61,-2399)))],
    [(1,(1029,(-705,1056,-2136),(-320,-827,-736),(103,-20,-895)))],
    [(1,(3087,(-2589,2712,-3000),(-328,-1873,-6752),(323,668,-1859)))],
    [(1,(343,(235,-432,-72),(-144,-233,-96),(-3,-12,341)))],
    [(1,(9261,(-183,-5736,-42360),(-2912,-7217,8120),(1585,-1685,1661)))],
    [(1,(9261,(5787,-12132,-8784),(-2764,-1991,-21704),(1106,2023,-4865)))],
    [(1,(3087,(-951,3804,-9552),(-748,-2153,-5072),(538,-94,-1585)))],
    [(139,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(343,(79,468,-960),(-12,-197,-792),(68,-27,29)))],
    [(1,(1029,(417,-1584,-1080),(-472,-233,-1640),(95,145,-821)))],
    [(1,(343,(-191,-36,-1392),(-84,-287,336),(50,-66,-151)))],
    [(1,(1029,(723,-972,-2304),(-404,-335,-1912),(-44,-281,617)))],
    [(1121,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(3087,(-1821,528,-12120),(1232,-1393,-4928),(-263,-968,611)))],
    [(989,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(3087,(-2109,-456,-10968),(1064,-1967,-4256),(265,836,-1501)))],
    [(1,(343,(-149,-456,792),(8,-185,-816),(63,-42,91)))],
    [(43,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(343,(139,528,-360),(32,-103,-912),(63,-42,91)))],
    [(1,(3087,(-2055,-1860,9984),(-404,-2311,-5440),(448,-616,1295)))],
    [(419,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(1029,(723,972,-2304),(-236,-239,-2584),(124,-293,-55)))],
    [(100,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(343,(-191,36,-1392),(84,-287,-336),(50,66,-151)))],
    [(989,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(6,(3087,(-2109,456,-10968),(1064,1967,-4256),(265,-836,-1501)))],
    [(1121,(21,(-3,12,96),(-4,-19,16),(4,-2,5))),(6,(3087,(-1821,-528,-12120),(1232,1393,-4928),(-263,968,611)))],
    [(1,(9261,(-5463,1584,-36360),(-872,-9137,-40),(1495,-425,-5539)))],
    [(1,(9261,(-5463,-1584,-36360),(872,-9137,40),(1495,425,-5539)))],
    [(3404,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(9261,(-6327,1368,-32904),(3184,-4721,-16264),(799,2803,-2755)))],
    [(323,(9,(3,-12,24),(-4,1,16),(1,2,5))),(1,(3087,(-2589,-2712,-3000),(-328,1873,-6752),(323,-668,-1859)))],
    [(412,(9,(3,-12,24),(-4,1,16),(1,2,5))),(3,(1029,(-579,-1140,-2640),(100,547,-2416),(170,-202,-197)))],
    [(181,(21,(15,-24,24),(-8,-11,32),(1,4,17))),(5,(1029,(-705,-1056,-2136),(-320,827,-736),(103,20,-895)))],
    [(1,(343,(1,-564,-528),(-92,95,-816),(62,18,-151)))],
    [(1,(343,(-341,48,120),(-16,-41,-960),(5,120,-43)))],
    [(1,(3087,(1863,-4140,-2880),(-1420,-1837,-920),(20,-235,3013)))],
    [(1,(343,(-257,300,-720),(-100,-293,-120),(30,-15,-307)))],
    [(1,(343,(85,-312,-1368),(-176,-157,24),(-27,87,-199)))],
    [(1,(9261,(-4587,-11892,20544),(-2428,-2069,-22592),(1400,-2072,-2093)))],
    [(1,(9261,(1545,6504,-40776),(-3632,-5681,-10552),(1351,-2219,-1603)))],
    [(178,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(3,(3087,(765,2808,-12312),(-1664,-293,-3016),(163,-923,-1441)))],
    [(1006,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(5,(9261,(1545,-6504,-40776),(-3632,5681,-10552),(1351,2219,-1603)))],
    [(23,(63,(51,-48,120),(-16,-1,160),(5,20,13))),(5,(343,(-341,-48,120),(-16,41,-960),(5,-120,-43)))],
    [(1,(9261,(-9237,12,-3264),(364,-2905,-24808),(44,3109,-2897)))],
    [(656,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(5,(9261,(-4587,11892,20544),(-2428,2069,-22592),(1400,2072,-2093)))],
    [(124,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(15,(343,(1,564,-528),(-92,-95,-816),(62,-18,-151)))],
    [(1,(9261,(1065,-480,-45048),(-5032,-2993,-2600),(-601,3097,-605)))],
    [(1,(9261,(-6135,7320,26952),(-4000,-4111,-12920),(-73,2525,-5885)))],
    [(1,(343,(-305,-180,-576),(84,-91,-840),(-12,111,-125)))],
    [(1,(1029,(-195,-1620,-1872),(-580,221,-80),(-22,-130,955)))],
    [(1,(343,(181,192,-1320),(-136,-131,-600),(35,-105,-7)))],
    [(1,(9261,(3243,-13404,-19200),(-1916,2759,-23176),(1636,1511,-1807)))],
    [(164,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(5,(9261,(-6135,-7320,26952),(-4000,4111,-12920),(-73,-2525,-5885)))],
    [(1,(1029,(543,-576,-3960),(-416,-709,-544),(-101,236,-607)))],
    [(3697,(63,(51,-48,120),(-16,-1,160),(5,20,13))),(25,(9261,(3243,13404,-19200),(-1916,-2759,-23176),(1636,-1511,-1807)))],
    [(298,(63,(51,-48,120),(-16,-1,160),(5,20,13))),(25,(1029,(-195,1620,-1872),(-412,-403,-1760),(146,-52,-725)))],
    [(734,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(5,(9261,(1065,480,-45048),(-5032,2993,-2600),(-601,-3097,-605)))],
    [(152,(63,(39,12,240),(-4,-61,40),(10,-5,-37))),(3,(3087,(-195,-1032,-14808),(-944,2587,-1144),(533,557,-479)))],
    [(109,(1029,(33,-384,4920),(-56,-1001,-616),(209,-31,-53))),(4,(9261,(5589,12420,-8640),(-1580,-43,-25024),(1400,-2072,-2093)))],
    [(527,(147,(141,24,192),(-8,-115,256),(8,-32,-109))),(20,(3087,(1161,2412,-12240),(-1508,-583,-4352),(238,-952,-959)))],
    [(1,(9261,(-3447,-12672,-22104),(-4952,2609,6568),(115,-1783,7747)))],
    [(1,(3087,(-2781,2304,792),(-448,-1295,-7616),(223,872,-1501)))],
    [(1,(1029,(-897,648,-1656),(-56,-805,-1792),(101,184,-737)))],
    [(1,(1029,(45,-1356,-3264),(-572,-211,512),(-56,224,-763)))],
    [(1,(3087,(-1149,-4224,7368),(-448,-1295,-7616),(563,-488,-131)))],
    [(316,(27,(21,24,48),(-8,5,64),(-2,8,-11))),(1,(9261,(1317,-15852,2544),(-188,-571,-26128),(1870,458,-403)))],
    [(1,(1029,(-513,-888,3576),(-56,-805,-1792),(181,-136,353)))],
    [(31,(147,(141,24,-192),(-8,-115,-256),(8,-32,109))),(5,(1029,(237,1404,2880),(-556,19,1024),(56,-224,763)))],
    [(1254,(343,(79,468,960),(-12,-197,792),(68,-27,-29))),(139,(3087,(249,-4524,-7968),(-284,1577,-7376),(620,166,-289)))],
    [(527,(147,(141,24,-192),(-8,-115,-256),(8,-32,109))),(20,(3087,(1161,2412,12240),(-1508,-583,4352),(238,-952,959)))]]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem pass7L4 : ∀ r ∈ survivors7L3, ∀ i < 7, ∀ j < 7, ∀ k < 7,
    refineAt 7 343 27 1323 7 certificates7L4 survivors7L4 r i j k = true := by
  unfold survivors7L3
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level7L4 {s : ℤ} {v w : V} (h : Case 7 s v w) :
    reduceV 9261 w ∈ survivors7L4 := by
  exact refineLevel h 343 27 1323 7 (by decide +kernel) certificates7L4 survivors7L4
    survivors7L3 (level7L3 h) pass7L4

private theorem reduceNear {p m s : ℤ} {v w : V} (h : Case p s v w)
    (dvd : m ∣ 27*p^3) : Near m v (scale s (reduceV m w)) := by
  exact ⟨(h.near.1.of_dvd dvd).trans ((Int.mod_modEq _ _).symm.mul_left s),
    (h.near.2.1.of_dvd dvd).trans ((Int.mod_modEq _ _).symm.mul_left s),
    (h.near.2.2.of_dvd dvd).trans ((Int.mod_modEq _ _).symm.mul_left s)⟩

private theorem chooseSigns (x : ℤ) : |x|=x ∨ |x|= -x := by
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h)
  · exact Or.inr (abs_of_nonpos h)

private theorem five {N : ℤ} (bad : Missing N) (hn : Active 5 N=true)
    {x y z : ℤ} (f : x^2+3*y^2+24*z^2=N) (hx : x%3=1) :
    15 ∣ y ∧ (15 ∣ x-8*z ∨ 15 ∣ x+8*z ∨ 15 ∣ x-2*z ∨ 15 ∣ x+2*z) := by
  have e : form (x,|y|,|z|)=N := by dsimp [form];rwa [sq_abs,sq_abs]
  obtain ⟨s,w,h⟩ := beginCase (p:=5) (Or.inl rfl)
    (by rw [e];exact bad) hx (abs_nonneg y) (abs_nonneg z) (by rw [e];exact hn)
  have g := reduceNear h (by decide : (675:ℤ) ∣ 27*5^3)
  have cut := level5L3 h
  simp only [survivors5L3,List.mem_cons,List.not_mem_nil,or_false] at cut
  rcases cut with h|h <;> rw [h] at g <;>
    simp only [Near,scale,Int.modEq_iff_dvd] at g <;>
    rcases chooseSigns y with hy|hy <;> rcases chooseSigns z with hz|hz <;> omega

set_option maxHeartbeats 1800000 in
private theorem seven {N : ℤ} (bad : Missing N) (hn : Active 7 N=true)
    {x y z : ℤ} (f : x^2+3*y^2+24*z^2=N) (hx : x%3=1) :
    (147 ∣ y ∧ (49 ∣ x-4*z ∨ 49 ∣ x+4*z ∨ 49 ∣ x-10*z ∨ 49 ∣ x+10*z)) ∨
    (147 ∣ z ∧ (147 ∣ x-4*y ∨ 147 ∣ x+4*y) ∧ ¬7 ∣ y) := by
  have e : form (x,|y|,|z|)=N := by dsimp [form];rwa [sq_abs,sq_abs]
  obtain ⟨s,w,h⟩ := beginCase (p:=7) (Or.inr rfl)
    (by rw [e];exact bad) hx (abs_nonneg y) (abs_nonneg z) (by rw [e];exact hn)
  have g := reduceNear h (by decide : (9261:ℤ) ∣ 27*7^3)
  have cut := level7L4 h
  have no : ¬(7 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) := by
    rintro ⟨a,b,c⟩
    have hN : (7:ℤ) ∣ N := f ▸ dvd_add (dvd_add (dvd_pow a (by decide : 2≠0))
      (dvd_mul_of_dvd_right (dvd_pow b (by decide : 2≠0)) 3))
      (dvd_mul_of_dvd_right (dvd_pow c (by decide : 2≠0)) 24)
    simp [Active,Int.emod_eq_zero_of_dvd hN] at hn
  simp only [survivors7L4,List.mem_cons,List.not_mem_nil,or_false] at cut
  clear hn e f hx bad h
  rcases cut with a|a|a|a|a|a|a <;> rw [a] at g <;>
    simp only [Near,scale,Int.modEq_iff_dvd] at g
  all_goals
    rcases chooseSigns y with hy|hy <;> rcases chooseSigns z with hz|hz <;> omega

private theorem everyPower {p : ℕ} (hp : 2 ≤ p) (y : ℤ)
    (h : ∀ k : ℕ, (p:ℤ)^k ∣ y) : y=0 := by
  by_contra ne
  have pos := Int.natAbs_pos.mpr ne
  have d := Int.natAbs_dvd_natAbs.mpr (h y.natAbs)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at d
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp y.natAbs)).not_ge (Nat.le_of_dvd pos d)

private theorem firstDescent {N : ℤ} (bad : Missing N) (hn : Active 5 N=true)
    {x y z : ℤ} (f : x^2+3*y^2+24*z^2=N) (hx : x%3=1) :
    y=0 := by
  apply everyPower (p:=5) (by decide)
  intro k
  induction k generalizing x y z with
  | zero => simp
  | succ k ih =>
    obtain ⟨hy,edge⟩ := five bad hn f hx
    obtain ⟨b,rfl⟩ := hy
    have reduce (t : ℤ) (fn : x^2+3*(15*b)^2+24*t^2=N) (g : 15 ∣ x-8*t ∨ 15 ∣ x-2*t) :
        (5:ℤ)^(k+1) ∣ 15*b := by
      have prime : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
      have done (l u : ℤ) (hl : ¬(5:ℤ) ∣ 2*l) (h₁ : 5^k ∣ u+l*b) (h₂ : 5^k ∣ u-l*b) :
          (5:ℤ)^(k+1) ∣ 15*b := by
        have dv : (5:ℤ)^k ∣ 2*l*b := by
          rw [show 2*l*b=u+l*b-(u-l*b) by ring]
          exact dvd_sub h₁ h₂
        obtain ⟨j,hj⟩ := prime.pow_dvd_of_dvd_mul_left k hl dv
        exact ⟨3*j,by rw [hj,pow_succ];ring⟩
      rcases g with ⟨a,ha⟩|⟨a,ha⟩
      · have ex : x=8*t+15*a := by omega
        rw [ex] at fn
        refine done 7 (4*a) (by decide) ?_ ?_
        · apply ih (x:=8*t+9*a+12*b) (z:= -t-2*a+4*b)
          · linear_combination fn
          · omega
        · apply ih (x:=8*t+9*a-12*b) (z:= -t-2*a-4*b)
          · linear_combination fn
          · omega
      · have ex : x=2*t+15*a := by omega
        rw [ex] at fn
        refine done 13 (4*a) (by decide) ?_ ?_
        · apply ih (x:=2*t-9*a+12*b) (z:= -t-2*a+b)
          · linear_combination fn
          · omega
        · apply ih (x:=2*t-9*a-12*b) (z:= -t-2*a-b)
          · linear_combination fn
          · omega
    rcases edge with h|h|h|h
    · exact reduce z f (Or.inl h)
    · exact reduce (-z) (by rwa [neg_sq]) (Or.inl (by omega))
    · exact reduce z f (Or.inr h)
    · exact reduce (-z) (by rwa [neg_sq]) (Or.inr (by omega))

private theorem finish5 {N : ℤ} (odd : N%2=1) (bad : Missing N) (hn : Active 5 N=true)
    {x y z : ℤ} (f : x^2+3*y^2+24*z^2=N) (hx : x%3=1) : False := by
  obtain ⟨_,edge⟩ := five bad hn f hx
  have zero := firstDescent bad hn f hx
  subst y
  have ox : x%2=1 := by
    by_contra! h
    obtain ⟨a,ha⟩ : (2:ℤ) ∣ x := by omega
    rw [ha] at f
    ring_nf at f
    omega
  have close (t : ℤ) (fn : x^2+3*0^2+24*t^2=N) (g : 15 ∣ x-8*t ∨ 15 ∣ x-2*t) : False := by
    rcases g with ⟨a,ha⟩|⟨a,ha⟩
    · have ex : x=8*t+15*a := by omega
      rw [ex] at fn
      have := firstDescent bad hn (x:=8*t+9*a) (y:=4*a) (z:= -t-2*a)
        (by linear_combination fn) (by omega)
      omega
    · have ex : x=2*t+15*a := by omega
      rw [ex] at fn
      have := firstDescent bad hn (x:=2*t-9*a) (y:=4*a) (z:= -t-2*a)
        (by linear_combination fn) (by omega)
      omega
  rcases edge with h|h|h|h
  · exact close z f (Or.inl h)
  · exact close (-z) (by rwa [neg_sq]) (Or.inl (by omega))
  · exact close z f (Or.inr h)
  · exact close (-z) (by rwa [neg_sq]) (Or.inr (by omega))

/- For p = 7 one branch controls y and the other controls z.
The first uses denominator 49, the second denominator 21. -/
private theorem secondDescent {N : ℤ} (bad : Missing N) (hn : Active 7 N=true)
    {x y z : ℤ} (f : x^2+3*y^2+24*z^2=N) (hx : x%3=1) :
    (3 ∣ y → y=0) ∧ (¬7 ∣ y → z=0) := by
  have prime : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have all (k : ℕ) : (3 ∣ y → (7:ℤ)^k ∣ y) ∧ (¬7 ∣ y → (7:ℤ)^k ∣ z) := by
    induction k generalizing x y z with
    | zero => simp
    | succ k ih =>
      constructor
      · intro hy
        obtain ⟨dv,edge⟩ := (seven bad hn f hx).resolve_right (by omega)
        obtain ⟨b,rfl⟩ : (49:ℤ) ∣ y := by omega
        have reduce (t : ℤ) (fn : x^2+3*(49*b)^2+24*t^2=N)
            (g : 49 ∣ x-4*t ∨ 49 ∣ x-10*t) : (7:ℤ)^(k+1) ∣ 49*b := by
          have done (l u : ℤ) (hl : ¬(7:ℤ) ∣ 2*l) (h₁ : 7^k ∣ u+l*b) (h₂ : 7^k ∣ u-l*b) :
              (7:ℤ)^(k+1) ∣ 49*b := by
            have d : (7:ℤ)^k ∣ 2*l*b := by
              rw [show 2*l*b=u+l*b-(u-l*b) by ring]
              exact dvd_sub h₁ h₂
            obtain ⟨j,hj⟩ := prime.pow_dvd_of_dvd_mul_left k hl d
            exact ⟨7*j,by rw [hj,pow_succ];ring⟩
          rcases g with ⟨a,ha⟩|⟨a,ha⟩
          · have ex : x=4*t+49*a := by omega
            rw [ex] at fn
            refine done 41 (12*a) (by decide) ?_ ?_
            · exact (ih (x:=4*t-5*a+36*b) (z:= -t-9*a+6*b)
                (by linear_combination fn) (by omega)).1 (by omega)
            · exact (ih (x:=4*t-5*a-36*b) (z:= -t-9*a-6*b)
                (by linear_combination fn) (by omega)).1 (by omega)
          · have ex : x=10*t+49*a := by omega
            rw [ex] at fn
            refine done 13 (12*a) (by decide) ?_ ?_
            · exact (ih (x:=10*t+37*a+36*b) (z:= -t-5*a+15*b)
                (by linear_combination fn) (by omega)).1 (by omega)
            · exact (ih (x:=10*t+37*a-36*b) (z:= -t-5*a-15*b)
                (by linear_combination fn) (by omega)).1 (by omega)
        rcases edge with h|h|h|h
        · exact reduce z f (Or.inl h)
        · exact reduce (-z) (by rwa [neg_sq]) (Or.inl (by omega))
        · exact reduce z f (Or.inr h)
        · exact reduce (-z) (by rwa [neg_sq]) (Or.inr (by omega))
      · intro ny
        obtain ⟨⟨b,hb⟩,edge,_⟩ := (seven bad hn f hx).resolve_left (by omega)
        subst z
        have reduce (t : ℤ) (fn : x^2+3*t^2+24*(147*b)^2=N) (t7 : ¬7 ∣ t)
            (g : 147 ∣ x-4*t) : (7:ℤ)^(k+1) ∣ 147*b := by
          obtain ⟨a,ha⟩ := g
          have ex : x=4*t+147*a := by omega
          rw [ex] at fn
          have h₁ := (ih (x:=4*t+105*a+168*b) (y:=t+56*a-224*b) (z:= -7*a-119*b)
            (by linear_combination fn) (by omega)).2 (by omega)
          have h₂ := (ih (x:=4*t+105*a-168*b) (y:=t+56*a+224*b) (z:= -7*a+119*b)
            (by linear_combination fn) (by omega)).2 (by omega)
          have d : (7:ℤ)^k ∣ 34*(7*b) := by
            rw [show 34*(7*b)= -7*a+119*b-(-7*a-119*b) by ring]
            exact dvd_sub h₂ h₁
          obtain ⟨j,hj⟩ := prime.pow_dvd_of_dvd_mul_left k (by decide : ¬(7:ℤ) ∣ 34) d
          exact ⟨3*j,by rw [pow_succ];linear_combination 21*hj⟩
        rcases edge with h|h
        · exact reduce y f ny h
        · exact reduce (-y) (by rwa [neg_sq]) (by omega) (by omega)
  exact ⟨fun h => everyPower (p:=7) (by decide) y fun k => (all k).1 h,
    fun h => everyPower (p:=7) (by decide) z fun k => (all k).2 h⟩

private theorem finish7 {n : ℕ} (lo : 200 < n) (free : Squarefree (6*n+1))
    (bad : Missing (6*(n:ℤ)+1)) (hn : Active 7 (6*(n:ℤ)+1)=true)
    {x y z : ℤ} (f : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=1) : False := by
  have elim := secondDescent bad hn f hx
  rcases seven bad hn f hx with ⟨hy,edge⟩|⟨hz,edge,ny⟩
  · have zero := elim.1 (by omega)
    subst y
    have ox : x%2=1 := by
      by_contra! h
      obtain ⟨a,ha⟩ : (2:ℤ) ∣ x := by omega
      rw [ha] at f
      ring_nf at f
      omega
    have close (t : ℤ) (fn : x^2+3*0^2+24*t^2=6*(n:ℤ)+1)
        (g : 49 ∣ x-4*t ∨ 49 ∣ x-10*t) : False := by
      rcases g with ⟨a,ha⟩|⟨a,ha⟩
      · have ex : x=4*t+49*a := by omega
        rw [ex] at fn
        have := (secondDescent bad hn (x:=4*t-5*a) (y:=12*a) (z:= -t-9*a)
          (by linear_combination fn) (by omega)).1 (by omega)
        omega
      · have ex : x=10*t+49*a := by omega
        rw [ex] at fn
        have := (secondDescent bad hn (x:=10*t+37*a) (y:=12*a) (z:= -t-5*a)
          (by linear_combination fn) (by omega)).1 (by omega)
        omega
    rcases edge with h|h|h|h
    · exact close z f (Or.inl h)
    · exact close (-z) (by rwa [neg_sq]) (Or.inl (by omega))
    · exact close z f (Or.inr h)
    · exact close (-z) (by rwa [neg_sq]) (Or.inr (by omega))
  · have zero := elim.2 ny
    subst z
    have close (t : ℤ) (fn : x^2+3*t^2+24*0^2=6*(n:ℤ)+1)
        (t7 : ¬7 ∣ t) (g : 147 ∣ x-4*t) : False := by
      obtain ⟨a,ha⟩ := g
      have ex : x=4*t+147*a := by omega
      rw [ex] at fn
      have z0 := (secondDescent bad hn (x:=4*t+105*a) (y:=t+56*a) (z:= -7*a)
        (by linear_combination fn) (by omega)).2 (by omega)
      rw [show a=0 by omega] at fn
      have nn : 6*n+1=t.natAbs*t.natAbs*19 := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [←pow_two,sq_abs]
        linear_combination -fn
      have one := Nat.isUnit_iff.mp (free t.natAbs ⟨19,nn⟩)
      rw [one] at nn
      omega
    rcases edge with h|h
    · exact close y f ny h
    · exact close (-y) (by rwa [neg_sq]) (by omega) (by omega)

end PentaCone

theorem OMA.solution : OMA.R_oeis_a160325_R1_H2_R2.H1 := by
  intro n lo free active x y z f hx _ _ _
  by_contra missing
  have bad : PentaCone.Missing (6*(n:ℤ)+1) := missing
  by_cases a : (6*n+1)%5=2 ∨ (6*n+1)%5=3
  · have good : PentaCone.Active 5 (6*(n:ℤ)+1)=true := by
      simp [PentaCone.Active]
      omega
    exact PentaCone.finish5 (by omega) bad good f hx
  · have good : PentaCone.Active 7 (6*(n:ℤ)+1)=true := by
      simp [PentaCone.Active]
      omega
    exact PentaCone.finish7 lo free bad good f hx

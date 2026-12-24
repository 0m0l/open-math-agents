import OMAReductions.R_oeis_a160325_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a160325.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A160325
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350320
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350870

/-!
# The local direction test at 17

We normalize each potential exceptional representation independently
at 3 and 17. The positive-combination rule excludes residue classes
using rational isometries of the form x²+3y²+24z². Individual
directions can have different congruence moduli.

This adapts my earlier normalized cone computation. The tables are
only hints. For every case Lean verifies the isometry, admissibility
and weight conditions of the selected rule or checks that the
triple belongs to the next level. The final list is tested for
all signs, including that of the first coordinate.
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
  decide (n%p ∈ ([1,2,4,8,9,13,15,16] : List ℤ))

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

private theorem active_mul {p a b : ℤ} (hp : p=17)
    (h : Active p (a^2*b)=true) : Active p b=true := by
  have table : ∀ i : ℕ, i < 17 → ∀ j : ℕ, j < 17 →
      Active p ((i:ℤ)^2*(j:ℤ)) = true → Active p j=true := by
    subst p; decide +kernel
  have g : 0<p := by omega
  have red (v : ℤ) : ((v%p).toNat:ℤ)=v%p := Int.toNat_of_nonneg (Int.emod_nonneg _ g.ne')
  have lt (v : ℤ) : (v%p).toNat < 17 := by have := Int.emod_lt_of_pos v g;omega
  have cut := table _ (lt a) _ (lt b)
  rw [red,red] at cut
  have e := ((Int.mod_modEq a p).pow 2).mul (Int.mod_modEq b p)
  unfold Active at cut h ⊢
  rw [show ((a%p)^2*(b%p))%p=a^2*b%p from e,Int.emod_emod] at cut
  exact cut h

private theorem norm_near {p m s : ℤ} {v r : V}
    (hp : p=17) (pm : p ∣ m) (h : Near m v (scale s r))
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
    (po : P ∣ p^2) (to' : T ∣ 243)
    (h : normal p (p^2) 243 w=true) :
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
  prime : p=17
  bad : Missing (form v)
  hx : 0 ≤ v.1
  hy : 0 ≤ v.2.1
  hz : 0 ≤ v.2.2
  sg : s%3=1
  unit : ∃ g : ℤ, g*s ≡ 1 [ZMOD 243*p^2]
  near : Near (243*p^2) v (scale s w)
  act : Active p (form v)=true
  can : normal p (p^2) 243 w=true

private def refineAt (p P T b : ℤ) (f : ℕ) (pick : V → ℕ → ℕ → ℕ → Rule) (next : List V)
    (r : V) (i j k : ℕ) : Bool :=
  let q := (r.1+b*i,r.2.1+b*j,r.2.2+b*k)
  !(normal p P T q && Active p (form q)) ||
    (rejects (b*f) q (pick r i j k) || next.contains q)


-- Check the first two coordinates before traversing the last loop.
private def layer (p P T b : ℤ) (f : ℕ) (pick : V → ℕ → ℕ → ℕ → Rule)
    (next : List V) (r : V) : Bool :=
  (List.range f).all fun j =>
    (List.range f).all fun i =>
      let x := r.1+b*i
      let y := r.2.1+b*j
      if (x%T=1 ∧ (x%P=1 ∨ x%p=0)) ∧ (x%P=1 ∨ y%P=1 ∨ y%p=0) then
        (List.range f).all (refineAt p P T b f pick next r i j)
      else true

private theorem of_layer {p P T b : ℤ} {f : ℕ} {pick : V → ℕ → ℕ → ℕ → Rule}
    {next : List V} {r : V} (ok : layer p P T b f pick next r=true)
    {i j k : ℕ} (hi : i < f) (hj : j < f) (hk : k < f) :
    refineAt p P T b f pick next r i j k=true := by
  let x := r.1+b*i
  let y := r.2.1+b*j
  by_cases norm : normal p P T (x,y,r.2.2+b*k)=true
  · simp only [normal,decide_eq_true_eq] at norm
    have h1 : x%T=1 ∧ (x%P=1 ∨ x%p=0) := ⟨norm.1,norm.2.imp_right And.left⟩
    have h2 : x%P=1 ∨ y%P=1 ∨ y%p=0 := norm.2.imp_right fun t => t.2.imp_right And.left
    have a := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    have c := List.all_eq_true.mp a i (List.mem_range.mpr hi)
    dsimp only at c
    rw [if_pos (And.intro h1 h2)] at c
    exact List.all_eq_true.mp c k (List.mem_range.mpr hk)
  · have e := Bool.eq_false_iff.mpr norm
    dsimp only [x,y] at e
    simp only [refineAt,e,Bool.false_and,Bool.not_false,Bool.true_or]

private theorem refineLevel {p s : ℤ} {v w : V} (H : Case p s v w)
    (P T b : ℤ) (f : ℕ)
    (bounds : 0<b ∧ 0<f ∧ 1<P ∧ 1<T ∧ p ∣ P ∧ P ∣ b*f ∧ T ∣ b*f ∧
      P ∣ p^2 ∧ T ∣ 243 ∧ b*f ∣ 243*p^2)
    (pick : V → ℕ → ℕ → ℕ → Rule) (next prior : List V) (old : reduceV b w ∈ prior)
    (checked : ∀ r ∈ prior, layer p P T b f pick next r=true) :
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
  have ok := of_layer (checked _ old) hi hj hk
  simp only [refineAt,reduceV,←a,←d,←e] at ok
  change (!(normal p P T (reduceV (b*f) w) && Active p (form (reduceV (b*f) w))) ||
    (rejects (b*f) (reduceV (b*f) w) (pick (reduceV b w) i j k) || next.contains (reduceV (b*f) w))) = true at ok
  rw [ready,act,Bool.and_true,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with h|h
  · exact (eliminate H.bad near H.sg H.hx H.hy H.hz _ h).elim
  · exact List.contains_iff_mem.mp h

private theorem invert {s p : ℤ} (hp : p=17)
    (s3 : s%3=1) (sp : s%p≠0) :
    ∃ g : ℤ, g*s ≡ 1 [ZMOD 243*p^2] := by
  have cp (q : ℤ) (hq : q.natAbs.Prime) (h : s%q≠0) : IsCoprime s q := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs_gcd_natAbs]
    change s.natAbs.Coprime q.natAbs
    exact (hq.coprime_iff_not_dvd.mpr
      (fun d => h (Int.emod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mp d)))).symm
  have c3 := cp 3 (by decide) (by omega)
  have c := cp p (by subst p; decide) sp
  have cp' : IsCoprime s (243*p^2) := by
    rw [show (243:ℤ)=3^5 by decide]
    exact c3.pow_right.mul_right c.pow_right
  obtain ⟨a,b,h⟩ := cp'
  exact ⟨a,Int.modEq_iff_dvd.mpr ⟨b,by linear_combination -h⟩⟩

private theorem choose {p x y z : ℤ} (hp : p=17) (h : x%3=1)
    (a : Active p (form (x,y,z))=true) :
    ∃ s g : ℤ, s%3=1 ∧ g*s ≡ 1 [ZMOD 243*p^2] ∧
      normal p (p^2) 243 (scale g (x,y,z))=true := by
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
        exact (by decide : (0:ℤ) ∉ ([1,2,4,8,9,13,15,16] : List ℤ)) (of_decide_eq_true a)
      · assumption
    · assumption
  obtain ⟨u,v,e⟩ : IsCoprime (p^2) (243:ℤ) := by
    subst p; decide +kernel
  let s := u*p^2*x+v*243*t
  have sx : s ≡ x [ZMOD 243] :=
    Int.modEq_iff_dvd.mpr ⟨v*(x-t),by unfold s;linear_combination -x*e⟩
  have st : s ≡ t [ZMOD p^2] :=
    Int.modEq_iff_dvd.mpr ⟨u*(t-x),by unfold s;linear_combination -t*e⟩
  have sp : p ∣ p^2 := dvd_pow_self _ (by decide)
  have pp : 1 < p^2 := by subst p; decide
  have h₃ : s%3=1 := (show s%3=x%3 from sx.of_dvd (by decide : (3:ℤ) ∣ 243)).trans h
  have hₚ : s%p≠0 := (show s%p=t%p from st.of_dvd sp).trans_ne tpos
  obtain ⟨g,d⟩ := invert hp h₃ hₚ
  have x₀ : g*x%243=1 := (show g*x%243=1%243 from (sx.symm.mul_left g).trans (d.of_dvd (dvd_mul_right _ _))).trans
    (Int.emod_eq_of_lt (by decide) (by decide))
  have t₀ : g*t%(p^2)=1 := (show g*t%(p^2)=1%(p^2) from (st.symm.mul_left g).trans (d.of_dvd (dvd_mul_left _ _))).trans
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

private theorem beginCase {p x y z : ℤ} (hp : p=17)
    (bad : Missing (form (x,y,z))) (hx : x%3=1)
    (hy : 0≤y) (hz : 0≤z) (hn : Active p (form (x,y,z))=true) :
    ∃ s w, Case p s (x,y,z) w := by
  have xp : 0 ≤ x := by
    by_contra! he
    exact bad ⟨-x,y,z,by simp [form],by omega,by omega⟩
  obtain ⟨s,g,sg,H,can⟩ := choose hp hx hn
  have near (i : ℤ) : i ≡ s*(g*i) [ZMOD 243*p^2] := by
    simpa only [one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using H.symm.mul_right i
  exact ⟨s,scale g (x,y,z),hp,bad,xp,hy,hz,sg,⟨g,H⟩,⟨near _,near _,near _⟩,hn,can⟩

private theorem reduceNear {p m s : ℤ} {v w : V} (h : Case p s v w)
    (dvd : m ∣ 243*p^2) : Near m v (scale s (reduceV m w)) := by
  exact ⟨(h.near.1.of_dvd dvd).trans ((Int.mod_modEq _ _).symm.mul_left s),
    (h.near.2.1.of_dvd dvd).trans ((Int.mod_modEq _ _).symm.mul_left s),
    (h.near.2.2.of_dvd dvd).trans ((Int.mod_modEq _ _).symm.mul_left s)⟩

private theorem chooseSigns (x : ℤ) : |x|=x ∨ |x|= -x := by
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h)
  · exact Or.inr (abs_of_nonpos h)




-- An entry has a 3-bit length field (used on the first row), a
-- 32-bit positive weight, and ten 21-bit fields for the denominator
-- and coordinates. The latter nine are biased by 2^20. The stride
-- is 248 bits. Pages begin every 16 rows and include up to three
-- further rows to finish any rule that crosses a page boundary.
private def fieldAt (u i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight u (35+21*i)) 2097152

private def unpackRow (u : ℕ) : ℤ × Frame :=
  let a := fun j => (fieldAt u j : ℤ)-1048576
  (Nat.mod (Nat.shiftRight u 3) 4294967296,fieldAt u 0,
    (a 1,a 2,a 3),(a 4,a 5,a 6),(a 7,a 8,a 9))

private def takeRows : ℕ → ℕ → Rule
  | 0, _ => []
  | l+1, u => unpackRow u :: takeRows l (Nat.shiftRight u 248)

private def selectRule (pages : List ℕ) (n : ℕ) : Rule :=
  let page := (pages[n/16]?).getD 0
  let u := Nat.shiftRight page (248*(n%16))
  takeRows (u%8) u

set_option maxHeartbeats 3000000 in
private def survivors17L0 : List V := [(1,0,0),(1,0,1),(1,0,3),(1,0,7),(1,0,17),(1,0,20),(1,0,34),(1,0,37),(1,0,44),(1,1,11),(1,1,23),(1,1,28),(1,1,40),(1,1,46),(1,2,9),(1,2,31),(1,2,42),(1,3,29),(1,4,10),(1,4,17),(1,4,34),(1,5,15),(1,5,21),(1,5,30),(1,5,32),(1,6,19),(1,6,28),(1,6,36),(1,7,25),(1,8,20),(1,8,30),(1,8,31),(1,8,47),(1,9,3),(1,9,13),(1,9,48),(1,10,8),(1,10,24),(1,10,41),(1,10,42),(1,10,43),(1,11,15),(1,11,36),(1,12,35),(1,12,49),(1,13,0),(1,13,7),(1,13,27),(1,13,32),(1,13,44),(1,14,6),(1,14,45),(1,15,31),(1,15,43),(1,16,6),(1,16,12),(1,16,17),(1,16,23),(1,16,34),(1,17,0),(1,17,3),(1,17,17),(1,17,34),(1,18,6),(1,18,45),(1,19,8),(1,19,9),(1,19,14),(1,19,25),(1,19,26),(1,19,43),(1,19,48),(1,20,28),(1,21,0),(1,21,10),(1,21,41),(1,22,1),(1,22,4),(1,22,13),(1,22,36),(1,22,38),(1,22,47),(1,22,50),(1,23,2),(1,23,19),(1,24,7),(1,24,25),(1,24,26),(1,25,3),(1,25,16),(1,25,35),(1,25,48),(1,26,3),(1,26,48),(1,27,7),(1,27,24),(1,27,25),(1,27,26),(1,28,2),(1,28,19),(1,28,32),(1,28,49),(1,29,13),(1,29,38),(1,30,10),(1,30,15),(1,30,41),(1,31,11),(1,31,23),(1,31,28),(1,31,40),(1,32,9),(1,32,26),(1,32,48),(1,33,0),(1,33,6),(1,33,40),(1,34,0),(1,34,3),(1,34,17),(1,34,20),(1,34,34),(1,35,6),(1,35,12),(1,35,45),(1,36,9),(1,36,31),(1,36,42),(1,36,43),(1,37,45),(1,38,0),(1,38,27),(1,38,44),(1,39,21),(1,39,30),(1,39,35),(1,39,49),(1,40,2),(1,40,36),(1,40,45),(1,41,8),(1,41,24),(1,41,42),(1,42,13),(1,43,4),(1,43,14),(1,43,20),(1,43,30),(1,43,31),(1,43,37),(1,43,47),(1,44,25),(1,45,15),(1,45,28),(1,45,36),(1,46,15),(1,46,18),(1,46,19),(1,46,21),(1,46,30),(1,46,32),(1,47,10),(1,47,15),(1,48,6),(1,48,29),(1,48,45),(1,49,31),(1,50,0),(1,50,23),(1,50,40),(1,50,46),(34,1,12)]

set_option maxHeartbeats 6000000 in
private def pages17L0 : List ℕ :=
  [0xffff580001c00009fffd1000057fffc4000c200030fffff000088000000080fffff8000040000200000fffff8000040000200001000010000080000006a0fffd17ffffc00011ffff0fffcf7fffc3ffe8200030fffd3000198000000090fffdd7fffdc0001dfff31000077fff6400061fff58ffff1000198000000090ffff37ffff400029fff20fffe37fffc3ffdc200090ffffd0001980000000910000d7fff8400011fff00fffed7fffc3ffe82000310002d0001980000000810002380006bffffdfffb1000077fff24002a1fff88ffff1000198000000520fffe77ffff400025fff60fffdb7fffa4002a1fff890000f000198000000090fffe980002400025fff00ffff57fffa400061fff590000f000198000000090ffff37fff9400019fffe0fffe37fff43ffc4200030ffffd000198000000090ffff580001bffff9fffd100005800043fff41fffd0fffff000088000000080ffff580001bffffa00030ffffb7fffc3fff41fffd0fffff0000880000002a1000197ffff400026000a0fffdb7fffa3ffd61fff890000f000198000000080fffff80000c00001ffff0fffff8000040000200001000030000180000001a0fffdd80006bffffe00051000077fff23ffd61fff88ffff1000198000000091000017fffec0000dfffd0ffff37fffe3ffee200019000050000880000000910000b80001bffff9fffd0ffffb7fffc4000c1fffd0fffff000088000000090fffff7fffdc00029fffb0fffd17fffc3ffc420003100003000198000000090fffdd80004400019fff81000137fff43ffdc1fff70ffffd00019800000009,
   0xfffff80000c00001ffff0fffff800004000020000100003000018000000080fffff8000040000200000fffff800004000020000100001000008000000630fffe9800083ffffdfffc0ffff57fff23ffca1fffb90000f0001980000000910002380002c0001dfff31000078000a3fffa2000a8ffff10001980000000810002380006bffffdfffb1000077fff24002a1fff88ffff10001980000003a0ffff380007400019fffe10001d7fff43ffc41fffd0ffffd000198000000080fffff8000040000200000fffff800004000020000100001000008000000aa10000d8000740001a000210001d7fff44003c1fffd0ffffd000198000000080fffff80000c00001ffff0fffff800004000020000100003000018000000600fffff8000040000200000fffff8000040000200001000010000080000004b0fffff80002c0002a00050fffd1800043ffc41fffd100003000198000001380fffff80002c00029fffb10002f7fffc3ffc41fffd100003000198000001ba0ffff580001bffffa00030ffffb7fffc3fff41fffd0fffff0000880000000810000180000c00001ffff1000018000040000200001000030000180000000a100017800083ffffe00040ffff57fff2400361fffb90000f000198000000300fffff80003400001fffa0fffff8000040000200001000110000880000006a0ffff580001c00009fffd1000057fffc4000c200030fffff000088000000080fffff8000040000200000fffff8000040000200001000010000080000006a0fffd17ffffc00011ffff0fffcf7fffc3ffe8200030fffd300019800000009,
   0x1000197fffb40001e00020fffdb7fff63ffca1fffb90000f000198000000090fffdd800043fffea00080fffed7fff440024200090ffffd000198000000080fffff80000c00001ffff0fffff8000040000200001000030000180000007210002380006bffffdfffb1000077fff24002a1fff88ffff10001980000000810000180000c00001ffff1000018000040000200001000030000180000001210000180003400001fffa100001800004000020000100011000088000000080ffff580001bffffa00030ffffb7fffc3fff41fffd0fffff0000880000003210002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000080ffff580001c00009fffd1000057fffc4000c200030fffff0000880000001a10002f7ffffc0001200010fffcf7fffc40018200030fffd3000198000000080fffff80000c00001ffff0fffff8000040000200001000030000180000002a1000197ffff400026000a0fffdb7fffa3ffd61fff890000f0001980000000810000180000c00001ffff1000018000040000200001000030000180000001a100023800043fffe9fff80fffed7fff43ffdc200090ffffd0001980000000810000180000c0000200010fffff8000040000200001000030000180000007210000b80001c0000a00031000057fffc3fff4200030fffff000088000000080fffff80000c00001ffff0fffff800004000020000100003000018000000080fffff8000040000200000fffff800004000020000100001000008000000630fffe9800083ffffdfffc0ffff57fff23ffca1fffb90000f00019800000009,
   0x10002380002c0001e000d0ffff97fff63fffa2000a8ffff1000198000000080fffff80003400001fffa0fffff800004000020000100011000088000000100fffff8000040000200000fffff8000040000200001000010000080000009b1000237fff9bffffdfffb0ffff97fff24002a200078ffff1000198000000080fffff80000c00001ffff0fffff800004000020000100003000018000000100fffff8000040000200000fffff8000040000200001000010000080000005b0ffff37fff8400011fff010001380004400182000310002d000198000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000006210000180003400001fffa1000018000040000200001000110000880000000810000b80001c0000a00031000057fffc3fff4200030fffff000088000000300fffff8000040000200000fffff8000040000200001000010000080000027b1000178000240002600100ffff57fffa3fffa1fff590000f0001980000001010000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000002a0fffdd7fff9bffffe00050ffff97fff23ffd6200078ffff1000198000000080fffff8000040000200000fffff8000040000200001000010000080000006a0fffd180000c0001200010fffcf800043ffe81fffd0fffd3000198000000091000197fffb40001e00020fffdb7fff63ffca1fffb90000f000198000000090fffdd800043fffea00080fffed7fff440024200090ffffd000198000000080fffff80000c00001ffff0fffff80000400002000010000300001800000072,
   0x10000d80008400011fff01000137fffc3ffe81fffd10002d0001980000000810002380006bffffdfffb1000077fff24002a1fff88ffff1000198000000521000177fff83ffffe000410000b7fff2400362000490000f000198000000300fffff80003400001fffa0fffff800004000020000100011000088000000680fffff8000040000200000fffff800004000020000100001000008000003eb0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000080fffff80000c00001ffff0fffff8000040000200001000030000180000003a1000237fffdc0001dfff30ffff98000a3fffa1fff58ffff1000198000000301000237fffdc0001e000d1000077fff63fffa1fff58ffff10001980000003a10000d7fff940001a00020fffe37fff44003c200030ffffd0001980000000810000180000c00001ffff1000018000040000200001000030000180000006210000b80001c00009fffd0ffffb800043fff4200030fffff0000880000000810000b80001c0000a00031000057fffc3fff4200030fffff000088000000280fffff8000040000200000fffff800004000020000100001000008000002230fffdd80002c0001dfff30ffff97fff6400062000a8ffff1000198000000080fffff8000040000200000fffff800004000020000100001000008000000aa10002380002c0001e000d0ffff97fff63fffa2000a8ffff1000198000000080fffff80003400001fffa0fffff800004000020000100011000088000000100fffff8000040000200000fffff8000040000200001000010000080000009b,
   0xfffff80003400001fffa0fffff8000040000200001000110000880000002a10000d7fff940001a00020fffe37fff44003c200030ffffd000198000000080fffff80000c00001ffff0fffff8000040000200001000030000180000006210002380006bffffdfffb1000077fff24002a1fff88ffff1000198000000180fffff80003400001fffa0fffff8000040000200001000110000880000000a10000d80008400011fff01000137fffc3ffe81fffd10002d000198000000181000237fffdc0001e000d1000077fff63fffa1fff58ffff10001980000002a10002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000001010000180003400001fffa1000018000040000200001000110000880000000a10000d7fff8400011fff00fffed7fffc3ffe82000310002d00019800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000000a210002380002c0001e000d0ffff97fff63fffa2000a8ffff10001980000000810000180003400001fffa100001800004000020000100011000088000000100fffff8000040000200000fffff800004000020000100001000008000000bb0fffff80002c0002a00050fffd1800043ffc41fffd100003000198000000601000237fffdc0001e000d1000077fff63fffa1fff58ffff10001980000002a10000d80008400011fff01000137fffc3ffe81fffd10002d0001980000000810002380006bffffdfffb1000077fff24002a1fff88ffff1000198000000521000177fff83ffffe000410000b7fff2400362000490000f00019800000030,
   0xfffff8000040000200000fffff800004000020000100001000008000000531000237fff9bffffdfffb0ffff97fff24002a200078ffff1000198000000180fffff80003400001fffa0fffff800004000020000100011000088000000080fffff8000040000200000fffff8000040000200001000010000080000013310002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000100fffff80003400001fffa0fffff8000040000200001000110000880000000a10000d80008400011fff01000137fffc3ffe81fffd10002d000198000000181000017fffdc0002a00050fffd17fffc4003c2000310000300019800000022100017800083ffffe00040ffff57fff2400361fffb90000f0001980000000810000180000c00001ffff1000018000040000200001000030000180000006a10000d80008400011fff01000137fffc3ffe81fffd10002d000198000000180fffff7fffec0000e00030ffff37fffe40012200019000050000880000005210000d7fff8400011fff00fffed7fffc3ffe82000310002d000198000000081000237fff9bffffdfffb0ffff97fff24002a200078ffff1000198000000500fffff8000040000200000fffff800004000020000100001000008000003bb10002f7ffffc0001200010fffcf7fffc40018200030fffd3000198000000300fffff80003400001fffa0fffff8000040000200001000110000880000002a10000d7fff940001a00020fffe37fff44003c200030ffffd000198000000080fffff80000c00001ffff0fffff80000400002000010000300001800000062,
   0xffff380007400019fffe10001d7fff43ffc41fffd0ffffd0001980000002a10002380006bffffdfffb1000077fff24002a1fff88ffff10001980000002810000b80001c00009fffd0ffffb800043fff4200030fffff000088000000121000178000240002600100ffff57fffa3fffa1fff590000f000198000000200ffff380007400019fffe10001d7fff43ffc41fffd0ffffd0001980000002a10000d7fff8400011fff00fffed7fffc3ffe82000310002d000198000000180fffff7fffec0000e00030ffff37fffe400122000190000500008800000052100017800083ffffe00040ffff57fff2400361fffb90000f000198000000600fffdd80002c0001dfff30ffff97fff6400062000a8ffff10001980000006a0fffff80003400001fffa0fffff8000040000200001000110000880000000810000b80001c0000a00031000057fffc3fff4200030fffff000088000000300fffff8000040000200000fffff8000040000200001000010000080000026b0fffff80003400001fffa0fffff800004000020000100011000088000000080ffff580001bffffa00030ffffb7fffc3fff41fffd0fffff000088000000321000177fff83ffffe000410000b7fff2400362000490000f000198000000080fffff80000c00001ffff0fffff800004000020000100003000018000000680fffff8000040000200000fffff800004000020000100001000008000000531000237fff9bffffdfffb0ffff97fff24002a200078ffff1000198000000180fffff80003400001fffa0fffff80000400002000010001100008800000008,
   0x10000180003400001fffa1000018000040000200001000110000880000000a0fffff80002c00029fffb10002f7fffc3ffc41fffd100003000198000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000007a0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000100fffdd7fff9bffffe00050ffff97fff23ffd6200078ffff10001980000003a1000017fffdc0002a00050fffd17fffc4003c20003100003000198000000200fffdd80002c0001dfff30ffff97fff6400062000a8ffff10001980000002a1000017fffdc0002a00050fffd17fffc4003c200031000030001980000001010000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000002a0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000300fffff80003400001fffa0fffff8000040000200001000110000880000003a0fffff80002c0002a00050fffd1800043ffc41fffd1000030001980000006010000d8000740001a000210001d7fff44003c1fffd0ffffd0001980000002a10000d80008400011fff01000137fffc3ffe81fffd10002d0001980000001810002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000a210000180002c00029fffb0fffd1800044003c1fffd100003000198000000600ffff380007400019fffe10001d7fff43ffc41fffd0ffffd0001980000002a10002380006bffffdfffb1000077fff24002a1fff88ffff10001980000002810000b80001c00009fffd0ffffb800043fff4200030fffff00008800000012,
   0xfffdd7fff9bffffe00050ffff97fff23ffd6200078ffff10001980000001a1000237fffdc0001e000d1000077fff63fffa1fff58ffff10001980000000810000180003400001fffa100001800004000020000100011000088000000120fffdd80002c0001dfff30ffff97fff6400062000a8ffff10001980000000810002380006bffffdfffb1000077fff24002a1fff88ffff100019800000032100017800083ffffe00040ffff57fff2400361fffb90000f0001980000003010000180003400001fffa1000018000040000200001000110000880000006a1000237fffdc0001e000d1000077fff63fffa1fff58ffff1000198000000080fffff80003400001fffa0fffff800004000020000100011000088000000121000237fffdc0001e000d1000077fff63fffa1fff58ffff10001980000000810000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000120fffff80002c00029fffb10002f7fffc3ffc41fffd1000030001980000001010002380006bffffdfffb1000077fff24002a1fff88ffff10001980000007a100017800083ffffe00040ffff57fff2400361fffb90000f0001980000002810000b80001c00009fffd0ffffb800043fff4200030fffff0000880000006a10002380006bffffdfffb1000077fff24002a1fff88ffff10001980000001810000180003400001fffa1000018000040000200001000110000880000000a0fffff80002c00029fffb10002f7fffc3ffc41fffd100003000198000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000007a,
   0x10000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000000a10002380002c0001dfff31000078000a3fffa2000a8ffff1000198000000080fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000001210000d7fff8400011fff00fffed7fffc3ffe82000310002d0001980000000810000d7ffff40002a000e0fffe37fffc40024200090ffffd0001980000000a0fffff80002c0002a00050fffd1800043ffc41fffd1000030001980000006010002380002c0001e000d0ffff97fff63fffa2000a8ffff10001980000002a10000180002c00029fffb0fffd1800044003c1fffd100003000198000000600fffdd80002c0001dfff30ffff97fff6400062000a8ffff10001980000002a1000177fff83ffffe000410000b7fff2400362000490000f0001980000003010000180003400001fffa100001800004000020000100011000088000000680fffff8000040000200000fffff800004000020000100001000008000004bb0fffe97fffe400025fff010000b7fffa400062000a90000f000198000000100fffff7fffec0000e00030ffff37fffe4001220001900005000088000000280fffff8000040000200000fffff8000040000200001000010000080000010b10002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000100fffdd7fff9bffffe00050ffff97fff23ffd6200078ffff10001980000001a1000237fffdc0001e000d1000077fff63fffa1fff58ffff10001980000000810000180003400001fffa10000180000400002000010001100008800000012,
   0xfffff7fffec0000e00030ffff37fffe40012200019000050000880000000a0fffcf80002c00001fffb0fffcf8000040000200001000330001980000000810002f80000c0001200011000317fffc400181fffd0fffd30001980000000a0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000003010000180003400001fffa1000018000040000200001000110000880000003a10000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000080ffff580001bffffa00030ffffb7fffc3fff41fffd0fffff0000880000003210000d7fff8400011fff00fffed7fffc3ffe82000310002d0001980000001810002380002c0001e000d0ffff97fff63fffa2000a8ffff1000198000000280fffff8000040000200000fffff800004000020000100001000008000002431000237fff9bffffdfffb0ffff97fff24002a200078ffff10001980000001810000180003400001fffa100001800004000020000100011000088000000080fffff8000040000200000fffff8000040000200001000010000080000014310002f7ffffc0001200010fffcf7fffc40018200030fffd30001980000003010000180003400001fffa1000018000040000200001000110000880000002a10002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000001010000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000000a10002380002c0001dfff31000078000a3fffa2000a8ffff1000198000000080fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800000012,
   0xffff380008400011fff00fffed80004400181fffd10002d0001980000000810002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000220fffff80002c00029fffb10002f7fffc3ffc41fffd100003000198000000081000178000240002600100ffff57fffa3fffa1fff590000f0001980000000a10002f7ffffc0001200010fffcf7fffc40018200030fffd3000198000000100fffdd7fff9bffffe00050ffff97fff23ffd6200078ffff10001980000002a0ffff580001c00009fffd1000057fffc4000c200030fffff000088000000080ffff580001bffffa00030ffffb7fffc3fff41fffd0fffff0000880000000a0fffe97fffe400025fff010000b7fffa400062000a90000f000198000000081000017fffdc0002a00050fffd17fffc4003c200031000030001980000000a0ffff37fff8400011fff010001380004400182000310002d0001980000000810002380006bffffdfffb1000077fff24002a1fff88ffff10001980000003210000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000000a0fffcf80002c00001fffb0fffcf8000040000200001000330001980000000810002f80000c0001200011000317fffc400181fffd0fffd30001980000000a]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def codes17L0 (i : ℕ) : ℕ :=
  if i == 1 then 0xa0e00000300000000004a00100200320000240009030000000000480004020020000128000f0300000000a717001102000000007a003000023d031500770019000009000000001100022603040021000100004800001c001100027c0300000e002000001775000045530000000000200333000002000000002400040000000032030b000002007500000e6010000000000003110000020000100030000009020717000021000300260004000100000f0215a000000e0003000b0000000a00000002004800002400030033030900342100000000000011c000040102030000000e0000000000003000000000020300000b20000000000000113d0048190200206000007e000702000400000e000000003253000000003302001000000fbe000000001100009e000002000a0000099c000002000000000e03480f281100000000000002000000000a031700673000000000bc00020000000021039a092e110000000032000100040000001500000200004800003400b9000000000007000002000020000043003d0000090000000000020000005e000b0051000b8c0000940000320000035a000f006000347e000024000030000003b60009005300330000000e00002000000305000400300000000007200a004c0200000000030011000000001533191c00020000000003001100000000003201006902000000000300000302000000002111000b000000000000000302000009000e30004800001572000000030200002600041100170000070000000f000010030000000000000292000b000e098c000003000000000000020000016011200500040300000000000002b40033532400690002000000030e1900000900b20010000b000200000003240100000f003200040033000200001c03210a000015002000000e0000151900000000000320020000110038000007010b00000000038a020000110021000000b03400000000031c0200003000000009000200ae000033000000030000010000000002003051040b002c000300008c00000f0002002a00100e002c000300000a00240700100000000000690100020f0003001715000432000000004c0a0002110003000e0000002000000000002800020900033400030000020100001c00000072002600040003000002ac0000aa0e000000000c000b00030000021900000907000000003d00000124003403000000000060000402002000070e000f0300000000a75300100200320000800009030000000000640030020000000000001100027c0304000e0032000048000069003000020003070024002000000900004c001100020003100021000100000f1500000ea404000000000003110000020075000045480000000000000311000002000000002117000000000020030b000002000004001100000f02000000008c000300a20010000a00000902076000002400030033000000010000000207a000000e0003000b032e000b320000000000001100004a19020309003320000000000000696d00100102030f00000e000000000000302600040a0200001100009e00000200190000099c000000003000006b001502000100000e00000000204800001c000702000400004500000002000000000a039a09671100000000320002000000000e030000008c00000000000002000000004503600f0030000000002000190000090000000000020000202e000b000100100f000007000002000098280033000a00046900001500000200003200001c004800001c00000e0000110000033d00000096000b4300009400002000000326000400000034720000210000300000030000090011000000000032017e58020000000003003000000000070b00000502000000000300110000000007200a8c000200000000030000030200000f00101100480000154e000000030200002600042e000b000000000000000302000009000e300033000007000000003d00000300000000000002000000483020260004030000000000000292000b900e0943000003000000000000020000010011008e000200008c03240000000f000500040033000200007e030e0a00000900200010000b000200000003450100000700320000210000000a3300000000038a02000030000e0000074c00000000000332020000110024000015010b00000000032002000011000000000002002600040e002c000300001900000900020011000045000000030000010000000002003000000b00150003000043000e0000040000000000880a00020900030045070010200000000013010002110003002407007e3200000000005100020f000304000300000286000009240000690028003300030000020100000f0000004c0084001000030000020a0000820e000000002e00000080000903000000007217003002000000012100340300000000003d001102000000070e000003000000000048000402002000007e0011000200031000240020000053000000001100027c0300000e003200000f00007a003000020503040077000a0000090000002148000000000032030b000002007500000e17100000000020033300000200150000244a0400000000000311000002000072000100000002074800000e0003000b000000110000000200170000430003002600040030000009021500000021000300000300003320000000000000306f00600002030f000b32000000000000110500040a020309003424000000000000116d0010010200324a00006b001502001000002400000000204800002e0000020004000009690000000030000028003302000100000f4c00000200000000450300000030000000001500020000000021034809001100000000200002000000000e03170067110000000000006400000f000007000002000032620033000a0004090000000000020000605e000b0001001000000007000002000020000034002800330000004c000020000003260004005c00000000000e00001100000300000f002e000b1c0000240000320000035a001000110000000007341943260200000000030011000000000020010058020000000003003000000000150b551c3d020000000003000003020000090004300053000007000000000302000000001011003300000700000000030200000f002451000b0000004e00000926000403000000000000022800334c240f000000030000000000000200000a4a303200001003000000000000022e000b480e000b000200001c0345010000150020000000340002000043032140000007003d0000003b0002000000030e190000090026000438000007010b000000000336020000110024000000003400000000032002000030000e0000070a33000000000332020000110000000f000200302e000b002c000300000a0000000002002a28100e00150003000019000009000200260004240000000300000100210700002000000000001e0002110003000e00001c00000000000019000209000300171500040000000000130100021100031000030000020000000f0e000000000c000b00030000020a000009070000000005000400030000020100000000000000000000 else
  if i == 34 then 0xc2040a000002c800004a0b03000000000032ce09000002150000483303000000000020100f000002000000cc2e030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c21001000002000000603303000000000020050f000002c80000530b030000000000320409000002c800008cca030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202609000002c800004334030000000000c20401000002000000c6c4030000000000c23d00000002150000480b03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  0

private def pick17L0 (_r : V) (i j k : ℕ) : Rule :=
  let key := j*51+k
  let n := Nat.mod (Nat.shiftRight (codes17L0 i) (Nat.mul 8 key)) 256
  selectRule pages17L0 n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 130000000 in
private theorem pass17L0 : ∀ r ∈ [(0,0,0)],
    layer 17 17 3 1 51 pick17L0 survivors17L0 r = true := by
  rw [List.forall_mem_cons]
  constructor
  · rw [layer,List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    interval_cases j <;> decide +kernel
  · simp

private theorem level17L0 {s : ℤ} {v w : V} (h : Case 17 s v w) :
    reduceV 51 w ∈ survivors17L0 := by
  exact refineLevel h 17 3 1 51 (by decide +kernel) pick17L0 survivors17L0
    [(0,0,0)] (by simp [reduceV]) pass17L0

set_option maxHeartbeats 3000000 in
private def survivors17L1 : List V := [(1,0,0),(1,0,51),(1,0,102),(1,51,0),(1,51,51),(1,51,102),(1,102,0),(1,102,51),(1,102,102),(1,0,1),(1,0,105),(1,0,71),(1,0,88),(1,0,44),(1,2,133),(1,104,82),(1,54,80),(1,56,83),(1,107,32),(1,6,36),(1,6,138),(1,57,87),(1,108,87),(1,8,30),(1,110,132),(1,9,54),(1,9,105),(1,60,3),(1,111,3),(1,9,48),(1,60,99),(1,111,150),(1,61,8),(1,62,138),(1,63,35),(1,12,49),(1,115,0),(1,64,58),(1,115,7),(1,13,32),(1,64,32),(1,115,134),(1,15,31),(1,118,12),(1,16,125),(1,67,23),(1,17,3),(1,18,6),(1,69,6),(1,120,57),(1,120,108),(1,69,147),(1,120,96),(1,70,9),(1,19,14),(1,70,116),(1,70,43),(1,121,145),(1,19,48),(1,22,55),(1,124,106),(1,73,138),(1,24,58),(1,25,16),(1,25,35),(1,25,137),(1,127,86),(1,129,58),(1,27,24),(1,78,75),(1,28,2),(1,79,53),(1,79,70),(1,130,19),(1,82,11),(1,133,62),(1,83,9),(1,134,48),(1,33,57),(1,33,108),(1,84,6),(1,135,6),(1,34,71),(1,36,60),(1,138,111),(1,36,133),(1,138,31),(1,138,42),(1,39,21),(1,90,72),(1,90,123),(1,141,21),(1,39,132),(1,90,30),(1,141,81),(1,90,35),(1,141,137),(1,141,49),(1,43,116),(1,94,14),(1,145,65),(1,43,132),(1,145,30),(1,43,98),(1,96,66),(1,147,15),(1,45,87),(1,96,87),(1,147,36),(1,147,138),(1,99,80),(1,49,82),(1,151,133),(136,1,12)]

set_option maxHeartbeats 6000000 in
private def pages17L1 : List ℕ :=
  [0x10003780014bfffbdffe10fffd57ffde4008a1ffec8fffcd0004c8000000091000377fff0c0005e00290fffd57ffe63ff9a1ffe68fffcd0004c8000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd000048000000620fffc980007400071fff21000897fff03ff581fff40fffd90004c8000000080fffff8000040000200000fffff8000040000200001000010000080000034a0fffc97fff9400071fff20fff777fff03ff582000c0fffd90004c8000000090fffa57fffe400065ffe00fff9f7ffea400661ffe69000330004c8000000090fff837ffffc00049ffe10ffff37ffdc3fff4200210ffff70004c8000000101000078000140000200020ffff98000040000200001000090000480000010a0fffc97ffe9400031ffce1000297fff4400181fff10fff790004c80000000810000180000c0000200010fffff800004000020000100003000018000001720fff8380000c00049ffe110000d7ffdc3fff41ffdf0ffff70004c8000000090fffc980017400031ffce0fffd77fff4400182000f0fff790004c80000000910002f7ffffc0001200010fffcf7fffc40018200030fffd3000198000000100ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000002a10001d80012c00059ffcb10000d800083fff4200180fff970004c80000000810002f7ffffc0001200010fffcf7fffc40018200030fffd30001980000005a10000780000bffffdffff0ffffb7fffe3fffa200018ffffd0000480000000910001d7ffedc00059ffcb0ffff3800083fff41ffe80fff970004c800000009,
   0xfffe37ffe5c00009ffdb10000d7ffe0400841fffa0fff970004c8000000090fffff80003400001fffa0fffff800004000020000100011000088000000081000058000140000600021000017fffe400061fffe900003000048000000121000058000140000600021000017fffe400061fffe900003000048000000100ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000001a0fffa5800103fffbe00040fff9f7ffde3ff6a1ffef9000330004c80000000910002980015bfffbdffe30fffcb7ffde400961ffef8fffcd0004c8000000091000138000bc00071ffd70fffad80010400781ffe81000270004c80000001010000780000c0000600011000057fffe400061fffe8ffffd000048000000aa0fffff7fffec0000e00030ffff37fffe400122000190000500008800000008100005800013ffffdfffe0fffff7fffe3fffa20001900003000048000000120fff997fff6400051ffec0fffa77ffe03ff88200180fffd90004c8000000090fffff80003400001fffa0fffff800004000020000100011000088000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd0000480000001a0ffffb80001400005fffe1000017fffe3fffa1fffe900003000048000000090fff9b8000e3fffbe00080fffa17ffde3ff761ffec9000330004c80000000910003780014bfffbdffe10fffd57ffde4008a1ffec8fffcd0004c8000000091000377fff0c0005e00290fffd57ffe63ff9a1ffe68fffcd0004c8000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd00004800000062,
   0x10000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000001400ffffb800013ffffe00020fffff7fffe4000620001900003000048000000ab0fffed7fff4c00071ffd70fffad7fff03ff88200181000270004c8000000090ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000000810000180000c0000200010fffff800004000020000100003000018000000120fff8d8000ec00031ffdd0fff937fff4400181fff11000870004c8000000180ffffb800013ffffe00020fffff7fffe4000620001900003000048000000fa10005b80002400065ffe00fff9f800163ff9a200199000330004c8000000100ffff980000bffffe00010ffffb7fffe40006200018ffffd0000480000018a0fffc98000fc0005dffd710002b7ffe640066200198fffcd0004c8000000080fffff8000040000200000fffff8000040000200001000010000080000037a100005800013ffffdfffe0fffff7fffe3fffa20001900003000048000000080fffff8000040000200000fffff8000040000200001000010000080000001a0fffc97fff0c0005dffd70fffd57ffe6400661ffe68fffcd0004c8000000090fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c8000000081000058000140000600021000017fffe400061fffe9000030000480000002a0fffe37ffe5c00009ffdb10000d7ffe0400841fffa0fff970004c8000000090fffff80003400001fffa0fffff800004000020000100011000088000000081000058000140000600021000017fffe400061fffe90000300004800000012,
   0xfffc980014c00045ffe110002b7ffde4008a200138fffcd0004c8000000080fffff8000040000200000fffff800004000020000100001000008000002fa1000738000ec0003200230fff937fff43ffe81fff11000870004c800000018100005800013ffffdfffe0fffff7fffe3fffa20001900003000048000000fa10001d8001ac0000a00250ffff37ffe03ff7c200060fff970004c8000000080fffff80000c00001ffff0fffff8000040000200001000030000180000007a0fffd780015bfffbe001d0fffcb7ffde3ff6a1ffef8fffcd0004c8000000080fffff80000c00001ffff0fffff8000040000200001000030000180000002210000780000c0000600011000057fffe400061fffe8ffffd000048000000080fffff80000c00001ffff0fffff800004000020000100003000018000000120fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c80000000810000180000c0000200010fffff8000040000200001000030000180000007a10000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000280ffff980001400001fffe0ffff9800004000020000100009000048000000480ffffb800013ffffe00020fffff7fffe4000620001900003000048000000330fffd180003c00001fff90fffd18000040000200001000330001980000004810000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000001400ffffb800013ffffe00020fffff7fffe4000620001900003000048000000ab0fffed7fff4c00071ffd70fffad7fff03ff88200181000270004c800000009,
   0x10000d80008400011fff01000137fffc3ffe81fffd10002d000198000000180ffffb800013ffffe00020fffff7fffe4000620001900003000048000000a00fffff8000040000200000fffff800004000020000100001000008000002eb10000d8000840001200100fffed800043ffe81fffd10002d000198000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd000048000000320fff8d80011bffff1ffe30fff937ffec3ffb81fff71000870004c8000000300fffff80001c0000e000310000d7fffe400121fffe9000050000880000014a0fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c80000001810000d8000840001200100fffed800043ffe81fffd10002d000198000000520fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c80000002010000d8000840001200100fffed800043ffe81fffd10002d0001980000002a0fff6980004400009fff80fff997ffe03fff41ffe81000690004c8000000091000977fffcbffff5fff90fffd57ffd63ffee1ffe090002d0004c8000000091000017fffdc0002a00050fffd17fffc4003c2000310000300019800000008100005800013ffffdfffe0fffff7fffe3fffa200019000030000480000002a0fffd78000bc0006dffd110002b7ffee3ffb21ffe390002d0004c8000000090fffc980014c00045ffe110002b7ffde4008a200138fffcd0004c8000000080fffff8000040000200000fffff800004000020000100001000008000002fa1000738000ec0003200230fff937fff43ffe81fff11000870004c800000018,
   0x10000180000c00001ffff100001800004000020000100003000018000000520fffa580010400045fffc1000617ffde40096200109000330004c8000000481000017fffdc0002a00050fffd17fffc4003c20003100003000198000000a00fffff80000c00001ffff0fffff80000400002000010000300001800000f4b100017800083ffffe00040ffff57fff2400361fffb90000f00019800000018100005800013ffffdfffe0fffff7fffe3fffa200019000030000480000006a0fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c800000068100017800083ffffe00040ffff57fff2400361fffb90000f0001980000014210007380011bffff2001d0fff937ffec400481fff71000870004c800000018100005800013ffffdfffe0fffff7fffe3fffa200019000030000480000014a1000678000a40005200141000597ffe0400781ffe80fffd90004c8000000180ffff380008400011fff00fffed80004400181fffd10002d000198000000520ffff380008400011fff00fffed80004400181fffd10002d0001980000000810000780000c0000600011000057fffe400061fffe8ffffd000048000000320fff8d80011bffff1ffe30fff937ffec3ffb81fff71000870004c8000000180ffffb800013ffffe00020fffff7fffe40006200019000030000480000014a10000d80008400011fff01000137fffc3ffe81fffd10002d000198000000180ffffb800013ffffe00020fffff7fffe4000620001900003000048000000a00fffff8000040000200000fffff800004000020000100001000008000002eb,
   0xfffff8000040000200000fffff800004000020000100001000008000000bb1000058000a400075ffd81000617fff64007e200168fffd30004c80000001810002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000009a10002f80000c00011ffff0fffcf80004400181fffd0fffd300019800000008100005800013ffffdfffe0fffff7fffe3fffa200019000030000480000000a10002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000100ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000001a0fff8d80011bffff1ffe30fff937ffec3ffb81fff71000870004c8000001b80fffe380012c0005a003510000d800084000c200180fff970004c80000014a0fff8d80011bffff1ffe30fff937ffec3ffb81fff71000870004c8000000580fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c80000014a10007380011bffff2001d0fff937ffec400481fff71000870004c80000005810008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c80000014a10007380011bffff2001d0fff937ffec400481fff71000870004c8000001b810001d80012c00059ffcb10000d800083fff4200180fff970004c80000014a1000978000440000a00080fff997ffe04000c1ffe81000690004c80000000810000180000c00001ffff100001800004000020000100003000018000000520fffa580010400045fffc1000617ffde40096200109000330004c8000000481000017fffdc0002a00050fffd17fffc4003c20003100003000198000000a0,
   0xfffff7fffec0000e00030ffff37fffe4001220001900005000088000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000001a0fffc980007400072000e0fff77800103ff581fff40fffd90004c80000002810002f80000c0001200011000317fffc400181fffd0fffd30001980000007210008b7fff53ffff6000210002f7ffd63ffb21ffe38fffd30004c8000000090ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd000048000000080fffff8000040000200000fffff8000040000200001000010000080000000a0fffd780015bfffbe001d0fffcb7ffde3ff6a1ffef8fffcd0004c800000018100005800013ffffdfffe0fffff7fffe3fffa200019000030000480000002210000180003400001fffa1000018000040000200001000110000880000000810000780000c0000600011000057fffe400061fffe8ffffd000048000000180fffff8000040000200000fffff800004000020000100001000008000000231000978000440000a00080fff997ffe04000c1ffe81000690004c80000001810000180003400001fffa1000018000040000200001000110000880000002a1000237fff9bffffdfffb0ffff97fff24002a200078ffff1000198000000080ffffb800013ffffdfffe100001800024000620001900003000048000000100fffff8000040000200000fffff800004000020000100001000008000000bb1000058000a400075ffd81000617fff64007e200168fffd30004c80000001810002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000009a,
   0xfffe38001ac00009ffdb0ffff37ffe040084200060fff970004c8000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000007a1000298000bc0006e002f10002b7ffee4004e1ffe390002d0004c8000000700fffc97ffeec00055ffdd0fffcb7ffe23ff822001690002d0004c80000007a10008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c8000000101000078000140000200020ffff98000040000200001000090000480000005a0fffc97ffeec00055ffdd0fffcb7ffe23ff822001690002d0004c8000000080fffff8000040000200000fffff8000040000200001000010000080000003a10008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c80000003810002f80003c0000200070fffd18000040000200001000330001980000005a0fff757fff53ffff5fffe10002f7ffd64004e1ffe38fffd30004c80000000810000180000c00001ffff1000018000040000200001000030000180000005a0ffff980001400001fffe0ffff9800004000020000100009000048000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd0000480000000a10005b800103fffbdfffc0fff9f7ffde400961ffef9000330004c80000000810000180000c00001ffff100001800004000020000100003000018000000aa0fffff7fffec0000e00030ffff37fffe4001220001900005000088000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000001a0fffc980007400072000e0fff77800103ff581fff40fffd90004c800000028,
   0xfffff8000040000200000fffff800004000020000100001000008000003fa10003780014c00046001f10002b7ffde3ff76200138fffcd0004c80000000810000180000c00001ffff100001800004000020000100003000018000000400fffff8000040000200000fffff8000040000200001000010000080000033b0fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c8000000100ffff980001400001fffe0ffff98000040000200001000090000480000005a0fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c8000000380fffd180003c00001fff90fffd18000040000200001000330001980000005a0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000100ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000003a0fffc980007400071fff21000897fff03ff581fff40fffd90004c8000000080fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000320fffa580002400065ffe01000617ffea40066200199000330004c8000000700fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000c810000580001400005fffe0fffff80002400061fffe900003000048000005781000058000140000600021000017fffe400061fffe900003000048000002340fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c8000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000007a1000298000bc0006e002f10002b7ffee4004e1ffe390002d0004c800000070,
   0xfffd780015bfffbe001d0fffcb7ffde3ff6a1ffef8fffcd0004c8000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd000048000000120fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c8000000080fffff8000040000200000fffff800004000020000100001000008000000ca1000137fff4c0007200290fffad7fff040078200181000270004c8000000780fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c8000001ea10000180003400001fffa100001800004000020000100011000088000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd0000480000001a10001d80012c00059ffcb10000d800083fff4200180fff970004c8000000300fffff7fffec0000e00030ffff37fffe4001220001900005000088000001ba10002380006bffffdfffb1000077fff24002a1fff88ffff10001980000000810000580001400005fffe0fffff80002400061fffe900003000048000000120fffa580002400065ffe01000617ffea40066200199000330004c8000000080ffff980001400001fffe0ffff9800004000020000100009000048000001200ffffb800013ffffe00020fffff7fffe4000620001900003000048000000eb10009780003bffff5fff910002b7ffd63ffee2001f90002d0004c8000000080fffff8000040000200000fffff800004000020000100001000008000003fa10003780014c00046001f10002b7ffde3ff76200138fffcd0004c80000000810000180000c00001ffff10000180000400002000010000300001800000040,
   0xfffd780017bfffce00170fffd57ffda400a22000d90002d0004c8000001c80fffe780001400025fff61000257fffa4002a2000790000f000198000005b00ffff980001400001fffe0ffff980000400002000010000900004800002c8b0fffc980014bfffbe001f0fffd57ffde3ff761ffec8fffcd0004c8000000180fffff80003400001fffa0fffff800004000020000100011000088000000220fff6980003bffff6000710002b7ffd6400122001f90002d0004c8000000080fffff80000c00001ffff0fffff800004000020000100003000018000000500fffff8000040000200000fffff800004000020000100001000008000003ab10000d7fff8400011fff00fffed7fffc3ffe82000310002d000198000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd000048000000520fffc980007400071fff21000897fff03ff581fff40fffd90004c80000002810002f7ffffc0001200010fffcf7fffc40018200030fffd3000198000001520fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c8000000080fffff8000040000200000fffff8000040000200001000010000080000001a1000658000e3fffbdfff80fffa17ffde4008a1ffec9000330004c8000000100ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000007a0fffd780015bfffbe001d0fffcb7ffde3ff6a1ffef8fffcd0004c8000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd000048000000120fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c800000008,
   0xfffe78000540001dfffe1000257fff6400362000490000f000198000000680ffff980001400001fffe0ffff98000040000200001000090000480000032010000180000c00001ffff100001800004000020000100003000018000002dc0fffc980007400072000e0fff77800103ff581fff40fffd90004c8000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd0000480000003a0ffff37fff8400011fff010001380004400182000310002d000198000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd000048000000300fffff8000040000200000fffff800004000020000100001000008000000ab10000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000080ffffb800013ffffe00020fffff7fffe4000620001900003000048000000100fffff8000040000200000fffff8000040000200001000010000080000007b10000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000000810000780000c0000600011000057fffe400061fffe8ffffd000048000000180fffff8000040000200000fffff8000040000200001000010000080000006310005b8001040004600041000617ffde3ff6a200109000330004c8000000080fffff8000040000200000fffff8000040000200001000010000080000046a0fffd780017bfffce00170fffd57ffda400a22000d90002d0004c8000001c80fffe780001400025fff61000257fffa4002a2000790000f000198000005b00ffff980001400001fffe0ffff980000400002000010000900004800002c8b,
   0x1000057fff6400075ffd80fff9f7fff64007e1ffe98fffd30004c80000000910007380011bffff2001d0fff937ffec400481fff71000870004c80000003010000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000014a0fff8d8000ec00031ffdd0fff937fff4400181fff11000870004c80000004810000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000004aa1000378001740003200320fffd77fff43ffe82000f0fff790004c8000000080fffff80000c00001ffff0fffff800004000020000100003000018000001721000058000140000600021000017fffe400061fffe900003000048000000080fffff80000c00001ffff0fffff8000040000200001000030000180000001a0fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c8000000180fffff7fffec0000e00030ffff37fffe4001220001900005000088000000a20fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c8000000100fffff7fffec0000e00030ffff37fffe40012200019000050000880000002a10007d80000c0004a001f10000d7ffdc4000c1ffdf0ffff70004c8000000080fffff80000c00001ffff0fffff8000040000200001000030000180000010a0fffd780017bfffce00170fffd57ffda400a22000d90002d0004c8000000200fffe78000540001dfffe1000257fff6400362000490000f000198000000680ffff980001400001fffe0ffff98000040000200001000090000480000032010000180000c00001ffff100001800004000020000100003000018000002dc,
   0x1000738000ec0003200230fff937fff43ffe81fff11000870004c8000001380fffe97fffe400025fff010000b7fffa400062000a90000f000198000004aa10005b800103fffbdfffc0fff9f7ffde400961ffef9000330004c800000008100005800013ffffdfffe0fffff7fffe3fffa200019000030000480000003a10005b800103fffbdfffc0fff9f7ffde400961ffef9000330004c8000000100fffff80003400001fffa0fffff8000040000200001000110000880000003a0fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c8000000080fffff80000c00001ffff0fffff800004000020000100003000018000000580fffff8000040000200000fffff800004000020000100001000008000000930fffd77fff4c0006dffd10fffd57ffee3ffb22001c90002d0004c8000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000005210001d80012c00059ffcb10000d800083fff4200180fff970004c8000000180ffffb800013ffffe00020fffff7fffe4000620001900003000048000001b80fffff8000040000200000fffff80000400002000010000100000800000c6310008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c8000000080fffff8000040000200000fffff800004000020000100001000008000000ea1000057fff6400075ffd80fff9f7fff64007e1ffe98fffd30004c80000000910007380011bffff2001d0fff937ffec400481fff71000870004c80000003010000180001c0000dfffd10000d7fffe3ffee1fffe9000050000880000014a,
   0xfffc97ffeec00055ffdd0fffcb7ffe23ff822001690002d0004c8000000180fffff7fffec0000e00030ffff37fffe4001220001900005000088000000e21000978000440000a00080fff997ffe04000c1ffe81000690004c8000000180fffff80003400001fffa0fffff8000040000200001000110000880000002a1000978000440000a00080fff997ffe04000c1ffe81000690004c800000018100005800013ffffdfffe0fffff7fffe3fffa20001900003000048000000520fffc980014bfffbe001f0fffd57ffde3ff761ffec8fffcd0004c8000000080ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000002210001d80012c00059ffcb10000d800083fff4200180fff970004c8000000780ffff980001400001fffe0ffff9800004000020000100009000048000007380ffffb800013ffffe00020fffff7fffe4000620001900003000048000004d310008b7ffff3fffcdffea0fffd17ffda3ffee2001f8fffd30004c8000000080fffff8000040000200000fffff8000040000200001000010000080000012a1000137fff4c0007200290fffad7fff040078200181000270004c8000000780fffe97fffe400025fff010000b7fffa400062000a90000f000198000001e80fffff8000040000200000fffff800004000020000100001000008000041731000738000ec0003200230fff937fff43ffe81fff11000870004c8000001380fffe97fffe400025fff010000b7fffa400062000a90000f000198000004aa10005b800103fffbdfffc0fff9f7ffde400961ffef9000330004c800000008,
   0x10008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c8000000fa1000138000bc00071ffd70fffad80010400781ffe81000270004c8000000080fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000001a0fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c8000000181000017fffdc0002a00050fffd17fffc4003c20003100003000198000000421000017fffdc0002a00050fffd17fffc4003c20003100003000198000000100ffff980000c00005ffff1000057fffe3fffa1fffe8ffffd0000480000007a10002980002400079ffcc0ffff98000c4000c1ffdf1000090004c8000000e01000377ffeec0005600230fffcb7ffe24007e2001690002d0004c8000000ca10002980002400079ffcc0ffff98000c4000c1ffdf1000090004c8000001c80fffe780001400025fff61000257fffa4002a2000790000f000198000005500fffff7fffec0000e00030ffff37fffe400122000190000500008800000edb0fffc980014bfffbe001f0fffd57ffde3ff761ffec8fffcd0004c8000000080fffff80000c00001ffff0fffff8000040000200001000030000180000004210000180003400001fffa100001800004000020000100011000088000000081000058000140000600021000017fffe400061fffe900003000048000000120fffc97ffeec00055ffdd0fffcb7ffe23ff822001690002d0004c8000000180fffff7fffec0000e00030ffff37fffe4001220001900005000088000000e21000978000440000a00080fff997ffe04000c1ffe81000690004c800000018,
   0xfffff80003400001fffa0fffff800004000020000100011000088000000ca0fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c8000000280fffcf80002c00001fffb0fffcf8000040000200001000330001980000005a10008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c80000002810003180002c0000200050fffcf8000040000200001000330001980000005a0fffa580010400045fffc1000617ffde40096200109000330004c8000002481000017fffdc0002a00050fffd17fffc4003c200031000030001980000090810000180003400001fffa10000180000400002000010001100008800001e931000138000bc00071ffd70fffad80010400781ffe81000270004c8000005380fff697fffc400009fff81000677ffe03fff4200181000690004c8000005401000058000140000600021000017fffe400061fffe9000030000480000248b0fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c80000000810002f7ffffc0001200010fffcf7fffc40018200030fffd30001980000001a0fff8d8000ec00031ffdd0fff937fff4400181fff11000870004c8000000580fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c8000000fa1000738000ec0003200230fff937fff43ffe81fff11000870004c80000005810008b8000b3ffff600020fffd17ffd63ffb22001c8fffd30004c8000000fa1000138000bc00071ffd70fffad80010400781ffe81000270004c8000000080fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000001a,
   0xfffff8000040000200000fffff800004000020000100001000008000001cb1000138000bc00071ffd70fffad80010400781ffe81000270004c80000008810002380002c0001dfff31000078000a3fffa2000a8ffff10001980000018010002380002c0001e000d0ffff97fff63fffa2000a8ffff1000198000001c01000058000140000600021000017fffe400061fffe900003000048000003bc0fffc980007400071fff21000897fff03ff581fff40fffd90004c80000000810002380006bffffdfffb1000077fff24002a1fff88ffff1000198000000aa0fffc980007400072000e0fff77800103ff581fff40fffd90004c800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000000721000137fff4c00071ffd71000538001040078200181000270004c80000000810002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000003a0fff998000a400051ffec1000597ffe03ff881ffe80fffd90004c80000001810002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000001420fffe38001ac00009ffdb0ffff37ffe040084200060fff970004c80000000810002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000002a0fffd780017bfffce00170fffd57ffda400a22000d90002d0004c8000000180fffff80003400001fffa0fffff800004000020000100011000088000000ca0fff758000b3ffff5fffe0fffd17ffd64004e2001c8fffd30004c8000000280fffcf80002c00001fffb0fffcf8000040000200001000330001980000005a,
   0xfffc98000fc0005dffd710002b7ffe640066200198fffcd0004c80000002810000180002c00029fffb0fffd1800044003c1fffd100003000198000000c20fffc980007400072000e0fff77800103ff581fff40fffd90004c80000003010002380002c0001e000d0ffff97fff63fffa2000a8ffff10001980000003a0fffd77fff4c0006dffd10fffd57ffee3ffb22001c90002d0004c8000005380fff697fffc400009fff81000677ffe03fff4200181000690004c80000139810000180002c00029fffb0fffd1800044003c1fffd10000300019800003ea31000298000bc0006e002f10002b7ffee4004e1ffe390002d0004c80000000810000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000500fffff8000040000200000fffff800004000020000100001000008000001cb1000138000bc00071ffd70fffad80010400781ffe81000270004c80000008810002380002c0001dfff31000078000a3fffa2000a8ffff100019800000180]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def codes17L1 (r : V) : ℕ :=
  if r == (1,0,1) then 0x20040401000040000 else
  if r == (1,0,3) then 0x7040281006038000e06 else
  if r == (1,0,7) then 0x106840180e00834020c else
  if r == (1,0,17) then 0x120a0542a120a0502612 else
  if r == (1,0,20) then 0x140b86830140b85c0014 else
  if r == (1,0,34) then 0x1100743c1c00874021c else
  if r == (1,0,37) then 0x231100444010f0040022 else
  if r == (1,0,44) then 0x250a0a850260a0504a00 else
  if r == (1,1,11) then 0x34180b85c31180c05c2c else
  if r == (1,1,23) then 0x371707038071701c3837 else
  if r == (1,1,28) then 0x3b1c8f4723d1d8f47639 else
  if r == (1,1,40) then 0x6208988206098fc2606 else
  if r == (1,1,46) then 0x432311c7247231188843 else
  if r == (1,2,9) then 0x482714ca04c271309448 else
  if r == (1,2,31) then 0x17000502817040002817 else
  if r == (1,2,42) then 0x591811caa471811cae55 else
  if r == (1,3,29) then 0x5d0a0a0b6000a050ba5b else
  if r == (1,4,10) then 0x392f9188c441c9108c5f else
  if r == (1,4,17) then 0x6217190cc62170b8c862 else
  if r == (1,4,34) then 0x6a1c91c86473411c8639 else
  if r == (1,5,15) then 0x6c390341a6c381b81a6c else
  if r == (1,5,21) then 0x7a27140ee7527138a675 else
  if r == (1,5,30) then 0x260987038473e11c3813 else
  if r == (1,5,32) then 0x13f0001800009f8020c else
  if r == (1,6,19) then 0x10e088402200888021e else
  if r == (1,6,28) then 0x1001fc007f009fc0200 else
  if r == (1,6,36) then 0x8000281400040001000 else
  if r == (1,7,25) then 0x13231108244231182641 else
  if r == (1,8,20) then 0x100074007e00874027e else
  if r == (1,8,30) then 0x6a050218068350200 else
  if r == (1,8,31) then 0x830a0542a870a0510a83 else
  if r == (1,8,47) then 0x1060881822008880246 else
  if r == (1,9,3) then 0x8f448011a8b000000089 else
  if r == (1,9,13) then 0x990088c021e4ba4d2201 else
  if r == (1,9,48) then 0x4d90c86004ea6c8600 else
  if r == (1,10,8) then 0x2e522893e2e002893e2e else
  if r == (1,10,24) then 0x141100444010b8054e14 else
  if r == (1,10,41) then 0x8172a55262170b81062 else
  if r == (1,10,42) then 0x140e8042401558042414 else
  if r == (1,10,43) then 0x41130944c25208948226 else
  if r == (1,11,15) then 0x1c099f0261c180c0f81c else
  if r == (1,11,36) then 0xb5599e8007a59ac55ead else
  if r == (1,12,35) then 0x170c0502817000682817 else
  if r == (1,12,49) then 0x10f2dc04b7008100200 else
  if r == (1,13,0) then 0x100000001400ae40214 else
  if r == (1,13,7) then 0x3b128004a001daec7625 else
  if r == (1,13,27) then 0x10aaf84014008540214 else
  if r == (1,13,32) then 0x600b85c08000205c00 else
  if r == (1,13,44) then 0xc31707038c3170b838a2 else
  if r == (1,14,6) then 0x4e640c0604e6294c604e else
  if r == (1,14,45) then 0x4713154f855239548e59 else
  if r == (1,15,31) then 0xc068053201068041800 else
  if r == (1,15,43) then 0x22008000200110004401 else
  if r == (1,16,6) then 0x1090502822008880217 else
  if r == (1,16,12) then 0x140080002146732c1c01 else
  if r == (1,16,17) then 0x2c1801c5c071801c5cc8 else
  if r == (1,16,23) then 0x2e0427c102e00001a02e else
  if r == (1,16,34) then 0x39030fc7ad403018723d else
  if r == (1,17,0) then 0xb10e10426b30e070f413 else
  if r == (1,17,3) then 0xd86b20502186b0610200 else
  if r == (1,17,17) then 0x1d00b6802da0eb683a01 else
  if r == (1,17,34) then 0x140a84824140aa142414 else
  if r == (1,18,6) then 0x1c0c070001c0c00 else
  if r == (1,18,45) then 0xd40037800d46e379b8d4 else
  if r == (1,19,8) then 0x2e700c0602e700b0602e else
  if r == (1,19,9) then 0xe20085002e20029c2801 else
  if r == (1,19,14) then 0x81729000d0170b81000 else
  if r == (1,19,25) then 0x47218e44c392390c8e26 else
  if r == (1,19,26) then 0x2e038dc0e2e72b8c6e07 else
  if r == (1,19,43) then 0x260180c39000e40c4c else
  if r == (1,19,48) then 0x10a0882e22008500200 else
  if r == (1,20,28) then 0x140ba1c10140b85dd014 else
  if r == (1,21,0) then 0x9d21a2dc6ea2190d1ee3 else
  if r == (1,21,10) then 0x1d00830020c0e8343a01 else
  if r == (1,21,41) then 0x140abbdda14098542614 else
  if r == (1,22,1) then 0x25798180c3f128984af1 else
  if r == (1,22,4) then 0x1d8e47639458e4003b else
  if r == (1,22,13) then 0x471304c4c132384c8e43 else
  if r == (1,22,36) then 0x1143d8001400bd80214 else
  if r == (1,22,38) then 0x2e72988c42e71be0c42e else
  if r == (1,22,47) then 0x2e0e30d862e0e071862e else
  if r == (1,22,50) then 0xc8180b85c2c180c05c34 else
  if r == (1,23,2) then 0x2200b6802da113684401 else
  if r == (1,23,19) then 0x80a05c2e830a0502e83 else
  if r == (1,24,7) then 0x910080002004c8000001 else
  if r == (1,24,25) then 0xd00870020d7d8303801 else
  if r == (1,24,26) then 0x1455848241455aac2414 else
  if r == (1,25,3) then 0x140084802140e8002401 else
  if r == (1,25,16) then 0x25458997626128984a00 else
  if r == (1,25,35) then 0xa2000b85ca4510005c00 else
  if r == (1,25,48) then 0x140088002140a8557c01 else
  if r == (1,26,3) then 0x1c7f9389c1c09bf4261c else
  if r == (1,26,48) then 0x5523ac48e7a2a9e8aa47 else
  if r == (1,27,7) then 0x1000883c220088802a9 else
  if r == (1,27,24) then 0x8054060200040281000 else
  if r == (1,27,25) then 0x1818743c1d008740303 else
  if r == (1,27,26) then 0x250a0542aef0a0504aed else
  if r == (1,28,2) then 0x71b8b85c00038dc0e00 else
  if r == (1,28,19) then 0x3b030007200030187639 else
  if r == (1,28,32) then 0x30170703830170b83830 else
  if r == (1,28,49) then 0x131eb507a2609898263d else
  if r == (1,29,13) then 0xab0905028850904828ab else
  if r == (1,29,38) then 0x3f0060a013f0040105 else
  if r == (1,30,10) then 0x1c00878021c5f081f601 else
  if r == (1,30,15) then 0x10a4e90c8608750208707 else
  if r == (1,30,41) then 0x1455848241412aac2414 else
  if r == (1,31,11) then 0x2e0001c6e070001c6e2e else
  if r == (1,31,23) then 0xc8180b85c2c180c05c34 else
  if r == (1,31,28) then 0x39238180c3f2190c0c47 else
  if r == (1,31,40) then 0x3d130e44c391e8e47ad4 else
  if r == (1,32,9) then 0x720c2050270001c10218 else
  if r == (1,32,26) then 0x7e11004440100004007e else
  if r == (1,32,48) then 0xd860021c0d86430880d else
  if r == (1,33,0) then 0x66e01da8076f01da806 else
  if r == (1,33,6) then 0xa04000100a000000008 else
  if r == (1,33,40) then 0x103110044401818043c22 else
  if r == (1,34,0) then 0x120a0043a010a0042a12 else
  if r == (1,34,3) then 0x1400c4002141105c4401 else
  if r == (1,34,17) then 0x1c618b85c1c61b0c5c1c else
  if r == (1,34,20) then 0x37038200e37170b80007 else
  if r == (1,34,34) then 0x13208ec823b098ec2641 else
  if r == (1,35,6) then 0xad3e07038133e04c3826 else
  if r == (1,35,12) then 0x5506c308e4406834aa47 else
  if r == (1,35,45) then 0xb1628c060b33d32060b3 else
  if r == (1,36,9) then 0x3c480e8d030180007 else
  if r == (1,36,31) then 0x2200800021e110004401 else
  if r == (1,36,42) then 0x11421801b89d2190dbcdc else
  if r == (1,36,43) then 0x1118103c0200c580202 else
  if r == (1,37,45) then 0x22008500217114602801 else
  if r == (1,38,0) then 0x552394c8efd2a938aa47 else
  if r == (1,38,27) then 0xd86112360d86430ee0d else
  if r == (1,38,44) then 0x1061188c1d00874020c else
  if r == (1,39,21) then 0x8d4580000008f23e3c00 else
  if r == (1,39,30) then 0x43002764043000024043 else
  if r == (1,39,35) then 0x2e850282500094282a else
  if r == (1,39,49) then 0x106000180d009b0020d else
  if r == (1,40,2) then 0x2e0e48a442e0e070102e else
  if r == (1,40,36) then 0x10b8884014008880214 else
  if r == (1,40,45) then 0x100038001400ae40214 else
  if r == (1,41,8) then 0x46828060a01060041846 else
  if r == (1,41,24) then 0x6c941ba486c931ba486c else
  if r == (1,41,42) then 0x130e0341b0c0e070270c else
  if r == (1,42,13) then 0xc110044401068041822 else
  if r == (1,43,4) then 0x26128f44a3d6a0f44c25 else
  if r == (1,43,14) then 0x2e0027d3e2e000013e2e else
  if r == (1,43,20) then 0x62170703862170b83862 else
  if r == (1,43,30) then 0x14008000214670025401 else
  if r == (1,43,31) then 0x3b2191c72472191c7639 else
  if r == (1,43,37) then 0x411304c4c132084c8226 else
  if r == (1,43,47) then 0x3703a880e37170b80007 else
  if r == (1,44,25) then 0x1455848241455a142414 else
  if r == (1,45,15) then 0xde6a001b8006a351bcdc else
  if r == (1,45,28) then 0xd02004040106004180d else
  if r == (1,45,36) then 0x38000e00030180007 else
  if r == (1,46,15) then 0x14710065801710054e14 else
  if r == (1,46,18) then 0x22008500217114b82801 else
  if r == (1,46,19) then 0x431291c4a471311c4c25 else
  if r == (1,46,21) then 0x10a05400be008500200 else
  if r == (1,46,30) then 0x10a0755612008500212 else
  if r == (1,46,32) then 0x62173e1ca62170b9c662 else
  if r == (1,47,10) then 0x140aa0d0614428550614 else
  if r == (1,47,15) then 0x182a91caa470c11d0255 else
  if r == (1,48,6) then 0xdc99235a8de6e379a88f else
  if r == (1,48,29) then 0x180a05c2e000a0502e25 else
  if r == (1,48,45) then 0x7218180cea0390c0eea else
  if r == (1,49,31) then 0x230e48839231180044 else
  if r == (1,50,0) then 0xc8181f0f8af180c0f826 else
  if r == (1,50,23) then 0x16d089b4220088802da else
  if r == (1,50,40) then 0x140b84824140b85c2414 else
  if r == (1,50,46) then 0xa20a2150f350a0514487 else
  if r == (34,1,12) then 0xa0059c010a0067538 else
  0

private def pick17L1 (r : V) (i j k : ℕ) : Rule :=
  let key := (i+j)%3*3+(i+k)%3
  let n := Nat.mod (Nat.shiftRight (codes17L1 r) (Nat.mul 9 key)) 512
  selectRule pages17L1 n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 130000000 in
private theorem pass17L1 : ∀ r ∈ survivors17L0,
    layer 17 17 9 51 3 pick17L1 survivors17L1 r = true := by
  unfold survivors17L0
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level17L1 {s : ℤ} {v w : V} (h : Case 17 s v w) :
    reduceV 153 w ∈ survivors17L1 := by
  exact refineLevel h 17 9 51 3 (by decide +kernel) pick17L1 survivors17L1
    survivors17L0 (level17L0 h) pass17L1

set_option maxHeartbeats 3000000 in
private def survivors17L2 : List V := [(1,0,0),(1,0,153),(1,0,306),(1,153,0),(1,153,153),(1,153,306),(1,306,0),(1,306,153),(1,306,306),(1,0,1),(1,0,411),(1,0,224),(1,0,394),(1,0,197),(1,410,82),(1,54,386),(1,360,80),(1,6,444),(1,261,240),(1,263,132),(1,9,54),(1,9,207),(1,162,360),(1,315,360),(1,213,3),(1,366,156),(1,62,291),(1,368,138),(1,63,188),(1,216,35),(1,115,0),(1,115,287),(1,268,134),(1,421,134),(1,118,12),(1,424,318),(1,67,176),(1,323,156),(1,223,315),(1,223,422),(1,376,269),(1,70,349),(1,121,145),(1,19,48),(1,172,201),(1,124,106),(1,277,412),(1,73,291),(1,177,211),(1,178,35),(1,331,341),(1,79,223),(1,232,376),(1,385,376),(1,82,164),(1,133,215),(1,133,368),(1,286,62),(1,236,315),(1,287,201),(1,440,48),(1,34,224),(1,187,377),(1,36,133),(1,189,286),(1,291,42),(1,90,72),(1,90,378),(1,243,225),(1,396,225),(1,243,35),(1,396,188),(1,247,14),(1,400,320),(1,196,132),(1,43,251),(1,349,404),(1,405,386),(136,154,318)]

set_option maxHeartbeats 6000000 in
private def pages17L2 : List ℕ :=
  [0xffe81800073fff36004a0fff337ff9a400ae200588fff67000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000033a10014580024c000ce00670fffe17ff9a400ae1ffa7900099000e58000000080fffff80000c00001ffff0fffff800004000020000100003000018000004220ffe7f7ffff3fff3600520fff4d7ff9a400722005b8fff67000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000032a10017f800073fff35ffb60fff337ff9a3ff52200588fff67000e580000000810000180000c0000200010fffff8000040000200001000030000180000033a100001800043ffff5fffc0ffff37fffa4001e1fffe8ffff70000d8000000080fffff80000c00001ffff0fffff8000040000200001000030000180000000a0ffff580003bffff5ffff0fffef7fffa3ffe21fffe9000090000d8000000090ffe81800074000cdffb61000cd7ff9a3ff521ffa78fff67000e58000000090ffebb80024c000cdff990fffe17ff9a3ff521ffa7900099000e58000000091001817ffff3fff35ffae0fff4d7ff9a3ff8e2005b8fff67000e580000000810000180000c0000200010fffff8000040000200001000030000180000032a10017f800074000ce004a1000cd7ff9a400ae1ffa78fff67000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000033a0ffe7f7ffff4000cdffae1000b37ff9a3ff8e1ffa48fff67000e58000000090fffff800043ffff600040ffff37fffa3ffe21fffe8ffff70000d800000009,
   0x100017800083ffffe00040ffff57fff2400361fffb90000f000198000000c20fff3f7ffd5400115fffe0ffe8d7ffb23fe02200198fff67000e58000000090fffc57ffd0c0012e00410ffe9f7ffbe401fe20019900099000e58000000080ffff580003c0000e00011000117fffa4001e200019000090000d8000000e80fffff80000c00001ffff0fffff80000400002000010000300001800000a2310018b7ffd83fffd1ffb00ffeab7ffc43ffb81ffd3100195000e58000000180fffff7fffec0000e00030ffff37fffe4001220001900005000088000001720fff297ffd0c000f9ff711000a77ffd8400242004810013b000e58000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d80000044a10002f7ffffc0001200010fffcf7fffc40018200030fffd30001980000001010000b800043ffff9fff81000057fffc3fff4200031000150000d80000000a10000b800043ffff9fff81000057fffc3fff4200031000150000d8000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000000520ffff580004400009fff80ffffb7fffc3fff41fffd1000150000d8000000090fff298002fc000f9ff710fff597ffd8400241ffb810013b000e580000002810002f7ffffc0001200010fffcf7fffc40018200030fffd30001980000044a0ffe81800073fff36004a0fff337ff9a400ae200588fff67000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000033a10014580024c000ce00670fffe17ff9a400ae1ffa7900099000e5800000008,
   0x1001078002dc000e1ffa50fff8780068401501ffb210004b000e58000001581000a77ffb4bffff1ffd70fffe77ff80401f8200240fff8b000e580000011a0fff657fffb400161ff8a0ffee57ffd83feb02004e0fffb5000e58000000091000a78004bbffff1ffd71000197ff80401f81ffdc0fff8b000e580000003010000b80004400009fff8100005800044000c1fffd1000150000d80000015a0ffe697ffdcc00039ffb71001997fff83ffc41fff40ffe3b000e58000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000029a0fff6f800384000f5ff740fff1d8000e3ff22200348ffea7000e58000000090ffff580000c00015fff90fffef7fffe400121fffb9000090000d8000000090ffe6980023c00039ffb70ffe677fff83ffc42000c0ffe3b000e58000000090ffe757fff54000b9ffc61001857ffcc400cc20033100165000e58000008501000138000bc00071ffd70fffad80010400781ffe81000270004c8000015c8100017800083ffffe00040ffff57fff2400361fffb90000f0001980000328b1000177ffbbc000c9ff691000478002c3ff341ffcd0ffe9b000e580000000910001980000bffff9ffff0fffe97fffc3fff4200030fffeb0000d8000000090ffe758000b4000b9ffc60ffe7b7ffcc400cc1ffcd100165000e5800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000000c20fff3f7ffd5400115fffe0ffe8d7ffb23fe02200198fff67000e58000000090fffc57ffd0c0012e00410ffe9f7ffbe401fe20019900099000e5800000008,
   0x10001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d80000017a1000a77ffb4bffff1ffd70fffe77ff80401f8200240fff8b000e580000003010000b80004400009fff8100005800044000c1fffd1000150000d8000001580fffff8000040000200000fffff8000040000200001000010000080000094b0fffe780000c0000a00010fffe9800043fff41fffd0fffeb0000d8000000300ffff580003c0000e00011000117fffa4001e200019000090000d80000000a10018b7ffd7400019ffce0ffee57ffa0400e42003c0ffec5000e58000000091000257ffafbfffddffcf10001f7ff82402162000a8fff79000e58000000080ffff980001400001fffe0ffff9800004000020000100009000048000000a20fff3f800354000edff6e0fff4d7ffe63ffbe200408ffea7000e58000000091001397ffcdc00091ffa50ffe997ffdc401081fffd0ffe6b000e580000000910008f7ffe0400145fffc0ffe5d7ffca3fdea1fff5900087000e580000000910000180002c00029fffb0fffd1800044003c1fffd100003000198000000180fffe780000c00009ffff1000177fffc3fff41fffd0fffeb0000d80000002a1000a78004bbffff1ffd71000197ff80401f81ffdc0fff8b000e58000000300ffff5800043ffff9fff80ffffb800044000c200031000150000d80000015a1001078002dc000e1ffa50fff8780068401501ffb210004b000e58000001581000a77ffb4bffff1ffd70fffe77ff80401f8200240fff8b000e580000011a0fff657fffb400161ff8a0ffee57ffd83feb02004e0fffb5000e5800000009,
   0xfffff7fffec0000e00030ffff37fffe4001220001900005000088000004ea0ffea58001dc000cdff9b0fffbf7ff9a3ff8e1ffa4900099000e580000000910001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d8000000081000018000440000e000410000d7fffa3ffe2200018ffff70000d80000000a1000d77ffb8c00019ffa10fff597ffa03fe8c1ffe210013b000e580000000910000b80003bffff600010fffef7fffa4001e1fffe9000090000d8000000080fffff80000c00001ffff0fffff8000040000200001000030000180000003210001980000c0000a00011000177fffc4000c1fffd0fffeb0000d8000000080fffff80000c00001ffff0fffff800004000020000100003000018000000180fffff8000040000200000fffff8000040000200001000010000080000006310015b7ffd5400091ffb60ffe7b7ffdc3fef81fffd100195000e58000002b810009b7fffb40016200760ffee57ffd8401502004e0fffb5000e58000001da1000178000240002600100ffff57fffa3fffa1fff590000f0001980000001010000b800043ffff9fff81000057fffc3fff4200031000150000d80000001a0ffef98002dc000e1ffa51000797ff983feb01ffb210004b000e580000000910013980032c00091ffa51001677ffdc40108200030ffe6b000e580000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d80000017a1000a77ffb4bffff1ffd70fffe77ff80401f8200240fff8b000e580000003010000b80004400009fff8100005800044000c1fffd1000150000d800000158,
   0xffef97ffd6c000f1ff930fffb97ffa0401081ffac0fff8b000e58000000091001457fffc400109ffd80ffe4b80018401741ffe20ffec5000e58000000080fffff80000c00001ffff0fffff800004000020000100003000018000000b21001077ffd6c000f2006d0fffb97ffa03fef81ffac0fff8b000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000020a0ffeb17fff64000fdffa80fff1d7ffa6400ea1ffaa900087000e58000000091000857ffc24000da002c0fff157ff943fdfc1ffd90fffe5000e58000000091000258002f400131ff621000657fff8400782004e0ffef5000e58000000281000017fffdc0002a00050fffd17fffc4003c20003100003000198000001720ffff57ffffc00015fff91000117fffe40012200049000090000d80000000810000780000c0000600011000057fffe400061fffe8ffffd000048000000100fffff8000040000200000fffff800004000020000100001000008000000fb0fffff7fffe400015fff80ffff37fffe400121fffb8ffff70000d8000000090ffe758000b4000b9ffc60ffe7b7ffcc400cc1ffcd100165000e58000000080ffffb800013ffffe00020fffff7fffe4000620001900003000048000000420fff3f7ffcb4000edff6e1000b37ffe63ffbe1ffbf8ffea7000e58000000300fffff7fffec0000e00030ffff37fffe4001220001900005000088000004ea0ffea58001dc000cdff9b0fffbf7ff9a3ff8e1ffa4900099000e580000000910001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d800000008,
   0x10000b800043ffff9fff81000057fffc3fff4200031000150000d80000003a0fffe780000c0000a00010fffe9800043fff41fffd0fffeb0000d80000001810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d80000000a1000857ffcac0010600130ffec17ffa23fdea1ffe3900039000e58000000090fff697fffc400009fff81000677ffe03fff4200181000690004c80000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d80000005210009b7ffc0c000c5ff710fffe18003e3ff461ffc28ffeb9000e58000000081000058000140000600021000017fffe400061fffe900003000048000001d20ffef97ffd2c000e1ffa50fff877ff983feb02004e10004b000e58000000081000058000140000600021000017fffe400061fffe9000030000480000018a10009b80005400161ff8a0ffee580028401501ffb20fffb5000e58000000181000058000140000600021000017fffe400061fffe900003000048000001f20ffe758000b4000b9ffc60ffe7b7ffcc400cc1ffcd100165000e58000000681000177fff83ffffe000410000b7fff2400362000490000f000198000000c21000498004abfff79ff750fffe77ffbc401141ffd90ffe9b000e58000000090ffebb7fffc40010a00280ffe4b800183fe8c1ffe20ffec5000e58000000090ffef97ffd6c000f1ff930fffb97ffa0401081ffac0fff8b000e58000000091001457fffc400109ffd80ffe4b80018401741ffe20ffec5000e58000000080fffff80000c00001ffff0fffff800004000020000100003000018000000b2,
   0x10008580035c00106001310013f7ffa23fdea2001c900039000e58000000080fffff8000040000200000fffff80000400002000010000100000800000c5a10004980012c00169ffc50ffe67800243fdfc2002710001b000e58000000180ffffb800013ffffe00020fffff7fffe40006200019000030000480000048a0fffe97fffe400025fff010000b7fffa400062000a90000f0001980000001010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d8000000180fffff8000040000200000fffff8000040000200001000010000080000013b0ffec77ffcdc00092005b0ffe997ffdc3fef81fffd0ffe6b000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000017a10000b80003c0000dffff1000117fffa3ffe2200019000090000d8000000080fffff8000040000200000fffff800004000020000100001000008000000aa1001077ffd2c000e2005b0fff877ff98401502004e10004b000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000049a1000977fffc40000a00081000677ffe04000c200181000690004c8000000080fffe780000c0000a00010fffe9800043fff41fffd0fffeb0000d8000000520fff7b7ffcac00105ffed0ffec17ffa2402161ffe3900039000e580000000810000b800043ffff9fff81000057fffc3fff4200031000150000d80000003a0fffe780000c0000a00010fffe9800043fff41fffd0fffeb0000d80000001810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d80000000a,
   0xfffff8000040000200000fffff8000040000200001000010000080000008a10015b8001dc000ce00650fffbf7ff9a400721ffa4900099000e580000000810000180000c00001ffff100001800004000020000100003000018000003c20fffe780000c0000a00010fffe9800043fff41fffd0fffeb0000d8000000181000058000140000600021000017fffe400061fffe9000030000480000000a0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000005010000b800043ffff9fff81000057fffc3fff4200031000150000d80000003a10009b7fffb400161ff8a10011b80028401502004e0fffb5000e580000027010001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d800004b1810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d8000032600ffffb800013ffffdfffe10000180002400062000190000300004800004b1c0ffea5800254000b1ffaa0ffe7b7fffc400d81ffe5100195000e5800000e1010014f7ffd43fff65ffec1000e37ff8e4017a20043900087000e5800000e6810000180000c00001ffff10000180000400002000010000300001800026b7b0fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d80000000810000180000c00001ffff1000018000040000200001000030000180000001a10008580035c00106001310013f7ffa23fdea2001c900039000e58000000080fffff8000040000200000fffff80000400002000010000100000800000c5a10004980012c00169ffc50ffe67800243fdfc2002710001b000e5800000018,
   0x10000180000c0000200010fffff8000040000200001000030000180000049a10002380006bffffdfffb1000077fff24002a1fff88ffff10001980000002810000b800043ffff9fff81000057fffc3fff4200031000150000d80000000a1000f17ffd8400105ff9c10009d8005e3feb61ffb08fffc7000e580000001010002380006bffffdfffb1000077fff24002a1fff88ffff1000198000004da10002380006bffffdfffb1000077fff24002a1fff88ffff1000198000000180ffff5800043ffff9fff80ffffb800044000c200031000150000d80000000a10003b7ffd0c0012dffbf0ffe9f7ffbe3fe0220019900099000e58000000090fffdb80050bfffde00310fffe17ff823fdea1fff58fff79000e580000000910008f80020400145fffc1001a37ffca3fdea2000a900087000e58000009100fffc57ffd0c0012e00410ffe9f7ffbe401fe20019900099000e5800000c380fffff80001c0000e000310000d7fffe400121fffe90000500008800008c780fffff80000c00001ffff0fffff800004000020000100003000018000728d410002580050bfffddffcf0fffe17ff82402161fff58fff79000e58000000080fffff80000c00001ffff0fffff800004000020000100003000018000001421000018000440000e000410000d7fffa3ffe2200018ffff70000d8000000080fffff8000040000200000fffff8000040000200001000010000080000008a10015b8001dc000ce00650fffbf7ff9a400721ffa4900099000e580000000810000180000c00001ffff100001800004000020000100003000018000003c2,
   0xfff297ffd0c000f9ff711000a77ffd8400242004810013b000e58000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000044a1001678002fbfffb1ffa11001077ffb43ff882003910016b000e58000000181000058000140000600021000017fffe400061fffe900003000048000003980fffff8000040000200000fffff80000400002000010000100000800001c231000d77ffd0c000f9ff710fff59800283ffdc2004810013b000e58000004981001078002dc000e2005b1000797ff98401501ffb210004b000e58000004aa0fff7b80035c00105ffed10013f7ffa2402162001c900039000e58000001201000738000ec0003200230fff937fff43ffe81fff11000870004c8000002080fffff80000c00001ffff0fffff80000400002000010000300001800008dbb10018b7ffd83fffd1ffb00ffeab7ffc43ffb81ffd3100195000e58000000180fffff80001c0000e000310000d7fffe400121fffe900005000088000001720fff7b80035c00105ffed10013f7ffa2402162001c900039000e580000001010000d80008400011fff01000137fffc3ffe81fffd10002d000198000000380fffff8000040000200000fffff80000400002000010000100000800001b1b0ffef97ffd2c000e1ffa50fff877ff983feb02004e10004b000e580000000810000180000c0000200010fffff8000040000200001000030000180000049a10002380006bffffdfffb1000077fff24002a1fff88ffff10001980000002810000b800043ffff9fff81000057fffc3fff4200031000150000d80000000a,
   0xfffff8000440000dfffc10000d7fffa4001e200018ffff70000d80000000810000180000c00001ffff100001800004000020000100003000018000000080fffff8000040000200000fffff8000040000200001000010000080000009310015b8001dbfff35ff9b1000417ff9a3ff8e2005b900099000e58000000080fffff8000040000200000fffff800004000020000100001000008000009aa1000d780047c00019ffa11000a77ffa03fe8c2001e10013b000e58000000080fffff8000040000200000fffff800004000020000100001000008000007ba0fff298002fc000f9ff710fff597ffd8400241ffb810013b000e58000000181000058000140000600021000017fffe400061fffe9000030000480000044a0fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d80000000810000580001400005fffe0fffff80002400061fffe9000030000480000001a0ffea5800254000b1ffaa0ffe7b7fffc400d81ffe5100195000e58000001e00fffa580002400065ffe01000617ffea40066200199000330004c8000004480ffffb800013ffffe00020fffff7fffe4000620001900003000048000034ab10009b8003fc000c5ff7110001f8003e3ff462003d8ffeb9000e58000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000005720fff297ffd0c000f9ff711000a77ffd8400242004810013b000e58000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000044a1001678002fbfffb1ffa11001077ffb43ff882003910016b000e5800000018,
   0xfffff80000c00001ffff0fffff800004000020000100003000018000003c20fff3f7ffcb4000edff6e1000b37ffe63ffbe1ffbf8ffea7000e58000000781000017fffdc0002a00050fffd17fffc4003c20003100003000198000004ea1000f180028400105ff9c0fff638005e3feb62004f8fffc7000e580000001810002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000004da10000b80004400009fff8100005800044000c1fffd1000150000d8000000080fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000000120ffe758000b4000b9ffc60ffe7b7ffcc400cc1ffcd100165000e58000000081000237fff9bffffdfffb0ffff97fff24002a200078ffff10001980000006210014580038c0002e005f0fff217ffaa400de1ffcb900159000e58000003201000297fffe400079ffcc1000078000c4000c200211000090004c8000008400fffe780001400025fff61000257fffa4002a2000790000f000198000005d80ffffb800013ffffe00020fffff7fffe4000620001900003000048000005dc0fffa580010400045fffc1000617ffde40096200109000330004c8000009381000177fffdc00001fffb0fffe980000400002000010001b0000d80000349810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d8000006f30fffff8000440000dfffc10000d7fffa4001e200018ffff70000d80000000810000180000c00001ffff100001800004000020000100003000018000000080fffff8000040000200000fffff80000400002000010000100000800000093,
   0x10000b800043ffff9fff81000057fffc3fff4200031000150000d80000001a0fff7b80009c00165ff9510013f7ffda4018620046900039000e58000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd000048000000a80fffff8000040000200000fffff80000400002000010000100000800000f330fffff80002400015fff810000d7fffe40012200048ffff70000d8000000100ffff980000bffffe00010ffffb7fffe40006200018ffffd000048000000280fffff8000040000200000fffff8000040000200001000010000080000016b1000257ffd1400131ff620fff9b7fff8400781ffb20ffef5000e580000000910000b80004400009fff8100005800044000c1fffd1000150000d8000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd0000480000001a0fff7b7ffc24000d9ffd40fff157ff94402041ffd90fffe5000e58000000080fffff80000c00001ffff0fffff8000040000200001000030000180000015210003b80050400029ff60100035800104003c1fff41001c5000e58000001900fffa580002400065ffe01000617ffea40066200199000330004c8000001581000058000140000600021000017fffe400061fffe900003000048000054db10015b8001dc000ce00650fffbf7ff9a400721ffa4900099000e58000000080fffff80000c00001ffff0fffff800004000020000100003000018000003c20fff3f7ffcb4000edff6e1000b37ffe63ffbe1ffbf8ffea7000e58000000781000017fffdc0002a00050fffd17fffc4003c20003100003000198000004ea,
   0xfffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800018810100017800083ffffe00040ffff57fff2400361fffb90000f000198000044400ffff5800043ffff9fff80ffffb800044000c200031000150000d80001c96c0fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000280fffff80002400015fff810000d7fffe40012200048ffff70000d80000003a10015b8001dbfff35ff9b1000417ff9a3ff8e2005b900099000e580000014810007380011bffff2001d0fff937ffec400481fff71000870004c8000003c20fff7b7ffc24000d9ffd40fff157ff94402041ffd90fffe5000e580000000810000180000c00001ffff1000018000040000200001000030000180000015210009b7fffb400161ff8a10011b80028401502004e0fffb5000e580000001810002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000001f210002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000000200ffff57ffffc00015fff91000117fffe40012200049000090000d80000001a10009b8003fc000c5ff7110001f8003e3ff462003d8ffeb9000e580000000810002f80000c00011ffff0fffcf80004400181fffd0fffd3000198000001d210002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000005010000b800043ffff9fff81000057fffc3fff4200031000150000d80000001a0fff7b80009c00165ff9510013f7ffda4018620046900039000e58000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd000048000000a8,
   0xfffff80000c00001ffff0fffff8000040000200001000030000180000b74c10013980032c00091ffa51001677ffdc40108200030ffe6b000e58000000080fffff8000040000200000fffff80000400002000010000100000800000b7a10018b80029400019ffce10011b7ffa0400e41ffc40ffec5000e58000000080fffff8000040000200000fffff800004000020000100001000008000003da1000177fff83ffffe000410000b7fff2400362000490000f000198000000080fffe780000c0000a00010fffe9800043fff41fffd0fffeb0000d80000006a10015b8001dbfff35ff9b1000417ff9a3ff8e2005b900099000e58000000f81000738000ec0003200230fff937fff43ffe81fff11000870004c8000003c20fffff8000440000dfffc10000d7fffa4001e200018ffff70000d8000000080fffff80000c00001ffff0fffff800004000020000100003000018000000080fffff8000040000200000fffff800004000020000100001000008000000830ffea58001dbfff3600651000417ff9a400722005b900099000e580000001810000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000001280ffff980001400001fffe0ffff9800004000020000100009000048000005a30ffe757fff54000b9ffc61001857ffcc400cc20033100165000e58000024f80fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800018810100017800083ffffe00040ffff57fff2400361fffb90000f000198000044400ffff5800043ffff9fff80ffffb800044000c200031000150000d80001c96c,
   0x10008f80020400145fffc1001a37ffca3fdea2000a900087000e58000001201000017fffdc0002a00050fffd17fffc4003c2000310000300019800000c380fffff80001c0000e000310000d7fffe400121fffe900005000088000011700fffff80000c00001ffff0fffff8000040000200001000030000180000b74c10013980032c00091ffa51001677ffdc40108200030ffe6b000e58000000080fffff8000040000200000fffff80000400002000010000100000800000b7a]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def codes17L2 (r : V) : ℕ :=
  if r == (1,0,51) then 0x6000040006020080200 else
  if r == (1,0,102) then 0x8058341607040241007 else
  if r == (1,51,0) then 0x40001c0009020080e00 else
  if r == (1,51,51) then 0x80583c160f0403c100b else
  if r == (1,51,102) then 0x6088040206088440206 else
  if r == (1,102,0) then 0x8008180c1104004100b else
  if r == (1,102,51) then 0x90681c0e09068340e09 else
  if r == (1,102,102) then 0x2020000800010000404 else
  if r == (1,0,1) then 0x1a0a86026160a8542600 else
  if r == (1,0,105) then 0x210007000210f0003800 else
  if r == (1,0,71) then 0x26128904424128900022 else
  if r == (1,0,88) then 0x2a160ac5629150005429 else
  if r == (1,0,44) then 0x3318090622418090002e else
  if r == (1,2,133) then 0x371c8e074381c8e06e35 else
  if r == (1,104,82) then 0x1e000783d000e4003c else
  if r == (1,54,80) then 0x30120004830188007e24 else
  if r == (1,56,83) then 0x44249148e45221148842 else
  if r == (1,107,32) then 0x4522130884f271389844 else
  if r == (1,6,36) then 0x906800a20001000a209 else
  if r == (1,6,138) then 0x211d00402211b8000221 else
  if r == (1,57,87) then 0x371d144a2091b834a209 else
  if r == (1,108,87) then 0x8844200000040002 else
  if r == (1,8,30) then 0x54120a448522a1485224 else
  if r == (1,110,132) then 0x292b168ac2900168ae56 else
  if r == (1,9,54) then 0x2e174005d2e1700000 else
  if r == (1,9,105) then 0x11800401001780001 else
  if r == (1,60,3) then 0x5e00004025d00174025e else
  if r == (1,111,3) then 0x1180045c00180005c else
  if r == (1,9,48) then 0x6303820c408038201262 else
  if r == (1,60,99) then 0x630002400630381c0800 else
  if r == (1,111,150) then 0x630382412630381c1263 else
  if r == (1,61,8) then 0x1e010786400010003c else
  if r == (1,62,138) then 0x64120004864158ac0024 else
  if r == (1,63,35) then 0x3032890ca24000900030 else
  if r == (1,12,49) then 0x6b0a8a8d22a0a8a8d267 else
  if r == (1,115,0) then 0x6d3a1bce46f381bcda00 else
  if r == (1,64,58) then 0x91201c48093c1d80e24 else
  if r == (1,115,7) then 0x7a3e090f8243b090ec7a else
  if r == (1,13,32) then 0x371d0a4527f1b9fc523a else
  if r == (1,64,32) then 0x40a0d0615002040015 else
  if r == (1,115,134) then 0x29000000029002140000 else
  if r == (1,15,31) then 0x2b46111184444111102b else
  if r == (1,118,12) then 0x470a8722a470a87200 else
  if r == (1,16,125) then 0x64000a40064022405200 else
  if r == (1,67,23) then 0x29320e86e29321900029 else
  if r == (1,17,3) then 0x24000ac5629121504829 else
  if r == (1,18,6) then 0x1000080001490083c00 else
  if r == (1,69,6) then 0x805a50160f0403c100b else
  if r == (1,120,57) then 0x24b001280001001281e else
  if r == (1,120,108) then 0x10402c10010782c1e08 else
  if r == (1,69,147) then 0x9a0893098064d0453406 else
  if r == (1,120,96) then 0x9a4d81c0e094d26d3409 else
  if r == (1,70,9) then 0x9c12a8000a0128953c9c else
  if r == (1,19,14) then 0x15000f00015510f10600 else
  if r == (1,70,116) then 0x3c0000000001e0007829 else
  if r == (1,70,43) then 0x2452170b894120004894 else
  if r == (1,121,145) then 0xa953890bc2453890bc00 else
  if r == (1,19,48) then 0x2a470e47200152385400 else
  if r == (1,22,55) then 0x4c03090222403090224c else
  if r == (1,124,106) then 0xa42e09000242e0914800 else
  if r == (1,73,138) then 0x30560a95c2a560a80030 else
  if r == (1,24,58) then 0x8c15acd6600158ad18b1 else
  if r == (1,25,16) then 0x5c3d090f8243d090ec5c else
  if r == (1,25,35) then 0xf0003c000f16a00 else
  if r == (1,25,137) then 0x830aa8870830a8554438 else
  if r == (1,127,86) then 0x3c0a80144000a8007883 else
  if r == (1,129,58) then 0x2a0aae8d6b815054546b else
  if r == (1,27,24) then 0x21001300021302f09800 else
  if r == (1,78,75) then 0x212e8dcba211d0dc9821 else
  if r == (1,28,2) then 0x8320ac56c00419010be else
  if r == (1,79,53) then 0x64158000800158012064 else
  if r == (1,79,70) then 0x4a09000244a09000c3 else
  if r == (1,130,19) then 0x24538180c111229c4811 else
  if r == (1,82,11) then 0xc631020c408158200062 else
  if r == (1,133,62) then 0x2b00214002b000000000 else
  if r == (1,83,9) then 0x24673300015123284815 else
  if r == (1,134,48) then 0x2415801a000120ac48d0 else
  if r == (1,33,57) then 0x211d13098211b8446e21 else
  if r == (1,33,108) then 0x4811a407000100007 else
  if r == (1,84,6) then 0x371d01c0e091b9e00e09 else
  if r == (1,135,6) then 0x260844204000100011 else
  if r == (1,34,71) then 0x2b14800000014800002b else
  if r == (1,36,60) then 0x5e300014e005e0014e5e else
  if r == (1,138,111) then 0x4a181785c00250005c else
  if r == (1,36,133) then 0x2a6a0a45200153505400 else
  if r == (1,138,31) then 0x69338a82a2a338a82a69 else
  if r == (1,138,42) then 0x9b4d025349b0035c129a else
  if r == (1,39,21) then 0x69170b8040001000d2 else
  if r == (1,90,72) then 0x5d00170b8002e800b800 else
  if r == (1,90,123) then 0x4000180011021300c00 else
  if r == (1,141,21) then 0x5d03044224c03018ba4c else
  if r == (1,39,132) then 0x63288241263289441263 else
  if r == (1,90,30) then 0x620418c10513102cc408 else
  if r == (1,141,81) then 0x498cc651000240051 else
  if r == (1,90,35) then 0x25000905c24000906625 else
  if r == (1,141,137) then 0xd91237c48dc6db6db224 else
  if r == (1,141,49) then 0xe2223a088e671391c444 else
  if r == (1,43,116) then 0x90320000800320012004 else
  if r == (1,94,14) then 0x3f990c8ea003a8c87f else
  if r == (1,145,65) then 0x62043b010ec32190c408 else
  if r == (1,43,132) then 0xdb153b854db000b1dc2a else
  if r == (1,145,30) then 0x2a160944a39153c05439 else
  if r == (1,43,98) then 0xf0003c158f00000 else
  if r == (1,96,66) then 0x9a7a00402924d3d13492 else
  if r == (1,147,15) then 0x9a4d944a2094d26d3409 else
  if r == (1,45,87) then 0x40004400a7030180800 else
  if r == (1,96,87) then 0x85f25128f7043dc10be else
  if r == (1,147,36) then 0x87d29d4e06040441006 else
  if r == (1,147,138) then 0xd2020000800690012804 else
  if r == (1,99,80) then 0x32891f82419891f865 else
  if r == (1,49,82) then 0xa749091fc2468091a0a7 else
  if r == (1,151,133) then 0xd081091282468091a100 else
  if r == (136,1,12) then 0x2a1cab80030150e45430 else
  0

private def pick17L2 (r : V) (i j k : ℕ) : Rule :=
  let key := (i+j)%3*3+(i+k)%3
  let n := Nat.mod (Nat.shiftRight (codes17L2 r) (Nat.mul 9 key)) 512
  selectRule pages17L2 n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 130000000 in
private theorem pass17L2 : ∀ r ∈ survivors17L1,
    layer 17 17 27 153 3 pick17L2 survivors17L2 r = true := by
  unfold survivors17L1
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level17L2 {s : ℤ} {v w : V} (h : Case 17 s v w) :
    reduceV 459 w ∈ survivors17L2 := by
  exact refineLevel h 17 27 153 3 (by decide +kernel) pick17L2 survivors17L2
    survivors17L1 (level17L1 h) pass17L2

set_option maxHeartbeats 3000000 in
private def survivors17L3 : List V := [(1,0,0),(1,0,459),(1,0,918),(1,459,0),(1,459,459),(1,459,918),(1,918,0),(1,918,459),(1,918,918),(1,0,1),(1,0,394),(1,0,197),(1,869,1000),(1,1328,541),(1,360,539),(1,213,462),(1,1131,3),(1,1033,0),(1,115,287),(1,574,287),(1,1033,1205),(1,424,318),(1,1342,777),(1,223,1340),(1,682,881),(1,1141,422),(1,580,145),(1,19,507),(1,172,1119),(1,631,660),(1,636,211),(1,1095,670),(1,790,341),(1,1249,1259),(1,385,1294),(1,844,835),(1,133,674),(1,1205,1119),(1,1358,507),(1,400,320)]

set_option maxHeartbeats 6000000 in
private def pages17L3 : List ℕ :=
  [0xffe6f800bfbffd9dff9f0ffcbd7fece4062a200228ffe35002b08000000080fffff80000c00001ffff0fffff8000040000200001000030000180000053210010f800c6c00265ff7d10031d7fece406361fffe8ffe35002b08000000280fffcf80002c00001fffb0fffcf8000040000200001000330001980000043210004180003c0002600110fffed7ffee3fffa200108fffe5000288000000080ffff980001400001fffe0ffff980000400002000010000900004800000042100191800bfbffd9e00610ffcbd7fece3f9d6200228ffe35002b08000000090ffef1800c6bffd9dff7d0ffce37fece40636200018ffe35002b08000000080fffff80000c00001ffff0fffff800004000020000100003000018000004320ffefd800c73ffd9dff7a0ffce77fece3f9ca200019001cb002b08000000091000437fffe3fffddfff00fffe77ffee400061ffef90001b000288000000090ffef1800c6c00266008310031d7fece3f9ca1fffe8ffe35002b080000002810003180002c0000200050fffcf800004000020000100033000198000004320fffbf80003c00025ffef0fffed7ffee40006200108fffe5000288000000081000078000140000200020ffff9800004000020000100009000048000000420fffbd7fffe3fffde00100fffe77ffee3fffa1ffef90001b000288000000080fffff80000c00001ffff0fffff8000040000200001000030000180000007a10004180003bfffddffef1000137ffee400061ffef8fffe50002880000000910010f800c6bffd9e00830ffce37fece3f9ca200018ffe35002b0800000009,
   0xfffff7fffec0000e00030ffff37fffe40012200019000050000880000002a0fffe18000cc00015ffe70fffed7fff63ffe21fff8900045000288000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000002a0fffb37ffb0400425fe840ffce97ff9e4041a1ff208ffecb002b08000000090ffbf18009ec0005dff9b0fff5d7fe7e3fbe61ff20900135002b08000000091000eb80048c00421fe6f0ffd6b800783fc70200f60fff1f002b08000000300fffff7fffec0000e00030ffff37fffe40012200019000050000880000114a0fffef8000d3fffe9ffea0fffe17fff44003c1fffd0fffc1000288000000090ffc217ffaa4002a1ff2c0ffda17fec8403901ff0a1000e1002b08000000090fffcb80009bfffe9fff30fffc57fff43ffc41fffd10003f000288000000091000118000b400029ffe610001f7fffc40024200090fffc1000288000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000000a2100185800e1c00119fe2d100175800203fff42004e0ffacf002b08000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d800000eaa1000117fff5400029ffe60fffe17fffc400241fff70fffc1000288000000091001857ff1ec00119fe2d0ffe8b800203fff41ffb20ffacf002b08000000090ffe6f800bfbffd9dff9f0ffcbd7fece4062a200228ffe35002b08000000080fffff80000c00001ffff0fffff8000040000200001000030000180000053210010f800c6c00265ff7d10031d7fece406361fffe8ffe35002b0800000028,
   0xfffb3800013fffee00020fffb77fff64001e200078fffbb00028800000bba10001f8000cbfffedffe71000137fff63ffe220007900045000288000000380fffb3800013fffee00020fffb77fff64001e200078fffbb000288000000f20fff537ff244001cdfe340fffe97ff7e401fe1ff808ffb6b002b08000000091003df8006a3ffda1ff540ffda17feb8403f01ff161000e1002b080000000910002b80000c00039ffef10003b800084003c2000c0fffdf000288000000100fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000001810000580001400005fffe0fffff80002400061fffe9000030000480000003b0fffe17fff6400029ffec0fffef7fff03ffc42000c100021000288000000081000058000140000600021000017fffe400061fffe900003000048000000520fffe18000a400029ffec1000117fff03ffc41fff41000210002880000000910002b7ffffc00039ffef0fffc5800084003c1fff40fffdf000288000000181000058000140000600021000017fffe400061fffe9000030000480000003a0fffed800da4001f5fe301000a97ff92401fe2007f8ffb6b002b08000000300fffff7fffec0000e00030ffff37fffe400122000190000500008800000bda10001f8000cbfffedffe71000137fff63ffe220007900045000288000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000002a0fffe18000cc00015ffe70fffed7fff63ffe21fff8900045000288000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000002a,
   0xfffb3800be4002bdff601003177fed640636200498ffecb002b08000000100ffff5800043ffff9fff80ffffb800044000c200031000150000d8000001180fffff8000040000200000fffff800004000020000100001000008000040fb1001917ffbbc00406004f0ffb037ff7a3f9ca1ffb6900135002b08000000091000137fff4c00071ffd71000538001040078200181000270004c8000000080fffb3800013fffee00020fffb77fff64001e200078fffbb0002880000001a10001f8000cbfffedffe71000137fff63ffe22000790004500028800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000000f21002ef7ff7fc002ddfe910ffc838002a4026a1ff5c8ffbf5002b08000000091004cd8006a400085ff801003d77fefe3fd96200a390040b002b08000003b81000138000bc00071ffd70fffad80010400781ffe81000270004c8000016580fffff7fffec0000e00030ffff37fffe40012200019000050000880000dd631004cd7ffc03ffe65ff2c0ffc297ff26400c61ff3e90040b002b08000000091000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000002810001f8000cbfffedffe71000137fff63ffe2200079000450002880000003a0fff53800dc4001cdfe341000177ff7e401fe2007f8ffb6b002b08000000380fffb3800013fffee00020fffb77fff64001e200078fffbb00028800000bba10001f8000cbfffedffe71000137fff63ffe220007900045000288000000380fffb3800013fffee00020fffb77fff64001e200078fffbb000288000000f2,
   0xfffff7fffec0000e00030ffff37fffe40012200019000050000880000002a10001180007400039fff21000417fff83ffac1fffa100021000288000000781000017fffdc0002a00050fffd17fffc4003c20003100003000198000000e20fff51800e6c0014dfeb50ffe638010a3fb3e200228ffc55002b080000000810000780000c0000600011000057fffe400061fffe8ffffd0000480000085a0ffe9d800e9400095fe2a0ffe99800023ffbe200258ffaab002b08000000090ffc21800564002a1ff2c10025f7fec840390200f61000e1002b08000000080fffff8000040000200000fffff8000040000200001000010000080000277a10003580009c00019fff310003b7fff43ffc42000310003f000288000000300fffff7fffec0000e00030ffff37fffe4001220001900005000088000000b80fffff8000040000200000fffff8000040000200001000010000080000061b1004f17ffda3ffe69ff5c0ffbc17ff343fea4200b10ffbd1002b08000000090ffe7b7ff61c00319fe731002f5800483fcac1ff640ffc4f002b08000000300fffff7fffec0000e00030ffff37fffe4001220001900005000088000010da0fffbf80003c00025ffef0fffed7ffee40006200108fffe50002880000003810002f80003c0000200070fffd1800004000020000100033000198000000820fffb3800be4002bdff601003177fed640636200498ffecb002b08000000100ffff5800043ffff9fff80ffffb800044000c200031000150000d8000001180fffff8000040000200000fffff800004000020000100001000008000040fb,
   0xffffb7fff3c00021fff90fffdb7ffec3ffa02000310000f000288000000090ffea58001dbfff3600651000417ff9a400722005b900099000e580000093810003580009c00019fff310003b7fff43ffc42000310003f000288000006f00ffff980001400001fffe0ffff98000040000200001000090000480001d95b10007d800cb400265ff5a1002e77fece3f9d61ffdd9001cb002b08000000080fffff8000040000200000fffff8000040000200001000010000080000145a0ffca580080c00289ff4110024b7febc3fb8c1ff250fffaf002b080000000810000180000c0000200010fffff80000400002000010000300001800000bea10007d800cb3ffd9e00a60ffd197fece4062a200229001cb002b08000000080fffff80000c00001ffff0fffff80000400002000010000300001800000d6a0fffbd7fffe400025fff01000197ffee400062001090001b000288000000080fffff8000040000200000fffff8000040000200001000010000080000022a10046f80089c0002dfeed10046380032400421ffda900555002b080000006810002b7fff7c00029ffff0fffc57fff040054200060fffdf000288000008400fffff8000040000200000fffff80000400002000010000100000800003cdb0fffe17fff6400029ffec0fffef7fff03ffc42000c100021000288000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000002a10001180007400039fff21000417fff83ffac1fffa100021000288000000781000017fffdc0002a00050fffd17fffc4003c20003100003000198000000e2,
   0x1000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000009a0fffb380050400425fe841003177ff9e4041a200df8ffecb002b0800000b281000138000bc00071ffd70fffad80010400781ffe81000270004c8000056b00fffff7fffec0000e00030ffff37fffe400122000190000500008800012f6b0ffb4b7fffdc00221ff1b0ffed57feac400c01fedd1000ff002b08000000090fffed7ff264001f5fe300fff577ff92401fe1ff808ffb6b002b08000000091004cf7ffd3c001cdff5f0ffb3d800823fe022007f900495002b08000322581000ad800e6400155fe480fffe9800aa3fd4e200618ffb6b002b080008ca981000ad800e640015601b81000177ff563fd4e200618ffb6b002b0800025f5310010f7ff13c00095fec10ffec37fee2404ce200108ffc55002b08000000091000d1800ef3fff81ff9e0fff8f7fe7c406601ffcd0fff01002b080000000810000180003400001fffa100001800004000020000100011000088000000ea0fffcb80006c00029ffed0fffc57fffc400241fff710003f000288000000180ffffb800013ffffe00020fffff7fffe40006200019000030000480000006a1000ad800e6400155fe480fffe9800aa3fd4e200618ffb6b002b080000001010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000037a0ffffb7fff3c00021fff90fffdb7ffec3ffa02000310000f000288000000090ffea58001dbfff3600651000417ff9a400722005b900099000e580000093810003580009c00019fff310003b7fff43ffc42000310003f000288000006f0,
   0xffffb800013ffffe00020fffff7fffe40006200019000030000480000003a1000f57ff2dc00211fe250ffed57fff43ff28200871004bf002b0800000de00fffbd8000840000600041000197ffea400362000d90001b000288000084480fffff7fffec0000e00030ffff37fffe400122000190000500008800049db010000180000c00001ffff1000018000040000200001000030000180006b7ac1000a17ff114000a9fe1e0fff517ffe8400841ffd60ffab1002b08000000090ffd137ff9840032dfe6c1002297ff663ff2e1ff0e8ffceb002b08000000090ffe7b7ff16c00009fe3d1001757ff98401a41ffe80ffacf002b08000000c80fffcb7fff9c0002a00130fffc580004400242000910003f00028800000bea0ffb6f7ff88bfff2600a70ffec37fe96402a61ff059001f5002b080000000810000b800043ffff9fff81000057fffc3fff4200031000150000d8000000e21003438000d40037e014e0ffd197ff3e402a6200fa8ffe0b002b08000000a010000d7fff8400011fff00fffed7fffc3ffe82000310002d00019800000dfa0ffcbd8000d40037dfeb20ffd197ff3e3fd5a200fa8ffe0b002b08000000091004917ff88bfff25ff590ffec37fe963fd5a1ff059001f5002b080000000910010f800ecc00095fec110013d7fee2404ce1ffef8ffc55002b08000000381000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000009a0fffb380050400425fe841003177ff9e4041a200df8ffecb002b0800000b281000138000bc00071ffd70fffad80010400781ffe81000270004c8000056b0,
   0xffd118000ec003adfe6d1000a37ff26400de20127900015002b08000001f01001458002fc0009600710fff217ffba400421ffbf900159000e58000005ba10046f7ff76c0002dfeed0ffb9d800324004220025900555002b08000004e80fff697fffc400009fff81000677ffe03fff4200181000690004c8000028381000058000140000600021000017fffe400061fffe900003000048000235d30ffe9d7ff17400095fe2a100167800023ffbe1ffda8ffaab002b08000000181000058000140000600021000017fffe400061fffe90000300004800000f0a10053b80035bfffaa00650ffacb7ffc8400b41ffdc10054f002b08000000601000118000d400019ffea10001f7fff44003c200030fffc10002880000041a1003dd8000d40030e01520fff597fee63ffb21fed89000ab002b080000000810000180000c00001ffff10000180000400002000010000300001800000a2a1000118000d400019ffea10001f7fff44003c200030fffc1000288000000080fffff8000040000200000fffff8000040000200001000010000080000013a0ffcbd800a73ffe3dffe60ffd197feb24053a200918ffe0b002b080000000810000180000c00001ffff1000018000040000200001000030000180000062a10002b7ffffc00039ffef0fffc5800084003c1fff40fffdf000288000000180ffffb800013ffffe00020fffff7fffe40006200019000030000480000003a1000f57ff2dc00211fe250ffed57fff43ff28200871004bf002b0800000de00fffbd8000840000600041000197ffea400362000d90001b00028800008448,
   0xffbf17ff61c0005dff9b1000a37fe7e3fbe6200df900135002b080000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d8000008a20ffe0d7ff1e40005e00580fff297fe7e3f9fa200648ffecb002b080000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d80000054a0fffb380050400425fe841003177ff9e4041a200df8ffecb002b08000000300fffff7fffec0000e00030ffff37fffe4001220001900005000088000006680fffff8000040000200000fffff8000040000200001000010000080000ca6b0fffbf80003c00025ffef0fffed7ffee40006200108fffe5000288000000580fffe78000540001e00020fffdb8000a400362000490000f000198000000820fff83800cb3ffd9dff5a0ffd197fece3f9d6200229001cb002b080000000910023b7ff5ac002a9fe8b0ffcab7ffbc3fcc42007510042f002b08000000180ffffb800013ffffe00020fffff7fffe400062000190000300004800000ffa0fffcb7fff9c0002a00130fffc580004400242000910003f000288000000b80ffffb8000cc00021fff91000257ffec3ffa01fffd10000f000288000000ca1001458002fc0009600710fff217ffba400421ffbf900159000e58000000b80ffffb8000cc00021fff91000257ffec3ffa01fffd10000f000288000003e20ffd118000ec003adfe6d1000a37ff26400de20127900015002b08000001f01001458002fc0009600710fff217ffba400421ffbf900159000e58000005ba10046f7ff76c0002dfeed0ffb9d800324004220025900555002b08000004e8,
   0x1003dd7fff340030e01521000a77fee63ffb2201279000ab002b08000000101000738000ec0003200230fff937fff43ffe81fff11000870004c8000000380fffff80000c00001ffff0fffff80000400002000010000300001800001b1b1003dd7fff340030e01521000a77fee63ffb2201279000ab002b08000000080fffcb80006c00029ffed0fffc57fffc400241fff710003f000288000000ca0fff357fffe400151ff841000f57ffd04010820054100075000e5800001f380fffcb80006c00029ffed0fffc57fffc400241fff710003f0002880000929010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000be8b0ffe7b8009ec00319fe730ffd0b800483fcac2009c0ffc4f002b08000000091003a1800b340004a01060ffdaf7fee0403541ff641003b1002b080000002810000d80008400011fff01000137fffc3ffe81fffd10002d0001980000032a0ffaeb7ffd8c00142002f0ffacb7ffa43fdf0200390ffaff002b08000000091000f57ff2dc00211fe250ffed57fff43ff28200871004bf002b08000010500ffea580032bfffb6003b1000417ff86401322004c900099000e58000007c80fffa580002400065ffe01000617ffea40066200199000330004c8000039100fffff7fffec0000e00030ffff37fffe400122000190000500008800056d4c0ffbf17ff61c0005dff9b1000a37fe7e3fbe6200df900135002b080000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d8000008a20ffe0d7ff1e40005e00580fff297fe7e3f9fa200648ffecb002b0800000008,
   0xfffa780016400001ffd40fffa78000040000200001000990004c80000002010004180003c0002600110fffed7ffee3fffa200108fffe50002880000005a0fffcb80006c00029ffed0fffc57fffc400241fff710003f0002880000008010004180003c0002600110fffed7ffee3fffa200108fffe50002880000006a1002bd7ff2f400046009a1000a77fe8a40546200949001cb002b08000001600fffa780016400001ffd40fffa78000040000200001000990004c800000bda0fffcb80006c00029ffed0fffc57fffc400241fff710003f000288000000781000437fffe40002600101000197ffee3fffa2001090001b0002880000006a100185800e9c00009fe3d100175800683fe5c200180ffacf002b080000005010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000104a1000cb7ffc23fff5200041000f57ff90401f820024100075000e58000072301000138000bc00071ffd70fffad80010400781ffe81000270004c800016ec80fffcb7fff9c00029ffed10003b7fffc400242000910003f0002880000b47b1000d17ff113fff81ff9e1000717fe7c40660200330fff01002b08000000381000138000bc00071ffd70fffad80010400781ffe81000270004c8000001d210014b7ff9dc003e200250ffb2b7ff543f9a01ffcd1000ff002b08000000091003dd7fff340030e01521000a77fee63ffb2201279000ab002b08000000101000738000ec0003200230fff937fff43ffe81fff11000870004c8000000380fffff80000c00001ffff0fffff80000400002000010000300001800001b1b,
   0xfffe17fff6400029ffec0fffef7fff03ffc42000c1000210002880000002a10043d800734001bdff921004677ff2e3fc3a2006190040b002b080000006010001180002400041fffc0fffb180004400601fffd0ffff10002880000087a10028f7ff6ac002c5febb0ffc237ffb2403c61ff9e8ffbf5002b08000000091000118000d3fffea00160fffe17fff43ffc41fffd0fffc10002880000000810000180000c00001ffff100001800004000020000100003000018000000621000af7ff4ec002f5ff750ffc5d7fef23f9be2001f900195002b08000000090ffd117fff1c003adfe6d0fff5d7ff26400de1fed8900015002b08000000090ffe1b800a4c002d9fe390ffed57ff903ffac1ff2e1003cf002b08000000180ffffb800013ffffe00020fffff7fffe400062000190000300004800000eaa0fffe17fff6400029ffec0fffef7fff03ffc42000c100021000288000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000000f2100305800b1bffe49feed0ffff57feb8403fc1ff340ffdcf002b08000000091004f17ffabbfff2dff410ffbfd7ff2a4004e200a98ffb95002b08000000091003a38008f4001f601660ffce77ff723ffb21ff5690046b002b08000003d00ffd118000ec003adfe6d1000a37ff26400de20127900015002b080000039a0fffa780016400001ffd40fffa78000040000200001000990004c80000002010004180003c0002600110fffed7ffee3fffa200108fffe50002880000005a0fffcb80006c00029ffed0fffc57fffc400241fff710003f00028800000080,
   0x100185800e1c00119fe2d100175800203fff42004e0ffacf002b08000000300fffff7fffec0000e00030ffff37fffe400122000190000500008800000eaa0ffe0d800e240005e00581000d77fe7e3f9fa1ff9b8ffecb002b08000000090fffb380050400425fe841003177ff9e4041a200df8ffecb002b080000001810002f80000c00011ffff0fffcf80004400181fffd0fffd30001980000066a1000d1800ef3fff81ff9e0fff8f7fe7c406601ffcd0fff01002b080000000810000180000c00001ffff1000018000040000200001000030000180000057210001180002400041fffc0fffb180004400601fffd0ffff1000288000000081000118000d400019ffea10001f7fff44003c200030fffc10002880000000a10007380011bffff2001d0fff937ffec400481fff71000870004c8000000f00fffe17fff6400029ffec0fffef7fff03ffc42000c1000210002880000014a1001cd7ff203fff1e007c1001977fe92405fa2004c9001cb002b0800005dc00ffea5800254000b1ffaa0ffe7b7fffc400d81ffe5100195000e580002c6a00fffe780001400025fff61000257fffa4002a2000790000f000198001199480ffffb800013ffffe00020fffff7fffe40006200019000030000480011994c0fffed7fffb40003e000a0fffb77fffa4005a2000490001b000288000000300fffe17fff6400029ffec0fffef7fff03ffc42000c1000210002880000002a10043d800734001bdff921004677ff2e3fc3a2006190040b002b080000006010001180002400041fffc0fffb180004400601fffd0ffff10002880000087a,
   0x10003580009bfffea000d0fffc57fff44003c1fffd10003f0002880000003010000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000ba0ffc5f800b3400049fefa0ffdaf7fee03fcac1ff641003b1002b08000000090ffc8f7ffcac0033dfe8b1001637ff163ff9a1fee78ffe35002b08000000091003df7ffaa4002a200d40ffda17fec83fc701ff0a1000e1002b08000000080fffff80000c00001ffff0fffff800004000020000100003000018000001e210046f7ff76c0002dfeed0ffb9d800324004220025900555002b08000006280ffcbd800a73ffe3dffe60ffd197feb24053a200918ffe0b002b08000008420ffdd1800d1400161fe5e0ffd718004c402101ffc7100501002b08000006280ffcbd800a73ffe3dffe60ffd197feb24053a200918ffe0b002b0800000a520ffdd1800d1400161fe5e0ffd718004c402101ffc7100501002b08000000e81000d17ff113fff81ff9e1000717fe7c40660200330fff01002b08000001ba1000d1800ef3fff81ff9e0fff8f7fe7c406601ffcd0fff01002b080000000810000b80004400009fff8100005800044000c1fffd1000150000d8000000ea0fffe17fff6400029ffec0fffef7fff03ffc42000c1000210002880000000810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000001a100185800e1c00119fe2d100175800203fff42004e0ffacf002b08000000300fffff7fffec0000e00030ffff37fffe400122000190000500008800000eaa0ffe0d800e240005e00581000d77fe7e3f9fa1ff9b8ffecb002b0800000009,
   0x10000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000025a0fffe18000cc00015ffe70fffed7fff63ffe21fff89000450002880000000810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000001a0fff53800dc4001cdfe341000177ff7e401fe2007f8ffb6b002b0800000068100017800083ffffe00040ffff57fff2400361fffb90000f00019800000bba0fffe18000cc00015ffe70fffed7fff63ffe21fff890004500028800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000000f20ffd437ffb3400385fe5e1000a77ff3a3ff9a201189001cb002b08000000081000437fffe40002600101000197ffee3fffa2001090001b000288000000e80fffff8000040000200000fffff80000400002000010000100000800005b230fff157ff9cc003f200790ffb2b7ff70406482003010015f002b0800000d980ffd437ffb3400385fe5e1000a77ff3a3ff9a201189001cb002b0800000c2a0fffbf80003bfffde00111000137ffee3fffa1ffef8fffe5000288000000080fffff80000c00001ffff0fffff800004000020000100003000018000000820fffef8000d40001a001610001f7fff43ffc4200030fffc1000288000000080ffff980001400001fffe0ffff98000040000200001000090000480000003210003580009bfffea000d0fffc57fff44003c1fffd10003f0002880000003010000180001c0000dfffd10000d7fffe3ffee1fffe900005000088000000ba0ffc5f800b3400049fefa0ffdaf7fee03fcac1ff641003b1002b0800000009,
   0xffdd1800d1400161fe5e0ffd718004c402101ffc7100501002b0800001c7010014580038c0002e005f0fff217ffaa400de1ffcb900159000e58000047180fffc57ffd0c0012e00410ffe9f7ffbe401fe20019900099000e58000023b80fffa580002400065ffe01000617ffea40066200199000330004c8000165340ffaa1800053fffca000a0ffc2f7fee840054200d20ffc31002b080000000810000180000c00001ffff100001800004000020000100003000018000000c21000117fff9400039fff20fffbf7fff83ffac200061000210002880000000910046f7ff76c0002dfeed0ffb9d800324004220025900555002b08000000080ffff980000bffffe00010ffffb7fffe40006200018ffffd000048000004220fffbd8000840000600041000197ffea400362000d90001b000288000000380fffd180003c00001fff90fffd18000040000200001000330001980000006a10001180002400041fffc0fffb180004400601fffd0ffff1000288000000a00fffe780001400025fff61000257fffa4002a2000790000f000198000001580ffff980001400001fffe0ffff9800004000020000100009000048000003c00ffffb800013ffffe00020fffff7fffe40006200019000030000480000015c0fff53800dc4001cdfe341000177ff7e401fe2007f8ffb6b002b080000001010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000025a0fffe18000cc00015ffe70fffed7fff63ffe21fff89000450002880000000810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000001a,
   0xfffb3800be4002bdff601003177fed640636200498ffecb002b080000000810000580001400005fffe0fffff80002400061fffe900003000048000003480fffff8000040000200000fffff80000400002000010000100000800000e730fff53800dc4001cdfe341000177ff7e401fe2007f8ffb6b002b08000000100fffff7fffec0000e00030ffff37fffe4001220001900005000088000003ea0fffb380050400425fe841003177ff9e4041a200df8ffecb002b080000007010003780007400071fff20fff7780010400a81fff40fffd90004c80000066a0ffdd1800d1400161fe5e0ffd718004c402101ffc7100501002b0800001c7010014580038c0002e005f0fff217ffaa400de1ffcb900159000e58000047180fffc57ffd0c0012e00410ffe9f7ffbe401fe20019900099000e58000023b8]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def codes17L3 (r : V) : ℕ :=
  if r == (1,0,153) then 0x4000040206020080200 else
  if r == (1,0,306) then 0x8060341808048281208 else
  if r == (1,153,0) then 0x4000201002020341000 else
  if r == (1,153,153) then 0x90603c180f0483c120c else
  if r == (1,153,306) then 0x6088040206088440206 else
  if r == (1,306,0) then 0x900818181100804120c else
  if r == (1,306,153) then 0xa06820100a06834100a else
  if r == (1,306,306) then 0x2020000800010000404 else
  if r == (1,0,1) then 0x130b8502a14098502600 else
  if r == (1,0,411) then 0x1a0d870321c0d86c3419 else
  if r == (1,0,224) then 0x240f07c3c22100803e1e else
  if r == (1,0,394) then 0x2b148a04c28148a04c00 else
  if r == (1,0,197) then 0x34190bc5c2f180bc5c00 else
  if r == (1,410,82) then 0x36000e8003a1b8e86e36 else
  if r == (1,54,386) then 0x2e0f8bc7a2f0f8bc762e else
  if r == (1,360,80) then 0x40178ec5e3b1f8fc002f else
  if r == (1,6,444) then 0x430d91400450d86c8600 else
  if r == (1,261,240) then 0x4b2386c364b241203647 else
  if r == (1,263,132) then 0x4d2a148a44d271409c4d else
  if r == (1,9,54) then 0x12b84422010483c1201 else
  if r == (1,9,207) then 0xd0416cb25b04020b20d else
  if r == (1,162,360) then 0xd04164120d040201e09 else
  if r == (1,315,360) then 0x12e84422012d974b601 else
  if r == (1,213,3) then 0x5f0d800b65f0d86c005b else
  if r == (1,366,156) then 0x90d83cae0f0d86c1257 else
  if r == (1,62,291) then 0x6234994d26233994c662 else
  if r == (1,368,138) then 0x62371b4dc62339b4d462 else
  if r == (1,63,188) then 0x221f878e41e1f878446f else
  if r == (1,216,35) then 0x1e171bc44240f0b83c22 else
  if r == (1,115,0) then 0x743d000f0743a9d8ea74 else
  if r == (1,115,287) then 0x3f1f0f87d001f4f800 else
  if r == (1,268,134) then 0x82421f4a47d421f4a482 else
  if r == (1,421,134) then 0x880c9f0328a44218f819 else
  if r == (1,118,12) then 0x283a239188e141d0508c else
  if r == (1,424,318) then 0x95001d0e89149a44e800 else
  if r == (1,67,176) then 0x9922a688a974ca693297 else
  if r == (1,323,156) then 0x824e078a41e11078a482 else
  if r == (1,223,315) then 0x140987c26a10a27c2813 else
  if r == (1,223,422) then 0x3a5180146001d000747e else
  if r == (1,376,269) then 0x3a53a09048453a9c7484 else
  if r == (1,70,349) then 0x1542a9540134aa0d201 else
  if r == (1,121,145) then 0xb03486c36ae002ac3669 else
  if r == (1,19,48) then 0x3659ad166365b2d000b3 else
  if r == (1,172,201) then 0x28460d86c0014000508c else
  if r == (1,124,106) then 0x65c80402065eaec02b9 else
  if r == (1,277,412) then 0x8053057e085c8297208 else
  if r == (1,73,291) then 0xc51f9d0e895628fd8ac3 else
  if r == (1,177,211) then 0xc6000518e14000518ec6 else
  if r == (1,178,35) then 0x621d32d96623eb24fa62 else
  if r == (1,331,341) then 0x3e9f0f83a000e8f87d else
  if r == (1,79,223) then 0x6e368040206372a8026d else
  if r == (1,232,376) then 0x6550040269551a40206 else
  if r == (1,385,376) then 0x6e36b30da0037000dc6d else
  if r == (1,82,164) then 0xcb3133da0cf311899acb else
  if r == (1,133,215) then 0xd83eb50fad241208007d else
  if r == (1,133,368) then 0x1965988c41a0c868c4da else
  if r == (1,286,62) then 0x623eb2cfa626e3719662 else
  if r == (1,236,315) then 0xe00b879c21e70079c0de else
  if r == (1,287,201) then 0x34934d265719949a69 else
  if r == (1,440,48) then 0x6500188c469329a4c4e5 else
  if r == (1,34,224) then 0x1941068381a0c8683252 else
  if r == (1,187,377) then 0x8242148a48242210a482 else
  if r == (1,36,133) then 0xe95389966e753a9c4cb3 else
  if r == (1,189,286) then 0xa7130a1d628130a118a7 else
  if r == (1,291,42) then 0xef79bc1e2f077bc1deed else
  if r == (1,90,72) then 0x82d834b608050281a08 else
  if r == (1,90,378) then 0x1063dc180103019ea01 else
  if r == (1,243,225) then 0x80603418087a829ea08 else
  if r == (1,396,225) then 0x67c804025b7c96c0206 else
  if r == (1,243,35) then 0x1f7f1b5f86d1d9b5f81f else
  if r == (1,396,188) then 0x1023487cd302804003e69 else
  if r == (1,247,14) then 0x6277831de62820319662 else
  if r == (1,400,320) then 0xc843bcf8ef063bc1800 else
  if r == (1,196,132) then 0x10c14230510c852321428 else
  if r == (1,43,251) then 0xc91d188c4c986c34c43a else
  if r == (1,349,404) then 0x10f538e9043a53a9d050f else
  if r == (1,405,386) then 0x1150f0883c2210082261e else
  if r == (136,154,318) then 0x3f62c5d8a3f1b0d92ac5 else
  0

private def pick17L3 (r : V) (i j k : ℕ) : Rule :=
  let key := (i+j)%3*3+(i+k)%3
  let n := Nat.mod (Nat.shiftRight (codes17L3 r) (Nat.mul 9 key)) 512
  selectRule pages17L3 n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 130000000 in
private theorem pass17L3 : ∀ r ∈ survivors17L2,
    layer 17 17 81 459 3 pick17L3 survivors17L3 r = true := by
  unfold survivors17L2
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level17L3 {s : ℤ} {v w : V} (h : Case 17 s v w) :
    reduceV 1377 w ∈ survivors17L3 := by
  exact refineLevel h 17 81 459 3 (by decide +kernel) pick17L3 survivors17L3
    survivors17L2 (level17L2 h) pass17L3

set_option maxHeartbeats 3000000 in
private def survivors17L4 : List V := [(1,0,0),(1,0,15606),(1,0,7803),(1,15606,0),(1,15606,15606),(1,15606,7803),(1,7803,0),(1,7803,15606),(1,7803,7803),(1,0,1),(1,0,10033),(1,0,16721),(1,17557,0),(1,1951,12680),(1,17557,20483),(1,1801,7203),(1,18481,22177),(1,2926,19020),(1,20483,19020)]

set_option maxHeartbeats 6000000 in
private def pages17L4 : List ℕ :=
  [0xff7d380041c004c9fe031001bd7fd9c3fd541fddb0fff67005148000000090fcc757f66fc02b09f17f0fde7b7ea7c44dac1f1c90ffa9f02db8800000009100415804583ff1a9ffc00fee5b7f8d43db04200cf0ffe3500f3d8000000091004797ff90c0072e01310ff75b7fece3f59e1fef99002fd005148000000090ffd537ffe0400199ff500fffbd7ff34400e41ff490fffcd001b18000000090ffc398009bc0072dfcb91000657fece3fdde1fdee9002fd005148000000090ffca7800aec0072dfcc310017b7fece3fc821fdfd9002fd005148000000090fffb97ffb4400265ff2c0ffdfb7ff9a3fd06200769000ff001b18000000090ffd6d7ffd2400199ff540fff837ff344015c1ff4f0fffcd001b18000000091000ad7fe89c004ca006d0ffa3d7fd9c3f3ac1ffbb0fff67005148000000090fff7180004c000cdffaf0fff7d7ffde4007e1ffc8900055000908000000090fffb37fe88c004ca002f0ffa237fd9c3f3941fffd0fff67005148000000090fff6f80001c000cdffb50fff637ffde400a21ffcb900055000908000000091000d77ffbd400265ffce0ffcf57ff9a3fc0a200079000ff001b18000000091004277ff79c0072e00d30ff7057fece3f5021ff329002fd0051480000000910009b8001fbfff79ffdf0fff757ffbc3feec200270fffef0009080000000910008580022bfff79ffe50fff6b7ffbc3fed4200210fffef000908000000091000a97ffb9400265ffae0ffd0b7ff9a3fc162001c9000ff001b18000000090fff877ffb6400265ff180ffe457ff9a3fd5a200859000ff001b1800000009,
   0xfffff80000c00001ffff0fffff80000400002000010000300001800003e42100c417f82bc0408df3cf0fb3f37f53e3995e2055f901ae502db880000000910416b80662bfd4f9ee9b0fec5b7ea7c431ec1ee510ffa9f02db88000000090fff658001fbfff7a00210fff757ffbc40114200270fffef000908000000080fffff80000c00001ffff0fffff8000040000200001000030000180000027a0fff7b80022bfff7a001b0fff6b7ffbc4012c200210fffef000908000000080fffff80000c00001ffff0fffff8000040000200001000030000180000026a10115f7f87ac0408df70d0fb06d7f53e3968220334901ae502db88000000090ff3718018d401585f6320ffd9d7fc6a3fe261f9b39008f700f3d80000000910012b804663ff1aa007c0fee657f8d43dabc200090ffe3500f3d8000000090ff48f801cd401585f62a1000e37fc6a3f9fa1f9c89008f700f3d8000000090ff80d8006cc004c9fe191002637fd9c3fbec1fded0fff67005148000000090fe945801cd400e59faaa10092b7f8d43ef5c1fa1b0ffe3500f3d8000000090ffea38006d3ffe6a006a0ffe6d7ff343fc7c1ff9d0fffcd001b18000000090fe83b80151400e59fa521007557f8d43f3641f9cd0ffe3500f3d8000000090ffe5d800653ffe6a007a0ffe937ff343fcc41ff8b0fffcd001b18000000090ff7d380041c004c9fe031001bd7fd9c3fd541fddb0fff67005148000000090fcc757f66fc02b09f17f0fde7b7ea7c44dac1f1c90ffa9f02db8800000009100415804583ff1a9ffc00fee5b7f8d43db04200cf0ffe3500f3d800000009,
   0xfe2057f68ac03761e9150fde7b7f018445f01f1ae0fe50f02db88000000090fe84f7f1d3401e39fb460fdd617e7e039514205dc1002c102db88000000090ffec98006d4001adff360ffdcb8005e3fd42200318ffd9f001b18000000091000cd7ffdc3ffffe000c1000297ffae3ff0a1ffd48fffcb0009080000000910000b7ffdac000a1ffb50fff757ffd8400f01ffe20fff5f000908000000091011957fd36c00fbe02830fec917f98a3e2c61fc3b90078900f3d8000000090ff8ff7f7f8c0408de9d90fc8cd7f53e3aee220c58901ae502db8800000009104535804fbbfd4f9ede90ff2457ea7c425d41ed670ffa9f02db88000000090ffe617f7e1c0408dec4b0fc1d37f53e3a73e20a93901ae502db88000000090ffd6d8002e400199ff5410007d7ff344015c200b10fffcd001b180000002810003180002c0000200050fffcf800004000020000100033000198000003921016bb801cd400e5a055610092b7f8d4410a41fa1b0ffe3500f3d8000000080fffff80000c00001ffff0fffff800004000020000100003000018000040e20ffd5380020400199ff501000437ff34400e4200b70fffcd001b18000000280fffe97fffdc0000200050fffe980000400002000010001b0000d8000004521017c580151400e5a05ae1007557f8d440c9c1f9cd0ffe3500f3d8000000080fffff80000c00001ffff0fffff80000400002000010000300001800003e42100c417f82bc0408df3cf0fb3f37f53e3995e2055f901ae502db880000000910416b80662bfd4f9ee9b0fec5b7ea7c431ec1ee510ffa9f02db8800000009,
   0x1019617fd44c0469e0f590fb3f37f8663a2761f587900dc502db8800000009101615803aebffdbe02d50ff3ef7f8423e8362040c8ff1c900f3d8000000090ffab57fba5400e01f8760ff6d57fa4c3e62020357100fa500f3d8000000091001e77fe49c001f5fe8b0ffd057fd763f4de1ffda90047d005148000000090fff4d80065400201fef60ffe6d8002c3fe202006f0ffdbd001b18000000090fff297ffebc018e1fc770fe3377ffcc3dcc02022b0fff5b00f3d8000000090fff9f7ffe54000ba002a0fff117ffe03fed41fff40fff71000908000000091000017ffb1c0026200830ffd5f7ff8c3fc401ffbb0fff43001b18000000090ff92380051c005f1fde30ff8bd7fee4405881fe831005f7005148000000091002ad7ffa43fffa9ffd810001d7ff083fd841ff6a10002d001b18000000090ffd537ffbac00126003b0ffd377ff7a3fd96200408ffd81001b18000000091000fd7ffeb3fffc5ffd60fff997ffba3ffa61ffcb90008b000908000000090ffe998002640026dff500ffd3b7fff63fd12200618ffe5f001b18000000091001f98005c3ffe7dffb40ffe457ff323fcca200738fff7f001b180000000910061d7fff9c006a2016d0ff73d7ff143f7601fee3100537005148000000090fffdb80013c000d9ffa90fff6b800083ff4c200300fff8f000908000000090fe2057f68ac03761e9150fde7b7f018445f01f1ae0fe50f02db88000000090fe84f7f1d3401e39fb460fdd617e7e039514205dc1002c102db88000000090ffec98006d4001adff360ffdcb8005e3fd42200318ffd9f001b1800000009,
   0xffe997ffa84001f6004c0ffd3b7ff7e3fc5e200078ffe5f001b180000000910063b7fac73ffc99f6420ff8ab8031c40e041ffa9101c3500f3d8000000080fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000013c210037f7fbd4c04815ee790fb54d7face3a1fe20a36900fa502db8800000009104f0d7f88d3ff105efc60fb9977f59a40306208bc8fadfb02db88000000091006658013940031dffa20ffbe1802aa3f66a201579001e3005148000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d800000fba0ffe937ffb2c00819fd2b0ffa237ff603f88c201c2100087005148000000090ffc47800024007b9fee40ff6697ffa83f514200ba0ffc790051480000000910015d800674001b9ff0e0fffb380098401ec1ff761001ad001b18000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000005020ff845800da4017c1f74c0fee657fef43ec20205490ff7a500f3d8000000091000538008c400119fee80fffbd80064401a41ffb51002cd001b18000000080fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000002320fff9f8001b4000b9ffd60fff11800203fed42000c0fff71000908000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000002e21019617fd44c0469e0f590fb3f37f8663a2761f587900dc502db8800000009101615803aebffdbe02d50ff3ef7f8423e8362040c8ff1c900f3d8000000090ffab57fba5400e01f8760ff6d57fa4c3e62020357100fa500f3d800000009,
   0xff011802c34010f5f6de0ff91d7fbc63fc8e1fa889010d700f3d8000000090ffe218003fc00201ff210ffdc17ffd4401b01ff8b100243001b18000000181000058000140000600021000017fffe400061fffe900003000048000004ba10008f7ffdc400079ffb80fff3f7ffec400b41fff10fff11000908000000090fff1d7fff740008dffca0fffa77ffbe400721ffc590002b000908000000091001a37ff813fff39ff6e1000137ff243fcf41ff9710014d001b18000000091000cd7ffe840007dffc40fff17800064008a1ffe98fff0b000908000000090ffa95801784001cdfd740ffa31801363fa421ffda8ff703005148000000090ffe3d7ffd0c00821fc810ffea37ff74401e01fdd50fff37005148000000090ffe5d8001a400261fef40fff837ff8c400301ff491000bd001b18000000090ff7dd7ffe1c004f1fec30ff8437fe64406181fe951005f7005148000000090ff729800524003d1fe3c0ffd897fd8c3ff881fde7100309005148000000091000537ffd03fffd5ffac0fffd77ffd23ff521ffec9000eb000908000000090fff997ff5d4007c1fd860ff9397ff2c409001fe8f0ffdc9005148000000091007d57fbbec00dddfcc30fed517f9923ddb61ffdd900c0900f3d8000000090ffd6d80024c001adff691001577ff3e3fe3e1ff598fff61001b18000000090ffe997ffa84001f6004c0ffd3b7ff7e3fc5e200078ffe5f001b180000000910063b7fac73ffc99f6420ff8ab8031c40e041ffa9101c3500f3d8000000080fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d8000013c2,
   0xfffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800000ec20ffe99800584001f5ffb40ffd3b800823fc5e1fff88ffe5f001b18000000081000058000140000600021000017fffe400061fffe9000030000480000026a100b89800b1c016d1f6231006178031440528206690ffa1b00f3d8000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f0001980000480a1030437f56640284e07a00fd2877e9f63a49e1f4c19009db02db88000000090ffe1f805603fff2dfa940ffe2d7f86a4202e2003d8ff09700f3d80000000910003d8000f4000ddffa60fff998001a3ff6a200378fffcb000908000000181000058000140000600021000017fffe400061fffe9000030000480000039a10019d7f6a4403cddec540fc4477f41a458da1f6568fdebb02db88000000090fc0757fe2fc03509ea710fe7657eda83e1dc212f00ff5bf02db88000000181000058000140000600021000017fffe400061fffe9000030000480000d4aa1008237f7f2404065ec880fbe797f6b6458da1f6568fdebb02db88000000090ff3717fd7d40137df7aa0ff79d7fafa411fa1fa738ff87700f3d8000000090ff12b7f4c6c03459eab30fd69b7f0243adbc20b1310231f02db88000000090fe795801a8400cc9fa800fe7a57fd343f454203690fe7b500f3d8000000090ff011802c34010f5f6de0ff91d7fbc63fc8e1fa889010d700f3d8000000090ffe218003fc00201ff210ffdc17ffd4401b01ff8b100243001b18000000181000058000140000600021000017fffe400061fffe900003000048000004ba,
   0xff8457fc51401109f9720ff2ab7fa2c41c141fc250ff6b500f3d8000000091000617ffeb4000c9ffca0fff117fff0401141ffe80fff71000908000000091000258002bbfff8a00270fff6b7ffc03febc1fffa0fff8f00090800000009104fdb80137bfdc11f1110feefb7e91c411581ec9b100baf02db88000000090fede97fe67c012a1fa310fef697fa58416501fad21004fb00f3d8000000090fffd180031c0002dff9d0fffdd7ffee3ffbe1fff2900115000908000000a81000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000001ba1007d580441c00dddfcc31012af7f9923ddb620022900c0900f3d8000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000047a20ffe217ffc0c00201ff2110023f7ffd4401b020075100243001b18000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000004ba0ffa957fe884001cdfd741005cf801363fa42200258ff703005148000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800001c0a1002f38004ac00035ff7d1002c97ffa23fefe20037900321001b18000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f000198000005720ff7297ffae4003d1fe3c1002777fd8c3ff8820219100309005148000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800000ec20ffe99800584001f5ffb40ffd3b800823fc5e1fff88ffe5f001b18000000081000058000140000600021000017fffe400061fffe9000030000480000026a,
   0xff9bd7fba24047b5e6000fcd477fa5e4421e1f06b8fef9b02db880000000910194f7fd3b3ffaa5feea10075d7f7823eb8a1fa918ffb7700f3d8000000090ff845803af401109f972100d557fa2c41c14203db0ff6b500f3d8000000080fffff8000040000200000fffff8000040000200001000010000080000bcea0ffec37ff4bc00791fcd70ffc1d7ff2c405b81fe290ffcf7005148000000090ffbcd80020c00789fd010ffba37fefc4048c1fe05100267005148000000090ff713800babffde9fe4b0ff9038019c3ff641fead0ff7e7005148000001501000377fff9400072000e0fff777fff0400a82000c0fffd90004c800000e7a1002ad7ffe2c0019dff750ffd3780056401b61ff9b8ffd81001b18000000091000b37ff7b400141ff360ffe6d7ff6c403001ffdf0ffdbd001b1800000009101e557ffc6400239ff9c0fe19b7ff6c4036c200690fe1b500f3d8000001181001078002dc000e1ffa50fff8780068401501ffb210004b000e580000017210144b803e33ffb41fafa10062b7f86c415c01fba10ff1a500f3d8000000090ffe8d7ffe5c00275feeb1000377ff96400121ff478fff61001b18000000090ffe077ffda400225ff480ffe457ff663fdba2009a8fff7f001b18000000090fff6f8001cc0009dffa90fff7d7ffea3ffca2002b8fff35000908000000090ff8457fc51401109f9720ff2ab7fa2c41c141fc250ff6b500f3d8000000091000617ffeb4000c9ffca0fff117fff0401141ffe80fff71000908000000091000258002bbfff8a00270fff6b7ffc03febc1fffa0fff8f00090800000009,
   0xffe8d8001ac00275feeb0fffc97ff9640012200b88fff61001b18000000a81000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000044a10000180041c00281ff630ffd5f8005c3fc70200570fff43001b18000000701000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000033a0ffb51803774012adf8460feddd80332419621fcd19010d700f3d800000cd80ff7137ff45bffdea01b50ff9037fe643ff64201530ff7e700514800001bfa0fdd557f166c00f0a0dc30fdec57ea203a3fc204860fd03f02db88000000090fffd17ffcec0002dff9d1000237ffee3ffbe2000d900115000908000000a81000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000001ba0ffe558018240044dfcc81000f17feba405222012d8ff883005148000001501000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000012ea0ffea37ffe1400279fffe0ffcb37ffc83fc34200120ffead001b18000000090fe78f80cfe3fd8520b240fd82f7ea0c39b381f7f90ff15102db88000000090ff87b8012b40016dfdaa0ff9a17febe3fdde1ff0e900903005148000001501000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000158a0feff77fec2c01461f97b0fee777fb28416501fad21004fb00f3d8000000090ff9bd7fba24047b5e6000fcd477fa5e4421e1f06b8fef9b02db880000000910194f7fd3b3ffaa5feea10075d7f7823eb8a1fa918ffb7700f3d8000000090ff845803af401109f972100d557fa2c41c14203db0ff6b500f3d800000008,
   0x101ab97fe50bff6e9faef0ff3e97f910403cc205b20ff0eb00f3d80000000810000180000c0000200010fffff8000040000200001000030000180000237a1009a37ff96bffe31ff931003e37fd503fc581fe080ffc970051480000000910015d7ff7d4000e9feea0ffe9380004400841ffc70ffccd001b180000000910064d800e0c00519fdbf0ffe5d8023c3fa24201e30ffde700514800000cd80ff7137ff45bffdea01b50ff9037fe643ff64201530ff7e7005148000019da0fe4e17fe79c046f5f5a50fab2d7faee464c21f8d890166502db8800000e780ff7137ff45bffde9fe4b1006fd8019c3ff64201530ff7e700514800003382101e558003a40023a00640fe19b800944036c1ff970fe1b500f3d8000001181001078002dc000e1ffa50fff8780068401501ffb210004b000e58000007b210064d800e0c00519fdbf0ffe5d8023c3fa24201e30ffde70051480000003810011580004bfffc1fff70fff157ffd0400601ffdc1000df000908000019da100d45801314015b9fc0e0fe6558037c3e14c2033f1008b500f3d8000004981001078002dc000e2005b1000797ff98401501ffb210004b000e580000488210012d7ff7cc0010dfee70ffea97fff23ff2e2003d900321001b18000000a81000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000004f20ffe8d8001ac00275feeb0fffc97ff9640012200b88fff61001b18000000a81000377fff9400072000e0fff777fff0400a82000c0fffd90004c80000044a10000180041c00281ff630ffd5f8005c3fc70200570fff43001b1800000070,
   0xfff9f800154000c9ffca0fff11800103feec200180fff71000908000000091004197fef4c005ddfcef100065801863fbe61fe368ffb1d005148000000080fffff7fffec0000e00030ffff37fffe4001220001900005000088000005020ffeeb80004bfffc200090fff157ffd03ffa01ffdc1000df000908000000090ffe4f80084bfffd9ff290ffe817ff744021c2002d0ffd33001b18000000090ffeed80026400289ff140ffddd7ffe83fdb42008a0ffead001b18000000091000e97ff3540076a010a0ff7677feb03f4241ff580fff79005148000000090fec15802ccc00db5f7f10fef0f7fcce404621fbb79016e900f3d8000000180fffff7fffec0000e00030ffff37fffe400122000190000500008800001d521002597ff984000adff440ffd857ffb6401922000a8ffcdf001b180000000910003d8000f4000ddffa60fff998001a3ff6a200378fffcb000908000000300fffff7fffec0000e00030ffff37fffe40012200019000050000880000039a1001097ffcb400276004a0ffd0b7ff963fc2e1ffbf90009f001b18000000091000917ffe3c0009dffa90fff7d80016400361ffd48fff35000908000000090fc9217f4a1401c71f0020ffb9f7e9183b99820e0a101d3102db88000000080fffff7fffec0000e00030ffff37fffe4001220001900005000088000024fa101ab97fe50bff6e9faef0ff3e97f910403cc205b20ff0eb00f3d80000000810000180000c0000200010fffff8000040000200001000030000180000237a1009a37ff96bffe31ff931003e37fd503fc581fe080ffc9700514800000009,
   0x10000180002c00029fffb0fffd1800044003c1fffd1000030001980000055a0fe98b8026dc00c8df8d30fed517fc42404621fbb79016e900f3d8000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000089a0ffd358063cc044d9dfe91008db7fe103f2d41edd61022bf02db88000000300fffff7fffec0000e00030ffff37fffe40012200019000050000880001124a1003178001f3fff05ff861000cb7ff223ff9a200b29000ff001b180000002810000180002c00029fffb0fffd1800044003c1fffd1000030001980000045a0fff177fe453ffde9fd1a1002397fe643f8bc1ffa9100819005148000000180fffff7fffec0000e00030ffff37fffe4001220001900005000088000010721000d97ffd840029600dc0ffdfb7ffa63fd4e1ff718fffdf001b180000000810000180000c00001ffff1000018000040000200001000030000180000034a0ffe4f8006bc00169fef70ffe817ffc43ffc4200690ffd33001b18000000090ffd5380059bfff7dff830ffd897ff763fe1a1ffbc9002c1001b18000000090ff70780074400349fe580ffcd77fd903feec1fdfc1003f9005148000000090ff9b380150bffda9ff810ffb5d7fd6c3f6641fee31003e700514800000009100ef57fbdb400a32016a0ff3d57f8043dfd81fcb51002e500f3d8000000090fff9f800154000c9ffca0fff11800103feec200180fff71000908000000091004197fef4c005ddfcef100065801863fbe61fe368ffb1d005148000000080fffff7fffec0000e00030ffff37fffe400122000190000500008800000502,
   0xfc885808e2c02ae1fdc5103e7b7ecd03a7501f67c0fdd8f02db880000000810000180002c00029fffb0fffd1800044003c1fffd10000300019800001b3a0fcb857f8ddc03381ff650fb3a57f17c3a450206810fd4ef02db88000000091007398051fc004fa04311002e97f7f03dec4201f20ff56b00f3d80000000810000180002c00029fffb0fffd1800044003c1fffd1000030001980000022a1003498001d40006e004a0ffdb57ff523ffe2200858ffd9f001b180000000810000180000c00001ffff1000018000040000200001000030000180000022a100d757fbd9400b71f66e0ff255800e43fb38202fd101ae500f3d8000019680ffecd801c8bfffda013f10003d7fd4040b9420042100387005148000052f21007c380104bffd71ffb70ffc037fd50407f81fe681002970051480000000810000180000c00001ffff1000018000040000200001000030000180000085a10024d8004ec00175ff531002c97ffee401f22002e8ffd21001b180000000810000180002c00029fffb0fffd1800044003c1fffd100003000198000000920ffab5803734012a1fa1a0fead58041c3e1702022b0ff1a500f3d8000000080fffff7fffec0000e00030ffff37fffe400122000190000500008800000eaa1002e9800233ffebdff661000b57ff2e3ff9a200b29000ff001b180000002810000180002c00029fffb0fffd1800044003c1fffd1000030001980000055a0fe98b8026dc00c8df8d30fed517fc42404621fbb79016e900f3d8000000080fffff7fffec0000e00030ffff37fffe40012200019000050000880000089a,
   0x10003d7fff14000ddffa61000678001a3ff6a1ffc88fffcb00090800000068100017800083ffffe00040ffff57fff2400361fffb90000f0001980000039a1002ff7ffc1bfff61ff830ffe817ff383ff101ff6a1001e3001b18000000090ff83d7f9724043f60dd80fb3397f72e39b3e1f8d88fe99b02db880000000910064d800e0c00519fdbf0ffe5d8023c3fa24201e30ffde700514800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000019da10010980035400275ffb60ffd0b8006a3fc2e2004090009f001b1800000068100017800083ffffe00040ffff57fff2400361fffb90000f0001980000076a0fef617f534c035e5e5070fe60d7f38643a4a1f2608fd1c502db88000000090ff3d1800e940166dfaee0fe5237ff9e3e2a2202e98ff2d700f3d8000000091000b9800be400789fd8c0ff977801043f6f42016b0ffd9900514800000008100017800083ffffe00040ffff57fff2400361fffb90000f000198000002721002ad7ffa3c0004dff6f0ffd977ff7e4019e200438ffd21001b18000000090fde5f7f3d2c028b5fe250fcc2d7ea4e3980e2069a8ff0e502db88000000091000ef8008abfff19fff50ffee17ff14403fc1ffcd100033001b180000000810000180000c00001ffff100001800004000020000100003000018000004fa0fc885808e2c02ae1fdc5103e7b7ecd03a7501f67c0fdd8f02db880000000810000180002c00029fffb0fffd1800044003c1fffd10000300019800001b3a0fcb857f8ddc03381ff650fb3a57f17c3a450206810fd4ef02db8800000009,
   0x100017800083ffffe00040ffff57fff2400361fffb90000f00019800005cb210015d7ffea400281ff541002838005c3fd001ff851000bd001b1800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000009620ffe558018240044dfcc81000f17feba405222012d8ff88300514800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000012ea0feff780366c00e31f70d0ff8c97fb90406d8204e00fec3b00f3d800000068100017800083ffffe00040ffff57fff2400361fffb90000f00019800003e7a0ffe0780026400225ff481001bb7ff663fdba1ff658fff7f001b1800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000008ca1000017ffbec00281ff631002a18005c3fc701ffa90fff43001b1800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000009aa0fd4317fe5b404119e3ca100ee17f3d83f55c1ec920ff0c102db88000000090fee4980122c01391fa050fe7577fe4c3e9c82039f0fee1b00f3d8000000090ffad77fed7c017f1f9510fe9977fd9841c981fbc20fffbb00f3d8000000090fff17801bb3ffde9fd1a0ffdc77fe643f8bc20057100819005148000000090fef15801efc012adf7610ff1717fcce3f77e2054a8fef2900f3d80000000910003d7fff14000ddffa61000678001a3ff6a1ffc88fffcb00090800000068100017800083ffffe00040ffff57fff2400361fffb90000f0001980000039a1002ff7ffc1bfff61ff830ffe817ff383ff101ff6a1001e3001b1800000009,
   0xfbcc18015bc03235eab90fe24d7ee12412121ed59901ae502db88000000090ffd4380098c00781fcd11002dd7feec3fb501fe05100237005148000000090ffe8d8008abffff600351000377ff0a3fc521ffb08fff61001b18000000091006c57f1a1c021c1e4bd0fe4c57f4303c460206e410468f02db8800000009101abf7fad1c04345ea350fbc937feda44bf61f43a8fd88502db88000000090ff9e180f8ac013eddfcd0ffb937fe02406ae2055c8fa82502db880000000810000180000c0000200010fffff8000040000200001000030000180000f8b20fffdb7ffecc000d9ffa9100095800083ff4c1ffd00fff8f000908000000a01000298000bc0006e002f10002b7ffee4004e1ffe390002d0004c80000013a100b277fb02c00249f6050ff4a97ff743fc9420069101e4b00f3d800000068100017800083ffffe00040ffff57fff2400361fffb90000f0001980000546a0fff3580255c0166df55b0ffb6f80062405be1fa22900d2900f3d800000068100017800083ffffe00040ffff57fff2400361fffb90000f00019800004d820ffda180779c0422de0d30fe993802a23e27e210de8fd6a502db8800000068100017800083ffffe00040ffff57fff2400361fffb90000f000198000120c21009b57ff8d401781f65a10092b802e43f4601f9bb1000a500f3d800000068100017800083ffffe00040ffff57fff2400361fffb90000f00019800005cb210015d7ffea400281ff541002838005c3fd001ff851000bd001b1800000068100017800083ffffe00040ffff57fff2400361fffb90000f00019800000962,
   0x1000298000bc0006e002f10002b7ffee4004e1ffe390002d0004c8000000ba0ffaeb801224004edff381005cf7fdae40a6e20127900183005148000000080fffcf80002c00001fffb0fffcf8000040000200001000330001980000018a100a457fbbb3ff359f99610074b7f94041b3c203b40ff41500f3d8000000080ffee17fffa400002000c0ffee1800004000020000100121000908000001420ffdd9800743fff9600bc1001457ff523fe0e1ff9b8ffd9f001b18000000080fffff80000c00001ffff0fffff8000040000200001000030000180000034a10157f80f36c01225e2b5101bad7f83242766202fb8fab8502db88000000280fffe97fffdc0000200050fffe980000400002000010001b0000d80000b5d20fef757fd75c0114df8bb0ff86f7f9e2412ae1fa6a8ffa6900f3d80000000910035380006c00086002b0ffd377ff763ff761ff959002c1001b18000000080fffff80000c00001ffff0fffff800004000020000100003000018000000a210121380fc53ff8d608c60ff2697e6e639682203348fe51b02db88000000090ff78b800fa4000e5fe280ff90f7fe7a4029a201128ff763005148000000090ff7c7800cec00325fe550ff7058002a3fb86200498ff69d005148000000090ffea38000140028a003e0ffcb3800183fc4c1ffd60ffead001b18000000090fbcc18015bc03235eab90fe24d7ee12412121ed59901ae502db88000000090ffd4380098c00781fcd11002dd7feec3fb501fe05100237005148000000090ffe8d8008abffff600351000377ff0a3fc521ffb08fff61001b1800000009,
   0xffd6d7ffffc001cdff391000297ff424001e200bb900021001b180000057a1003317ffe4bfff39ffc910017f7ff243fed41ff5b0ffeb3001b18000000091002cf7ffacbfffa9ffe91000617ff083fdb41ff640fffd3001b18000000090feb2f803bf400595f82e0fed637fd363fce21fd7f901c1700f3d8000000c00ffea58001dbfff3600651000417ff9a400722005b900099000e5800000d5a1016ab80f86c00979e91310189b7eecc449ec1fe950fbb9f02db88000000080fffe97fffdc0000200050fffe980000400002000010001b0000d8000010fa0fb90d809af3ff13def120fb8177f75a3d89a1fd0490547b02db88000000400ffea58001dbfff3600651000417ff9a400722005b900099000e5800000c8a10004d7fe88c004c9ffd10ffa237fd9c40c6c1fffd0fff67005148000000080fffff80000c00001ffff0fffff80000400002000010000300001800000f1a1001737ff97c001a6008f0ffea97ff3a4033620073900081001b18000000080fffff80000c00001ffff0fffff800004000020000100003000018000008c20ffe397ff92400145ff600fff7b7ff2e3fd362007f9000ff001b180000000810000180000c0000200010fffff800004000020000100003000018000008ba0fff878004a400265ff181001bb7ff9a3fd5a1ff7a9000ff001b18000000201000298000bc0006e002f10002b7ffee4004e1ffe390002d0004c8000000ba0ffaeb801224004edff381005cf7fdae40a6e20127900183005148000000080fffcf80002c00001fffb0fffcf8000040000200001000330001980000018a,
   0x1006bb7f42ac032920dab0fc9db7ede439ad81f9550fe7af02db88000000090ffe4f7ffa3c001ba00370ffd617ff683fc7c200240ffe53001b18000000090ff9a57ff2d40053dfeba0ffa617fdca3f75a201878ffe23005148000000090feb6b8022ac00f65f8150ff7117fa9e3fd961fa46900f0900f3d8000000090ffd538000fc001adff870ffd297ffa2401f21ff9b900261001b18000000281000977fffc40000a00081000677ffe04000c200181000690004c80000009a1019c77fd38bffc99fa4f0fe8777fce4402dc202730fe3cb00f3d8000000090fffd17ffefc000ddffdf0fff037ffe23feb6200168ffff5000908000000090ffeb17ffdcc00279ff290ffe1f7ff903fd84200960fffd3001b18000000090fff6f8002bbfffddffc70fff7d7ffc6400ea200108fff35000908000000090ffb9d8019ebfffc1fd430ffc1d7fe7840600200720ff7570051480000000910055d7fe79c00011fe330ffcc37fda440888200ed0ff9f7005148000000090ffdb38001ec001f5ff2d0ffe497ff7e4010e1ff629001a1001b18000000090ff7597ff57c0031dfe811000657fd56403f61fdf48ffe1d005148000000090ff8638012ec000a1fe430ffb437fdd4405a02014d0ff937005148000000090ffbcf7ff7440011a01180ffb9f7ffe0401a420018100531002b08000003080ffd6d7ffffc001cdff391000297ff424001e200bb900021001b180000057a1003317ffe4bfff39ffc910017f7ff243fed41ff5b0ffeb3001b18000000091002cf7ffacbfffa9ffe91000617ff083fdb41ff640fffd3001b1800000009,
   0xfff937ffc7c0028dff270ffde97ffaa402e21ff7d8fff61001b18000000090ffff9801ac3ffcf9fe180ffcd77fdb040a8c1ff940ffaf9005148000000090ffe078005c3ffe7e004c0ffe457ff3240336200738fff7f001b18000000a010000d7fff8400011fff00fffed7fffc3ffe82000310002d000198000006aa10002f7ffefc000de00210fff037ffe24014a200168ffff50009080000002810000b800043ffff9fff81000057fffc3fff4200031000150000d8000001620ffcd17fc57401215fe420fea637f9f63db5e2013f90011700f3d8000000090ffd317ffacbfffaa00171000617ff084024c1ff640fffd3001b180000005010000b800043ffff9fff81000057fffc3fff4200031000150000d8000003ca1002ad7ffbac00125ffc50ffd377ff7a4026a200408ffd81001b180000002810000b800043ffff9fff81000057fffc3fff4200031000150000d8000000b21001b17ffa3c001b9ffc90ffd617ff6840384200240ffe53001b180000001010000b800043ffff9fff81000057fffc3fff4200031000150000d80000009a1004317ff74400119fee80ffb9f7ffe03fe5c20018100531002b08000000e80fff33800243ffffdfff40fffd77ffae400f62002b8fffcb00090800000af20faa8580032c01a81f4850ffe5b7e7543ff701ec351001ef02db88000000091006bb7f42ac032920dab0fc9db7ede439ad81f9550fe7af02db88000000090ffe4f7ffa3c001ba00370ffd617ff683fc7c200240ffe53001b18000000090ff9a57ff2d40053dfeba0ffa617fdca3f75a201878ffe2300514800000009,
   0xffffb800013ffffe00020fffff7fffe40006200019000030000480000518a0ffff580025c000a1ffb50fff75800283ff102001e0fff5f000908000000300fffff7fffec0000e00030ffff37fffe40012200019000050000880000039a0fff4d8007ec00175fedb0fff09800123ff222005b8ffd21001b18000000091009957ffa4400235ff5c0ff60f7ffb24037e2001c8ff643005148000000090ffcad80006c00085ffd50ffd377ff764008a1ff959002c1001b180000000910120580311c047d1e2dd0fdfe5806b43d4c8212270ff6af02db88000000100fffff7fffec0000e00030ffff37fffe4001220001900005000088000060ea0ff0577fc7fc00df1fb3f0ff5097f8c43e4882046b10031b00f3d80000000810000180000c0000200010fffff80000400002000010000300001800004aaa0fffcf7ff73c00119ff770ffee17ff303fc4c2002a100153001b180000000910024d7ffd54001e1ff2a0ffe3380078400f01ff6a0ffe1d001b18000000080ffffb800013ffffe00020fffff7fffe4000620001900003000048000001d210029380000c001ce00c70fffd77ff423ffe21ff44900021001b180000000810000180000c00001ffff100001800004000020000100003000018000006121000257ffecc000d9ffa90fff6b7fff8400b41ffd00fff8f000908000000090fff937ffc7c0028dff270ffde97ffaa402e21ff7d8fff61001b18000000090ffff9801ac3ffcf9fe180ffcd77fdb040a8c1ff940ffaf9005148000000090ffe078005c3ffe7e004c0ffe457ff3240336200738fff7f001b18000000a0,
   0xfaa3180319401579f81e0fa8817fbd441b6c1fbad10566102db88000035a01000f57ff2dc00211fe250ffed57fff43ff28200871004bf002b08000948a80ffffb800013ffffe00020fffff7fffe4000620001900003000048062d57cb0fc2c3805b04030d5eaec0fbff97f852427d21f3b3903fdb02db88000000180ffffb800013ffffe00020fffff7fffe40006200019000030000480000738a0fc23180b83400e29f73a0fffe17e6983b3441f21a1011c102db88000000090fd85380e593ff475ef6a0fdcd77ebbe452f2205058fc71b02db88000000090fffd180010c000ddffdf1000fd7ffe23feb61ffe98ffff50009080000014810007380011bffff2001d0fff937ffec400481fff71000870004c8000002c20fd73f7f96c403b89fcf80fb0f17f2f839c4c205d60fe04102db88000000090ffd6d7ffdbc001adff690ffea97ff3e3fe3e200a68fff61001b180000000810000180000c0000200010fffff800004000020000100003000018000007120ff5698006fc01741f6bf0ff2f77fd843f1f0205f10ff95b00f3d8000000300fffff7fffec0000e00030ffff37fffe400122000190000500008800005cca0ffe8d7ff97c001a5ff710ffea97ff3a3fcca20073900081001b18000000091010e17fe4c40132df78c10036d8055e3f5921f9c88ffa5700f3d8000000180ffffb800013ffffe00020fffff7fffe40006200019000030000480000518a0ffff580025c000a1ffb50fff75800283ff102001e0fff5f000908000000300fffff7fffec0000e00030ffff37fffe40012200019000050000880000039a,
   0xffed980120c00665ff710ff81b801ca3f3ca2001c8ffe1d005148000001c80fffe780001400025fff61000257fffa4002a2000790000f000198000028080ffffb800013ffffe00020fffff7fffe400062000190000300004800018a4310006d80092c000bdfed31000897ffe6400962002e8ffcc1001b180000000810000180000c0000200010fffff800004000020000100003000018000008a20ffa1d80135c003d1fd6b0ff9038004c404c81ff671008f7005148000000680fffbd8000840000600041000197ffea400362000d90001b00028800000e4a0fb84f7fbac4029d1f0480fe4ef7ea4c42b381edd910095102db88000000091009e97ffd54001aa00ca1003677fd503ffc41fdf00ffc790051480000000810000180000c00001ffff100001800004000020000100003000018000006021048a17f95d4021720eda0ff8ff7e8a43d3781ee030ff45102db880000000810000180000c00001ffff10000180000400002000010000300001800003b7210029b80149400566009e1006617fdc63f42a200ac9000630051480000041810053b80035bfffaa00650ffacb7ffc8400b41ffdc10054f002b0800000ada10053b80035bfffaa00650ffacb7ffc8400b41ffdc10054f002b080000015010008f80024400079ffb81000c17ffec400b42000f0fff110009080000041a0faa3180319401579f81e0fa8817fbd441b6c1fbad10566102db88000035a01000f57ff2dc00211fe250ffed57fff43ff28200871004bf002b08000948a80ffffb800013ffffe00020fffff7fffe4000620001900003000048062d57cb,
   0xfffd180010c000ddffdf1000fd7ffe23feb61ffe98ffff5000908000000c80fffed7fffb40003e000a0fffb77fffa4005a2000490001b000288000002c20ff029801f4c01341fc170fe429801a041ce01fec810127b00f3d8000003981007398051fc004fa04311002e97f7f03dec4201f20ff56b00f3d80000026a100d757fbd9400b71f66e0ff255800e43fb38202fd101ae500f3d800000be80fffbd8000840000600041000197ffea400362000d90001b0002880007f8000ffff380008400011fff00fffed80004400181fffd10002d0001980008a2000fffff7fffec0000e00030ffff37fffe40012200019000050000880014928c10120b7ff70c013e606f70fefcf7fb2e3ee061fa7390078900f3d80000000810000180000c00001ffff10000180000400002000010000300001800001fc20fffd180010c000de00210fff038001e3feb61ffe98ffff5000908000000680fffbd8000840000600041000197ffea400362000d90001b000288000000b20ffdeb7f075c01479e28b100c2580a4c3d1ec1fb3b0faf9f02db8800000009102bcf7f5de402de1f27c0fb8d17f3a43a990200a5103a1102db880000000910091380995403badf6c61047e97f18a3953e1fc8f90169b02db88000000c80fffed7fffb40003e000a0fffb77fffa4005a2000490001b0002880000d82a0ffed980120c00665ff710ff81b801ca3f3ca2001c8ffe1d005148000001c80fffe780001400025fff61000257fffa4002a2000790000f000198000028080ffffb800013ffffe00020fffff7fffe400062000190000300004800018a43,
   0x1002d17fab34003d5f9060ffa9d7f97a41c3e1ffcb8fec1700f3d8000000090fe98b8026dc00c8df8d30fed517fc42404621fbb79016e900f3d8000000081000058000140000600021000017fffe400061fffe900003000048000011320fe06d7f11f3ff255ed621021177eca6452fe1fd138fc41b02db880000000810000180002c00029fffb0fffd1800044003c1fffd100003000198000007aa101ab37f38f402a660d5e0fd8577eade39f6a1f6b98fee7b02db88000000090ffec9802bac01572014b101a297fb9c3daf82008d0ffd1b00f3d80000002810000180002c00029fffb0fffd1800044003c1fffd1000030001980000270a1000e97fec7400609fc6e0ffee7800103ff34201981006f9005148000000081000058000140000600021000017fffe400061fffe900003000048000009e20ffef78009140004dff020fff4b7ff7e3fe0e1ffd19002df001b18000000091008397ff024001a9fe0c0ff7897ffb4402c41fff10ff619005148000000090ffff57ffdac000a1ffb510008b800283ff101ffe20fff5f000908000000181000058000140000600021000017fffe400061fffe9000030000480000039a1007398051fc004fa04311002e97f7f03dec4201f20ff56b00f3d80000041810053b80035bfffaa00650ffacb7ffc8400b41ffdc10054f002b0800000aca0fffd180010c000ddffdf1000fd7ffe23feb61ffe98ffff5000908000000c80fffed7fffb40003e000a0fffb77fffa4005a2000490001b000288000002c20ff029801f4c01341fc170fe429801a041ce01fec810127b00f3d800000398,
   0x10000180002c00029fffb0fffd1800044003c1fffd100003000198000064420ffcad7ffe43fffda00380ffd437ff744003c1ff971002cd001b18000005380fff697fffc400009fff81000677ffe03fff4200181000690004c800001da00ffff5800043ffff9fff80ffffb800044000c200031000150000d80000396b1004797fee4400569ffa80ff8577fe183f4e41ff821003f9005148000000091000ef8008abfff19fff50ffee17ff14403fc1ffcd100033001b18000000100ffff5800043ffff9fff80ffffb800044000c200031000150000d8000001aa0fbe1d808a84020e5edbc0ff8397ea5642d06210a28fdebb02db880000000810000180002c00029fffb0fffd1800044003c1fffd1000030001980000113a100247801be4000c9fcb41002777ff143fbec1fff7100999005148000000181000058000140000600021000017fffe400061fffe90000300004800001fd210181d7f356402a05e1180fe5798012a3f19620ae1904b7b02db88000000181000058000140000600021000017fffe400061fffe90000300004800010a7a1003e97fffb4007a9fd260ffac7800f43fa24201e3100219005148000000181000058000140000600021000017fffe400061fffe90000300004800001ea2103f4f809953fe14a06260fbfff7edd43b20c207e30fc96102db88000000091002d17fab34003d5f9060ffa9d7f97a41c3e1ffcb8fec1700f3d8000000090fe98b8026dc00c8df8d30fed517fc42404621fbb79016e900f3d8000000081000058000140000600021000017fffe400061fffe90000300004800001132,
   0xff51f8042e400cf5f6000ff5137ff1a404021fc929019d700f3d8000000180ffffb800013ffffe00020fffff7fffe400062000190000300004800004aaa0ffd317ffacbfffaa00171000617ff084024c1ff640fffd3001b18000000300ffff5800043ffff9fff80ffffb800044000c200031000150000d8000003ca0fddcf806d3403da9fcc60fad6180b00398bc1fe8c0fdd4102db88000000081000058000140000600021000017fffe400061fffe900003000048000036821053ed7fdb33fe455f3560fd4697eb3a4073e1eed3902d1b02db88000000090fc9217f4a1401c71f0020ffb9f7e9183b99820e0a101d3102db88000000501000117fffe40004200040fffb17fffc40060200030ffff100028800006eea1000238002d40006dffa61000597ffe23ff5e1ffe99000eb000908000000081000058000140000600021000017fffe400061fffe9000030000480000013a0ffab57fae1c00675ff1b0ff86f7f782424a21fec08ffee900f3d8000000180ffff5800043ffff9fff80ffffb800044000c200031000150000d8000014da1002ad7ffbac00125ffc50ffd377ff7a4026a200408ffd81001b180000000810000580001400005fffe0fffff80002400061fffe900003000048000001620fff8f80b2640361205d410412f7ee1c391d8202850ff45102db880000002810000180002c00029fffb0fffd1800044003c1fffd100003000198000064420ffcad7ffe43fffda00380ffd437ff744003c1ff971002cd001b18000005380fff697fffc400009fff81000677ffe03fff4200181000690004c800001da0,
   0x10000180000c0000200010fffff800004000020000100003000018000063a21010617f9db4043c20df60fb6ff7f4ec39d001f6c10ffe1102db88000000090fc81b803b3c03891f2270fada57fe1044a881f8b0103b4f02db88000001080fffa580002400065ffe01000617ffea40066200199000330004c80000a2fa0fffad7ff85c001a600230ffdf77ff3a4041a1fffe900081001b180000000810000180000c00001ffff100001800004000020000100003000018000006920ffc4780173c003d5fcb70ffbe57fff23fdde200f18ff6fd005148000000091002dd7ffb0400051ff600ffd1d7fff83ff882000610035d001b18000000580ffea580032bfffb6003b1000417ff86401322004c900099000e58000000921004197fef4c005ddfcef100065801863fbe61fe368ffb1d005148000000080ffffb800013ffffe00020fffff7fffe400062000190000300004800000a020ffbe77feb8c004c5fed90ffb257fd9a3f5562012190005d005148000000090fbd5f80673402991ea1a0fce9f7f2d040b581f154103cb102db88000000091049c37f7583fed55f4ec0ff8c77e74a3ca121ef5a90169b02db88000000090fb421808e9400691feae1008e17e5c03c1a81ef980ffab102db88000000091003017ffbdbfff91ff7b0ffdbf7ff683ff581ff8e1002a3001b18000000090ff51f8042e400cf5f6000ff5137ff1a404021fc929019d700f3d8000000180ffffb800013ffffe00020fffff7fffe400062000190000300004800004aaa0ffd317ffacbfffaa00171000617ff084024c1ff640fffd3001b1800000030,
   0x100d757fbd9400b71f66e0ff255800e43fb38202fd101ae500f3d8000792c01012858042a3ffb7204ac0ff0457f980418d81fd901013c500f3d80008e8c80fffa580002400065ffe01000617ffea40066200199000330004c80176417b0ffcbd7ff48c00721ff710ff7237fea440ba01ff611002370051480000000810000180000c00001ffff10000180000400002000010000300001800000b0a1007398051fc004fa04311002e97f7f03dec4201f20ff56b00f3d8000000080fffff8000040000200000fffff800004000020000100001000008000040ca0fe78f80f803ff8e1e2800fe60f7f8383dd502002a1056f102db88000000180fffff7fffec0000e00030ffff37fffe400122000190000500008800008d220fb07b7fc22c02041f0451033857ee603f6a01f0580fc88f02db880000000810000180000c0000200010fffff80000400002000010000300001800008a5a0ffed980120c00665ff710ff81b801ca3f3ca2001c8ffe1d005148000001b80ffea580032bfffb6003b1000417ff86401322004c900099000e5800000a620ffed37ff73bfff75fef91001577ffae3fe6e1fff5900321001b18000000080fffff7fffec0000e00030ffff37fffe4001220001900005000088000001ba1037ff7f3e7bfecf6023f10220d7e7923a7ce1f5218fe66502db880000000810000180000c0000200010fffff800004000020000100003000018000063a21010617f9db4043c20df60fb6ff7f4ec39d001f6c10ffe1102db88000000090fc81b803b3c03891f2270fada57fe1044a881f8b0103b4f02db8800000108,
   0x10003580009c0001a000d0fffc58000c3ffc42000310003f0002880000067210030d7ffbdc0000e001d1000897ff0a3fe3e1ff598fff61001b18000000090ffd3180023c00169ff870ffcff7ffc43fe5c2004b0ffd33001b18000000090ffe397ff92400145ff600fff7b7ff2e3fd362007f9000ff001b180000005010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d8000008ba1007037fec7bffdf1fd710ffa237fed43fe681ff011008f7005148000000100fffff80001c0000e000310000d7fffe400121fffe9000050000880000078a0ffeed7ffda400289ff141002237ffe83fdb41ff760ffead001b180000002810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000053a1002597ffa240010dff300ffd858000e401021ffc88ffcdf001b180000000910041f805023ff775fb780ff8137f85a3de82201ba900ad700f3d8000000090ffd6d80000c001cdff390fffd77ff424001e1ff44900021001b18000000090ff01180029401535f7f20ff0dd7fc1e40f4e1fa4690089700f3d8000000090ffeb17ffb4c00229fee71000617ffa04006c1ff5e0ffe53001b18000000090fb63180925400c99f1aa0fb99f80c203d45c1fa240fb04102db88000000090fbe8b8014fc033c9ec610fcc7b7f1343d954210470fd69f02db8800000009100d757fbd9400b71f66e0ff255800e43fb38202fd101ae500f3d8000792c01012858042a3ffb7204ac0ff0457f980418d81fd901013c500f3d80008e8c80fffa580002400065ffe01000617ffea40066200199000330004c80176417b,
   0x10000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000081a0ffd0d800413fff51ffa20ffd137ff9c3fe681ffcd1002fd001b18000000080fffff80001c0000e000310000d7fffe400121fffe900005000088000000da10015d800834000e9feea10016d8000440084200390ffccd001b18000000f81000738000ec0003200230fff937fff43ffe81fff11000870004c80000080210029b7feb7400566009e0ff99f7fdc63f42a1ff53900063005148000000091000fd800153fffc5ffd61000677ffba3ffa62003490008b000908000000f81000738000ec0003200230fff937fff43ffe81fff11000870004c8000001ca101dab800febffc9dfeed0ffa117f76a3f84a2065b8ffac900f3d8000000f81000738000ec0003200230fff937fff43ffe81fff11000870004c8000012e20fc4c57feb2c03891e765100a5b7ef243fc281ec650ff3af02db88000000090fffdb7ffecc000d9ffa9100095800083ff4c1ffd00fff8f0009080000005010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d8000003aa0ff9e380155c00271fd2b0ffafd7feec3fe681ff011008f7005148000000300fffff80001c0000e000310000d7fffe400121fffe900005000088000018ca0ffff58055dc0024dfa051002517f8b641f0e200588fef2900f3d80000001810003580009c0001a000d0fffc58000c3ffc42000310003f0002880000067210030d7ffbdc0000e001d1000897ff0a3fe3e1ff598fff61001b18000000090ffd3180023c00169ff870ffcff7ffc43fe5c2004b0ffd33001b1800000009,
   0x1000058000140000600021000017fffe400061fffe9000030000480000032210077b8007940052e026e0ffd617fdfa3ffbe2020b8ffc43005148000000a81000138000bc00071ffd70fffad80010400781ffe81000270004c80000131a100053800303fffd5ffac1000297ffd23ff52200139000eb000908000000181000058000140000600021000017fffe400061fffe9000030000480000038a0ff1df7f9b74043d1f96e0faee17f510393b8204ec0ffab102db88000000090ffab5803734012a1fa1a0fead58041c3e1702022b0ff1a500f3d8000000081000058000140000600021000017fffe400061fffe90000300004800001d521001a38007f3fff39ff6e0fffed7ff243fcf42006910014d001b18000000081000058000140000600021000017fffe400061fffe900003000048000002e20fe32b8006a4007d9fd340fe8c57fac8407441fbc210169500f3d8000000090fbde17fab9c02d75ff4d0fb06d7f30244d521f8b19038e502db880000000810000d80008400011fff01000137fffc3ffe81fffd10002d000198000004e21001f77fe6dc017c1f73b0feea97fef43ea702051310085b00f3d80000001010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d8000013ca0ffe077ff904000fdff740fffc57ff223fd362007f9000ff001b180000005010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000081a0ffd0d800413fff51ffa20ffd137ff9c3fe681ffcd1002fd001b18000000080fffff80001c0000e000310000d7fffe400121fffe900005000088000000da,
   0xfffff8000040000200000fffff80000400002000010000100000800007aeb0ffb198017dc00255fced0ffac580026402521ff869009bd00514800005bb00ffbc3800e4c00651ff771008037fe4040b28200cc100297005148000049781000058000140000600021000017fffe400061fffe9000030000480031b50b0fb78380080402d75ec4c0ffa797eb22401621ec3f90061b02db8800000009100bff7fde84014bdfe7c0fe3ed7fcce3de161ffd4900cb700f3d80000000910190d7f4af40313e06e60fc6e97ec2a396fa1f9239001fb02db88000000091018917fdb3400a35f9c60fea1d8036a404ce1fc5f8fe6d700f3d80000000910263b7f1bdbfefd204bb101b857e720464682072c10174f02db88000015800ffb198017dc00255fced0ffac580026402521ff869009bd0051480000abba0fffff80041c00281ff631002a17ffa440390200570fff43001b18000005401000138000bc00071ffd70fffad80010400781ffe81000270004c800001c481000058000140000600021000017fffe400061fffe9000030000480000c5fb0ffe197ff45c0076dfc931002fb7ffce402ee201e790047d005148000001080ffcad7ffe43fffda00380ffd437ff744003c1ff971002cd001b1800000bc210015d80016400281ff540ffd7d8005c3fd002007b1000bd001b18000000081000058000140000600021000017fffe400061fffe9000030000480000032210077b8007940052e026e0ffd617fdfa3ffbe2020b8ffc43005148000000a81000138000bc00071ffd70fffad80010400781ffe81000270004c80000131a,
   0x10002f80000c00011ffff0fffcf80004400181fffd0fffd30001980002f5a810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d80008e4840ff6178004a400141ff6c0fff777fd1c3fe201fdd51000c9005148000000090fff9f8001b4000b9ffd60fff11800203fed42000c0fff71000908000000180ffffb800013ffffe00020fffff7fffe4000620001900003000048000002e21005997ff354005e1fd160ffb19800f8402701fe560ff9a9005148000000091000018004ec00261ff7d0ffd5f800743fc40200450fff43001b18000000080ffffb800013ffffe00020fffff7fffe40006200019000030000480000030a1018d37f0a53ff475e3160feea97f54e427d2204ea8fad9b02db88000000090fb1b1807874010a9f0f20fd1617ece83e7041f1ae103bc102db88000000090ff0ab803cec00c65f8d51001917f9723eb661fb57900d8900f3d80000000910030b7fc5dc01235f57b100251801ca3f8ce1fb278fec2900f3d8000000091002937ff9cbfffee00011000297ff06402b22008e900021001b18000000a81000138000bc00071ffd70fffad80010400781ffe81000270004c8000003a20ffe197ff45c0076dfc931002fb7ffce402ee201e790047d005148000000181000058000140000600021000017fffe400061fffe900003000048000017800fffff8000040000200000fffff80000400002000010000100000800007aeb0ffb198017dc00255fced0ffac580026402521ff869009bd00514800005bb00ffbc3800e4c00651ff771008037fe4040b28200cc10029700514800004978,
   0x10001980000c0000a00011000177fffc4000c1fffd0fffeb0000d8000026520ff7297ffae4003d1fe3c1002777fd8c3ff88202191003090051480000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d800000ec21010397fba7c00669faa10fef697fa104198c201860feaeb00f3d8000000091007198002f4005e2005e0ff5e7800203f7301ffe81007290051480000000810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d8000002f20fdadb7f918c03c51e70f1039fb7fe9c436d820cc31035af02db88000000380fffe77fffb40001dfffe0fffdb7fff6400361fffb90000f00019800007e6a0ffe99800584001f5ffb40ffd3b800823fc5e1fff88ffe5f001b18000000080ffffb800013ffffe00020fffff7fffe40006200019000030000480000026a0ffb9d7fea1c00401fcc31003e37ff683ffa01feda0ff7570051480000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d800001a6a0fef75802d5c0104df8030febaf7ff4e40ebe1fc839016e900f3d80000000810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d800000ec21002d180006c00189ff63100181800b83ff1c1ff58100153001b1800000ba810014580038c0002dffa11000df80056400de1ffcb900159000e58000075c010002f80000c00011ffff0fffcf80004400181fffd0fffd30001980002f5a810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d80008e4840ff6178004a400141ff6c0fff777fd1c3fe201fdd51000c900514800000009,
   0xfffdb8002bbfff89ffd90fff6b7ffc0401441fffa0fff8f0009080000000810000180000c00001ffff1000018000040000200001000030000180000007a0ffaef7fafb3ff7f5ff1a100a5d7f7c23db52200d990041700f3d80000014810007380011bffff2001d0fff937ffec400481fff71000870004c80000381a0fc53180905402729e7da0fe3ff7f06c412e420f450fc7e102db880000000810000180000c0000200010fffff8000040000200001000030000180000a80210047b80ec9c01df1e5ad10189b7f26c440c8205f70fbaaf02db880000014810007380011bffff2001d0fff937ffec400481fff71000870004c800007c3a0fc3bd8082c402995ea140ff8c77ecb63db8e1eefd90241b02db8800000009101ccd7f4e54030e5e3b20fd4697fdea3d6f620adb9044bb02db88000001c01000377ffeec0005600230fffcb7ffe24007e2001690002d0004c80001192a1013337f411402fdde2b20fdc177fbe63d6f620adb9044bb02db88000001c01000377ffeec0005600230fffcb7ffe24007e2001690002d0004c80001212a0fe84f80e2d401e39fb4610229f7e7e0395141fa241002c102db880000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d80000b4620feceb80264c00ff5f8c10fe9f17fea240ebe1fc839016e900f3d80000001810001980000c0000a00011000177fffc4000c1fffd0fffeb0000d8000026520ff7297ffae4003d1fe3c1002777fd8c3ff88202191003090051480000000810001980000c00009ffff0fffe9800044000c1fffd0fffeb0000d800000ec2,
   0x10001f8000cbfffedffe71000137fff63ffe220007900045000288000000420fe83b7feaf400e59fa520ff8ab7f8d43f364206330ffe3500f3d8000000081000078000140000200020ffff980000400002000010000900004800001f221034ff7f2d4c00155e6c70fccb37f8b241a5e202e68fa82502db88000000090fff937ffda4002a9ff440ffd7d7ffbc4033c1ff8b0fffcd001b18000000090fff7b80022c00089ffe51000957ffbc3fed41ffdf0fffef000908000000101000078000140000200020ffff98000040000200001000090000480000026a0ffd6d7ff9dbfffbdffdb1000f77ff12402a61ff7a8fff01001b18000000080fffff80000c00001ffff0fffff800004000020000100003000018000002621000317faf74008ddfca20ff5a37f8323dc8a200b29008f700f3d80000000910120580311c047d1e2dd0fdfe5806b43d4c8212270ff6af02db88000017801012858042a3ffb7204ac0ff0457f980418d81fd901013c500f3d8000060ea0ffff580025c000a1ffb50fff75800283ff102001e0fff5f000908000001c01000377ffeec0005600230fffcb7ffe24007e2001690002d0004c80000039a0fc3e17facbc032ddfdc10fb00d7f352454061f8cf90328502db88000000100ffff57ffffc00015fff91000117fffe40012200049000090000d800002f0a0fffdb8002bbfff89ffd90fff6b7ffc0401441fffa0fff8f0009080000000810000180000c00001ffff1000018000040000200001000030000180000007a0ffaef7fafb3ff7f5ff1a100a5d7f7c23db52200d990041700f3d800000148,
   0xff5698006fc01741f6bf0ff2f77fd843f1f0205f10ff95b00f3d80000014810007380011bffff2001d0fff937ffec400481fff71000870004c800005cca10005f8008cc0011201270fffff7ffbc3fef82004b0ffd03001b18000000080fffff80000c00001ffff0fffff800004000020000100003000018000007da10083980065bffb7dfea50ffac57fdbe3fa66201d28ffc9d00514800000009100bb97fb17c003b9f6210ff3e97ff78404441ff400fe1eb00f3d8000000090fac137fec1401d15f6660fd0a97ead241d821ef2190295b02db88000000091007d57fb46400a19f90c0ff1bb7fab041adc1ff4c0feb1500f3d800000009103bcb7f9acc03059f7370fabdb7f8903b0ec1ffd61040bf02db88000000300fffff80001c0000e000310000d7fffe400121fffe9000050000880000afba0fff0f7ffffc002a9fee10fff3f7ffbc400e41ff49100033001b180000000910016d7ff52c00799fc750ffea380048401141fdfc0ffc07005148000000090fddcf7fea94044f9ed620fba817f80c3ae9420cc30fea6102db88000000090ffbff80cf2402c99fdbc10364f7ead8390641fe7a1002c102db88000000081000078000140000200020ffff98000040000200001000090000480000537a10009180001c000ce004b0fff637ffde3ff5e1ffcb9000550009080000002810001f8000cbfffedffe71000137fff63ffe220007900045000288000000420fe83b7feaf400e59fa520ff8ab7f8d43f364206330ffe3500f3d8000000081000078000140000200020ffff980000400002000010000900004800001f22,
   0x10007380011bffff2001d0fff937ffec400481fff71000870004c800000a9210009180025bfff9600030fff637ffba401321ffe69000550009080000000810000180000c00001ffff100001800004000020000100003000018000001b20ffed9801c33ffeb1fd3a0ffe197fe383f8382001e1007e900514800000009100c61804e83ffe15f77410096d7fb623ef0e201cf9019d700f3d8000004b00fffc57ffd0c0012e00410ffe9f7ffbe401fe20019900099000e5800005afa0fe76f7ff3b400e4df9fe0ffba37f8ce4076e1f98990011700f3d8000000091039df7f8d9402f71e74e0fd31f80b1040e281f1240fc4b102db88000000080ffffb800013ffffe00020fffff7fffe400062000190000300004800003b920ffec9800654001d5ff260ffdcb800423fd7e200468ffd9f001b18000000091002937ffc23ffe99ff440fff5d7ff40400e4200a80ffead001b180000014810007380011bffff2001d0fff937ffec400481fff71000870004c8000004b20fefc77fe77c013d9f6e11006177fba83ff4c1f9d00ff56b00f3d8000000091000ef7ffbac00259fedb0fff3f800304006c1ff5e0ffe53001b18000000090fef75802d5c0104df8030febaf7ff4e40ebe1fc839016e900f3d8000000080ffff580003c0000e00011000117fffa4001e200019000090000d8000007620ff5698006fc01741f6bf0ff2f77fd843f1f0205f10ff95b00f3d80000014810007380011bffff2001d0fff937ffec400481fff71000870004c800005cca10005f8008cc0011201270fffff7ffbc3fef82004b0ffd03001b1800000008,
   0xfffff7ffbec00281ff630ffd5f7ffa4403901ffa90fff43001b18000000091005cb7ff08400525fd4c0ff971800624041a1fecf8ff82300514800000009100a27800053fffb1fff60ff7677fe703ff882012c0ff769005148000000090ffd357f9c3c044d9dfe90ff7257fe103f2d42122a1022bf02db88000000781000017fffdc0002a00050fffd17fffc4003c200031000030001980001124a1000237ffd340006dffa60fffa77ffe23ff5e200169000eb000908000000281000017fffdc0002a00050fffd17fffc4003c200031000030001980000013a0ffdb380013400201ff260ffecd7ff68400c01ff5210011d001b18000000090fff337fffa4000a5ffb81000297ffc63fffa1ffc28fffcb0009080000000910077b7ff8740052dfd920ffd61802063ffbe1fdf48ffc430051480000131810077b7ff8740052e026e10029f7fdfa3ffbe1fdf48ffc43005148000013ca0ffe19800bac0076dfc930ffd057ffce402ee1fe1890047d005148000000180ffffb800013ffffe00020fffff7fffe4000620001900003000048000017820feceb80264c00ff5f8c10fe9f17fea240ebe1fc839016e900f3d8000000180ffff580003c0000e00011000117fffa4001e200019000090000d80000132a1000cd8008f4000c1ff1e1001337ff703fd601fff410029d001b180000014810007380011bffff2001d0fff937ffec400481fff71000870004c800000a9210009180025bfff9600030fff637ffba401321ffe69000550009080000000810000180000c00001ffff100001800004000020000100003000018000001b2,
   0xff9c580188401751f5f00ff5857ff203f508205e80ff5c500f3d80000002810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d800002f920ffa957fe884001cdfd741005cf801363fa42200258ff703005148000000281000017fffdc0002a00050fffd17fffc4003c200031000030001980000095a0ffbe18008240188df7d010132d7fe8e3e8421fae88fff9700f3d80000005010000b8000440000a00080ffffb7fffc4000c1fffd1000150000d80000612a1003497ffdb3fffedffc60ffdb57ff4e400a2200828ffd9f001b180000000910003d7fff14000ddffa61000678001a3ff6a1ffc88fffcb000908000000181000017fffdc0002a00050fffd17fffc4003c20003100003000198000000ba0ffe5d7ffe6400261fef410007d7ff8c40030200b71000bd001b18000000181000017fffdc0002a00050fffd17fffc4003c20003100003000198000001a20fe981802c0400afdf8f40ff46d7fa3e3f9ca1fae89012b700f3d800000009100ef580425400a32016a100c2b7f8043dfd82034b1002e500f3d800000ab8100965800af3fffe6015e0ff6a1800323ffd620025900a2300514800001f920fc92180b5f401c71f0021004617e9183b9981f1f6101d3102db880000000910056f7feab4017b600920fe29d7fdb63db521ff5c9004d700f3d8000000090fffff7ffbec00281ff630ffd5f7ffa4403901ffa90fff43001b18000000091005cb7ff08400525fd4c0ff971800624041a1fecf8ff82300514800000009100a27800053fffb1fff60ff7677fe703ff882012c0ff76900514800000009,
   0xfa85f80419c009d5f7530fc56d7ed0240afe20e598fc1a502db88000000091006738010bbffbc9ffe70ff97d7fdc03f6642011a0ffc07005148000000091000e97fe37400089fd8e0ffee77fde03f6f41fff41006f90051480000000910082d80041bffb39fe030ffe437fd9c3fd54202250fff670051480000014810007380011bffff2001d0fff937ffec400481fff71000870004c80000137a0ff7dd800f5c00241fdeb0ffa237fe503fe201fea41007d7005148000000090fff4d80085400141ff360ffe6d800943fd00200210ffdbd001b18000000081000017fffdc0002a00050fffd17fffc4003c20003100003000198000000b210334d7f3ed401aa5ecd60fc3577f3f2440b6200e28fb57b02db88000000091018cb7fd1ebffa4df9e30fec6f7fb763fb321fc5f90192900f3d800000009102dc580d7dbfeed1f1851002057e868452f81f51a0fdccf02db88000000090ff10b8045fc007e5f8090fee4f803023eec6200708fe50900f3d8000000091007697facbc0023200d70ffdd77f7403dbe81fe5c0ffe3b00f3d8000000090ffbc37ff1bc00651ff770ff7fd7fe4040b281ff34100297005148000002c010002f7ffcec0002dff9d0fffdd80012400422000d90011500090800000a9a1002637ffb6400171ff2c0ffddd80058400a81ff8e0ffd5d001b18000000090ff9c580188401751f5f00ff5857ff203f508205e80ff5c500f3d80000002810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d800002f920ffa957fe884001cdfd741005cf801363fa42200258ff70300514800000028,
   0xffdb38006fbfffbdffd10fff177ff12402fa200768fff01001b18000000080ffff980001400001fffe0ffff9800004000020000100009000048000001420fef9f7f71dc03cede0731012ad7fdfa40df22100990346502db88000002480fff297ffbd40026600320ffcf57ff9a403f6200079000ff001b1800004df20fff7b80022bfff7a001b0fff6b7ffbc4012c200210fffef000908000000100ffff980001400001fffe0ffff98000040000200001000090000480000026a100dcf7f7c1403f39ed420fbc617f6f83a654208b210254102db88000000090ffff580025c000a2004b10008b7ffd83ff102001e0fff5f000908000000080fffd180003c00001fff90fffd18000040000200001000330001980000002a0fd8e180e27bfef45e5910fd40d7f7a23d4da200f190544502db88000000180ffffb800013ffffe00020fffff7fffe400062000190000300004800010d020ffd178004d3fffbe00461000b57ff12401e62009d9000ff001b18000000380fffd180003c00001fff90fffd1800004000020000100033000198000004ba10142980378c00992080f0fed897fd9c40228203150fe51b00f3d80000000810000180000c00001ffff1000018000040000200001000030000180000435a100f0b7fc84c00e7df6a10ff531803063ff6a1fb8a8fe98900f3d8000000090fa85f80419c009d5f7530fc56d7ed0240afe20e598fc1a502db88000000091006738010bbffbc9ffe70ff97d7fdc03f6642011a0ffc07005148000000091000e97fe37400089fd8e0ffee77fde03f6f41fff41006f900514800000009,
   0x1001c77ff9240014600a00fff7b7ff2e402ca2007f9000ff001b18000000100fffe780001400025fff61000257fffa4002a2000790000f000198000000d80ffff980001400001fffe0ffff9800004000020000100009000048000008bb105915803a5c00089f9051056057f9184075c1fafc0fa7bf02db880000017010030d8001f40011200620ffced7ffbc3fec81ffbb1002fd001b1800002e0a0fed71800ef401345f7820fff637fa96403662067f8ffb7700f3d80000014810007380011bffff2001d0fff937ffec400481fff71000870004c800003f6a0ffdb38006fbfffbdffd10fff177ff12402fa200768fff01001b18000000080ffff980001400001fffe0ffff9800004000020000100009000048000001420fef9f7f71dc03cede0731012ad7fdfa40df22100990346502db8800000248]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def codes17L4 (r : V) : ℕ :=
  if r == (1,0,0) then 0x10020020481701003054010000b0280e0680c0180500c150040001805038130081208010020070341702c0e03c0c0342102c080241a05c0600c1504c02048160200704c0204803054010000d0580e02809068190181502800068190180503013008120200703c17010030800c03c1b0340802c0a0240400c060140004c02038060141704c02054010000f0580e0700b02809040080040b02809038190180505013008070601703c03054120442103c0801c1802c0a00c15004060141404c02064060140304c02000200580e06c0d0440b0280801c000780b02809030190180502013008120100305401008120400801c1805c0400c1500400064060381404c17010030540104c020480e0700f0440d040080280906c0d0380b028090681901805050130080305401000130080801c1805c0400c150040a02416038060141402403054060141404c020480c0440f0400801c0b0280f0380d0300b028090200701805010030080100000 else
  if r == (1,0,459) then 0xa0381a0300601410020020481701003054010000b0400801c0d05c0b00c15004000180503813008120a00305413008120580e03c0c0342802c080241a05c060380a0241a064060200704c0204803054010000d0580801c0f05c0400c15028000681901805030130081201805000130080e0700c03c240340802c0a0240400c1c02c0a02410020060141704c02054010000f0580e01c1805c0f00c150040b02809038190180505013008010180505013008120882803c0801c1802c0a00c150341e02c0a02007064060140304c02000260580e090020480400c15004000780b02809030190180502013000190180e05013008120400801c1805c0400c1500424034100200a02417010030540104c020480e0700f04c0200c15004000900d0380b028090681901805050090580e01805050130080801c1805c0400c150040a03c100200702c0a02403054060141404c020480c0880400c02004000000f0380d0300b028090200701805 else
  if r == (1,0,918) then 0x400c150040002c0a0381a030060141002002048170140e04c02048280400801c0d05c0b00c15004000180b02009068170180305413008120580e03c0c0342800c1500400034160380a0241a064060200704c02048060140c04c020480801c0f05c0400c1502800068190200b028090100301805000130080e0700c03c24034150040003c160381c02c0a02410020060141704c02064060141404c0201c1805c0f00c150040b02809038070600b02803054010180505013008120882803c080080009816038240341e02c0a02007064060140304c0c064060140804c020480400c15004000780b02809060170100305401000190180e05013008120400801c13008120381c03c24034100200a0241701003054010241a064060141404c0200c15004000900d0380b028170100305401028090580e01805050130080801c1805013008120302203c100200702c0a02403054060140a0240801c060140400c02004000000f0380d0300b else
  if r == (1,459,0) then 0x20481002007060170100305401000190180e0501305c0400c1500413008120381c03c24034100200a024240340e02c0a0241a064060141404c0200c150040004c0202007060170100305401028090580e018050500900c150180505013008120302203c100200702c0a03c0e0340c02c0a0240801c060140400c020040000010020020481701003054010000b0280e0680c0180500c15004000180503813008120a010020070341702c0e03c0c0342802c080241a05c0600c1504c02048160200704c0204803054010000d0580e02809068190181502800068190180503013008120200703c17010030700c03c240340802c0a0240400c060140004c02038060141704c02054010000f0580e0700b02809040080040b02809038190180505013008070601703c03054120882803c0801c1802c0a00c15004060141404c02064060140304c02000260580e0900d0780b0280801c000780b02809030190180502013008120100305401 else
  if r == (1,459,459) then 0x64060381404c0204810020070601701003054010ac0d040080280905c0400c1500413008120381c03c1300803054010002a0340e02c0a0241a064060141402416038060141404c02020070601701003054010280f0400801c0b0280900c150180505013008120302b01003008010000003c0e0340c02c0a0240801c060140a0381a0300601410020020481701003054010000b0400801c0d05c0b00c15004000180503813008120800305413008120580e03c0c0342c02c080241a05c060380a0241a064060200704c0204803054010000d0580801c0f05c0400c15028000681901805030130081201805000130080e0800c03c2a0340802c0a0240400c1c02c0a02410020060141704c02054010000f0580e01c1805c0f00c150040b02809038190180505013008010180505013008120802c03c0801c1802c0a00c150342b02c0a02007064060140304c02000200580e0a8020480400c15004000780b02809030190180502013 else
  if r == (1,459,918) then 0x1805c0400c1500400064060381404c02048100200704c020480e0700f0440d040080280905c0400c150040906819018050501300803054010001b0340e02c0a05c0400c150040a02416038060141404c02020070601404c020480c0440f0400801c0b0280900c150180502809020070180501003008010000003c0e0340c02c0400c150040002c0a0381a030060141002002048170140e04c02048210400801c0d05c0b00c15004000180b02009068170180305413008120580e03c0c0342100c1500400034160380a0241a064060200704c02048060140c04c020480801c0f05c0400c1502800068190200b028090100301805000130080e0700c03c1b034150040003c160381c02c0a02410020060141704c02064060141404c0201c1805c0f00c150040b02809038070600b02803054010180505013008120442103c0800800098160381b0341102c0a02007064060140304c0c064060140804c020480400c15004000780b02809 else
  if r == (1,918,0) then 0x1c0300f0900d0200b028090100301805000130080e0180505c13008150040003c160381c02c0a024100200102c0a0240e064060141404c0201c1805c0f00c15048220a00f020070600b02803054010180505013008190180500c130080009816038240341e02c0a020070001e02c0a0240c064060140804c020480400c15004020481002007060170100305401000190180e0501305c0400c1500413008120381c03c24034100200a024240340e02c0a0241a064060141404c0200c150040004c0202007060170100305401028090580e018050500900c150180505013008120302203c100200702c0a03c0e0340c02c0a0240801c060140400c020040000010020020481701003054010000b0280e0680c0180500c15004000180503813008120a010020070341702c0e03c0c0342802c080241a05c0600c1504c02048160200704c0204803054010000d0580e02809068190181502800068190180503013008120200703c1701003 else
  if r == (1,918,459) then 0x60140004c020381c0300f06c0d0200b02809010030700b02809040080180505c13008150040003c16038070601703c030540102c0a0240e064060141404c02004060141404c02048110840f020070600b028030540d0440b0280801c190180500c1300800098160381b0081201003054010001e02c0a0240c064060140804c00064060381404c0204810020070601701003054010440d040080280905c0400c1500413008120381c03c1300803054010001b0340e02c0a0241a064060141402416038060141404c02020070601701003054010280f0400801c0b0280900c150180505013008120301101003008010000003c0e0340c02c0a0240801c060140a0381a0300601410020020481701003054010000b0400801c0d05c0b00c15004000180503813008120840305413008120580e03c0c0342102c080241a05c060380a0241a064060200704c0204803054010000d0580801c0f05c0400c150280006819018050301300812 else
  if r == (1,918,918) then 0x802c0a0240400c060140004c02038200300f0a80d054010000f0580e0700b02809040080180505c13008190180505013008070601703c030540102c0a0240e01c1802c0a00c15004060141404c02048200b00f02002000200580e0a80d0ac0b0280801c190180500c130301901805020130081201003054010001e02c0a0241805c0400c1500400064060381404c02048100200704c020480e0700f0ac0d040080280905c0400c150040906819018050501300803054010002a0340e02c0a05c0400c150040a02416038060141404c02020070601404c020480c0ac0f0400801c0b0280900c150180502809020070180501003008010000003c0e0340c02c0400c150040002c0a0381a030060141002002048170140e04c02048200400801c0d05c0b00c15004000180b02009068170180305413008120580e03c0c0342c00c1500400034160380a0241a064060200704c02048060140c04c020480801c0f05c0400c150280006819 else
  if r == (1,0,1) then 0x2f0dc3e0d43c0cc3d12c301282e104400fc4e0e8390fc330c4470bc420b82d0f03b0f44b0e4380dc3e0d4300d82e0b43f10c4e0e82f0e0370f83c0ec3312c4f0ec3d12c3a0e4380dc3e0d4340cc470bc301082e0f0390e0370f0350d0330c84a0d8410b83f1403111c2f0d4340cc2f120301082e0ec3d12c4e128390e0370f8360c0400b82d0c4470bc3a0e4380f03b0d44b0cc4a0b44b13c4a0d8390e0370f8350d02f0c8450c03c0b83a0e43c0dc3e0d4340cc36104300fc2e0b4470bc4e0f8350bc330c8480f03b0b84b13c4a0d83a0e4380dc41100301082e0b42f10c4e0e83c0e0370f835128330b82d128361043a0e4380dc3e0bc340cc320f03b0f44e0f0390e0370f8350d8331003f0c0310b82f130430dc2f0d4340cc3c0ec3012c2e12836104400fc390e0330fc480c0470bc2d114430f03b0e4380dc3e0d4341082e0d8411003f0e8390e02f0f8350d03c0ec3d0c03c0ec3a0e4380dc360d4340cc320c4300bc2e0b400 else
  if r == (1,0,394) then 0x5e14c5c16c5a17c6d1745718c551946a148621586916c561647a14c5718c5517c6d1486c1806617864170651605718c561506a14c621806717c6d1705b168591b055150651486218056178641705b1685917c581745f1485d1b067178651705b168561a45814c6315454180671785f1705d168591985815c63154561a45214c6917053168591e05f15c5d15454198521886019c5e168591585815c53154541a85f1885d1b05e1985c16c5815c631545415852188531c05e1905f16c5d164761746c1a8521946019c5e1585c16c53164741605f18c5217c6d1745e1905c16c5a164721585718c531506a14c5e1905c17c5a1746c1605718c551506a158621805c16c5a14c701605717c551746c1486219467178641646e1605618c5514c6a1486217c6d1786c1705b1685718c551506a148561a467178641705b17c59174581505d148621986517864170561685914c5815c6317c621805f1785d1705b168590005815c561545414c52 else
  if r == (1,0,197) then 0x93200a32149120ca5204971fc892688e234842708220ca1204972087e2008e2347c248a524c8a28c892447e2288e2248b218a12109c208852008327c8125c7f2609f24c9228c85228832248125c7f2109c2388d20084244832588025c7f1f8922388d2289822493218a125c891f8862388427082258802509f2149120cad2048d248982ac8a2a4892148620c8420497258802688e208962009120c7c204971fc8a26889234862848424ca7204972107e2088e2009427c7c24ca528c85244832688e2288b22487218a121085244832008125c7f1f88024c9f1f08524483228812247f2189a2108d20896244832708125c801f89a2388d22c9822893224a32148a1f8892388d2848427082258802149120c922049727c7c248932748a2148920c862048427082258802349c2149120094204971fc7e2688a234892608624c84204972187e2108e234962009424c7c248852448323c8e2348b22800224872188521083208812007f1f87c else
  if r == (1,869,1000) then 0xbe2f4bc2e45c310c3178b6330b02c4c22bcbf31cc63105c2d4b7178b6370c22c4bf31cc6358ba2f8b92f0b0178c2300bf31cc62bcba340b92f8bd2f0b5170c531cc62c4ca2bcb9348c42f8b52f0d4170c53085e2fcb92bcc430cb52f8bd2c0d4170c52fc5e2d8d62e8b12cccc2f8bd308c0170c73185e2d8d02e4b1310af2d4bd2fcc7170c52dc5e2e4d2310c32d4af330b0368c2170c52e45e2d8c32d4b1328af360c2300bf31cc63505e2d4b3338b0328c2300bf31cbe2f4bc3405c314c4338c2328bf31cc6358be2f4b93505c314b5178b62c0af358ba340be2f4c430c5c314b7178b6308c02fcc7348be2f4b53505c2c0b7178b62fcc7318ca2bcd02e4bc2c05c308b7178c7318ce2c4ca2e4d2310c32d4bd2fcc7178b62e8d02e4ca2bcc32d4b32f8bd2f0c2170b62e4ce310c32d4b3330b02f8c22f0bf170c62dc5e2d4ca2bcb0320c22f8bf31cc6170c52dc5e2d8c430cc2300bf2f8bd2f0ba170b92dc5e2d8b52ccb12c0af else
  if r == (1,1328,541) then 0xb02dc5e2d8bf31cc6328af340b9348be2f4b53805c31cc6358b1328b9348c430cb52f4bc2c05c308b7178b9328af30cb5384be2f4bc3085c2fcc7178b62e8d038ccc2c0be308bc2fc5c318b7178b62e4d2310c32d4be2fcc73185c314b7178b6310c32d4ca2bcb0320c23805c2e4b7178b62d4de2c4b02bcc2300bf2f8bd2f0c3178b6330b02c4c22bcbf31cc62f8bd2f0b9170c4370c22c4bf31cc6358ba2f8b92f0c4170b52dc5e2d8c62bcba340b92f8bd2f0b5170c52c05e308c02fcc7348c42f8b52f0e0170c53085e2fcc7318b1328af2e4bd2c0e0170c52fc5e2d8d62e8b12e4af310c32d4be170c73185e2d8d02e4b1310af2d4e3330be2f4c23805e2e4d2310c32d4af330b0384c22f4bf31c5c314b72d4b1328af360c2300bf31cc63805c314b9178b630cc2300bf31cbe2f4bc3805c314c4178b5370cc2c0ca358be2f4b93805c314b5178b62c0de308ca2fcc7318c430c5c314b7178b6308c02fcc72bcd62e8d02f8bd else
  if r == (1,360,539) then 0x83398e53cc81400973c05f420f83dcf61588e3a88d3d4973a4e7398e53ccf42148e3c05f20cef3acfe204f83dc562148e3a48d20ce53ccf4204f13c05f4110217c8d20cef3b456204ea25ce7398e53ccf43d8853c100204f017d06408eb3e0563d885238fa398833ccf4394f33d0f73d88517cfa234833bc563d4813a49739885238e6234833d1003c48117c97418eb3f0563d4f6158f53a88139ce6394f33d0f83dcf017c8e3e88d20c973acfc158f53a8f6214e63948d20cef3c4f017d043c05f2148e3e88d20cf53a8e9204e625cf33d1003c48d20cef3c05f2050225cfc158f53a8e93d8e6238f3204e525cf4400f13c05f3d885238fa158833a8e93f8ea3a4f739885238f4234833c05f3f8813ac97158f523856234833a4e7398813cc97400f13c05f3dcf6214ed3f8813f0563d4ea3a4f8398f62148e3e88d20c5f3c4f017cf83dcf6214563d48d20cef398e5204f425cf32148e3c4f017cef3b4eb2045625cea3a4e7398e5 else
  if r == (1,213,462) then 0x11c03d0c4511302c0a0f11a06406015150bc02459240bc1404c02459224291444c0d4443c02919440190180b441124542f0180505013009164511303d110f11a489110f10c0351002c0a0bd0f064060141404c0244c060151404c024443c4680f4400d4542f029124901943c0b029124a0190180505013009164651003d150bd10489150bd0f0352402c0a4491444c060143c04c024443c01414440024542f43c0f4900d0780b029134980d4500b029110f01901910050130bd164392403d0c009164892003d1444c1e02c3c44919440060142f04d174542f0141404c024590a45113431110f00b029100f00d46510029150bc1901805050130091444d1e44413009164443c03d194401e02c2f4490e06406014144491c064060151304c020f11a46510431150bc0b029150bc0d4380b0291242914018054443c009194411705013009164542f03d0e0341e02c0a45113064060f00a449110f0060151004c020bd0f4380f4300d4280b else
  if r == (1,1131,3) then 0x60141404c024b9194400f4542f4b00b0291c4a0194900b0290a45113018050f01300910489150bd0c035150bd2c03d240341e02c0a44d264443c0141444002064064401404c2f4b10e4900f4300d4500b029110f1130780b0f12a46510018050bc13009244892003d140092e4291444d0c4443c02c0a441174542f0141404c2f064060141404c0245113479110f00d4651002915465100780b0bd2c4381901805050130092e4443c03c130083c489194410c4542f02c0a4911c06406015134810a45006015110f0024651045d150bc0d4380b0280f4380d0780b0291444c190183c050130092e4542f440130082f4b10e03d0c0350a02c0a499110f0060140a0f12a06406015150bc02439244700f4311444c0b4291444c0d4443c02919440190182f050130092e48805050130090a4511303d110f01e02d1045d150bc0602c0a0bd2c064060141404c0244d224443c4300d4403c4a80f4400d4542f0290e49019018054501300911 else
  if r == (1,1033,0) then 0x2e0dd310e1384dd3c4ed42530334e5304f4354d43e4e1364d5345354f0cd414c1430d53b0f82e0dd390e14c4e939505304d8354d03e0b837500384e1374ec3a4c13c4ed420f82e4e5400e1364dd340e94d4c4335043e0b837500384e13b4fc3a4e9390cd414c1350d4000e1354dd3f0e93152833505304ec355313a4e4375013a4e5480cd414c1340d54f4c42e0dd400e13b4dd4c5053b508354e9390b8374d8384d1374fd31535460cd310f82e0dd404ed384dd3a4e54d51033505304f4354d4384e1374c43a535430cd3b4c14c0d5390f82e0dd390e9444d833505304f5315283e0b8374ec384e13a4ed414c13a4e5480f82e0dd340e1384c53f0e9434f0355183e0b837500384e9394fc3a4d9350cd414c1310dd400e1314dd3f0e93c4ec33505304e435511360b9374fd364d5340cd414c53d0d5430f82e0dd400e13950833505394f4354d83e0b837501314e1374fc3a4ed3d0d53c4ec2e0dd3a4e5384dd364d5344c8334c530 else
  if r == (1,115,287) then 0x15d5905c589585b956178b132153549515b15f3155e561595a956178b154d525456c57cbd5795d5915b1715617953549515b15f5b4bd5756456d621716e56560544bc57d69578bd59055589581716a565545585e5495e57564314555616e171605657754c5e5456c57d67315585b96a17154565535485e5b15f2f15e575642f5601717554d525445e57d655795d5916d2f5581556a549515b05e2c55e575645a56d560c5155605505c54c5e5795d591675a5582f4c5155545cc5c549515b15f2f1675616d2f4c51557054c5c5456c57d561795d5916d2f4c5155535485c5b15f5955e1796456cbc5616954d525445c57d595795d178b15895859d695b4bd3145c5955e57564178b1560bc59d695b4bd54d525456c59156179585b8bc59d695b553549515b15f1715e574b15a8bc59d6954d525445557d651715d5915b5585e59d53548bd3155f5955e17164565625605e2c5602f0bd57c555795d1715b565585585e2c5542f15354951 else
  if r == (1,574,287) then 0x153549511715f5655e5745e5ed625616761d852f4c5171655795d5905e619582f1676157e2f553549515f1645ec5e560c82f18560d7e54d525457c57c5c5795d619872f16763d53549511555f5945c575645ed561796754d522f4c557d655785c5917b5895817986614bc2f55f1555e5745c5ed59561561798660cbc54d525455d5905c589585e5561798632153549515f95f3155e5615961d851798654d525457c57cbd5795d5917b17156179535495159d5f5f8bd575645ed621717956585544bc57d65578bd590555895817187615835585e5495e575643145556179171855658b54c5e5457c57d67315585e58717183565535485e6195f2f15e575642f5851718954d525445e57d655795d5917b2f55815587549515585e6195e575645ed7e560c51558560c5c54c5e5795d5917b589582f4c5155836005c549515f15f2f1675617e2f4c51540054c5c5455957d561795d5917e2f4c5155535485c5f15f5955e179645ecbc56179 else
  if r == (1,1033,1205) then 0x183565535485e5b15f2f15e575642f4c55616e6445c5445e57d655795d5917b2f558155915805c5d5535495e575645ed7e560c51556060c5c54d525456c178b1589582f4c5155835cc5c549515b15f1795e575645ecc51540054c5c5456c57d561795d590bc59d585f8bd5485c5b15f5955e179645ecbc5616e5f8bd3145554d595795d1797b5895859d915f8bd31553549511715f178b1560bc59d605f8bd54d525456c171655795d590bc59d835f953549515b15f1715e575645ec5e5616e54d525445557d651715d5917b5585e2c5912f16764d5f5955e171645ed625605e2c5602f16754d522f4c51717b565585585e2c5832f153549512f55f1555e5756e5585e2c4c854d525456c57cc55795d5905c589582c553549515b15f2f55e575645ec5c56159645561796c57d7e2f55d5917b5885c5b9595815617953549512f564155625605c6455960d5617952544bc57d65579585b85c581595dd53179515b15f59d5e5756431455 else
  if r == (1,424,318) then 0x1a34d8b52e53b309ae689986a13a4c5392fcb030d99309b46999868d366c9954ed346b9a26d99e2d5314e5974e9314e4b030da0665a32d4b96753b4d1ae661a84d1ae689b62d4b94c5396a9a6661a865d36690bf4ecb9674c24ed34661a265d9e4e8bf4e4c36819b664b5661a865da34d8bf2c13b4d1ae688b52e53a30939698bf4c539681b466cb52e536309954ed986b9976c9a46b8b52e59d309314e5986a197665a32fcb030d3b4d1ac6553b4d197689a42fd3a4c5396a9b42d4b968cc266d992fd3630d954ed342d4b9674c24e9314e5a865d314e5aa2d4b9674c24d9a66613b4d1ae688bf2c13a688c26793a4c53965db2690bf2c136681954ecb52e5954ed346b8bf2c0c34e9314e4b52e59d309a34d9982c0c34d9af6553b2e5ae309ac6993a4c5396a9a42fd392e59d3099968d366a1974ed342fcb030da04e931699984e9314e5a42fcb030da34d8002d53b4d0c26893b2fcb0689a06793a2d539674c266d996613665d95 else
  if r == (1,1342,777) then 0xb52e53a30939699986a19768d362fcb04ed346b9a24ed986b9976f1a42fd314e5a06d19b2d4b94d8c2655a32fcb030d3b4d1ae2d4b96e0c24c539661a865d996fdb42d4b968cc26f5954ed3465da26f0bf4e9314e4c24e9314e5a865d9b664bf4d8c36553b4d0b52e5bc4d1ae688bf2c13a4c5396fcb52e5b8309366f5984ed36681954ecb52e5a23099e4e9314e5976d1a42fcb02e5b8309a34d9986553b4d1ae2fcb030d3a4c5392d53a4c5396fda42fcb030d366f5954ecb96b8c26f1a62fcb030da04e9314e4b96e0c2665a34d9a865d3b4d1bd2d53b4d0c2689bc6613a4c539690bf2c0c368d3666d996613665d954ecbf2c1a26f19e4e8b54e5b8309314e4bf2c0c3665a34d8b52e53b309ae689986a13a689bc678b54c539309ba6999868d366f5954ed346b9b84ed346b9986f1974e9314e4b030da0665a32d4b96a1974d9a42fd3b4d1ae689bc2d4b94c5396e9a66613930da066d992d4b96e0c24ed34661a265d9e4e8bf else
  if r == (1,223,1340) then 0x1cc71c5c31567179c42d5cf70d59748c2720bf31cbd311c4179c570dcd2c4c2748bf31cc6730bd2f1d1171c5154c22c4bf31cc6731c7718bd2f0c4170b559c5e31cc6731c7719d4728bd2f0b5171c359c5e308552fd7e728c4710b52f1c3170c53085e2fcc7319cc71dc6758bd2f1d1170c52fc5e319cc71dc6565d2311c42d5d1170c73185e71c55750b1311c42d4c870dd62f4c271c5e71455311c42d5d270dcd704c22f4bf31c5c314552d4b170dd25f8c2720bf31cc67305c31567178c4564c25f8bf31cc62f5c77445c314c4178b5155c32c4c6731c72f4bc7445c314b5179c3155c1309592fcc72f4c47105c315c3179c5309c82fcc7319cc71dc67505c31567179c52fcc7319cc71dc6751ca310bd2d5d1178c7319cc71dc67497e311c42d4bd70dd1170c259dc62c559311c42d5cf70cbd2f0c2170bf31c5e731c72d57e70dcd704c22f0bf170c67305e71455728c4710c2720bf31cc6171c77185e714c4710b5565c35f9c1 else
  if r == (1,682,881) then 0x5e704c2720bf31cc6731c7779d42f4c47105c315c331cc6731c75f9d4728c42f4b55585c31567179c82fdd85f8c4710b52f5c35585c30967178c7319cc71d59781c32f4bc3085c2fcc7179cc71dde61959311c42d4bc2fc5c319cc179da155ca311c42d57e70dcd704c271d67179da311c42d55970d7e704c2720bf31cc6171c42d5dc70d59760c2720bf31cbd731c7170c559c5e618c2760bf31cc6730bd2f156170c47105e769c3734c6731c7758bd2f0c4170b559c5e76855309862fcc7728bd2f0b5171c359c5e308552fcc7319cc71cc8751c3170c53085e2fcc7319cc71dd85f9ca311c42d4bc2fc5e319cc71d86565d8311c42d5d62f4bc5585c3145575186311c42d4c870dd62f4c25585c31cc6179c72d5d870dcd704c22f4bf31c5c315c7179d4154c4710c2720bf31cc67305c31567178c4154b5619c37617e2f5c75585c314c4178b5155c3619593097e2fcc73185c314b5179c3155c1309592fcc7319cc71cbd2f156 else
  if r == (1,1141,422) then 0x1e3760c4710b5758bd2f156170c52fc5e319cc71cb1321c3758bd30956170c73185e71c5578cb1311c42d4bd2fcc7170c571c5e78c55311c42d5d870dcd704c2170c578c5e310552d4b170dd85f8c2720bf31cc67305e2d45570cb1564c25f8bf31cc62f5c75585c314c4704c2564bf31cc6731c72f4bc5585c314b5179c3154c6731c7779e32f4c47105c315c3179c1309c82fcc7728c42f4b55585c31567179c82fcc7319cc71d7e78dc35585c30967178c7319cc71d5978d7e311c42d4bd2fcc7179cc71d9378d59311c42d57770cbd2f0c2171da155ca311c42d57e70dcd704c22f0bf170c67305e2d55970d7e704c2720bf31cc6171c759c5e768c4710c2720bf31cbd731c7170c559c5e710b564dc3565d8730bd2f1e3170c47105e769c3734b1309d82fcc7318c4170b559c5e76855308b12fcc7319cc71dd62f4bc59c5e308552fcc7319cc71cc878dca2f4bc2d45c70cc7319cc71dd878dca311c42d4bc70c5c314c2178bf else
  if r == (1,580,145) then 0x1e54511117c56399f17f43c7c02f7b1f67a5e87e1e77a1f4799e78111417c56399f17f6020f1f00bdee7a5f00bde97a1f4799e579de417c56399f17f6003d03c000f48083c7c02f7a1f4799e57e1e717c56399f1454e67c5fd454f4801ec0f1f00bdf4799e57edf817c567905f158e67c5fd7c91581a008083c7c02f799e57f82f795f67905f158e67c5fd444f4455ec801e90f1f07a5e80f1f00bdee7905f158e67c5fd451117c9157a9117b1157a5e87d03c7c02f7905f158e67c5e7811147f5e73d114445ea7a5e8801e60f1f00bc5f158e67c456399f17f5f879e04451117a5157d1e67943c7c02f8083c17c2f399f17f5fb3d1e77b1147a5e8455e6795f4455e5801e417c560bdf17f5f93d1f879dea7a51179de945111799e57f9e417c3c3982f7f5f63d1fb7e0f47e5ec7e1e77a114445e5455e417c560f1f10bdee0f1f00bcf47d9ec7a9e979df4451e57c91517c563985f158e67c43c7c02f7b9ec7a9e97a1e7799e5445e4 else
  if r == (1,19,507) then 0x20e3085c2fc6a17859848602e457148c32d60d2f8b016198178592e46016c572d60965cb02f8c2838bf17059848c32d457148b0820c22f8bf839b8170581a85e65cb0148c2820bf2f9b8661a4170b91a85e164b5180bf8220d2f9a4838b91705830c5e165972c05b308522f8b983a0b170b51a85e166123085b2fc526e198834b5171972c05e30a122fc5b15c52826082e4be864c33085e2fe126e19815c522e608834be2d60e65c5c161981805b2e452824c32d4be65cb082c5c160bf1785915c522d60865cbe858c26a05c161b817859848b916cb0834c26a0bf82c5c6606a178b98486016cb5149978520e6605c160b91785930cb516d9714a0930a0d2fc5c1606a178b5849972c05730a092fe0d2f998839a0178592c060308572fe09821982f9a02e60b170582d4602fc57149988220d2fa10838c31705865c5e164c214a092e60d2f8c32d60b170b01a85e164bf1805b660c32d4b365cb0170c21a85e165b86605b15cb982608 else
  if r == (1,172,1119) then 0xb01a85e164bf1805b66052190b986cbe30cb51885c1661e6605b15cb986e2530cb52cd972c05c30a1c178b915c5230cb52ccbe2c21d3085c2fc6a1785984860191972c0be30a1d2fc5c16198178592e61b16c572d4be2fe1d1885c1606a17859848c32d457148b0894c21885c2e61b178592d46065cb0148c2870bf2fa1e660c31785965cb016cc2148bf8961e2f9a4874b917058848c216cbf14a1e661a42f8b987462170b51a85e1645714864680b92fa2230cb5171972c05e30a1c2fc5b86e1f2f8b587597170583085e2fe128799815c522e5972c062170582fc5e165981805b2e452190c32d4be170588785e166122e45b15c522d4b365cbe858c21885e2e61b1805b2d45265cb0858c2870bf1885c6606a2d45b65c52190c2870bf8521d6605c160b91785930cc2870bf000be6621d1885c1606a178b5849972c057660be680b91885c160b5178592c060308572fc6487a1d30c5c161971785930a1c2fc5714998691a02fa1b else
  if r == (1,631,660) then 0xb916c57148b5895972fa1630862170586745e16612149972c0e130a1c2fc62171981a85e2e61b1805b2d61c2fe1487598170582e45e164c32d45b65c52190c287462170581a85e2d61265cb015cc2870bf384be660582d45e164b0180c215cbf1919d660be680b91885c164c2870bf15c52661a4680be86e1d30c5c161971785b66052190b986cbe30cb51885c2c06a178592fc6086db230cb56b1972c05c30a1c178596759816c572e4be2c21d3085c2fc6a17859848602e457148c32d4e12fc5c16198178592e61b16c572d46465cb02f8c28746a17859848c32d457148b0894c22f8bf87462170582d46065cb0148c2870bf2f99d66062170b986c5e164c2148bf8959d2f9a4874b91705830c5e165972c05b661a42f8b987462170b51a85e166123085b2fc52675b230cb5171972c05e30a1c2fc5b15c52191a02e4be170583085e2fe126759815c522e61b384be2d61d65c5e165981805b2e452190c32d4be65cb01885c160bf else
  if r == (1,636,211) then 0x390c0388f4370b83e8c035158348b8338b6390e85d0dc2e174530d63f0d22a17e298c03a158390c0388b4358de2d8b833174530ea3f0e43017e290dc2e1582d0cc568a03a900390c038174370b83e0b43517c348c05f0e4300e0560dc2e0fa2d0d637174530ce3f8c43a8fc370b85f0b4358d4568a0338ae2d0ea3b0e4530e05d0d6270d22e0cc5f8a6308d4560c0388f4370b83e8b4338ac5d14e270e4300e05f0dc2e0f8560d6370d03a1d0390c0388f4370b83e8fc358a85f8a4338ac560e23d0dc2e0f82d0d6390d05d0ce278fc3a8a85f0c03e17c358c034158338ae400ea390e45d0e2270dc2e0d23f0ce2a17c3a8c039158388f4370b83e0b43514e3b174530e4300e22a17c2e0f82d15a280d22e0ce390c0388e4370b8530b4358dc3417c338c23515a280e42e0f82d0d62d0d22e0cc5389c3a8c43917c388c0378a6308b8338a0740ea2d0e4300e0530dc2e0f82d17e2b8a85f8a4390c0568a0370b83e0b4351745389c33 else
  if r == (1,1095,670) then 0x370b83e0b43514c348fc331385f0ea300e4560e04215a280d22e0cc4e0c85d14c390c0381085f0b83e0b4338c03215a280e4300e0420dc2e14c2d0d6370d05f9103917c388c0370b83e0b4358b4348b83314e270e8530dc2e0f82d17e378c22e0ce280c83a8b4390c0380b4351745389c331383217e440e43015a280dc2e0fa2e0ce2d0c83a174390c038108370b83e8c035158340e8560e4300e22d0dc2e174530d63f0d22e17c4e8c05f108370b8560b4358de2d8b833174530ea3f0e4300f82d0d45f0d2300cc568a03a900390c038174370b85d14c338fc320e85f0e4300e0560dc2e0fa2d0d6378b43a9103914c388fc370b85f0b4358d4568a033138300e0420dc2e0f85d0d6270d22e0cc5f0ca308d4560b83e158358dc348b4331385d14e270e4300e05f0de4217e2e0cc4e1583a910390c038108370b83e8fc3589e3f0ea4217c300e0420dc2e0f82d0d6390d05d0cc391743889c370b83e17c358c03415833138320ea39 else
  if r == (1,790,341) then 0x1cc57d627224f56153578c2548c761d51591852fcb53195854cc2310c7575c7545642fcb57324b57dc8944c75495d705512fcb57324d9215f588c670d5854d5e2fcb57324a935c857cc670e463095331d795495d61e4d9455f70e463095854d5e71d52574bf2d5646164a308c431d5371dc1548bf2d5515918592a4d3195f5895e728bf2d5cc545646164a319c357cc2310c75615361d5159185319c3918c2310c793d5854d5e2fcb5575c3934c257cc794dc7561532fcb55495d61d51590c6589c77055854cb573152575c85456470e4a308c431d5357a4b5495d61cc659185308c431d5f71dc193cbf574c670d64308c431d5457dc1728bf2d55357a48548c431e4d71d5f588bf2d55854d5e72152575c3544c257cbf2d5cc5615357a51549c361cc2590c7929c77055854d5e31952574c2544c7615c7935ca2fcb57324f548c2310c7591c792a4d2fcb57324b9215854cc670d646164a2fcb557d62921c85615370e463095d31d51 else
  if r == (1,1249,1259) then 0xc431d5457dc1728bf2d553579e35495d319c3590c2588bf2d55854d5e72152575c3544c2310c795dc757d535796e549c3918c2590c75b1c77055f2fcb573158574c2544c7955c7705ca2fcb57324f56153578c6549c75b1ca2fcb5731cd78d5854cc670d52308c431d6457d6278dc85615370d6e3095d31d51591c15b0bf2d55854d5e3095231d6a54564954bf2d5cc57de37224f31d5d71d51590bf2d5cc5515f722513195854cc2310bf2d5cc735e357d62319c356153578c75495d705517215f319c3918c254cc75b9525756a2fcb57316c78cc256153579c75495d2fcb5592555b1c89455f70e46705522fcb55456478d6c944c657d62308c431d5371d51591c85b0c670d5f308c431d5854d5e5b8bf2d5cc70e46308c431e4f56153578bf2d55d5a9515925531a5371d5854cbf2d552575e354564319c3918c257cc72d5cc5495d72151591c35b0c2310c7589c77055854d6a31964954c2310c757dc77064f2fd535796e5495d else
  if r == (1,385,1294) then 0x1e57c417980037a6683a66e17cf497c569b264398089a0e69b9e57c65997a6f7a4f30200717c17998039b25e15a6c9900801de57c65900e5c7a4f39ba6717cf499c5f3d00315a68990e69ade57c65e9bc287a40801de99ba6b99c5f97a6615a6c020e69b5e57c40397268964289880801e6d05c5f00e6615a6c9b8e69a5e57c4177940396668969e99ace999c5f3d2661580801ce69ba6b39a5f795f196662021e93cc1799c033d268158f49980801e6d39a6000df19a25a9b9e93cce99785f3a40317e68998569ae6439a5e795f19640801de905e6b7a4f397a6717cf4020569b41739803795f19666e7c40801e6d7a4f300e6717cf49b8569b25f39a6f79403971e57c66e9ae697a65e3a66717c0801c5605e6015a5f978e60a1e5020079b4177a4033a66817e6e9ac5f01e6d15a6c00ce69a1e57c66b9a65f7a4f33a6673ce6899c5f3d26615a5e990e6988087c65905e6000e5f979e93cce90205f3d01715803970e6969e57c659 else
  if r == (1,844,835) then 0x399c5f3d26e15a6c97ce60ade57c40801e6d7a4f39a5e9978e999c5f020071581798003971e57c66e9ac0801e6d05de900ce99a05f9ba6b15a5f978e60b1e539a68795f19ae6997de93cce999c5f01e6d15a6c00c569782b39a62021f196417980033ce6899c5f3d26617cf405c5600e5c39a5a795f19665f979e93cce9022683a66e17cf497c560ac2c39808795f105e6000de99782b7a4f30200717c17998039b26839a6e795f1965e57c65900e5c7a4f39ba6717cf4978569b26402007990e69ade57c65e0ac2c7a40801e6717cf400c569a02b15a6c020e69b5e57c403972687a66e9ae6717e5e05c5f00e6615a6c9b8e69a5e57c6590b262020079b5e99ace999c5f3d2661580801ce605de500e599a25a96662021e93cc1799c033d26815a6e9ace697de57c66000df19a25a9b9e93cce99785f3d266020079b4e69ae6439a5e795f19640801de905ce900c5f9a266158f4020569b41739803795f19666e9ade93ce5e99c5f else
  if r == (1,133,674) then 0x1585746d9f27f5915f54e7917e775485d8e55e9d6739d96457d53a106d9f1521b16215a7917d585745d8e56a1763954a755895e5446d5615d1b27a1596417d539e45f5795117558576759ce765915f54e7f1b27a1586c560569e45f9d964175535aa759cd52a106d579511b67c5915f54c569e45f54a551755e546755615d929535aa841b5529fc6c578569e45f5764a176765915f54a559d55e546845615d9fc6c9d85657c5f5aa8217551a085d5764a9d6765915f54e7c9fc6c548569e45f15a7917d6457d538e6809d55295562579519fd585755f54e7a15a7917e555885d546805615d92a849d964a11529f27f579511595817e4aa085d5915f54e739f6755467d5615d9f27f1b1641595317e77a085d8e5621764aa02755915f54c6d9f27f54a7a15a7917e775605f57d53176399c5529cd62579519f1585764a15a799e8565485f5895e176395627592a7d9d96457d531b27c579519e8569e45f9de765915f54e759ce715486d else
  if r == (1,1205,1119) then 0x567a69c7a2a31b692a4690a4cf48e45da2e8a17e86a5c5fa28567a4e67a29c1b6a379a92a4690a4c5d79291176930005fa5c56a28e67a29a1b69c79aa3a8692a7294a8e3917691a405fa18567a4e6a2a9d1b69879a8aa75e6a3a9fa7294175e4a485fa40567a4e67a28b399e8a3297a2e8aa769f3d239a7294a8c5fa48567a6a315a9239a90a4c6da3297a2e8a3d239175e4a705f792a417e9c159e939a92a4690a4de6a3297a2e8a174f4a5c5da2a9d17e8615a9c39aa3a8692a4690a4e9fa4a91a40f48e45da5e8ba2a86159e939a9ca52a3a869aa7294a8ea1a4a91a405d7928c17e8ba29e9399e87a68a7a29a1b698a7294a8cf4a485da429317e861585fa4c567a4e6a2e8a1b69879a8ea70f4a8c5da4a91176a3a845fa44567a4e67a297a2e8a79a8ea7cf4a729d3d2391769ca505fa18567a4e67a29a1b697a2e8aa61e6a5e8ba2a39175e4a545fa50567a4e6a4690a4de8a4a91a41e6a3a8c3d28ba29e4a205fa18567a4e6 else
  if r == (1,1358,507) then 0x2a617e94159e939a91a4293a61e6a5e8ba2a39175e4a2e8a792a617eaa159e9399e8a4a91a41e6a3aa73d290a9cf48e45da2e8a17ea9159e9a71e8a8ea8a4a91aa2a379a92a4690a4c5d792a617e8a159e9399e8a70e67a29aaa29c79aa3a9e92a445da4ea617e9715a8aa18567a4e6a2a9aaa69879a9ca9ea38e45da469017de4a485fa40567a4e67a28ba2a9879a8ea9e9ca505d3d2aaa7294a8c5fa48567a4e67a28ca5e8ba2aaba9e97a2e8a3d2a9176aaa705fa8c56a48e6a4293aa28ca4690a4de6a3297a2e8a176a9a985fa70567a4e6a4a9c39aa3a8692a4690a4ea73d2971768aa985fa1856a2a86159e939a9ca52a3a8692a46903d23917697a2c5d792a617e8ba29e9399e8aaa9ca52a3a8692a4690a8cf4a485da42a617e86159e9a29e8aa6a8aaa9ca52a979aaaa70f4a8c5da4a9117e93159e939a8ba2aa87a297a2e8a79aa9a9cf4a705da8ea617e91159e9398567a4e67a29aaa297a2e8aa9cf48e45da72a617e86 else
  if r == (1,400,320) then 0x3056ae002bc5480e5740cab6c35440859158ae9530395257d5dacead0215193d645600354eb1002bc5b808ab6c3546b000c15ab953ac6c50396e0315257d5d05564562bc54c0eaf40c5b95454808576b3ab6b000d53ac6c1b1d6e0215257d5dac00305551001645600eacab65495f00c15ab4005464f0395803153ac6b80215d002adb0c0e93d64562ba54c08acab65bab000c155464f5915802153ac6b4ac0030555257d5dacc0eb0eba54eb100c155b8005495f03ab3032c3546b802158002bc5500e57d5daceadae008ac964562b000c15ab95f576b3022b25464f5900305553002bcb140eaf552b0d5100c155600054eb103abd032c15495f022b3ab558ae953ac40cb056eae00857d5daceb000c15ab964afeb8022b25495f57403056ae002bc5900eaf553ac55200c15acc00af15103964562ba54eb1022b25b954ab40e5440c59158ae153ac6b6ad2b000c1557c00acd64022b254eb1ac003056ae5495f5740eab40c5464f else
  0

private def pick17L4 (r : V) (i j k : ℕ) : Rule :=
  let key := (i+j)%17*17+(i+k)%17
  let n := Nat.mod (Nat.shiftRight (codes17L4 r) (Nat.mul 10 key)) 1024
  selectRule pages17L4 n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 130000000 in
private theorem pass17L4 : ∀ r ∈ survivors17L3,
    layer 17 289 81 1377 17 pick17L4 survivors17L4 r = true := by
  unfold survivors17L3
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level17L4 {s : ℤ} {v w : V} (h : Case 17 s v w) :
    reduceV 23409 w ∈ survivors17L4 := by
  exact refineLevel h 289 81 1377 17 (by decide +kernel) pick17L4 survivors17L4
    survivors17L3 (level17L3 h) pass17L4

set_option maxHeartbeats 3000000 in
private def survivors17L5 : List V := [(1,0,0),(1,0,23409),(1,0,46818),(1,23409,0),(1,23409,23409),(1,23409,46818),(1,46818,0),(1,46818,23409),(1,46818,46818),(1,0,1),(1,0,10033),(1,0,40130),(1,17557,0),(1,17557,43892),(1,40966,67301),(1,48619,54021),(1,18481,22177),(1,26335,65838),(1,43892,65838)]

set_option maxHeartbeats 6000000 in
private def pages17L5 : List ℕ :=
  [0xf750f7f880c0be01aeff0fd50f7d640448001c6100ff253089298000000090ff7e3800b0400af1fb401001fd7fd7c3fb681fca310023d00811800000009100b598014e40072e03a00fff057fc6a3f9b2203198ffa9f008118000000100ffff980001400001fffe0ffff98000040000200001000090000480000149a1000798001d40006dfffe10009b7ffca401021ffec8fffaf000798000000100ffff980001400001fffe0ffff98000040000200001000090000480000014a0ff5998018840072dfc5c10003b7fc6a40852202f28ffa9f008118000000280fffe97fffdc0000200050fffe980000400002000010001b0000d80000120a100d7380045bff8d5fd6d0ff8b77fc6a4064e1fce6900561008118000000091000798001d3fff9600020fff657ffca3fefe200138fffaf00079800000009100c9d8289ebf8615d6dd0f7d277c30a2d02220fd0905b7108929800000009100a67801883ff8d5fc5c0fffc57fc6a408521fd0d8ffa9f008118000000090f8e19823594079ee098210ad057c30a2d0221f02f8fa48f089298000000101000078000140000200020ffff98000040000200001000090000480001491a109d6781dad3f8615fafa0f517b7c30a2ed6221be88fa48f0892980000000910002380023bfff95ffd70fff997ffca3fefe2001390005100079800000009100b598014e3ff8d5fc601000fb7fc6a4064e1fce68ffa9f008118000000090fff878001d3fff95fffe0fff657ffca40102200138fffaf000798000000080fffff80000c00001ffff0fffff8000040000200001000030000180000014a,
   0x10ec1d7f2a6c05fedd9850f0be7811da46b2e1ea628f0ff1089298000000090fe8177d2de404f95a4780ff5d57e5fa394d22159d90f00f089298000000701000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000123ba0fe81782d22404f95a478100a2b7e5fa394d21ea6290f00f089298000000701000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000123ba1000b3800103fff91ffe00fff8d7ffc83ff582002a0fffcd000798000000090fe3e181f7dc0a8c9a20b0fbeef805c03b41c22aea0f4cc3089298000000081000058000140000600021000017fffe400061fffe90000300004800011c4a0ff79d7fe124006e1fb241007637fed03feb01fdfc0ff2dd008118000000181000058000140000600021000017fffe400061fffe900003000048000028a20ff79d801ee4006e1fb240ff89d7fed03feb0202040ff2dd0081180000000910003d7ffdbc0005e00110fff997ffc23fee61ffef8ffff1000798000000090ff7e37ff50400af1fb400ffe037fd7c3fb682035d10023d008118000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d800002c22100077800044000adffd41000cb8000e3ff2e1ffe390006f000798000000180fffe780000bffffa00010fffe97fffc4000c200030fffeb0000d80000027a0f750f7f880c0be01aeff0fd50f7d640448001c6100ff253089298000000090ff7e3800b0400af1fb401001fd7fd7c3fb681fca310023d00811800000009100b598014e40072e03a00fff057fc6a3f9b2203198ffa9f00811800000010,
   0xffffb800013ffffe00020fffff7fffe40006200019000030000481231132c0fff337fff340005a000a0fff237ffe43ff642000f0fff3d000798000000090ff79d80265400219fb2a0ff773800204021c1ff94100fed0081180000012810003d7ffd6c0000e001d1000077ffbe4010e2000d900051000798000011f21023e7816bb40c3adc9f610d17b7e62a2ec7e1e5a090630f089298000000300fffff7fffec0000e00030ffff37fffe400122000190000500008800031faa0ff60f800abc009e9fbd90ff75f7fe00405f41fd2a100813008118000000090ff19d7fec93ffdfa01ee0ff98d7fc083fa0c202d60ff7ed008118000000080ffff380008400011fff00fffed80004400181fffd10002d000198000000a20ff6937fef1c0098600950ff1377fe323f016200888ff6c1008118000000090fffe77fff34000bdfff60fff1b7ffea401261fff890000f0007980000005010000b800043ffff9fff81000057fffc3fff4200031000150000d80000013a0fffdd7ffd5c0000600050ffff97ffba3feda200078ffff1000798000000280ffff37fff840001200100fffed7fffc400182000310002d0001980000005a0f298181d64c020a9c8090f26af80fbc3b0bc1fbc50ef623089298000000091000197fff34000be000a0fff1b7ffea3feda1fff890000f0007980000000910ec1d7f2a6c05fedd9850f0be7811da46b2e1ea628f0ff1089298000000090fe8177d2de404f95a4780ff5d57e5fa394d22159d90f00f089298000000701000377fff9400072000e0fff777fff0400a82000c0fffd90004c8000123ba,
   0xf44c77f0f540943dba1a1024fb7ca26428e61c81b8fa96f089298000000090fffdd7ffd5c0000600050ffff97ffba3feda200078ffff1000798000000181000058000140000600021000017fffe400061fffe900003000048000001620f1f3d7fdcec08005d9530f47d97ce863759a22bf08f6e11089298000000090fff637fdf7400939fa5e10022d800643fcf41fd990ff48d008118000000090fffdd8002ac0000600051000077ffba3feda1fff88ffff1000798000000090ff0297ff9b4001be00020ff4cb7fca63fc3a202778ff4ff008118000000091039fd803ecc0da2da58910564780df639dde1c7d39026f1089298000000181000058000140000600021000017fffe400061fffe900003000048000356920ff61d801c7400669fbd20ff50d7ffc03fa242015c0ff1ed008118000000090f221780fb0406df5ce841007d57bbee462222382c8fd90f0892980000002810000180002c00029fffb0fffd1800044003c1fffd1000030001980001090a10ecad7e8bc4023c1cf780f155380a90418601f46c0ef3ad089298000000090f528f7f1d8c0a0c2044f0efe8f7e4e0503e01f50810a6530892980002cd800ff79d80265400219fb2a0ff773800204021c1ff94100fed008118001dc3600fffe780001400025fff61000257fffa4002a2000790000f000198123113280ffffb800013ffffe00020fffff7fffe40006200019000030000481231132c0fff337fff340005a000a0fff237ffe43ff642000f0fff3d000798000000090ff79d80265400219fb2a0ff773800204021c1ff94100fed00811800000128,
   0xff79d7fe124006e1fb241007637fed03feb01fdfc0ff2dd0081180000000810000b8000440000a00080ffffb7fffc4000c1fffd1000150000d800000412100c6180110bff921fc811002ff7fc6c403c01fcd30ffa03008118000000090f44c77f0f540943dba1a1024fb7ca26428e61c81b8fa96f089298000000090fffdd7ffd5c0000600050ffff97ffba3feda200078ffff1000798000000181000058000140000600021000017fffe400061fffe90000300004800000162]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def codes17L5 (r : V) : ℕ :=
  if r == (1,0,15606) then 0x40a0c103080c100 else
  if r == (1,0,7803) then 0x714245891424407 else
  if r == (1,15606,0) then 0xa1a0c383080c38a else
  if r == (1,15606,15606) then 0x9102c40b122c488 else
  if r == (1,15606,7803) then 0x504000050408005 else
  if r == (1,7803,0) then 0x804245890424405 else
  if r == (1,7803,15606) then 0x7143c7871428787 else
  if r == (1,7803,7803) then 0x41a0c683080c20d else
  if r == (1,0,1) then 0x1524448932448880 else
  if r == (1,0,10033) then 0x1b325cb983260b80 else
  if r == (1,0,16721) then 0x223a78ea2407801d else
  if r == (1,17557,0) then 0x234e912a44691180 else
  if r == (1,1951,12680) then 0x2d52a94ad58b1529 else
  if r == (1,17557,20483) then 0x3262a402962c402f else
  if r == (1,1801,7203) then 0x6ce5b3974e5bb6 else
  if r == (1,18481,22177) then 0x3e7ef5e3d7cf5e00 else
  if r == (1,2926,19020) then 0x428660018870e140 else
  if r == (1,20483,19020) then 0x3e2ef403d2ef5f44 else
  0

private def pick17L5 (r : V) (i j k : ℕ) : Rule :=
  let key := (i+j)%3*3+(i+k)%3
  let n := Nat.mod (Nat.shiftRight (codes17L5 r) (Nat.mul 7 key)) 128
  selectRule pages17L5 n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 130000000 in
private theorem pass17L5 : ∀ r ∈ survivors17L4,
    layer 17 289 243 23409 3 pick17L5 survivors17L5 r = true := by
  unfold survivors17L4
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  all_goals decide +kernel

private theorem level17L5 {s : ℤ} {v w : V} (h : Case 17 s v w) :
    reduceV 70227 w ∈ survivors17L5 := by
  exact refineLevel h 289 243 23409 3 (by decide +kernel) pick17L5 survivors17L5
    survivors17L4 (level17L4 h) pass17L5

private abbrev Direction := ℤ × ℤ × ℤ × ℤ × ℤ

private abbrev along (d : Direction) (m : ℤ) (v : V) : Prop :=
  m ∣ d.1*v.2.1-d.2.1*v.1 ∧ m ∣ d.1*v.2.2-d.2.2.1*v.1

private def flip (i j k : ℤ) (v : V) : V := (i*v.1,j*v.2.1,k*v.2.2)

private abbrev signs : List ℤ := [1,-1]

private abbrev correct (L : List Direction) (v : V) : Prop :=
  (∃ d ∈ L, ∃ i ∈ signs, ∃ j ∈ signs, along d d.2.2.2.2 (flip 1 i j v)) ∧
  ∀ d ∈ L, along d d.2.2.2.2 v → along d (d.2.2.2.1*d.2.2.2.2) v

private theorem signed_near {m s : ℤ} {v r : V}
    (e : Near m v (scale s r)) (i j k : ℤ) :
    Near m (flip i j k v) (scale s (flip i j k r)) := by
  have aux {x y : ℤ} (u : ℤ) (h : x ≡ s*y [ZMOD m]) :
      u*x ≡ s*(u*y) [ZMOD m] := by
    simpa only [mul_left_comm u s] using h.mul_left u
  exact ⟨aux i e.1,aux j e.2.1,aux k e.2.2⟩

private theorem along_iff {m s g t : ℤ} {v r : V}
    (unit : g*s ≡ 1 [ZMOD m]) (near : Near m v (scale s r)) (tm : t ∣ m) (d : Direction) :
    along d t v ↔ along d t r := by
  have aux {x y u w a b : ℤ} (hx : x ≡ s*u [ZMOD m]) (hy : y ≡ s*w [ZMOD m]) :
      t ∣ a*y-b*x ↔ t ∣ a*w-b*u := by
    have f : a*y-b*x ≡ s*(a*w-b*u) [ZMOD t] := by
      rw [mul_sub,mul_left_comm s a,mul_left_comm s b]
      exact ((hy.mul_left a).sub (hx.mul_left b)).of_dvd tm
    rw [← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
    constructor
    · intro h
      have k := ((f.symm.trans h).mul_left g)
      rw [← mul_assoc,mul_zero] at k
      simpa using (((unit.of_dvd tm).mul_right (a*w-b*u)).symm.trans k)
    · intro h
      simpa using (f.trans (h.mul_left s))
  exact and_congr (aux near.1 near.2.1) (aux near.1 near.2.2)

private theorem sign_sq {i : ℤ} (h : i ∈ signs) (x : ℤ) : (i*x)^2=x^2 := by
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp

private theorem lfit {i : ℤ} (h : i ∈ signs) (x : ℤ) : i*(i*x)=x := by
  simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp

private theorem lift_table {m s g : ℤ} {u r : V} {L : List Direction}
    (unit : g*s ≡ 1 [ZMOD m]) (near : Near m u (scale s r))
    (tm : ∀ d ∈ L, d.2.2.2.2 ∣ m) (valid : ∀ d ∈ L, d.2.2.2.1*d.2.2.2.2 ∣ m)
    (check : correct L r) :
    (∃ d ∈ L, ∃ v w : ℤ, v^2=u.2.1^2 ∧ w^2=u.2.2^2 ∧ along d d.2.2.2.2 (u.1,v,w)) ∧
    (∀ d ∈ L, along d d.2.2.2.2 u → along d (d.2.2.2.1*d.2.2.2.2) u) := by
  obtain ⟨⟨d,hd,i,hi,j,hj,f⟩,b⟩ := check
  refine ⟨⟨d,hd,i*u.2.1,j*u.2.2,sign_sq hi _,sign_sq hj _,?_⟩,?_⟩
  · have q := (along_iff unit (signed_near near 1 i j) (tm d hd) d).mpr f
    simpa only [flip,one_mul] using q
  · intro a ha h
    exact (along_iff unit near (valid a ha) a).mpr (b a ha ((along_iff unit near (tm a ha) a).mp h))

private theorem classify {p N : ℤ} (prime : p=17)
    (bad : Missing N) (n3 : N%3=1) (hn : Active p N=true)
    (m : ℤ) (L : List Direction) (surv : List V)
    (md : m ∣ 243*p^2) (tm : ∀ d ∈ L, d.2.2.2.2 ∣ m) (den : ∀ d ∈ L, d.2.2.2.1*d.2.2.2.2 ∣ m)
    (final : ∀ {s v w}, Case p s v w → reduceV m w ∈ surv)
    (small : ∀ r ∈ surv, ∀ i ∈ signs, ∀ j ∈ signs, ∀ k ∈ signs, correct L (flip i j k r))
    (x y z : ℤ) (e : x^2+3*y^2+24*z^2=N) :
    (∃ d ∈ L, ∃ v w : ℤ, v^2=y^2 ∧ w^2=z^2 ∧ along d d.2.2.2.2 (x,v,w)) ∧
    (∀ d ∈ L, along d d.2.2.2.2 (x,y,z) → along d (d.2.2.2.1*d.2.2.2.2) (x,y,z)) := by
  have ex : x^2%3=1 := by omega
  have h : x%3≠0 := by
    intro h
    have z : (3:ℤ) ∣ x^2 := dvd_pow (Int.dvd_of_emod_eq_zero h) (by decide)
    rw [Int.emod_eq_zero_of_dvd z] at ex
    omega
  obtain ⟨i,hi,ix⟩ : ∃ i ∈ signs, i*x%3=1 := by
    by_cases r : x%3=1
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨-1,by decide,by omega⟩
  have sign (a : ℤ) : ∃ j ∈ signs, 0 ≤ j*a := by
    by_cases b : 0≤a
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨-1,by decide,by omega⟩
  obtain ⟨j,hj,jy⟩ := sign y
  obtain ⟨k,hk,kz⟩ := sign z
  have en : form (i*x,j*y,k*z)=N := by
    dsimp only [form]
    rw [sign_sq hi,sign_sq hj,sign_sq hk,e]
  obtain ⟨s,w,H⟩ := beginCase prime (by rw [en];exact bad) ix jy kz (by rw [en];exact hn)
  obtain ⟨g,hg⟩ := H.unit
  have near := signed_near (reduceNear H md) i j k
  change Near m (i*(i*x),j*(j*y),k*(k*z)) _ at near
  rw [lfit hi,lfit hj,lfit hk] at near
  exact lift_table (hg.of_dvd md) near tm den (small _ (final H) i hi j hj k hk)

end PentaCone

open PentaCone

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a160325_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro N hn h3 bad
  exact classify (p:=17) rfl bad h3 (by simpa only [Active,decide_eq_true_eq] using hn)
    70227 [(1,0,0,17,17),(1,0,1,51,17),(4,1,0,51,17),(7,0,2,153,17),(7,0,4,867,9),(8,2,1,51,17),(13,4,3,4131,17),(16,2,3,153,17),(19,4,1,867,9)]
    survivors17L5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    level17L5 (by decide +kernel)

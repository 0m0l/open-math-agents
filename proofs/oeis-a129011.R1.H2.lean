import OMAReductions.R_oeis_a129011_R1

/-!
Churchhouse, OEIS A129011, R1.H2. QYshen-0521 with Codex.
Uses the reduction and tangent estimates of @masmt555.
This proves representability throughout the entire open interval (2^28,2^80).

Put T = (256 N / 81)^(1/4). For k >= 1 we cover a band where
T / (1 + k^(-4))^(1/4) lies between s + 1/12 and s + 11/12.
For k >= 2, take a short strip across the level curve and walk in
the direction (k,-1) or (-k,1). The two slopes after scaling by k
and 1 stay within the same unit interval, so a step cannot skip a
value. A lower bound on the total gain bridges gaps between starts.
The diagonal case k = 1 has its own argument.

We use 152 individual boxes for short gaps. In the longer stretches
the bands form chains indexed by the integer part of T. Homogeneity
and interpolation let two endpoint checks certify each comparison
throughout a block. All data are checked in Lean.
-/

-- Two-step generalization of the tangent and discrete-cover method of @masmt555.
namespace Churchhouse
open OMA.S_oeis_a129011

private theorem step_lower {s x k : ℕ} (h : 27*s^3 ≤ 64*k^3*x) :
    a x+s ≤ a (x+k) := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k:ℕ):ℝ))
    (by positivity) (by exact_mod_cast Nat.le_add_right x k)).1
  have hs : 3*(s:ℝ) ≤ 4*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E ⊢
  linarith only [E,hs]

private theorem pair_drift (x y k l t d A B D : ℕ) (ht : l*t ≤ y) (hD : 0 < D)
    (dd : D*(d+2) ≤ t*(A-B))
    (hx : 27*A^3 ≤ (4*D*k)^3*x) (hy : (4*D*l)^3*y ≤ 27*B^3) :
    a x+a y+d ≤ a (x+k*t)+a (y-l*t) := by
  have hAB : B ≤ A := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, mul_zero] at dd
    exact (Nat.mul_pos hD (by omega)).not_ge dd
  have low : 3*(A:ℝ) ≤ 4*(D:ℝ)*k*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast hx
  have high : 4*(D:ℝ)*l*(y:ℝ)^(1/3:ℝ) ≤ 3*(B:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,cube_of_third _ (by positivity),mul_pow 3]
    norm_num
    exact_mod_cast hy
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k*t:ℕ):ℝ))
    (by positivity) (by exact_mod_cast Nat.le_add_right x (k*t))).1
  have F := (tangent (x:=((y-l*t:ℕ):ℝ)) (y:=(y:ℝ))
    (by positivity) (by exact_mod_cast Nat.sub_le y (l*t))).2
  have get {r : ℕ} : (a r:ℝ) ≤ (r:ℝ)^(4/3:ℝ) ∧ (r:ℝ)^(4/3:ℝ) < (a r:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have up := (get (r:=x+k*t)).2
  have dn := (get (r:=y-l*t)).2
  have a0 := (get (r:=x)).1
  have b0 := (get (r:=y)).1
  have df : (D:ℝ)*((d:ℝ)+2) ≤ t*((A:ℝ)-B) := by
    rw [← Nat.cast_sub hAB]
    exact_mod_cast dd
  rw [Nat.cast_sub ht] at F dn
  push_cast at E F up dn
  have t0 := (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
  have D0 : 0 < (D:ℝ) := by exact_mod_cast hD
  have slope : 3*((d:ℝ)+2) ≤ 4*(k:ℝ)*t*(x:ℝ)^(1/3:ℝ)-4*(l:ℝ)*t*(y:ℝ)^(1/3:ℝ) := by
    apply (mul_le_mul_iff_right₀ D0).mp
    linarith only [df, mul_le_mul_of_nonneg_right low t0, mul_le_mul_of_nonneg_right high t0]
  exact_mod_cast (show (a x:ℝ)+a y+d ≤ a (x+k*t)+a (y-l*t) from by
    linarith only [E,F,slope,up,dn,a0,b0])

private theorem span_walk (x y k l t s N : ℕ) (ht : l*t ≤ y)
    (eu : 64*k^3*(x+k*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*l^3*(y-l*t))
    (n0 : a x+a y ≤ N) (finish : N ≤ a (x+k*t)+a (y-l*t)) : ∃ i j, a i+a j=N := by
  let f (i : ℕ) := a (x+k*i)+a (y-l*i)
  obtain ⟨i,_,e⟩ := discrete_cover f t N (by simpa [f] using n0) finish (by
    intro j hj
    have hk := Nat.mul_le_mul_left k (show j+1 ≤ t from hj)
    have hl := Nat.mul_le_mul_left l (show j+1 ≤ t from hj)
    have e : x+k*(j+1) = x+k*j+k := by ring
    have e' : y-l*(j+1)+l = y-l*j := by rw [mul_add, mul_one] at hl ⊢; omega
    have u : 64*k^3*(x+k*j+k) ≤ 27*(s+1)^3 :=
      (Nat.mul_le_mul_left _ (by omega)).trans eu
    have v : 27*s^3 ≤ 64*l^3*(y-l*(j+1)) :=
      el.trans (Nat.mul_le_mul_left _ (by omega))
    have upper := increment_upper u
    have lower := step_lower v
    rw [e'] at lower
    dsimp [f]
    rw [e]
    omega)
  exact ⟨x+k*i,y-l*i,e⟩

private theorem pair_cover (x y k l t s d A B D N : ℕ) (ht : l*t ≤ y) (hD : 0 < D)
    (dd : D*(d+2) ≤ t*(A-B))
    (lo : 27*A^3 ≤ (4*D*k)^3*x) (hi : (4*D*l)^3*y ≤ 27*B^3)
    (eu : 64*k^3*(x+k*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*l^3*(y-l*t))
    (n0 : a x+a y ≤ N) (n1 : N ≤ a x+a y+d) : ∃ i j, a i+a j=N := by
  have finish := n1.trans (pair_drift x y k l t d A B D ht hD dd lo hi)
  exact span_walk x y k l t s N ht eu el n0 finish

-- Overlapping rows reduce the covering problem to filling each gap
-- between two horizontally consecutive starting points.
private theorem stitch {N a b : ℕ} {P : Prop} (lo hi : ℕ → ℕ) (hab : a ≤ b)
    (h₀ : lo a ≤ N) (h₁ : N ≤ hi b)
    (adj : ∀ i, a ≤ i → i < b → lo (i+1) ≤ hi i)
    (part : ∀ i, a ≤ i → i ≤ b → lo i ≤ N → N ≤ hi i → P) : P := by
  induction b, hab using Nat.le_induction with
  | base => exact part a le_rfl le_rfl h₀ h₁
  | succ m hm ih =>
    by_cases h : N ≤ hi m
    · exact ih h (fun i a b => adj i a (by omega)) (fun i a b => part i a (by omega))
    · exact part (m+1) (by omega) le_rfl ((adj m hm (by omega)).trans (by omega)) h₁

private theorem rectangle (x0 x1 y0 y1 s d N : ℕ) (xx : x0 ≤ x1) (yy : y0 ≤ y1)
    (ex : 64*(x1+1) ≤ 27*d^3) (ey : 64*y1 ≤ 27*(s+1)^3) (span : a x0+(s+1) ≤ a x1)
    (n0 : a x0+a y0 ≤ N) (n1 : N ≤ a x1+a y1)
    (fill : ∀ x y, x0 ≤ x → x ≤ x1 → y0 ≤ y → y ≤ y1 →
      a x+a y ≤ N → N ≤ a x+a y+d → ∃ i j, a i+a j=N) : ∃ i j, a i+a j=N := by
  refine stitch (fun y => a x0+a y) (fun y => a x1+a y) yy n0 n1 ?_ ?_
  · intro y _ hy
    have w : 64*(y+1) ≤ 27*(s+1)^3 := by omega
    have v := increment_upper (x:=y) (k:=1) (s:=s+1) (by simpa using w)
    omega
  intro y hy₀ hy₁ lo hi
  refine stitch (fun x => a x+a y) (fun x => a x+a y+d) xx lo (by omega) ?_ ?_
  · intro x _ hx
    have w : 64*(x+1) ≤ 27*d^3 := by omega
    have v := increment_upper (x:=x) (k:=1) (s:=d) (by simpa using w)
    omega
  exact fun x hx₀ hx₁ => fill x y hx₀ hx₁ hy₀ hy₁

theorem box_forward (x0 x1 y0 y1 k l t s d A B D : ℕ) (xx : x0 ≤ x1) (yy : y0 ≤ y1)
    (ht : l*t ≤ y0) (hD : 0 < D) (dd : D*(d+2) ≤ t*(A-B))
    (lo : 27*A^3 ≤ (4*D*k)^3*x0) (hi : (4*D*l)^3*y1 ≤ 27*B^3)
    (eu : 64*k^3*(x1+k*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*l^3*(y0-l*t))
    (ex : 64*(x1+1) ≤ 27*d^3) (ey : 64*y1 ≤ 27*(s+1)^3) (span : a x0+(s+1) ≤ a x1)
    {N : ℕ} (n0 : a x0+a y0 ≤ N) (n1 : N ≤ a x1+a y1) : ∃ i j, a i+a j=N := by
  refine rectangle x0 x1 y0 y1 s d N xx yy ex ey span n0 n1 ?_
  intro x y hx₀ hx₁ hy₀ hy₁ p q
  exact pair_cover x y k l t s d A B D N (ht.trans hy₀) hD dd
    (lo.trans (Nat.mul_le_mul_left _ hx₀)) ((Nat.mul_le_mul_left _ hy₁).trans hi)
    ((Nat.mul_le_mul_left _ (by omega)).trans eu) (el.trans (Nat.mul_le_mul_left _ (by omega)))
    p q

theorem box_reverse (x0 x1 y0 y1 k l t s d A B D : ℕ) (xx : x0 ≤ x1) (yy : y0 ≤ y1)
    (ht : k*t ≤ x0) (hD : 0 < D) (dd : D*(d+2) ≤ t*(A-B))
    (lo : 27*A^3 ≤ (4*D*l)^3*y0) (hi : (4*D*k)^3*x1 ≤ 27*B^3)
    (eu : 64*l^3*(y1+l*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*k^3*(x0-k*t))
    (ex : 64*(x1+1) ≤ 27*d^3) (ey : 64*y1 ≤ 27*(s+1)^3) (span : a x0+(s+1) ≤ a x1)
    {N : ℕ} (n0 : a x0+a y0 ≤ N) (n1 : N ≤ a x1+a y1) : ∃ i j, a i+a j=N := by
  refine rectangle x0 x1 y0 y1 s d N xx yy ex ey span n0 n1 ?_
  intro x y hx₀ hx₁ hy₀ hy₁ p q
  exact pair_cover y x l k t s d A B D N (ht.trans hx₀) hD dd
    (lo.trans (Nat.mul_le_mul_left _ hy₀)) ((Nat.mul_le_mul_left _ hx₁).trans hi)
    ((Nat.mul_le_mul_left _ (by omega)).trans eu) (el.trans (Nat.mul_le_mul_left _ (by omega)))
    (by omega) (by omega)

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

-- Equal-width secants are increasing. In the overlapping case we
-- compare the two uncovered intervals, which have equal widths.
private noncomputable def power43 (x : ℝ) := x^(4/3:ℝ)

private theorem disjoint_secants (x y z w : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hw : w-z = y-x) :
    power43 y - power43 x ≤ power43 w - power43 z := by
  have hy := hx.trans hxy
  have hu := (tangent hx hxy).2
  have hv := (tangent (hy.trans hyz) (show z ≤ w by linarith)).1
  have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy hyz (by norm_num : 0 ≤ (1/3:ℝ)))
    (sub_nonneg.mpr hxy)
  rw [hw] at hv
  unfold power43
  linarith only [h,hu,hv]

private theorem boost_secant (x y k : ℕ) (hxy : x ≤ y) :
    power43 (↑(x+k) : ℝ) - power43 x ≤ power43 (↑(y+k) : ℝ) - power43 y := by
  push_cast
  have h : (x:ℝ) ≤ y := by exact_mod_cast hxy
  by_cases he : (x:ℝ)+k ≤ y
  · exact disjoint_secants x (x+k) y (y+k) (by positivity) (by simp) he (by ring)
  · have v := disjoint_secants x y (x+k) (y+k) (by positivity) h (le_of_not_ge he) (by ring)
    linarith only [v]

private theorem smooth_floor (x : ℕ) : (a x:ℝ) ≤ power43 x ∧ power43 x < (a x:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

private theorem power_cube (x : ℕ) : (power43 x)^3 = (x:ℝ)^4 := by
  unfold power43
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem power_upper {x R : ℕ} (h : x^4 ≤ R^3) : power43 x ≤ (R:ℝ) := by
  apply (pow_le_pow_iff_left₀ (show 0 ≤ power43 x by unfold power43; positivity)
    (by positivity) (by decide : 3≠0)).mp
  rw [power_cube]
  exact_mod_cast h

private theorem power_lower {x R : ℕ} (h : R^3 ≤ x^4) : (R:ℝ) ≤ power43 x := by
  apply (pow_le_pow_iff_left₀ (by positivity) (show 0 ≤ power43 x by unfold power43; positivity)
    (by decide : 3≠0)).mp
  rw [power_cube]
  exact_mod_cast h

private theorem floor_upper' {x R : ℕ} (h : x^4 ≤ R^3) : a x ≤ R := by
  exact_mod_cast (smooth_floor x).1.trans (power_upper h)

private theorem floor_lower' {x R : ℕ} (h : R^3 ≤ x^4) : R ≤ a x :=
  Nat.le_floor (power_lower h)

private theorem boost_drift {x y u v p q d R S T : ℕ}
    (hx : u ≤ x) (hy : y ≤ v) (hq : q ≤ y)
    (hR : u^4 ≤ R^3) (hS : v^4 ≤ S^3)
    (hT : T^3 ≤ (u+p)^4) (hW : (R+S+d+2-T)^3 ≤ (v-q)^4) :
    a x+a y+d ≤ a (x+p)+a (y-q) := by
  have h₁ := boost_secant u x p hx
  have h₂ := boost_secant (y-q) (v-q) q (by omega)
  rw [Nat.sub_add_cancel hq,Nat.sub_add_cancel (hq.trans hy)] at h₂
  have h₃ : (R:ℝ)+S+d+2 ≤ T+(↑(R+S+d+2-T):ℝ) := by
    exact_mod_cast (show R+S+d+2 ≤ T+(R+S+d+2-T) by omega)
  exact_mod_cast (show (a x:ℝ)+a y+d ≤ a (x+p)+a (y-q) by
    linarith only [h₁,h₂,h₃,power_upper hR,power_upper hS,power_lower hT,power_lower hW,
      (smooth_floor x).1,(smooth_floor y).1,(smooth_floor (x+p)).2,(smooth_floor (y-q)).2])

-- The polynomial inequalities check the allowed path and its endpoint
-- gain at the least favorable starting corner.
private def gainOK (u0 u1 v0 v1 k l t s d R S T : ℕ) : Bool :=
  decide (l*t ≤ v0 ∧ 64*k^3*(u1+k*t) ≤ 27*(s+1)^3 ∧ 27*s^3 ≤ 64*l^3*(v0-l*t) ∧
    u0^4 ≤ R^3 ∧ v1^4 ≤ S^3 ∧ T^3 ≤ (u0+k*t)^4 ∧ (R+S+d+2-T)^3 ≤ (v1-l*t)^4)

private theorem gain_covers {u0 u1 v0 v1 k l t s d R S T x y N : ℕ}
    (h : gainOK u0 u1 v0 v1 k l t s d R S T = true)
    (hx₀ : u0 ≤ x) (hx₁ : x ≤ u1) (hy₀ : v0 ≤ y) (hy₁ : y ≤ v1)
    (n0 : a x+a y ≤ N) (n1 : N ≤ a x+a y+d) : ∃ i j, a i+a j=N := by
  unfold gainOK at h
  obtain ⟨ht,eu,el,hR,hS,hT,hW⟩ := of_decide_eq_true h
  exact span_walk x y k l t s N (ht.trans hy₀)
    ((Nat.mul_le_mul_left _ (by omega)).trans eu) (el.trans (Nat.mul_le_mul_left _ (by omega)))
    n0 (n1.trans (boost_drift hx₀ hy₁ (ht.trans hy₀) hR hS hT hW))

private structure GapBox where
  x : ℕ
  y : ℕ
  z : ℕ
  X : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  s : ℕ
  d : ℕ
  rev : Bool
  R : ℕ
  S : ℕ
  T : ℕ

private def boxOK (L U : ℕ) : GapBox → Bool
  | ⟨x,y,z,X,k,l,t,s,d,rev,R,S,T⟩ =>
    decide (y ≤ z ∧ 64*(x+2*k+1) ≤ 27*d^3 ∧ 64*z ≤ 27*(s+1)^3 ∧
      27*(s+1)^3 ≤ 64*(2*k)^3*x ∧ X ≤ L ∧ x^4 ≤ X^3 ∧ X^3 ≤ (x+2*k)^4 ∧
      y^4 ≤ (L-X)^3 ∧ (U-X)^3 ≤ z^4) &&
    (if rev then gainOK y z x (x+2*k) l k t s d R S T
      else gainOK x (x+2*k) y z k l t s d R S T)

private theorem boxOK_covers {L U N : ℕ} (b : GapBox) (h : boxOK L U b = true)
    (lo : L ≤ N) (hi : N ≤ U) : ∃ i j, a i+a j=N := by
  obtain ⟨x,y,z,X,k,l,t,s,d,rev,R,S,T⟩ := b
  simp only [boxOK, Bool.and_eq_true] at h
  obtain ⟨yy,ex,ey,sp,hX,xl,xh,yl,yh⟩ := of_decide_eq_true h.1
  have n0 : a x+a y ≤ N := by
    have := floor_upper' xl
    have := floor_upper' yl
    omega
  have n1 : N ≤ a (x+2*k)+a z := by
    have := floor_lower' xh
    have := floor_lower' yh
    omega
  refine rectangle x (x+2*k) y z s d N (by omega) yy ex ey (step_lower sp) n0 n1 ?_
  intro i j a₀ a₁ b₀ b₁ h₀ h₁
  cases rev
  · exact gain_covers h.2 a₀ a₁ b₀ b₁ h₀ h₁
  · exact gain_covers h.2 b₀ b₁ a₀ a₁ (by omega) (by omega)

private def boxesOK : List (ℕ × ℕ) → List GapBox → Bool
  | [], _ => true
  | (L,U)::xs, b::bs => boxOK L U b && boxesOK xs bs
  | _, [] => false

private theorem boxesOK_covers (ps : List (ℕ × ℕ)) (bs : List GapBox)
    (h : boxesOK ps bs = true) {L U N : ℕ} (hm : (L,U) ∈ ps)
    (lo : L ≤ N) (hi : N ≤ U) : ∃ i j, a i+a j=N := by
  induction ps generalizing bs with
  | nil => simp at hm
  | cons p ps ih =>
    cases bs with
    | nil => simp [boxesOK] at h
    | cons b bs =>
      obtain ⟨l,u⟩ := p
      rw [boxesOK, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he | he
      · cases he
        exact boxOK_covers b h.1 lo hi
      · exact ih bs h.2 he

def special : List (ℕ × ℕ) := [
  (280225621,280385286),
  (286880902,287164377),
  (287164377,287447852),
  (287447852,288014802),
  (329336081,329724297),
  (337044406,338124551),
  (384635209,385305123),
  (393529842,394504978),
  (446622298,447633237),
  (456834183,457658608),
  (515816011,517233795),
  (527485311,528107338),
  (592754381,593703008),
  (593703008,594651636),
  (606030796,606392438),
  (665287672,665544723),
  (677994818,680155513),
  (693037887,693074548),
  (758102500,758774641),
  (772430376,774495971),
  (860305974,861472442),
  (876489008,878326026),
  (972510850,974258418),
  (990723346,992261669),
  (1095349257,1097772541),
  (1115776091,1116938262),
  (1229472695,1232674470),
  (1252309628,1253010540),
  (1353925614,1354281279),
  (1375552037,1377388226),
  (1377388226,1379224416),
  (1401006025,1401152609),
  (1510801518,1511839446),
  (1534716450,1538263240),
  (1680930627,1682761334),
  (1707548226,1710675163),
  (1865039163,1867782052),
  (1894582278,1897189642),
  (2063872720,2067656391),
  (2096576124,2098555504),
  (2278196264,2283158824),
  (2314306967,2315540950),
  (2474824940,2475254667),
  (2508794132,2514556856),
  (2548571692,2548933550),
  (2720011183,2721485411),
  (2757010868,2762654260),
  (2982979773,2985645482),
  (3023722720,3028672849),
  (3264570397,3268584807),
  (3309333186,3313455544),
  (3565642116,3571172994),
  (3614714603,3617864637),
  (3887073358,3894299335),
  (3940758990,3942781794),
  (4179470398,4179915342),
  (4229761929,4238287437),
  (4288378051,4289108053),
  (4541108798,4543069975),
  (4595212611,4603696191),
  (4925723271,4929389310),
  (4984818456,4992238798),
  (5334266968,5339838092),
  (5398689022,5404871643),
  (5767712414,5775400745),
  (5837811463,5842570485),
  (6227051506,6237081381),
  (6303192617,6306330455),
  (6642145991,6642504503),
  (6713295512,6725350017),
  (6795859003,6797166055),
  (7152270923,7154741320),
  (7228011405,7240215446),
  (7691230236,7696047985),
  (7773432142,7784091978),
  (8260090546,8267504056),
  (8349153477,8358049465),
  (8859937843,8870208779),
  (8956277380,8963177129),
  (9491877489,9505281080),
  (9595925508,9600583568),
  (10157034218,10173477708),
  (10269239197,10271396748),
  (10754473372,10757438372),
  (10856887714,10873837694),
  (18603791605,18604995949),
  (18755839821,18768105407),
  (19687794299,19706991632),
  (19863513441,19872785975),
  (20829680627,20846323249),
  (21849898773,21853619004),
  (22023511096,22026212954),
  (34993748828,35012667223),
  (36477599652,36505454793),
  (36753878925,36770547214),
  (38284800964,38311778886),
  (39891176621,39894938110),
  (40163742135,40168715612),
  (60014308708,60041668415),
  (62233691544,62271346240),
  (62642029971,62669813570),
  (64924283119,64965424404),
  (67306886616,67309373805),
  (67710273592,67718716930),
  (96527043922,96564702903),
  (99691968112,99739993526),
  (100267626462,100311319409),
  (103514803069,103574668595),
  (107460921888,107474394986),
  (147606314775,147656152693),
  (151953163335,152011376078),
  (152734980160,152800587181),
  (157187824873,157271756093),
  (162578291530,162598763704),
  (216691317413,216755187873),
  (222482847035,222550125199),
  (223513054699,223607927424),
  (229439600675,229553767374),
  (236589775107,236619672847),
  (307586083827,307665766617),
  (315111424879,315185524066),
  (316435465590,316568438756),
  (324131170703,324282618759),
  (325563750204,325577695791),
  (333387553294,333429808023),
  (1273093890964,1273432179319),
  (1294857508092,1295155832804),
  (1298761740438,1298992684323),
  (1320932352846,1321101379638),
  (1569954829189,1570156610225),
  (1599707805425,1599864712830),
  (3624436802560,3624524909714),
  (3671997946144,3672187052715),
  (3680160102486,3680176211844),
  (4200143801106,4200164501690),
  (4208961073740,4209272519358),
  (4262168887425,4263234432636),
  (4272130259203,4272278277331),
  (4316175237257,4316492183180),
  (4325384267911,4326372723997),
  (4380375102521,4380675598400),
  (4982153424761,4982204978919),
  (4992195981715,4992255813714),
  (39340584606112,39343507355211),
  (39624211559994,39627909870854),
  (39675230380438,39675459776898),
  (39961143544957,39961570308174),
  (42749933641602,42750419323569),
  (43052594387079,43054369910171),
  (43356859377180,43358006486843),
  (241294554077132,241306036052013),
  (242401532051330,242410181390085)]

private def specialBoxes : List GapBox := [
  ⟨254822,2071522,2072462,16155333,2,1,141,169,85,true,264070204,16155671,264094169⟩,
  ⟨260803,2107588,2109247,16662882,2,1,217,170,86,true,270218009,16663223,270255105⟩,
  ⟨80990,2185742,2187381,3504090,3,1,438,173,58,false,3504090,283943925,3580095⟩,
  ⟨80990,2187380,2190655,3504090,3,1,438,173,58,false,3504090,284510730,3580095⟩,
  ⟨290262,2336924,2339119,19218534,2,1,276,176,89,true,310117389,19218887,310166224⟩,
  ⟨91220,2464748,2470744,4106326,3,1,475,180,61,false,4106326,334018355,4192077⟩,
  ⟨100647,2721434,2725033,4681674,3,1,507,186,63,false,4681674,380623579,4776244⟩,
  ⟨102278,2768535,2773743,4783102,3,1,513,187,63,false,4783102,389722033,4879305⟩,
  ⟨112439,3044200,3049431,5426952,3,1,546,193,65,false,5426952,442206459,5532619⟩,
  ⟨114305,3096274,3100517,5547368,3,1,515,194,65,false,5547368,452111433,5647566⟩,
  ⟨125470,3391410,3398486,6281353,3,1,469,200,67,false,6281353,510952640,6375445⟩,
  ⟨415971,3325798,3328924,31051607,2,1,1170,199,100,false,31051607,497055832,31284727⟩,
  ⟨139219,3764149,3768722,7215471,3,1,461,207,70,false,7215471,586487559,7311200⟩,
  ⟨139345,3768679,3773251,7224180,3,1,251,207,70,true,586478637,7224595,586530717⟩,
  ⟨461414,3690802,3692558,35655048,2,1,2848,206,104,false,35655048,570737534,36243118⟩,
  ⟨488810,3961298,3962518,38505265,2,1,218,210,106,true,626782246,38505685,626828237⟩,
  ⟨153937,4163245,4173315,8250065,3,1,268,214,72,true,669744711,8250494,669802195⟩,
  ⟨2538066,2541483,2541686,346208093,1,1,5234,181,182,false,346208093,346866637,347160353⟩,
  ⟨542590,4367210,4370294,44255004,2,1,428,217,109,true,713847486,44255439,713940766⟩,
  ⟨169228,4591168,4600487,9360441,3,1,191,221,74,true,763069766,9360884,763112092⟩,
  ⟨183221,4977665,4982789,10406396,3,1,151,227,76,true,849899460,10406850,849933836⟩,
  ⟨185651,5047776,5055807,10590824,3,1,152,228,77,true,865898059,10591280,865932824⟩,
  ⟨200684,5457096,5464540,11749436,3,1,160,234,79,true,960761206,11749904,960798764⟩,
  ⟨203104,5533696,5540219,11938726,3,1,108,235,79,true,978784454,11939196,978809923⟩,
  ⟨219052,5966421,5976440,13204734,3,1,113,241,81,true,1082144342,13205216,1082171668⟩,
  ⟨729570,5833406,5838249,65678409,2,1,1406,240,121,false,65678409,1051260028,66016153⟩,
  ⟨1697803,5736614,5750024,202542607,3,2,666,477,160,true,1026929993,202543562,1027247932⟩,
  ⟨795270,6361109,6363947,73680540,2,1,3780,247,124,false,73680540,1179330161,74615912⟩,
  ⟨4196410,4197293,4198947,676867847,1,1,3658,215,216,true,677057754,676868277,677844621⟩,
  ⟨1408577,6518432,6525804,157897090,5,3,776,747,150,false,157897090,1219491286,158477269⟩,
  ⟨262337,7084293,7091463,16793688,3,1,961,256,86,false,16793688,1362430807,17040213⟩,
  ⟨4303406,4308265,4308942,699975912,1,1,7442,216,217,false,699975912,701176789,701590360⟩,
  ⟨909590,7325348,7329357,88130771,2,1,290,258,130,true,1422670573,88131288,1422745668⟩,
  ⟨284445,7682923,7696401,18706725,3,1,1015,263,88,false,18706725,1519556724,18974208⟩,
  ⟨304355,8225663,8232464,20472644,3,1,1061,269,90,false,20472644,1662288705,20758615⟩,
  ⟨307761,8323228,8334798,20778688,3,1,1069,270,91,false,20778688,1689896495,21067884⟩,
  ⟨328733,8892612,8902540,22687732,3,1,1117,276,93,false,22687732,1845094347,22996616⟩,
  ⟨332318,8998156,9007557,23018225,3,1,1126,277,93,false,23018225,1874171627,23330724⟩,
  ⟨354614,9594594,9607946,25100046,3,1,1097,283,95,false,25100046,2042556467,25411113⟩,
  ⟨1170854,9362101,9369145,123406204,2,1,1521,281,141,false,123406204,1975149382,123833884⟩,
  ⟨382312,10332415,10349499,27747503,3,1,411,290,97,true,2250448722,27748084,2250568079⟩,
  ⟨1260533,10082409,10086693,136167133,2,1,4713,288,145,false,136167133,2179373858,137526460⟩,
  ⟨6596742,6598454,6600173,1237198350,1,1,6657,250,251,false,1237198350,1238056389,1238863295⟩,
  ⟨410380,11107469,11126835,30496378,3,1,345,297,100,true,2478297734,30496972,2478400369⟩,
  ⟨6741228,6747783,6749220,1273460137,1,1,10039,251,252,false,1273460137,1275473520,1275989337⟩,
  ⟨1414062,11385301,11390217,158717423,2,1,408,299,150,true,2561293550,158718022,2561415931⟩,
  ⟨439789,11922119,11940642,33444586,3,1,271,304,102,true,2723566205,33445194,2723648749⟩,
  ⟨466048,12647891,12656472,36133293,3,1,187,310,104,true,2946846306,36133913,2946904398⟩,
  ⟨470571,12777315,12793193,36601612,3,1,189,311,104,true,2987120912,36602235,2987179824⟩,
  ⟨498324,13533297,13545930,39507760,3,1,196,317,106,true,3225062612,39508395,3225124889⟩,
  ⟨503053,13672361,13685290,40008444,3,1,197,318,107,true,3269324451,40009080,3269387258⟩,
  ⟨532057,14459088,14476113,43113262,3,1,205,324,109,true,3522528654,43113911,3522595243⟩,
  ⟨229300,14699019,14708664,14034774,4,1,230,326,82,true,3600679519,14035427,3600754640⟩,
  ⟨4020865,13604457,13627153,639380406,3,2,395,636,213,true,3247692855,639381678,3247944311⟩,
  ⟨1879010,15029105,15035254,231866918,2,1,5592,329,165,false,231866918,3710915163,233708858⟩,
  ⟨9772464,9775360,9776922,2089322297,1,1,9322,285,286,false,2089322297,2090593203,2091980071⟩,
  ⟨257516,16537614,16562705,16383460,4,1,177,339,85,true,4213378434,16384139,4213438560⟩,
  ⟨9966570,9962053,9964598,2144837011,1,1,6512,286,287,false,2144837011,2144271189,2146705751⟩,
  ⟨2077248,16721807,16727560,265043892,2,1,551,340,171,true,4276064776,265044572,4276252643⟩,
  ⟨647566,17487737,17512245,56024594,3,1,1756,346,116,false,56024594,4547671640,56633102⟩,
  ⟨2218858,17767647,17778184,289404989,2,1,1397,347,174,true,4636318074,289405685,4636804127⟩,
  ⟨687662,18588595,18609601,60696927,3,1,1828,353,118,false,60696927,4931542146,61343181⟩,
  ⟨723320,19557665,19573173,64929287,3,1,1891,359,120,false,64929287,5274909095,65609160⟩,
  ⟨729380,19734709,19751866,65655604,3,1,1901,360,121,false,65655604,5339216206,66340973⟩,
  ⟨766454,20738017,20759003,70142536,3,1,1965,366,123,false,70142536,5705258442,70862768⟩,
  ⟨773542,20926727,20939679,71008750,3,1,1713,367,123,false,71008750,5771561925,71638437⟩,
  ⟨812493,21964523,21991379,75815762,3,1,543,373,125,true,6151235698,75816509,6151438457⟩,
  ⟨2672509,21375603,21384083,370873300,2,1,6368,370,186,false,370873300,5935457167,373231727⟩,
  ⟨13832102,13836601,13837722,3320352894,1,1,12601,320,321,false,3320352894,3322151767,3324386613⟩,
  ⟨858645,23239023,23270698,81611532,3,1,423,380,127,true,6631683957,81612292,6631844904⟩,
  ⟨14076624,14070936,14074998,3398844903,1,1,8197,321,322,false,3398844903,3398321443,3401484080⟩,
  ⟨14624680,14622935,14630512,3576419847,1,1,8408,326,327,true,3575850879,3576420499,3578592565⟩,
  ⟨906513,24563278,24594760,87733486,3,1,292,387,130,true,7140277623,87734260,7140390797⟩,
  ⟨3096675,24819777,24832164,451364610,2,1,1030,388,195,true,7239865536,451365387,7240266135⟩,
  ⟨956582,25940962,25967966,94253237,3,1,303,394,132,true,7679178629,94254025,7679298223⟩,
  ⟨1000938,27149775,27168273,100125087,3,1,312,400,134,true,8159965321,100125887,8160090351⟩,
  ⟨1008462,27369220,27391357,101129855,3,1,314,401,134,true,8248023584,101130658,8248149754⟩,
  ⟨1054396,28615646,28640828,107317777,3,1,323,407,136,true,8752619981,107318591,8752751708⟩,
  ⟨7531337,25434720,25452315,1476259737,3,2,9013,784,262,false,1476259737,7486917588,1483330716⟩,
  ⟨471990,30321492,30353726,36748849,4,1,213,415,104,true,9455128232,36749679,9455216791⟩,
  ⟨3662836,29296307,29307640,564620487,2,1,6989,411,206,false,564620487,9035963425,567495228⟩,
  ⟨8276885,27951394,27992022,1674258689,3,2,1278,809,270,true,8482775292,1674260308,8483809577⟩,
  ⟨19184935,19177944,19183990,5135867090,1,1,10077,356,357,false,5135867090,5135529787,5139464263⟩,
  ⟨19857792,19856731,19864944,5377428070,1,1,10310,361,362,true,5377044986,5377428792,5380767796⟩,
  ⟨1234190,33325972,33365469,132386195,3,1,2700,429,144,false,132386195,10741451665,133545928⟩,
  ⟨29948943,29955439,29958349,9300550725,1,1,20056,414,415,false,9300550725,9304445600,9308856088⟩,
  ⟨13105134,44281330,44307331,3089740138,3,2,868,943,315,true,15666099314,3089742024,15666918214⟩,
  ⟨3297138,51573426,51612102,490737787,5,2,498,992,199,true,19197056503,490739771,19197550822⟩,
  ⟨6321203,50557949,50576756,1168780571,2,1,7554,493,247,false,1168780571,18704005733,1172506647⟩,
  ⟨14175234,47906473,47940837,3430628168,3,2,915,968,323,true,17399052459,3430630104,17399938642⟩,
  ⟨33791271,33792834,33801465,10924612377,1,1,14696,431,432,true,10925286133,10924613239,10931621583⟩,
  ⟨33997464,33988994,33995250,11013584718,1,1,14758,431,432,false,11013584718,11012628418,11019959712⟩,
  ⟨2963684,80168932,80201837,425705435,3,1,555,574,192,true,34568043305,425706584,34568362385⟩,
  ⟨1299909,83224354,83272200,141867833,4,1,1570,582,146,false,141867833,36363587128,142782406⟩,
  ⟨10028569,80209265,80238252,2162645268,2,1,6872,575,288,false,2162645268,34607902504,2166597999⟩,
  ⟨22369900,75626932,75674774,6303068935,3,2,1240,1127,376,true,31981731779,6303071189,31983130135⟩,
  ⟨53071272,53077538,53085046,19944018229,1,1,26123,501,502,false,19944018229,19950920162,19957108557⟩,
  ⟨53349791,53342520,53352430,20083695579,1,1,19929,501,502,false,20083695579,20085020203,20093699313⟩,
  ⟨4437473,120145969,120187553,729201632,3,1,547,657,220,true,59285106711,729202946,59285466594⟩,
  ⟨32238083,108851886,108911028,10260273687,3,2,23755,1273,425,false,10260273687,52011072558,10290526422⟩,
  ⟨32390261,109391334,109434903,10324901808,3,2,23830,1275,426,false,10324901808,52344912288,10355297718⟩,
  ⟨2002051,128243980,128305163,252328816,4,1,1815,672,169,false,252328816,64713095877,253549572⟩,
  ⟨78566014,78579549,78583905,33649578358,1,1,39328,571,572,false,33649578358,33659795625,33672038976⟩,
  ⟨78927712,78923683,78938446,33856288846,1,1,25875,571,572,false,33856288846,33862428162,33871088537⟩,
  ⟨20688943,165475817,165527261,5679599830,2,1,6668,732,367,false,5679599830,90885103275,5684481746⟩,
  ⟨45888720,155002745,155069794,16428878778,3,2,2002,1432,478,true,83263089045,16428881642,83265956837⟩,
  ⟨46081252,155677582,155738495,16520848938,3,2,2008,1434,479,true,83746777215,16520851806,83749657770⟩,
  ⟨2839019,181963570,182042799,401998469,4,1,528,755,189,true,103112804330,401999980,103113203263⟩,
  ⟨22342000,179383892,179401810,6292589433,2,1,2788,751,376,true,101168332058,6292590935,101170428552⟩,
  ⟨28449004,227550245,227611468,8684725346,2,1,10637,814,408,false,8684725346,138971427879,8693385607⟩,
  ⟨8926102,241150903,241221043,1851608335,3,1,1597,829,277,true,150101554512,1851609995,150102879891⟩,
  ⟨63171105,213465154,213547482,25158879688,3,2,2478,1593,532,true,127576099919,25158882874,127580049162⟩,
  ⟨64616973,218069508,218174082,25929579828,3,2,19086,1605,536,false,25929579828,131342176776,25960219766⟩,
  ⟨30487834,244699670,244724219,9524351793,2,1,2812,833,417,true,153053939164,9524353459,153056284288⟩,
  ⟨37940995,303480234,303551515,12749063613,2,1,15786,896,449,false,12749063613,204006124819,12763210816⟩,
  ⟨11854789,320989470,321063163,2703077130,3,1,812,912,305,true,219779769845,2703078954,219780511141⟩,
  ⟨5051788,324124248,324227829,866815808,4,1,517,915,229,true,222646238789,866817638,222646712302⟩,
  ⟨85775238,289611614,289741024,37828220252,3,2,45606,1764,589,false,37828220252,191725547907,37908693466⟩,
  ⟨40414301,324205569,324238210,13869051547,2,1,4493,915,458,true,222720722867,13869053377,222724838306⟩,
  ⟨49339374,394661580,394743052,18096371920,2,1,22259,978,490,false,18096371920,289569395469,18118145885⟩,
  ⟨250074909,250081238,250169443,157553053997,2,2,13954,1680,841,true,157558370577,157553057357,157581814802⟩,
  ⟨6573275,420672310,420805403,1231333616,4,1,4628,999,250,false,1231333616,315337105221,1235959445⟩,
  ⟨111122045,375297118,375454578,53423659488,3,2,3611,1923,642,true,270707511023,53423663334,270714456829⟩,
  ⟨256236934,256311049,256327515,162750490274,1,1,113476,846,847,false,162750490274,162827205578,162846597353⟩,
  ⟨52280848,419304737,419347078,19548952785,2,1,1731,997,499,true,313838600420,19548954779,313840327898⟩,
  ⟨9564411,1197086348,1197325291,2030225635,5,1,507,1415,284,true,1271063664846,2030228465,1271064382620⟩,
  ⟨314106988,1060403644,1060623049,213519133231,3,2,108335,2719,907,false,213519133231,1081636699734,213813753653⟩,
  ⟨723489491,723297558,723490508,649495734023,2,2,28331,2393,1197,false,649495734023,649496951341,649563557551⟩,
  ⟨147002019,1177456796,1177576847,77582612435,2,1,6769,1407,704,true,1243349739142,77582615249,1243359269560⟩,
  ⟨167533323,1340192724,1340329985,92356670994,2,1,97083,1470,736,false,92356670994,1477799940061,92499416631⟩,
  ⟨845793752,845768545,845892981,799869794518,1,1,125772,1260,1261,false,799869794518,799994918532,800028389079⟩,
  ⟨313771376,2510050554,2510099179,213215004077,2,1,139275,1812,907,false,213215004077,3411309907210,213467416414⟩,
  ⟨1577289484,1577238040,1577359883,1836038894851,1,1,139096,1552,1553,false,1836038894851,1836148159312,1836254783708⟩,
  ⟨1579767900,1580017099,1580027473,1839886558416,1,1,381522,1552,1553,false,1839886558416,1840289653877,1840479038237⟩,
  ⟨1744454454,1744582895,1744595793,2099968820598,1,1,332217,1605,1606,false,2099968820598,2100195681590,2100502066569⟩,
  ⟨1747308978,1747220278,1747414213,2104551759107,1,1,204011,1605,1606,false,2104551759107,2104720761636,2104879394397⟩,
  ⟨23704055,2962799108,2963355507,6809212090,5,1,6963,1915,384,false,6809212090,4256425221049,6822549932⟩,
  ⟨1766761264,1767029758,1767121583,2135848734672,1,1,411063,1611,1612,false,2135848734672,2136429543601,2136511342537⟩,
  ⟨1780566707,1780513868,1780709990,2158130313256,1,1,206579,1616,1617,true,2158044922552,2158130316488,2158378770279⟩,
  ⟨776191149,2620085949,2620623681,713331794081,3,2,197999,3676,1226,false,713331794081,3613040930722,714059743598⟩,
  ⟨361205585,2893481019,2893639178,257240458943,2,1,1447,1899,950,true,4123134642013,257240462741,4123137391262⟩,
  ⟨1982790542,1982913700,1982944478,2490973562064,1,1,345096,1675,1676,false,2490973562064,2491231417821,2491551636199⟩,
  ⟨1985677238,1986020761,1986056462,2495810131193,1,1,444353,1675,1676,false,2495810131193,2496445683442,2496554839049⟩,
  ⟨1876334145,15010075830,15010964461,2314267602781,2,1,258371,3289,1645,false,2314267602781,37029239754780,2315117440150⟩,
  ⟨579604779,15648531201,15649640126,483254540924,3,1,81980,3335,1112,false,483254540924,39144655332825,483527968680⟩,
  ⟨9399358042,9400176284,9400257805,19836463958079,1,1,1252688,2813,2814,false,19836463958079,19838995819083,19839988943818⟩,
  ⟨1896946333,15188075894,15188205140,2348226901709,2,1,53872,3301,1651,true,37612916641549,2348226908311,37613094525327⟩,
  ⟨9940541955,9941412860,9941582268,21373718413397,1,1,1300321,2866,2867,false,21373718413397,21376700912749,21377446352434⟩,
  ⟨616328999,16653552841,16654074297,524505608419,3,1,11316,3404,1135,true,42528088776390,524505615227,42528127306538⟩,
  ⟨10046890742,10046390395,10046789109,21679149446792,1,1,154401,2877,2878,false,21679149446792,21678857042792,21679593669256⟩,
  ⟨953342706,61043805298,61045992363,938279146638,4,1,8513,5249,1313,true,240356274926006,938279157136,240356319618567⟩,
  ⟨7335485774,58703407524,58705076646,14252963476353,2,1,48218,5181,2591,true,228148568570636,14252963486716,228148818433909⟩]

private theorem special_accept : boxesOK special specialBoxes = true := by
  decide +kernel

theorem special_covers (L U N : ℕ) (h : (L,U) ∈ special) (lo : L ≤ N) (hi : N ≤ U) :
    ∃ i j, a i+a j=N :=
  boxesOK_covers special specialBoxes special_accept h lo hi

end Churchhouse


namespace Churchhouse

open OMA.S_oeis_a129011

/-- A quadratic lower bound for the gap from a tangent to the fourth-thirds power.
Writing the arguments as cubes makes the estimate a polynomial identity. -/
private lemma tangent_sq (x y S : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxs : x ≤ S) (hys : y ≤ S) :
    2 * (y^3 - x^3)^2 ≤ 3*S^2 * (3*(y^4 - x^4) - 4*x*(y^3 - x^3)) := by
  have h : 0 ≤ 3*S^2*(3*y^2 + 2*y*x + x^2) - 2*(y^2 + y*x + x^2)^2 := by
    rcases le_total x y with h | h
    · obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le h
      obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hys
      ring_nf
      positivity
    · obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le h
      obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hxs
      ring_nf
      positivity
  nlinarith only [mul_nonneg h (sq_nonneg (y-x))]

private lemma diagGain {x t s : ℕ} (ht : t ≤ x)
    (hi : 64*(x+t+1) ≤ 27*(s+1)^3) (hg : 81*(s+1)^2*(s+4) ≤ 64*t^2) :
    2*a x+s+2 ≤ a (x+t)+a (x-t) := by
  let S := (3/4 : ℝ)*((s:ℝ)+1)
  have hb : (x:ℝ) + t ≤ S^3 := by
    have h : 64*((x:ℝ)+t+1) ≤ 27*((s:ℝ)+1)^3 := by exact_mod_cast hi
    dsimp [S]
    linarith only [h]
  have ht' : (t:ℝ) ≤ x := by exact_mod_cast ht
  have hm (y : ℝ) (hy : 0 ≤ y) (hys : y ≤ S^3) :
      2*(y-x)^2 ≤ 3*S^2*(3*(y^(4/3:ℝ)-(x:ℝ)^(4/3:ℝ))-4*(x:ℝ)^(1/3:ℝ)*(y-x)) := by
    have b (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ S^3) : z^(1/3:ℝ) ≤ S := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by dsimp [S]; positivity) (by decide : 3≠0)).mp
      rw [cube_of_third z hz]
      exact hu
    have hh := tangent_sq ((x:ℝ)^(1/3:ℝ)) (y^(1/3:ℝ)) S (by positivity) (by positivity)
      (b x (by positivity) (by linarith)) (b y hy hys)
    rwa [cube_of_third y hy, cube_of_third _ (by positivity),
      fourth_thirds y hy, fourth_thirds _ (by positivity)] at hh
  have hp := hm ((x:ℝ)+t) (by positivity) hb
  have hn := hm ((x:ℝ)-t) (by linarith) (by linarith)
  have he : (s:ℝ)+4 ≤
      ((x:ℝ)+t)^(4/3:ℝ)+((x:ℝ)-t)^(4/3:ℝ)-2*(x:ℝ)^(4/3:ℝ) := by
    apply le_of_mul_le_mul_left (a := 81*((s:ℝ)+1)^2) _ (by positivity)
    have h : 81*((s:ℝ)+1)^2*((s:ℝ)+4) ≤ 64*(t:ℝ)^2 := by exact_mod_cast hg
    dsimp [S] at hp hn
    linarith only [h,hp,hn]
  have h0 : (a x:ℝ) ≤ (x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  have h1 : ((↑(x+t):ℝ)^(4/3:ℝ)) < (a (x+t):ℝ)+1 := Nat.lt_floor_add_one _
  have h2 : ((↑(x-t):ℝ)^(4/3:ℝ)) < (a (x-t):ℝ)+1 := Nat.lt_floor_add_one _
  rw [Nat.cast_add] at h1
  rw [Nat.cast_sub ht] at h2
  exact_mod_cast (show 2*(a x:ℝ)+s+2 ≤ (a (x+t):ℝ)+a (x-t) by linarith only [he,h0,h1,h2])

/-- Use both diagonals, starting at (x,x) and (x+1,x), so the required spread
is just over one increment. -/
theorem diagCover {x t s N : ℕ} (ht : t ≤ x)
    (lo : 27*s^3 ≤ 64*(x-t)) (hi : 64*(x+t+1) ≤ 27*(s+1)^3)
    (gain : 81*(s+1)^2*(s+4) ≤ 64*t^2)
    (hN : 2*a x ≤ N) (hN' : N < 2*a (x+1)) : ∃ i j, a i+a j=N := by
  have inc := increment_upper (show 64*1^3*(x+1) ≤ 27*(s+1)^3 by omega)
  have g := diagGain ht hi gain
  by_cases h : N ≤ a (x+1)+a x
  · apply interval_cover x x 1 t s N ht (by omega) lo (by omega)
    simpa only [one_mul] using (show N ≤ a (x+t)+a (x-t) by omega)
  · apply interval_cover (x+1) x 1 t s N ht (by omega) lo (by omega)
    have hh := increment_lower (show 27*s^3 ≤ 64*(x+t) by omega)
    rw [one_mul, show x+1+t = x+t+1 by omega]
    omega

private lemma parameters12 (s : ℕ) (hs : 140 ≤ s) :
    let t := s^2/10
    81*(s+1)^2*(s+4) ≤ 64*t^2 ∧
    27*64*s^3 + 4096*(t+1) ≤ (12*s+1)^3 ∧
    (12*s+11)^3 + 4096*(t+2) ≤ 27*64*(s+1)^3 := by
  let t := s^2/10
  have h1 : 10*t ≤ s^2 := by dsimp [t]; omega
  have h2 : s^2 ≤ 10*t+9 := by dsimp [t]; omega
  have h3 : s^4 ≤ 100*t^2+18*s^2+81 := by
    nlinarith only [Nat.mul_le_mul h2 h2, h1]
  have hp :
      100*81*(s+1)^2*(s+4)+64*(18*s^2+81) ≤ 64*s^4 ∧
      10*27*64*s^3+4096*(s^2+10) ≤ 10*(12*s+1)^3 ∧
      10*(12*s+11)^3+4096*(s^2+20) ≤ 10*27*64*(s+1)^3 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    ring_nf
    omega
  change 81*(s+1)^2*(s+4) ≤ 64*t^2 ∧
    27*64*s^3 + 4096*(t+1) ≤ (12*s+1)^3 ∧
    (12*s+11)^3 + 4096*(t+2) ≤ 27*64*(s+1)^3
  rcases hp with ⟨hg, hl, hu⟩
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h3, hg]
  · linarith only [h1, hl]
  · linarith only [h1, hu]

/-- The middle five sixths of each slope cell are covered by the two diagonals. -/
theorem diagBand (s N : ℕ) (hs : 140 ≤ s)
    (hl : 2*81*(12*s+1)^4 ≤ 256*12^4*N)
    (hu : 256*12^4*N ≤ 2*81*(12*s+11)^4) : ∃ i j, a i+a j=N := by
  obtain ⟨x, hN, hN'⟩ := centered N
  let t := s^2/10
  obtain ⟨hg, h1, h2⟩ := parameters12 s hs
  change 27*64*s^3 + 4096*(t+1) ≤ (12*s+1)^3 at h1
  change (12*s+11)^3 + 4096*(t+2) ≤ 27*64*(s+1)^3 at h2
  have h3 : (12*s+1)^3 < 4096*(x+1) := by
    by_contra! he
    have hb := floor_model_up (d:=16) (p:=12*s+1) (x:=x+1) he
    omega
  have ht : t ≤ x := by omega
  have h4 : 27*s^3 ≤ 64*(x-t) := by omega
  have h5 : 64*(x+t+1) ≤ 27*(s+1)^3 := by
    by_contra! he
    have hs' : 2 ≤ x := by
      have h : 140^3 ≤ s^3 := Nat.pow_le_pow_left hs 3
      omega
    have hi := increment_lower (s:=1) (x:=x-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at hi
    have hb := floor_model_low (p:=12*s+11) (d:=16) (x:=x-1) (by decide)
      (show (12*s+11)^3 ≤ 16^3*(x-1) by omega)
    omega
  exact diagCover ht h4 h5 hg hN hN'

end Churchhouse


namespace Churchhouse.Tilt
open OMA.S_oeis_a129011

def pos (s v z : ℕ) : ℕ :=
  (27*(256*s+z)^3+(1024*v)^3-1)/(1024*v)^3

set_option maxRecDepth 8192 in
theorem slope (s v z : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2) :
    27*(256*s+z)^3 ≤ (1024*v)^3*pos s v z ∧
    (1024*v)^3*pos s v z ≤ 27*(256*s+z+1)^3 := by
  obtain ⟨lo,hi⟩ := ceil_enclose (27*(256*s+z)^3) ((1024*v)^3) (by positivity)
  refine ⟨lo,hi.trans ?_⟩
  have h := Nat.mul_le_mul_left 65536 hm
  clear hm lo hi
  calc
    _ ≤ 27*(256*s+z)^3 + 65536*(81*s^2) := by
      rw [show (1024*v)^3=65536*(16384*v^3) by ring]
      exact Nat.add_le_add_left h _
    _ ≤ 27*(256*s+z+1)^3 := by
      rw [show 27*(256*s+z+1)^3 = 27*(256*s+z)^3+65536*(81*s^2)+
        (81*(512*s*z+z^2)+81*(256*s+z)+27) by ring]
      exact Nat.le_add_right _ _

theorem height (s v z : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2) :
    81*(256*s+z)^4 < (1024*v)^4*(a (pos s v z)+1) ∧
    (1024*v)^4*a (pos s v z) ≤ 81*(256*s+z+1)^4 := by
  obtain ⟨lo,hi⟩ := slope s v z hv hm
  have p := floor_model_low (x:=pos s v z) (p:=3*(256*s+z)) (d:=1024*v)
    (by positivity) (by simpa [mul_pow] using lo)
  have q := floor_model_up (x:=pos s v z) (p:=3*(256*s+z+1)) (d:=1024*v)
    (by simpa [mul_pow] using hi)
  constructor
  · simpa [mul_pow] using p
  · simpa [mul_pow] using q

theorem order (s v z w : ℕ) (h : z≤w) : pos s v z ≤ pos s v w := by
  unfold pos
  gcongr

theorem down (s v z m t : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2)
    (move : 16384*v^4*t ≤ 81*s^2*m) (hz : m ≤ z) :
    v*t ≤ pos s v z ∧ 27*s^3 ≤ 64*v^3*(pos s v z-v*t) := by
  have lo := (slope s v z hv hm).1
  have step := Nat.mul_le_mul_left (81*s^2) hz
  have big : 27*s^3+64*v^3*(v*t) ≤ 64*v^3*pos s v z := by
    ring_nf at move lo step ⊢
    omega
  have ok : v*t ≤ pos s v z := Nat.le_of_mul_le_mul_left
    (show 64*v^3*(v*t) ≤ 64*v^3*pos s v z by omega) (by positivity)
  exact ⟨ok,by rw [Nat.mul_sub_left_distrib];omega⟩

theorem up (s v z m t : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2)
    (move : 16384*v^4*t ≤ 81*s^2*m) (hz : z+1+m ≤ 256) :
    64*v^3*(pos s v z+v*t) ≤ 27*(s+1)^3 := by
  have hi := (slope s v z hv hm).2
  have step : 27*(256*s+z+1+m)^3 ≤ 27*(256*(s+1))^3 := by
    gcongr;omega
  ring_nf at move hi step ⊢
  omega

theorem size (s k : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    128 ≤ s ∧ 64*k ≤ s ∧ 1024*k^4 ≤ s^2 ∧ 16384*k^3 ≤ 81*s^2 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
  ring_nf
  omega

theorem duration (s k : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    let t := 5*s/k
    let d := (s+1)/k+1
    256*(d+2) ≤ 55*t ∧ 16384*k^4*t ≤ 81*s^2*65 ∧
      16384*t ≤ 81*s^2*6 ∧ 1 ≤ k*t ∧ s+1 ≤ k*d := by
  let t := 5*s/k
  let d := (s+1)/k+1
  have sk := (size s k hk hs).2.1
  have p := Nat.mod_add_div (5*s) k
  have q := Nat.mod_lt (5*s) (show 0<k by omega)
  have r := Nat.mod_add_div (s+1) k
  have v := Nat.mod_lt (s+1) (show 0<k by omega)
  have h₁ : k*t ≤ 5*s ∧ 5*s < k*t+k := by unfold t;omega
  have h₂ : s+1 ≤ k*d ∧ k*d ≤ s+1+k := by unfold d;rw [mul_add,mul_one];omega
  change 256*(d+2) ≤ 55*t ∧ 16384*k^4*t ≤ 81*s^2*65 ∧
      16384*t ≤ 81*s^2*6 ∧ 1 ≤ k*t ∧ s+1 ≤ k*d
  refine ⟨?_,?_,?_,by omega,h₂.1⟩
  · apply Nat.le_of_mul_le_mul_left (c:=k) _ (by omega)
    ring_nf at h₁ h₂ ⊢
    omega
  · have hx := Nat.mul_le_mul_left (k^3) h₁.1
    have hy := Nat.mul_le_mul_right s hs
    ring_nf at hx hy ⊢
    omega
  · have vx := Nat.mul_le_mul_right t hk
    have vy := Nat.mul_le_mul_right s (size s k hk hs).1
    ring_nf at vx vy h₁ ⊢
    omega

theorem edge (s k z d : ℕ) (hk : 0 < k)
    (hx : 64*k^3*(z+1) ≤ 27*(s+1)^3) (hd : s+1 ≤ k*d) :
    64*(z+1) ≤ 27*d^3 := by
  apply Nat.le_of_mul_le_mul_left (c:=k^3) _ (by positivity)
  have d' := Nat.pow_le_pow_left hd 3
  ring_nf at hx d' ⊢
  omega

theorem wide (s k z : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    a (pos s k z) + (s+1) ≤ a (pos s k (z+4)) := by
  obtain ⟨h128,_,h4,h3⟩ := size s k hk hs
  have e := (height s k z (by omega) h3).2
  have f := (height s k (z+4) (by omega) h3).1
  have h5 := Nat.mul_le_mul_right s h4
  have h6 := Nat.mul_le_mul_right (s^2) h128
  by_contra! h
  have h7 := Nat.mul_le_mul_left ((1024*k)^4) h.le
  generalize a (pos s k z) = u at e h7
  generalize a (pos s k (z+4)) = v at f h7
  ring_nf at e f h4 h5 h6 h7
  omega

def band (k s c : ℕ) := 81*(1+k^4)*(12*s+c)^4
def scale (k : ℕ) := 256*12^4*k^4
def poly (k s u v : ℕ) := 12^4*81*((256*s+u)^4+k^4*(256*s+v)^4)

theorem lower_poly (s k : ℕ) (hk : 2 ≤ k) (hs : 128 ≤ s) :
    poly k s 187 8 ≤ 256^4*band k s 1 ∧
    poly k s 66 126 ≤ 256^4*band k s 6 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold poly band
  constructor <;> ring_nf <;> omega

theorem upper_poly (s k : ℕ) (hk : 2 ≤ k) (hs : 128 ≤ s) :
    256^4*(band k s 6+2*scale k) ≤ poly k s 190 130 ∧
    256^4*(band k s 11+2*scale k) ≤ poly k s 69 249 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold poly band scale
  constructor <;> ring_nf <;> omega

set_option maxRecDepth 8192 in
theorem limits (s k u v : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    let p := a (pos s k u)+a (pos s 1 v)
    256^4*scale k*p ≤ poly k s (u+1) (v+1) ∧
    poly k s u v ≤ 256^4*scale k*(p+2) := by
  obtain ⟨h128,_,_,h3⟩ := size s k hk hs
  have hm : 16384*1^3 ≤ 81*s^2 := by nlinarith only [h128]
  obtain ⟨lo,hi⟩ := height s k u (by omega) h3
  obtain ⟨lo',hi'⟩ := height s 1 v (by decide) hm
  dsimp only
  generalize a (pos s k u)=x at lo hi ⊢
  generalize a (pos s 1 v)=y at lo' hi' ⊢
  unfold scale poly
  constructor
  · have t := Nat.mul_le_mul_left (k^4) hi'
    have h := Nat.mul_le_mul_left (12^4) (Nat.add_le_add hi t)
    convert h using 1 <;> ring
  · have t := Nat.mul_le_mul_left (k^4) lo'.le
    have h := Nat.mul_le_mul_left (12^4) (Nat.add_le_add lo.le t)
    convert h using 1 <;> ring

theorem left_end (s k u v c N : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s)
    (cmp : poly k s (u+1) (v+1) ≤ 256^4*band k s c)
    (hn : band k s c ≤ scale k * N) : a (pos s k u)+a (pos s 1 v) ≤ N := by
  have e := ((limits s k u v hk hs).1.trans cmp).trans (Nat.mul_le_mul_left (256^4) hn)
  rw [← mul_assoc (256^4) (scale k) N] at e
  exact Nat.le_of_mul_le_mul_left e (by unfold scale;positivity)

theorem right_end (s k u v c N : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s)
    (cmp : 256^4*(band k s c+2*scale k) ≤ poly k s u v)
    (hn : scale k * N ≤ band k s c) : N ≤ a (pos s k u)+a (pos s 1 v) := by
  have e := cmp.trans (limits s k u v hk hs).2
  rw [mul_assoc (256^4) (scale k)] at e
  have f := Nat.le_of_mul_le_mul_left e (by positivity)
  rw [mul_add, mul_comm 2] at f
  apply Nat.le_of_mul_le_mul_left (c:=scale k) _ (by unfold scale;positivity)
  omega

theorem tilted (k s N : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s)
    (hl : band k s 1 ≤ scale k*N) (hu : scale k*N ≤ band k s 11) :
    ∃ i j, a i + a j = N := by
  let t := 5*s/k
  let d := (s+1)/k+1
  obtain ⟨h128,_,_,h3⟩ := size s k hk hs
  have hk' : 0 < k := by omega
  have hm : 16384*1^3 ≤ 81*s^2 := by nlinarith only [h128]
  obtain ⟨dt,mv,my,kt,hd⟩ := duration s k hk hs
  change 256*(d+2) ≤ 55*t at dt
  have m1 : 16384*1^4*t ≤ 81*s^2*6 := by simpa [t] using my
  have ex (z) (h : z+1+65 ≤ 256) : 64*(pos s k z+1) ≤ 27*d^3 := by
    apply edge s k _ d hk' _ hd
    exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left kt _))
      (up s k z 65 t hk' h3 mv h)
  have ey (z) (h : z+1+6 ≤ 256) : 64*pos s 1 z ≤ 27*(s+1)^3 := by
    have hh := up s 1 z 6 t (by decide) hm m1 h
    simp only [one_pow, mul_one, one_mul] at hh
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hh
  rcases le_total (scale k*N) (band k s 6) with hh | hh
  · have dd : 256*(d+2) ≤ t*((256*s+186)-(256*s+131)) := by
      rw [show (256*s+186)-(256*s+131)=55 by omega, mul_comm t]
      exact dt
    have down' := down s 1 7 6 t (by decide) hm m1 (by decide)
    exact box_forward (pos s k 186) (pos s k 190) (pos s 1 7) (pos s 1 130)
      k 1 t s d (256*s+186) (256*s+131) 256
      (order s k _ _ (by decide)) (order s 1 _ _ (by decide)) down'.1 (by decide) dd
      (slope s k 186 hk' h3).1
      (slope s 1 130 (by decide) hm).2
      (up s k 190 65 t hk' h3 mv (by decide)) down'.2
      (ex 190 (by decide)) (ey 130 (by decide)) (wide s k 186 hk hs)
      (left_end s k 186 7 1 N hk hs (lower_poly s k hk h128).1 hl)
      (right_end s k 190 130 6 N hk hs (upper_poly s k hk h128).1 hh)
  · have dd : 256*(d+2) ≤ t*((256*s+125)-(256*s+70)) := by
      rw [show (256*s+125)-(256*s+70)=55 by omega, mul_comm t]
      exact dt
    have down' := down s k 65 65 t hk' h3 mv (by decide)
    exact box_reverse (pos s k 65) (pos s k 69) (pos s 1 125) (pos s 1 249)
      k 1 t s d (256*s+125) (256*s+70) 256
      (order s k _ _ (by decide)) (order s 1 _ _ (by decide)) down'.1 (by decide) dd
      (slope s 1 125 (by decide) hm).1
      (slope s k 69 hk' h3).2
      (up s 1 249 6 t (by decide) hm m1 (by decide)) down'.2
      (ex 69 (by decide)) (ey 249 (by decide)) (wide s k 65 hk hs)
      (left_end s k 65 125 6 N hk hs (lower_poly s k hk h128).2 hh)
      (right_end s k 69 249 11 N hk hs (upper_poly s k hk h128).2 hu)
end Churchhouse.Tilt


namespace Churchhouse.Tilt

private theorem compare4 (a b u v x y : ℕ) (hy : 0 < y)
    (ht : u*y ≤ x*v) (h : a*x^4 ≤ b*y^4) : a*u^4 ≤ b*v^4 := by
  have h' : (a*u^4)*y^4 ≤ (b*v^4)*y^4 := calc
    _ = a*(u*y)^4 := by ring
    _ ≤ a*(x*v)^4 := Nat.mul_le_mul_left a (Nat.pow_le_pow_left ht 4)
    _ = (a*x^4)*v^4 := by ring
    _ ≤ (b*y^4)*v^4 := Nat.mul_le_mul_right _ h
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

/-- The ratio of two equally shifted endpoints is monotone on the interval. -/
theorem lerp4 (a b x y z r : ℕ) (hr : r ≤ z)
    (h₁ : a*x^4 ≤ b*y^4) (h₂ : a*(x+z)^4 ≤ b*(y+z)^4) :
    a*(x+r)^4 ≤ b*(y+r)^4 := by
  by_cases hxy : x ≤ y
  · by_cases hz : z = 0
    · simpa only [show r=0 by omega,Nat.add_zero] using h₁
    apply compare4 a b _ _ (x+z) (y+z) (by omega) _ h₂
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hxy
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
    nlinarith only [Nat.zero_le (u*v)]
  · by_cases hy : y=0
    · have hx : x ≠ 0 := by omega
      have ha : a = 0 := by simpa [hy,hx] using h₁
      simp [ha]
    apply compare4 a b _ _ x y (by omega) _ h₁
    nlinarith only [Nat.mul_le_mul_right r (show y ≤ x by omega)]

end Churchhouse.Tilt


namespace Churchhouse.Tilt

/-- Encodes num * (pos + 12*i)^4 / den at displacement i. -/
structure Endpoint where
  num : ℕ
  den : ℕ
  pos : ℕ

def value (a : Endpoint) (i : ℕ) := a.num*(a.pos+12*i)^4

def link (z : ℕ) (a b : Endpoint) : Bool :=
  value a 0 * b.den ≤ value b 0 * a.den &&
    (z == 0 || value a z * b.den ≤ value b z * a.den)

theorem link_sound {z i : ℕ} {a b : Endpoint} (hi : i ≤ z)
    (h : link z a b = true) : value a i * b.den ≤ value b i * a.den := by
  simp only [link,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h.2 with hz | hz
  · simpa only [show i=0 by omega] using h.1
  have e := lerp4 (a.num*b.den) (b.num*a.den) a.pos b.pos (12*z) (12*i) (by omega)
    (by simpa only [value,mul_zero,add_zero,mul_right_comm] using h.1)
    (by simpa only [value,mul_right_comm] using hz)
  simpa only [value,mul_right_comm] using e

theorem transfer {z i N : ℕ} {a b : Endpoint} (hi : i ≤ z)
    (h : link z a b = true) (hb : 0 < b.den)
    (hs : value b i ≤ b.den*N) : value a i ≤ a.den*N := by
  have e : value a i*b.den ≤ (a.den*N)*b.den := calc
    _ ≤ value b i*a.den := link_sound hi h
    _ ≤ (b.den*N)*a.den := Nat.mul_le_mul_right _ hs
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right e hb

theorem transferUp {z i N : ℕ} {a b : Endpoint} (hi : i ≤ z)
    (h : link z a b = true) (ha : 0 < a.den)
    (hs : a.den*N ≤ value a i) : b.den*N ≤ value b i := by
  have e : (b.den*N)*a.den ≤ value b i*a.den := calc
    _ = (a.den*N)*b.den := by ring
    _ ≤ value a i*b.den := Nat.mul_le_mul_right _ hs
    _ ≤ _ := link_sound hi h
  exact Nat.le_of_mul_le_mul_right e ha

def stage (m : ℕ) : Endpoint := ⟨81,256*12^4,12*m⟩

def boundary (special : List (ℕ × ℕ)) (p : ℕ × ℕ) (upper : Bool) : Endpoint :=
  let k := p.1
  let s := p.2
  if k = 0 then
    let interval := special.getD s (0,0)
    ⟨if upper then interval.2 else interval.1,1,1⟩
  else ⟨81*(1+k^4),256*12^4*k^4,12*s+(if upper then 11 else 1)⟩

def admissible (special : List (ℕ × ℕ)) (z : ℕ) (p : ℕ × ℕ) : Bool :=
  if p.1 = 0 then z == 0 && p.2 < special.length
  else decide ((if p.1 = 1 then 140 else 16*p.1^3) ≤ p.2)

theorem boundary_pos (special : List (ℕ × ℕ)) (p : ℕ × ℕ) (u : Bool) :
    0 < (boundary special p u).den := by
  simp only [boundary]
  split
  · exact Nat.zero_lt_one
  · have : 0 < p.1 := by omega
    change 0 < 256*12^4*p.1^4
    positivity

def chain (special : List (ℕ × ℕ)) (z : ℕ) (stop : Endpoint) :
    ℕ × ℕ → List (ℕ × ℕ) → Bool
  | p, [] => admissible special z p && link z stop (boundary special p true)
  | p, q::qs => admissible special z p &&
      link z (boundary special q false) (boundary special p true) && chain special z stop q qs

def check (m z : ℕ) (L special : List (ℕ × ℕ)) : Bool :=
  match L with
  | [] => false
  | p::ps => link z (boundary special p false) (stage m) && chain special z (stage (m+1)) p ps

theorem check_sound (P : ℕ → Prop) (special : List (ℕ × ℕ))
    (hspec : ∀ L U N, (L,U) ∈ special → L ≤ N → N ≤ U → P N)
    (bands : ∀ k s N, 0 < k → (if k=1 then 140 else 16*k^3) ≤ s →
      81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N →
      256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4 → P N)
    (m z : ℕ) (L : List (ℕ × ℕ)) (h : check m z L special = true)
    (i N : ℕ) (hi : i ≤ z) (h₁ : 81*(m+i)^4 ≤ 256*N)
    (h₂ : 256*N ≤ 81*(m+i+1)^4) : P N := by
  have emit (p : ℕ × ℕ) (v : admissible special z p = true)
      (l : value (boundary special p false) i ≤ (boundary special p false).den*N)
      (u : (boundary special p true).den*N ≤ value (boundary special p true) i) : P N := by
    obtain ⟨k,s⟩ := p
    by_cases hk : k = 0
    · simp only [admissible,hk,if_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
      have hm : special.getD s (0,0) ∈ special := by
        rw [List.getD_eq_getElem _ _ v.2]
        exact List.getElem_mem _
      simp only [value,boundary,hk,if_true,show i=0 by omega,mul_zero,add_zero,
        Bool.false_eq_true,if_false,one_pow,mul_one,one_mul] at l u
      exact hspec _ _ N hm l u
    · simp only [admissible,hk,if_false,decide_eq_true_eq] at v
      simp only [value,boundary,hk,if_false,Bool.false_eq_true,if_true] at l u
      apply bands k (s+i) N (by omega) (by omega)
      · rwa [show 12*(s+i)+1 = 12*s+1+12*i by omega]
      · rwa [show 12*(s+i)+11 = 12*s+11+12*i by omega]
  have hl : value (stage m) i ≤ (stage m).den*N := by
    simp only [value,stage,←mul_add,mul_pow]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (12^4) h₁
  have hu : (stage (m+1)).den*N ≤ value (stage (m+1)) i := by
    simp only [value,stage,←mul_add,mul_pow,show m+1+i=m+i+1 by omega]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (12^4) h₂
  have walk (ps : List (ℕ × ℕ)) (p : ℕ × ℕ)
      (hw : chain special z (stage (m+1)) p ps = true)
      (hl' : value (boundary special p false) i ≤ (boundary special p false).den*N) : P N := by
    induction ps generalizing p with
    | nil =>
      simp only [chain,Bool.and_eq_true] at hw
      exact emit p hw.1 hl' (transferUp hi hw.2 (by simp [stage]) hu)
    | cons q qs ih =>
      simp only [chain,Bool.and_eq_true] at hw
      by_cases hupper : (boundary special p true).den*N ≤ value (boundary special p true) i
      · exact emit p hw.1.1 hl' hupper
      · exact ih q hw.2 (transfer hi hw.1.2 (boundary_pos _ _ _) (le_of_not_ge hupper))
  cases L with
  | nil => simp [check] at h
  | cons p ps =>
    simp only [check,Bool.and_eq_true] at h
    exact walk ps p h.2 (transfer hi h.1 (by simp [stage]) hl)

end Churchhouse.Tilt


namespace Churchhouse.Tilt

/-- A list of up to 16 band indices, stored least significant group first.
Each group occupies 26 bits. Its low five bits hold k, the rest hold s+1.
The zero group ends the list. -/
def decodePairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | j+1, x =>
    let g := x % 67108864
    if g = 0 then [] else (g%32,g/32-1) :: decodePairs j (x/67108864)

/-- The low 21 bits give the maximum stage displacement z. -/
def verifyBlocks (special : List (ℕ × ℕ)) (m q : ℕ) : List ℕ → Bool
  | [] => false
  | x::xs =>
    let z := x%2097152
    check m z (decodePairs 16 (x/2097152)) special &&
      (if xs.isEmpty then m+z+1 == q else verifyBlocks special (m+z+1) q xs)

/-- Adjacent fourth-power intervals meet at their common endpoint. -/
private theorem locate (m z N : ℕ) (hl : 81*m^4 ≤ 256*N) (hu : 256*N ≤ 81*(m+z+1)^4) :
    ∃ i ≤ z, 81*(m+i)^4 ≤ 256*N ∧ 256*N ≤ 81*(m+i+1)^4 := by
  induction z with
  | zero => exact ⟨0,le_rfl,hl,hu⟩
  | succ z ih =>
    by_cases h : 256*N ≤ 81*(m+z+1)^4
    · obtain ⟨i,hi,a,b⟩ := ih h
      exact ⟨i,by omega,a,b⟩
    · exact ⟨z+1,le_rfl,le_of_not_ge h,hu⟩

theorem range_solution (P : ℕ → Prop) (special : List (ℕ × ℕ))
    (hspec : ∀ L U N, (L,U) ∈ special → L ≤ N → N ≤ U → P N)
    (bands : ∀ k s N, 0 < k → (if k=1 then 140 else 16*k^3) ≤ s →
      81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N →
      256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4 → P N)
    (m q : ℕ) (xs : List ℕ) (h : verifyBlocks special m q xs = true)
    (N : ℕ) (lo : 81*m^4 ≤ 256*N) (hi : 256*N ≤ 81*q^4) : P N := by
  induction xs generalizing m with
  | nil => simp [verifyBlocks] at h
  | cons x xs ih =>
    let z := x%2097152
    rw [verifyBlocks,Bool.and_eq_true] at h
    by_cases ht : 256*N ≤ 81*(m+z+1)^4
    · obtain ⟨i,hle,hl,hu⟩ := locate m z N lo ht
      exact check_sound P special hspec bands m z _ h.1 i N hle hl hu
    have hw := h.2
    split at hw
    · rw [beq_iff_eq] at hw
      change m+z+1 = q at hw
      rw [hw] at ht
      contradiction
    · exact ih (m+z+1) hw (le_of_not_ge ht)

end Churchhouse.Tilt


namespace Churchhouse.Tilt

private def tiling : List ℕ := [
  648659095108190209,
  44135237153403315207274496,
  234199339114465536799968628978886092259328,
  52304931826434084645634052,
  45948625900839657948577792,
  54118319920707742115823616,
  54420552037781283935354884,
  47762014639268801435140096,
  56233940114040542828953600,
  56536172249128483225075716,
  49575403377697944921702400,
  45036007281655808,
  49877635661545396477362176,
  50179867120952663802380291,
  3324546895934442770006016,
  765752674879537152,
  3468925927989730257901872576724992,
  51993255881899805358686211,
  788270685972594688,
  3570337919774048536513475606740992,
  62580800698542544595714048,
  937030209350139907,
  54713338142585317647974400,
  64394189436971690030530560,
  64696420896378944936214528,
  64998653094517280383959043,
  56526726885518060761907200,
  66509809634808088288559104,
  66812041846457222685523972,
  58340115623947204248469504,
  68625429828140889001689088,
  68927662057804421975244804,
  60153504362376347735031808,
  70741050021473689714819072,
  71043282269151621264965636,
  61966893100805491221594112,
  72856670214806490427949056,
  73158902480498820554686468,
  63780281839234634708156416,
  74972290408139291141079040,
  954903875138093059,
  65291439122760120833933312,
  5152999699296927754205480437678080,
  77087910610479291108950016,
  981925473372078082,
  66802597428884194797289472,
  4503328767284424127351522127249408,
  153122402230861824,
  67407060352202295782408192,
  67709291811609565389127683,
  10578102119866996371750912,
  1026961454877638656,
  81016919542241235174424576,
  1211749790109401092,
  70731605347054750548361216,
  83132539735574035887554560,
  83434772077827560015134724,
  72544994085483894034923520,
  85248159928906836600684544,
  85550392289174759304855556,
  74358382823913037521485824,
  87363780122239637313814528,
  87666012500521958594576387,
  75869540107438523647262720,
  89177168860668783553937408,
  89479400320076037654315008,
  89781632711869157884297219,
  77682928850371266761195520,
  91292789058505181006659584,
  91595021463809100185862148,
  79496317588800410247757824,
  93408409251837981719789568,
  93710641675156299475582980,
  81309706327229553734320128,
  95524029445170782432919552,
  95826261886503498765303812,
  83123095065658697220882432,
  238690798707671040,
  83425327741319310519304192,
  83727559200726582407725059,
  16320500042259665405345792,
  1265652236403343360,
  5720273433285155006090257073438720,
  85540947961673723964030978,
  1504483769646579712,
  86447641087613326833221632,
  101568658570265530501955584,
  101870890029672784199680000,
  1522498168357388291,
  88261029830546069947154432,
  103684278768101927552024576,
  103986511272485038936031236,
  90074418568975213433716736,
  105799898961434728265154560,
  106102131483832238225752068,
  91887807307404356920279040,
  107915519154767528978284544,
  108217751695179437515472900,
  93701196045833500406841344,
  110031139348100329691414528,
  110333371906526636805193732,
  95514584784262643893403648,
  112146759541433130404544512,
  112448992117873836094914563,
  97025742067788130019180544,
  113960148279862277449973760,
  114262379739269530745044992,
  1454803442500370435,
  98839130810720873133113344,
  116075768477698674097389568,
  116378001081160977686200324,
  6754676245681249780927575067983872,
  337769994402136064,
  100954752431976209690132480,
  101256983891383483994472451,
  22969592356384904419737600,
  1526861016267227136,
  6896653210848690923207089312497664,
  1797217749116649476,
  104279297026008303592800256,
  122422629057697076236779520,
  122724861715202575555362820,
  106092685764437447079362560,
  124538249251029876949909504,
  124840481926549774845083652,
  126351637984955424770621440,
  126653869444362677663039488,
  126956102137896974134804483,
  109417231786392076691701760,
  128467258182791821015384064,
  128769490889836916436369412,
  131801250473721141858926642,
  145392221121207253765980164,
  125435498905293117076799488,
  147205608395825781206417408,
  147507841332554453055700996,
  127248887643722260563361792,
  149321228589158576747970560,
  149623461543901652345421828,
  152957450785471808426475520,
  153259683758229277699473412,
  130573433661173290143580160,
  155073070978804609206714368,
  153552470507188793936707588,
  156886461600019872248496178,
  170175200738559131738177541,
  171988587724947282622152704,
  172290820949906330556039172,
  148405089513999874454978560,
  174104207918280077291290624,
  174406441161253529845760004,
  178042661569496967068778496,
  178344894830484812965347332,
  10182403475649706437071515850637312,
  12090217629295423145731311162884096,
  152031869202407053510836228,
  181971672726318602638065687,
  186797931411563707054948378,
  13083422011192303519593937328144389,
  29920916999252876596346880,
  168050136591524033613266944,
  168352368050931321205161987,
  30223148481178131989790720,
  2526660135154089984,
  11399348221439540140360681408954368,
  170165756811878462761467907,
  200398346616234435298721792,
  11500760273698483598600965541855232,
  201002810008208378613989380,
  172885837401728517792595968,
  205243492546854926491320320,
  205545726114087546577223684,
  207056883852617333027635251,
  220043391432670143861227524,
  221554546383190285453623296,
  221856780184610085556715524,
  190717493254555102238212096,
  223670166576523078377930752,
  223972400395957284846436356,
  228213083137547284353384448,
  228515316974995882081517573,
  230328703326376485506252800,
  230630937186343081371238404,
  232142094978916063417204787,
  244826371050022021428674564,
  246337525707808187241988096,
  246639759801961963057053700,
  211873695120329116502458368,
  248453145901140979293880320,
  248755380013309162346774532,
  253298293917068843368316928,
  253600528047251416875532293,
  255413914105898044521185280,
  255716148258598616165253124,
  257227306105214793806774323,
  269609350667373898996121604,
  271120505032426089030352896,
  271422739419313840557391876,
  233029896986103130766704640,
  273236125225758880209829888,
  273538359630661039847112708,
  278383504696590402383249408,
  18702283365310471766646264915034117,
  18823977624054639756639298325053440,
  236656678052611795797934084,
  282312517231513524196343825,
  284116461358714855750631457,
  251163788194372861061758980,
  36267779047424774841040896,
  252674945441728755029508096,
  252977176901136060002598915,
  36570010529350030234484736,
  3787668032227115008,
  17078423009593925162041115060207616,
  254790565662083201558904835,
  4463348762477068288,
  303468715476111961398181888,
  303770946935519208653455360,
  300436959459360116637171716,
  305584335669444762178420736,
  305886570403109685753282564,
  307397728357812254585913396,
  323415995774232344345444558,
  386591815500656058537345101,
  409249730160043461288394804,
  420120617123425106905792517,
  421934001078890708569423872,
  422236237334772304849141764,
  361780496824600766521016320,
  429197000738551407526805504,
  424351857546119504138862596,
  431010389472476965078302720,
  431312625764387359723356165,
  433126015448713163521916980,
  443694670907651555944562690,
  444601360214679409001496576,
  451269346759685266017878021,
  453082730422416891902427136,
  447019216952124182349479940,
  454896125240987007248760898,
  475145633102478756439654662,
  6953698685234446339,
  554623054541583625935126528,
  548266755632878891640553476,
  556436443275509169727209472,
  556738674734916407113285632,
  550382375844226090930274308,
  558552071080206815740297270,
  7228418265519751168,
  485393161916225430614966272,
  568818488207104182654599168,
  569120726286943629095206916,
  570631876941029726176149504,
  570934108400436963094560768,
  7264447063209803779,
  488717707938180058411171840,
  580926635887196331957026816,
  7286965063294910468,
  39107021059655520734709848127569920,
  39127303917175633309823264066895877,
  576374282659575558825836597,
  8935563985443356674,
  506549363791006643863420928,
  34014235332706803159623454989221888,
  8958081983848644612,
  602677864275545000656240899,
  682476414278656523428168414,
  60728704384147977270074692983587138,
  999810001738240825120260113,
  993151462912087261616013315,
  1006459079676594576175398912,
  994662620204619943634796548,
  1008272468410520119967481856,
  1008574699869927341312442368,
  996778240415967142924517380,
  1012513153521144257799258112,
  1010690334272398476458328119,
  1015214347153849301000519680,
  1015516590858684682297409540,
  1031553735189081873469931520,
  1017329979610624621845413892,
  1033367123923007417262014464,
  1033669367663871592824307717,
  1035482758640730491288813631,
  15727273820576285209,
  1218040005063126509735117566,
  1448935395339963845018910853,
  99730510987103924348308677826969862,
  103786359161104878995148918826729524,
  1584637320271126448555687937,
  106383775235211230484179515212824581,
  89648885861723461985105009111465984,
  23603788156137111556,
  89750297911555109071150284189728768,
  105145280626329091736552598870687749,
  106545400716094563280818508755107900,
  1610336439319562147141255504,
  114923937477977259067814255016283985,
  2898173022116394736491173176,
  4540205985809128429923083086,
  7272095036857537299426079673,
  16226023142723145784096806022,
  2857033500668370045580650129081683311,
  2642130914147354568978]

set_option maxRecDepth 8000 in
private theorem tiled : verifyBlocks Churchhouse.special 170 1400000 tiling = true := by
  decide +kernel

theorem finite_range (P : ℕ → Prop)
    (hspec : ∀ L U N, (L,U) ∈ Churchhouse.special → L ≤ N → N ≤ U → P N)
    (bands : ∀ k s N, 0 < k → (if k=1 then 140 else 16*k^3) ≤ s →
      81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N →
      256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4 → P N)
    (N : ℕ) (lo : 2^28 < N) (hi : N < 2^80) : P N := by
  apply range_solution P Churchhouse.special hspec bands 170 1400000 tiling tiled N
  · norm_num at lo ⊢
    omega
  · norm_num at hi ⊢
    omega

end Churchhouse.Tilt

namespace Churchhouse.Tilt
open OMA.S_oeis_a129011

theorem bands (k s N : ℕ) (hk : 0 < k)
    (hs : (if k=1 then 140 else 16*k^3) ≤ s)
    (hl : 81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N)
    (hu : 256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4) : ∃ i j, a i+a j=N := by
  by_cases h : k=1
  · subst k
    simp only [one_pow, mul_one, if_true] at hs hl hu
    exact diagBand s N hs hl hu
  · rw [if_neg h] at hs
    exact tilted k s N (by omega) hs hl hu

theorem middle (N : ℕ) (lo : 2^28 < N) (hi : N < 2^80) : ∃ i j, a i+a j=N :=
  finite_range (fun n => ∃ i j, a i+a j=n) special_covers bands N lo hi

end Churchhouse.Tilt

theorem OMA.solution : OMA.R_oeis_a129011_R1.H2 := by
  intro N m s lo hi _ _ _ _ _ _
  exact Churchhouse.segment_of_representation (Churchhouse.Tilt.middle N lo hi)

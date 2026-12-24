import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadIndex
def T (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => A
  | n+2 => 2*A*T A (n+1)-T A n
def S (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 2*A*S A (n+1)-S A n

theorem plus (A : ℤ) (n : ℕ) :
    T A (n+1)=A*T A n+(A^2-1)*S A n ∧ S A (n+1)=T A n+A*S A n := by
  induction n with
  | zero => simp [T,S]
  | succ n ih =>
    rw [T,S]
    rw [ih.1,ih.2]
    constructor <;> ring

private theorem moveDown {a c z W : ℤ} (ha : 0 < a) (ac : a < c)
    (hz : c ≤ z) (hw : 0 < W) (eq : W^2*c=(a*c+1)*(a*z^2+c-a)) :
    ∃ p V : ℤ, -c < p ∧ p < z ∧ 0 < V ∧ V^2*c=(a*c+1)*(a*p^2+c-a) ∧
      p=(2*a*c+1)*z-2*c*W ∧ z=(2*a*c+1)*p+2*c*V ∧
      W=2*a*(a*c+1)*p+(2*a*c+1)*V := by
  have hc : 0<c := by omega
  have hz0 : 0<z := by omega
  let A := 2*a*c+1
  let p := A*z-2*c*W
  let V := A*W-2*a*(a*c+1)*z
  have a1 : a*z < W := by
    have g : (a*z)^2*c<W^2*c := by
      nlinarith only [eq,mul_pos (show 0<a*c+1 by positivity) (show 0<c-a by omega),
        mul_pos ha (sq_pos_of_pos hz0)]
    by_contra! h
    exact (not_le_of_gt g) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h 2) hc.le)
  have diff : (A*z+c)^2-(2*c*W)^2 =
      (z^2-c^2)+2*A*c*(z-c)+4*a*c*(a*c+1) := by
    unfold A
    linear_combination -4*c*eq
  have pp : -c<p := by
    have l : (2*c*W)^2<(A*z+c)^2 := by
      have ap : 0 < A := by unfold A;positivity
      nlinarith only [diff,pow_le_pow_left₀ hc.le hz 2,
        mul_nonneg (by positivity : 0≤2*A*c) (show 0≤z-c by omega),
        show 0<4*a*c*(a*c+1) by positivity]
    by_contra! h
    unfold p at h
    have ap : 0 < A := by unfold A;positivity
    exact (not_le_of_gt l) (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2)
  have vp : 0<V := by
    have g : A^2*W^2*c-(2*a*(a*c+1)*z)^2*c =
        (a*c+1)*(a*z^2+A^2*(c-a)) := by
      unfold A
      linear_combination (2*a*c+1)^2*eq
    have small : (2*a*(a*c+1)*z)^2*c<(A*W)^2*c := by
      rw [mul_pow A]
      have h : 0<c-a := by omega
      nlinarith only [g,show 0 < (a*c+1)*(a*z^2+A^2*(c-a)) by positivity]
    by_contra! h
    unfold V at h
    have ap : 0<A := by unfold A;positivity
    exact (not_le_of_gt small) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2) hc.le)
  refine ⟨p,V,pp,?_,vp,?_,rfl,?_,?_⟩
  · unfold p A
    nlinarith only [mul_lt_mul_of_pos_left a1 hc]
  · unfold V p A
    linear_combination eq
  · unfold V p A
    ring
  unfold V p A
  ring

private theorem general {a c : ℤ} (ha : 0 < a) (ac : a < c)
    (z W : ℤ) (hz : -c < z) (hw : 0 < W)
    (eq : W^2*c=(a*c+1)*(a*z^2+c-a)) :
    ∃ (n : ℕ) (v U k : ℤ), -c<v ∧ v<c ∧ v=z+2*c*k ∧ 0<U ∧
      U^2*c=(a*c+1)*(a*v^2+c-a) ∧
      z=T (2*a*c+1) n * v + 2*c*S (2*a*c+1) n * U ∧
      W=2*a*(a*c+1)*S (2*a*c+1) n * v + T (2*a*c+1) n * U := by
  by_cases small : z<c
  · exact ⟨0,z,W,0,hz,small,by ring,hw,eq,by simp [T,S],by simp [T,S]⟩
  obtain ⟨p,V,lp,hp,hV,eV,ep,ez,eW⟩ := moveDown ha ac (le_of_not_gt small) hw eq
  obtain ⟨n,v,U,k,h1,h2,h3,h4,h5,h6,h7⟩ := general ha ac p V lp hV eV
  refine ⟨n+1,v,U,k+a*z-W,h1,h2,?_,h4,h5,?_,?_⟩
  · rw [h3,ep]
    ring
  · rw [ez,h6,h7,(plus _ _).1,(plus _ _).2]
    ring
  rw [eW,h6,h7,(plus _ _).1,(plus _ _).2]
  ring
termination_by z.toNat
decreasing_by omega

theorem reach {a c d s x z : ℤ} (ha : 0 < a) (ac : a < c)
    (hs : 0 < s) (hx : 0 < x) (hz : 8*c^3 < z)
    (es : s^2=a*c+1) (ex : x^2=a*d+1) (ez : z^2=c*d+1) :
    ∃ (n : ℕ) (v U k : ℤ), 2 ≤ n ∧ -c<v ∧ v<c ∧ v=z+2*c*k ∧ 0<U ∧
      U^2*c=(a*c+1)*(a*v^2+c-a) ∧
      z=T (2*a*c+1) n * v + 2*c*S (2*a*c+1) n * U := by
  have hc : 0<c := by omega
  have huge : 8*c ≤ 8*c^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤c^2 by nlinarith) hc.le]
  have e : (s*x)^2*c=(a*c+1)*(a*z^2+c-a) := by
    rw [mul_pow,es,ex,ez]
    ring
  obtain ⟨n,v,U,k,l,h,t,w,uu,ev,_⟩ := general ha ac z (s*x) (by omega) (mul_pos hs hx) e
  refine ⟨n,v,U,k,?_,l,h,t,w,uu,ev⟩
  have ac1 : a*c+1 ≤ c^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show a+1≤c by omega) hc.le,show 1≤c by omega]
  have usmall : U ≤ a*c+1 := by
    have q : U^2*c≤(a*c+1)^2*c := by
      have vv : v^2<c^2 := sq_lt_sq' l h
      nlinarith only [uu,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vv.le ha.le)
        (by positivity : 0≤a*c+1),show 0≤a*(a*c+1) by positivity]
    by_contra! bad
    exact (not_lt_of_ge q) (mul_lt_mul_of_pos_right (by nlinarith [show 0 < a*c+1 by positivity]) hc)
  by_contra! bad
  interval_cases n
  · simp [T,S] at ev
    omega
  simp only [T,S] at ev
  nlinarith only [hz,ev,mul_le_mul_of_nonneg_left h.le (by positivity : 0≤2*a*c+1),
    mul_le_mul_of_nonneg_left (usmall.trans ac1) hc.le,mul_le_mul_of_nonneg_left ac1 hc.le,
    show 0<c^3 by positivity,hc]

end QuadIndex

namespace QuadIndex
private theorem atThree {a c v U : ℤ} {n : ℕ} (ha : 0<a) (hc : 8≤c)
    (vl : -c<2*v) (vu : 2*v<c) (hu : 0<U)
    (eu : U^2*c=(a*c+1)*(a*v^2+c-a)) (hn : 2 ≤ n) (lt : n<4) :
    T (2*a*c+1) n * v + 2*c*S (2*a*c+1) n * U ≤ 64*a^3*c^4 := by
  let A := 2*a*c+1
  have hp : 0<c := by omega
  have mac : 8≤a*c := by nlinarith only [hc,mul_le_mul_of_nonneg_right (show 1≤a by omega) hp.le]
  have la : 1≤A := by unfold A; nlinarith only [mac]
  have big : 4*A ≤ 9*(a*c) := by unfold A; nlinarith only [mac]
  have u : U≤a*c := by
    have q : 4*U^2*c≤(a*c+1)*(a*c+4)*c := by
      have vv := sq_lt_sq' vl vu
      nlinarith only [eu,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vv.le ha.le)
        (show 0≤a*c+1 by positivity),show 0≤a*(a*c+1) by positivity]
    by_contra! h
    have p : (a*c+1)*(a*c+4)≤4*(a*c)^2 := by nlinarith only [mac]
    nlinarith only [q,mul_le_mul_of_nonneg_right p hp.le,mul_lt_mul_of_pos_right
      (show (a*c)^2<U^2 by nlinarith only [h,mac]) hp]
  have a2 : 1≤A^2 := by nlinarith only [la]
  have a3 : A^2≤A^3 := by nlinarith only [mul_le_mul_of_nonneg_right la (sq_nonneg A)]
  have bp : 0≤T A n ∧ T A n ≤ 4*A^3 ∧ S A n ≤ 4*A^2 := by
    interval_cases n <;> simp only [T,S] <;> constructor
    all_goals try constructor
    all_goals nlinarith only [la,a2,a3]
  have vv : T A n * v ≤ 2*A^3*c := by
    nlinarith only [mul_le_mul_of_nonneg_right bp.2.1 hp.le,mul_le_mul_of_nonneg_left vu.le bp.1]
  have uu : 2*c*S A n*U ≤ 8*A^2*a*c^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left bp.2.2 (show 0≤c*U by positivity),
      mul_le_mul_of_nonneg_left u (show 0≤A^2*c by positivity)]
  have l := pow_le_pow_left₀ (show 0≤4*A by omega) big 3
  have k := pow_le_pow_left₀ (show 0≤4*A by omega) big 2
  change T A n * v + 2*c*S A n * U ≤ _
  nlinarith only [vv,uu,mul_le_mul_of_nonneg_right l hp.le,
    mul_le_mul_of_nonneg_right k (show 0≤a*c^2 by positivity),show 0≤a^3*c^4 by positivity]
end QuadIndex

open QuadIndex in
theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro a c d s x z v ha ac hc hs hx hz es ex ez vl vu vk
  obtain ⟨n,w,U,l,hn,wl,wu,we,hu,eu,eq⟩ := reach ha ac hs hx hz es ex ez
  obtain ⟨k,ek⟩ := vk
  have same : w=v := by
    have h : w-v=2*c*(l-k) := by linear_combination we-ek
    rcases lt_trichotomy l k with lt|eq'|gt
    · nlinarith only [h,wl,vu,mul_le_mul_of_nonneg_left (show l-k≤ -1 by omega) (by omega : 0≤c),hc]
    · rw [eq'] at we
      omega
    nlinarith only [h,wu,vl,mul_le_mul_of_nonneg_left (show 1≤l-k by omega) (by omega : 0≤c),hc]
  rw [same] at eu eq
  refine ⟨n,U,fun i => T (2*a*c+1) i*v+2*c*S (2*a*c+1) i*U,hn,hu,eu,?_,?_,?_,eq.symm,?_⟩
  · simp [T,S]
  · simp [T,S]
  · intro j
    dsimp only
    rw [T.eq_3,S.eq_3]
    ring
  intro big
  by_contra! low
  rw [eq] at big
  exact big.not_ge (atThree ha hc vl vu hu eu hn low)

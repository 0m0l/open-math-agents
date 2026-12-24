import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadBounds

theorem balance {a b n m : ℤ} (ha : 0 < a) (hm : 2 ≤ m)
    (mn : m<n) (ratio : a*n^3<b*m^3) :
    n^2-m^2 < 2*(b*m^2-a*n^2) := by
  have p := mul_pos (show 0<2*n+m by omega) (sub_pos.mpr mn)
  have q := mul_nonneg (show 0 ≤ a-1 by omega)
    (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr mn.le))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m by omega)
  nlinarith only [ratio,q,mul_pos p (sub_pos.mpr mn)]

theorem unitLower {a b c s t n m ε : ℤ} (ha : 0 < a) (ab : a < b) (cg : a+b<c)
    (hs : 0 < s) (ht : 0 < t) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (hm : 2 ≤ m) (mn : m<n) (ratio : a*n^3<b*m^3)
    (eps : ε=1 ∨ ε= -1) (dv : c ∣ (n^2*a-m^2*b)*ε+n*s-m*t) : c ≤ 4*m^2*b := by
  set D := b*m^2-a*n^2
  set L := n^2-m^2
  have bal : L < 2*D := balance ha hm mn ratio
  have lpos : 0 < L := by unfold L; nlinarith only [mn,hm]
  have dp : 0 < D := by omega
  by_contra! h
  have hc : 0<c := by omega
  have ddl : 4*D < c := by unfold D; nlinarith only [h,mul_nonneg ha.le (sq_nonneg n)]
  have km : 4*m^2 < c := by nlinarith only [h,mul_nonneg (sq_nonneg m) (show 0≤b-1 by omega)]
  set R := m*t
  set N := n*s
  have rp : 0<R := mul_pos (by omega) ht
  have np : 0<N := mul_pos (by omega) hs
  have ident : R^2-N^2=c*D-L := by
    unfold R N D L
    linear_combination m^2*et-n^2*es
  have nr : N<R := by
    by_contra! kn
    nlinarith only [ident,bal,mul_nonneg (show 0 ≤ c-2 by omega) dp.le,
      mul_nonneg (sub_nonneg.mpr kn) (add_nonneg rp.le np.le)]
  have half : 2*R < c := by
    have hl : 4*m^2*b+1≤c := by omega
    have eq : 4*R^2 = 4*m^2*b*c + 4*m^2 := by unfold R; linear_combination 4*m^2*et
    by_contra! hz
    nlinarith only [eq,km,mul_le_mul_of_nonneg_right hl hc.le,
      mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*R+c by omega)]
  have diff : c ∣ -D*ε+N-R := by
    convert dv using 1
    unfold D N R
    ring
  have eq : -D*ε+N-R=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs diff
    rcases eps with e | e <;> rw [e] <;> simp only [mul_neg, mul_one, neg_neg] <;> omega
  have de : R-N=D := by
    rcases eps with e | e <;> rw [e] at eq <;> simp only [mul_neg, mul_one, neg_neg] at eq <;> omega
  have gg := mul_le_mul_of_nonneg_right (show R+N+2 ≤ c by omega) dp.le
  nlinarith only [ident,gg,bal,congrArg (fun w => (R+N)*w) de]

end QuadBounds

namespace QuadBounds

theorem separation {a b n m : ℤ} (ha : 0 < a)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    :
    (n+m)*(b-a)<2*(b*m^2-a*n^2) := by
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have mm := hm
  have pos : 0 < 2*m^2*n^2-(n+m)*(n^2+n*m+m^2) := by
    by_cases q : m=3
    · subst m
      interval_cases n <;> norm_num
    have j := mul_le_mul_of_nonneg_right (show 4≤ m by omega) (show 0≤ m*n^2 by positivity)
    have j1 := mul_le_mul_of_nonneg_right nm.le (sq_nonneg n)
    have j2 := mul_le_mul_of_nonneg_right mn.le (show 0≤ m*n by positivity)
    have j3 := mul_le_mul_of_nonneg_right mn.le (sq_nonneg m)
    nlinarith only [j,j1,j2,j3,show 0< m*n^2 by positivity]
  have p := mul_pos pos (sub_pos.mpr mn)
  have l : 0<2*m^2-n-m := by nlinarith only [mm,nm]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
  linarith only [mul_lt_mul_of_pos_left ratio l,mul_pos ha p]

theorem nonunit {a b c r n m ε w : ℤ} (ha : 0 < a) (ab : a < b) (cg : a+b<c)
    (hr : 0<r) (er : r^2=a*b+1)
    (hm : 3 ≤ m) (mn : m<n) (nm : n<2*m) (ratio : a*n^3<b*m^3)
    (eps : ε=1 ∨ ε= -1) (seed : c ∣ w^2-1)
    (dv : c ∣ (n^2*a-m^2*b)*(ε*w)+n*(r+a*w)-m*(r+b*w)) :
    let F := (ε*(b*m^2-a*n^2)+m*b-n*a)^2-(n-m)^2*r^2
    c ∣ F ∧ c ≤ F ∧ F < 4*b^2*m^4 := by
  set D := b*m^2-a*n^2
  set E := m*b-n*a
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have hc : 0<c := by omega
  have ar : a<r := by nlinarith only [er,mul_lt_mul_of_pos_left ab ha,hr,ha]
  have rb : r<b := by
    nlinarith only [er,mul_le_mul_of_nonneg_right (show a+1≤b by omega)
      (show 0≤b by omega),show 2≤b by omega,hr]
  have avg : 2*r ≤ a+b := by
    have l := mul_nonneg (show 0 ≤ b-a-2 by omega) (show 0 ≤ b-a+2 by omega)
    nlinarith only [er,l,hr,ha,ab]
  have sep := separation ha hm mn nm ratio
  have ep : 0<E := by
    unfold E
    apply lt_of_mul_lt_mul_left _ (show 0≤ m^2 by positivity)
    nlinarith only [ratio,mul_le_mul_of_nonneg_left (show m^2≤n^2 by nlinarith only [hm,mn])
      (show 0≤a*n by positivity)]
  have he : E+(n-m)*r<D := by
    unfold D E
    linarith only [sep,mul_le_mul_of_nonneg_left avg (sub_nonneg.mpr mn.le)]
  have rp := mul_pos (sub_pos.mpr mn) hr
  have dp : 0<D := by omega
  have eq : ε*D+m*b-n*a=ε*D+E := by unfold E; ring
  dsimp only
  rw [eq]
  set A := ε*D+E
  have sd : c ∣ A*w-(n-m)*r := by
    rw [show A*w-(n-m)*r = -((n^2*a-m^2*b)*(ε*w)+n*(r+a*w)-m*(r+b*w)) by unfold A D E; ring]
    exact dvd_neg.mpr dv
  have mod : c ∣ A^2-(n-m)^2*r^2 := by
    rw [show A^2-(n-m)^2*r^2=(A*w-(n-m)*r)*(A*w+(n-m)*r)-A^2*(w^2-1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left sd (A*w+(n-m)*r))
      (dvd_mul_of_dvd_right seed (A^2))
  have l : 0<A^2-(n-m)^2*r^2 := by
    unfold A
    rcases eps with e | e
    · rw [e,one_mul]
      nlinarith only [mul_pos (show 0<D+E-(n-m)*r by omega) (show 0<D+E+(n-m)*r by omega)]
    rw [e,neg_one_mul]
    nlinarith only [mul_pos (show 0<D-E-(n-m)*r by omega) (show 0<D-E+(n-m)*r by omega)]
  refine ⟨mod,Int.le_of_dvd l mod,?_⟩
  have up : D+E<2*b*m^2 := by
    unfold D E
    nlinarith only [mul_nonneg (show 0≤b by omega) (show 0≤ m^2-m by nlinarith only [hm]),
      mul_pos ha (show 0<n^2+n by positivity)]
  have u : A^2 < (2*b*m^2)^2 := by
    apply sq_lt_sq'
    · unfold A
      rcases eps with e | e <;> rw [e] <;> simp only [one_mul,neg_one_mul] <;> omega
    unfold A
    rcases eps with e | e <;> rw [e] <;> simp only [one_mul,neg_one_mul] <;> omega
  nlinarith only [u,mul_nonneg (sq_nonneg (n-m)) (sq_nonneg r)]

end QuadBounds

open QuadBounds in
theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro a b c r s t v U V n m ha ab cg hr hs ht hu hv er es et eu ev vs hm mn nm ratio dv
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have mi : 3 ≤ (m:ℤ) := by omega
  have mni : (m:ℤ)<n := by omega
  have nmi : (n:ℤ)<2*m := by omega
  have uniq {U V : ℤ} (p : 0<U) (q : 0<V) (eq : U^2*c=V^2*c) : U=V := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hc.ne' eq) with h | h <;> omega
  rcases vs with one | two
  · have eps : v=1 ∨ v= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using one : v^2=(1:ℤ)^2)
    rw [one] at eu ev
    have us := uniq hu hs (by rw [eu,es]; ring)
    have vt := uniq hv ht (by rw [ev,et]; ring)
    rw [us,vt] at dv
    exact ⟨v,eps,.inl ⟨rfl,us,vt,unitLower ha ab cg hs ht es et (by omega) mni ratio eps dv⟩⟩
  let w := r*c-s*t
  have q := mul_pos hr hc
  have l : (r*c)^2-(s*t)^2=c^2-(a+b)*c-1 := by
    rw [mul_pow,mul_pow,er,es,et]
    ring
  have wp : 0<w := by
    unfold w
    by_contra! h
    nlinarith only [l,pow_le_pow_left₀ q.le (show r*c ≤ s*t by omega) 2,
      mul_le_mul_of_nonneg_right (show a+b+1≤c by omega) hc.le,show 1<c by omega]
  have hw : w^2-1=c*(2*r*w-c+a+b) := by
    unfold w
    linear_combination -l
  have uu : U=r+a*w := by
    apply uniq hu (by positivity)
    rw [eu,two]
    change (a*c+1)*(a*w^2+c-a)=(r+a*w)^2*c
    linear_combination a*hw-c*er
  have vv : V=r+b*w := by
    apply uniq hv (by positivity)
    rw [ev,two]
    change (b*c+1)*(b*w^2+c-b)=(r+b*w)^2*c
    linear_combination b*hw-c*er
  obtain ⟨ε,eps,e⟩ : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧ v=ε*w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp two with k | k
    · exact ⟨1,Or.inl rfl,by rw [one_mul]; exact k⟩
    exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; exact k⟩
  rw [e,uu,vv] at dv
  exact ⟨ε,eps,.inr ⟨e,uu,vv,nonunit ha ab cg hr er mi mni nmi ratio eps ⟨_,hw⟩ dv⟩⟩

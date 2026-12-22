import OMAReductions.R_oeis_a258022_R1

/-!
# Integer fixed points of the floor tangent through absolute value 10¹⁰
Credit: @Oceanswave

An odd q brings qπ/2 close to n = |k|. On each dyadic interval two consecutive
rational convergents of π define integral coordinates u = aq−2bn and
v = cq−2dn. Their determinant is one, so both q and 2n are recovered exactly.
The twenty-decimal bounds on π put u and v into small boxes. The final finite
test uses only integer arithmetic and includes both signs of the original k.
-/
namespace TangentLattice
open Real Set
private abbrev den : ℤ := 100000000000000000000
private abbrev lower : ℤ := 314159265358979323846
private abbrev upper : ℤ := 314159265358979323847

private lemma arctan_bounds {x : ℝ} (hx : 0 < x) :
    x/(1+x^2) ≤ arctan x ∧ arctan x ≤ x := by
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope arctan hx continuous_arctan.continuousOn
    (differentiable_arctan.differentiableOn)
  rw [Real.deriv_arctan] at eq
  simp [arctan_zero] at eq
  have hcx : c^2 ≤ x^2 := by nlinarith [sq_nonneg (x-c),mul_nonneg (sub_nonneg.mpr hc.2.le) (add_nonneg hc.1.le hx.le)]
  rw [← one_div] at eq
  have ec := (div_eq_div_iff (show 1+c^2 ≠ 0 by positivity) hx.ne').mp eq
  have ea : 0 ≤ arctan x := arctan_nonneg.mpr hx.le
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg ea (sub_nonneg.mpr hcx)]
  · nlinarith [mul_nonneg ea (sq_nonneg c)]

private def possible (n q : ℤ) : Prop :=
  (q*upper-2*n*den)*(n+2)>2*den ∧ (q*lower-2*n*den)*(n-1)<2*den

private lemma pole_window {n : ℕ} (hn : 2 ≤ n) {j : ℤ} (hj : 0 ≤ j)
    (hlo : arctan (1/((n:ℝ)+1)) < (2*(j:ℝ)+1)*π/2-n)
    (hhi : (2*(j:ℝ)+1)*π/2-n < arctan (1/((n:ℝ)-1))) :
    0 ≤ 2*j+1 ∧ 2*j+1 ≤ (n:ℤ) ∧ possible n (2*j+1) := by
  let q := 2*j+1
  have hq : (0:ℝ)<q := by dsimp [q]; exact_mod_cast (show (0:ℤ)<2*j+1 by omega)
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ)<n-1 := by linarith
  have pos₁ : (0:ℝ)<n+1 := by positivity
  have lo := (arctan_bounds (one_div_pos.mpr pos₁)).1
  have hi := (arctan_bounds (one_div_pos.mpr pos)).2
  have le : 1/((n:ℝ)+2) ≤ (1/(n+1))/(1+(1/(n+1))^2) := by
    have e : 1/((n:ℝ)+1)/(1+(1/(n+1))^2) = (n+1)/((n+1)^2+1) := by field_simp <;> ring
    rw [e]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have eqQ : (q:ℝ)=2*(j:ℝ)+1 := by norm_num [q]
  rw [← eqQ] at hlo hhi
  have l := (div_lt_iff₀ (show (0:ℝ)<n+2 by positivity)).mp (le.trans_lt (lo.trans_lt hlo))
  have u := (lt_div_iff₀ pos).mp (hhi.trans_le hi)
  have ul : (q:ℝ)*π/2-n < 1 := (hhi.trans_le hi).trans_le ((div_le_one pos).mpr (by linarith))
  have qn : (q:ℝ) ≤ n := by nlinarith [mul_pos hq (sub_pos.mpr pi_gt_three)]
  refine ⟨by omega,by exact_mod_cast qn,?_⟩
  have pl : (lower:ℝ)<π*den := by norm_num [lower,den]; linarith only [pi_gt_d20]
  have pu : π*den<(upper:ℝ) := by norm_num [upper,den]; linarith only [pi_lt_d20]
  have e₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left pu hq) (show (0:ℝ)<n+2 by positivity)
  have e₂ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left pl hq) pos
  constructor
  · change (q*upper-2*(n:ℤ)*den)*((n:ℤ)+2)>2*den
    have scaled := mul_lt_mul_of_pos_right l (show (0:ℝ)<2*(den:ℝ) by norm_num)
    have result : ((q:ℝ)*(upper:ℝ)-2*(n:ℝ)*(den:ℝ))*((n:ℝ)+2) > 2*(den:ℝ) := by
      linear_combination scaled + e₁
    exact_mod_cast result
  · change (q*lower-2*(n:ℤ)*den)*((n:ℤ)-1)<2*den
    have scaled := mul_lt_mul_of_pos_right u (show (0:ℝ)<2*(den:ℝ) by norm_num)
    have result : ((q:ℝ)*(lower:ℝ)-2*(n:ℝ)*(den:ℝ))*((n:ℝ)-1) < 2*(den:ℝ) := by
      linear_combination scaled + e₂
    exact_mod_cast result

private abbrev Row := ℤ × ℤ × ℤ × ℤ × ℕ × ℕ
private def basis : List Row := [
  (22, 7, 3, 1, 15, 3),
  (22, 7, 3, 1, 5, 2),
  (22, 7, 3, 1, 3, 3),
  (22, 7, 3, 1, 2, 5),
  (22, 7, 333, 106, 2, 8),
  (22, 7, 333, 106, 2, 5),
  (355, 113, 333, 106, 2, 4),
  (355, 113, 333, 106, 1, 6),
  (355, 113, 333, 106, 1, 10),
  (355, 113, 333, 106, 1, 19),
  (355, 113, 103993, 33102, 1, 33),
  (355, 113, 103993, 33102, 1, 17),
  (355, 113, 103993, 33102, 1, 9),
  (355, 113, 103993, 33102, 2, 5),
  (355, 113, 103993, 33102, 2, 4),
  (104348, 33215, 103993, 33102, 3, 4),
  (312689, 99532, 208341, 66317, 3, 4),
  (312689, 99532, 833719, 265381, 3, 4),
  (1146408, 364913, 833719, 265381, 3, 4),
  (1146408, 364913, 4272943, 1360120, 2, 4),
  (5419351, 1725033, 4272943, 1360120, 2, 4),
  (5419351, 1725033, 4272943, 1360120, 2, 6),
  (5419351, 1725033, 80143857, 25510582, 2, 7),
  (5419351, 1725033, 80143857, 25510582, 2, 4),
  (5419351, 1725033, 80143857, 25510582, 3, 3),
  (165707065, 52746197, 80143857, 25510582, 3, 3),
  (411557987, 131002976, 245850922, 78256779, 3, 3),
  (411557987, 131002976, 245850922, 78256779, 3, 4),
  (411557987, 131002976, 1068966896, 340262731, 4, 3),
  (2549491779, 811528438, 1068966896, 340262731, 3, 3),
  (2549491779, 811528438, 6167950454, 1963319607, 3, 3),
  (14885392687, 4738167652, 6167950454, 1963319607, 4, 3),
  (14885392687, 4738167652, 6167950454, 1963319607, 3, 3)]

private def fits (l h a b : ℤ) (r : ℕ) : Prop :=
  0 ≤ b ∧
  h * max |a*den-b*lower| |a*den-b*upper| * (l-1) + 2*b*den ≤ r*den*(l-1)

private lemma bounded {l h n q a b : ℤ} {r : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) (hnh : n ≤ h)
    (hq : 0 ≤ q) (hqh : q ≤ h) (win : possible n q) (ok : fits l h a b r) :
    -(r:ℤ) ≤ a*q-b*(2*n) ∧ a*q-b*(2*n) ≤ r := by
  obtain ⟨hb,fit⟩ := ok
  obtain ⟨low,high⟩ := win
  let E := max |a*den-b*lower| |a*den-b*upper|
  have ep : 0 ≤ E := (abs_nonneg _).trans (le_max_left _ _)
  have e₁ : -(a*den-b*upper) ≤ E := (neg_le_abs _).trans (le_max_right _ _)
  have e₂ : a*den-b*lower ≤ E := (le_abs_self _).trans (le_max_left _ _)
  have L := (mul_le_mul_of_nonneg_left e₁ hq).trans (mul_le_mul_of_nonneg_right hqh ep)
  have U := (mul_le_mul_of_nonneg_left e₂ hq).trans (mul_le_mul_of_nonneg_right hqh ep)
  have hp : 0 < l-1 := by omega
  have dw : 0 ≤ q*upper-2*n*den := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg.le (show 0 ≤ n+2 by omega)
    have : 0 < den := by decide
    omega
  have up : (q*lower-2*n*den)*(l-1) ≤ 2*den := by
    by_cases hs : 0 ≤ q*lower-2*n*den
    · exact (mul_le_mul_of_nonneg_left (show l-1 ≤ n-1 by omega) hs).trans high.le
    · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) hp.le).trans (by decide)
  change h*E*(l-1)+2*b*den ≤ (r:ℤ)*den*(l-1) at fit
  have pos : 0 < den*(l-1) := mul_pos (by decide) hp
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [fit,mul_le_mul_of_nonneg_right L hp.le,
      mul_nonneg (mul_nonneg hb dw) hp.le,hb]
  · apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [fit,mul_le_mul_of_nonneg_right U hp.le,mul_le_mul_of_nonneg_left up hb]

private def block (i : Fin 33) : ℕ := 2^(i.val+1)
private def top (i : Fin 33) := min (2*block i-1) 10000000000

private def reject (lo hi : ℤ) (row : Row) : Prop :=
  let (a,b,c,d,U,V) := row
  a*d-b*c=1 ∧ fits lo hi a b U ∧ fits lo hi c d V ∧
  ∀ x : Fin (2*U+1), ∀ y : Fin (2*V+1),
    let u : ℤ := (x.val:ℤ)-U
    let v : ℤ := (y.val:ℤ)-V
    let q := d*u-b*v
    let k := c*u-a*v
    let n := k/2
    ¬ (k%2=0 ∧ q%2=1 ∧ lo≤n ∧ n≤hi ∧ 0≤q ∧ q≤hi ∧ possible n q)

private instance (n q : ℤ) : Decidable (possible n q) := by unfold possible; infer_instance
private instance (lo hi a b : ℤ) (r : ℕ) : Decidable (fits lo hi a b r) := by unfold fits; infer_instance
private instance (lo hi : ℤ) (row : Row) : Decidable (reject lo hi row) := by
  rcases row with ⟨a,b,c,d,U,V⟩
  unfold reject
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ i : Fin 33, reject (block i) (top i) (basis.getD i.val default) := by
  decide +kernel

private lemma in_box {z : ℤ} {r : ℕ} (hz : -(r:ℤ) ≤ z ∧ z ≤ r) :
    ∃ x : Fin (2*r+1), (x.val:ℤ)-r=z := by
  refine ⟨⟨(z+r).toNat,by omega⟩,by dsimp; omega⟩

private lemma exclude {l h n q : ℤ} (hl : 2 ≤ l) (hln : l ≤ n) (hnh : n ≤ h)
    (hq : 0 ≤ q) (hqh : q ≤ h) (odd : q%2=1) (row : Row) (cert : reject l h row)
    (win : possible n q) : False := by
  rcases row with ⟨a,b,c,d,U,V⟩
  obtain ⟨det,fitU,fitV,test⟩ := cert
  obtain ⟨x,hx⟩ := in_box (bounded hl hln hnh hq hqh win fitU)
  obtain ⟨y,hy⟩ := in_box (bounded hl hln hnh hq hqh win fitV)
  specialize test x y
  dsimp only at test
  rw [hx,hy] at test
  have rq : d*(a*q-b*(2*n))-b*(c*q-d*(2*n)) = q := by linear_combination q*det
  have rk : c*(a*q-b*(2*n))-a*(c*q-d*(2*n)) = 2*n := by linear_combination 2*n*det
  rw [rq,rk] at test
  apply test
  simpa using (show (2*n)%2=0 ∧ q%2=1 ∧ l≤n ∧ n≤h ∧ 0≤q ∧ q≤h ∧ possible n q from
    ⟨by omega,odd,hln,hnh,hq,hqh,win⟩)

private lemma finite_window (n : ℕ) (hn : 2 ≤ n) (cap : n ≤ 10000000000)
    (h : ⌊tan (n:ℝ)⌋=(n:ℤ) ∨ ⌊tan (-(n:ℝ))⌋= -(n:ℤ)) : False := by
  obtain ⟨j,hj,h₁,h₂⟩ := TangentFixed.exact_pole n hn h
  obtain ⟨hq,hqn,win⟩ := pole_window hn hj h₁ h₂
  have nz : n ≠ 0 := by omega
  have first : 1 ≤ n.log2 := (Nat.le_log2 nz).mpr (by simpa using hn)
  have last : n.log2 < 34 := (Nat.log2_lt nz).mpr (lt_of_le_of_lt cap (by decide))
  let i : Fin 33 := ⟨n.log2-1,by omega⟩
  have ei : i.val+1 = n.log2 := by dsimp [i]; omega
  have l : block i ≤ n := by rw [block,ei]; exact (Nat.le_log2 nz).mp le_rfl
  have lo : 2 ≤ block i := by unfold block; rw [pow_succ]; have := Nat.two_pow_pos i.val; omega
  have u : n < 2^(n.log2+1) := (Nat.log2_lt nz).mp (by omega)
  have hi : n ≤ top i := by
    apply Nat.le_min.mpr
    rw [block,ei]
    rw [pow_succ] at u
    omega
  exact exclude (by exact_mod_cast lo) (by exact_mod_cast l) (by exact_mod_cast hi)
    hq (hqn.trans (by exact_mod_cast hi)) (by omega) _ (certificate i) win

end TangentLattice

theorem OMA.solution : OMA.R_oeis_a258022_R1.H1 := by
  intro k cap hk
  by_cases h : 2 ≤ k.natAbs
  · exact False.elim (TangentLattice.finite_window _ h cap (TangentFixed.sign_case k hk))
  · have ht : (1:ℝ) < Real.tan 1 := Real.lt_tan (by norm_num) (by linarith [Real.pi_gt_three])
    have low := Int.floor_le (Real.tan (k:ℝ))
    rw [hk] at low
    have cases : k = -1 ∨ k=0 ∨ k=1 := by omega
    rcases cases with rfl|h
    · norm_num [Real.tan_neg] at low
      linarith
    · exact h

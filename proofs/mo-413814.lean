import OMAStatements.S_mo_413814
import Mathlib
open Real

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_413814.main := by
  intro d p J hd hp hJ a b ha u v k θ S hpos hamp hdil A hA
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p+1 := by positivity
  have hp2 : 0 < 2*p := by positivity
  have hb : 0 < b := by dsimp [b]; exact div_pos (mul_pos hd (sub_pos.mpr hp)) hp2
  have hab : 0 < a+b := add_pos ha hb
  have hu : 0 < u := div_pos hb hab
  have hv : 0 < v := div_pos ha hab
  have hk : 0 < k := by change 0 < 2*u+(p+1)*v; positivity
  have huv : u + v = 1 := by change b/(a+b)+a/(a+b)=1; rw [← add_div, add_comm b a, div_self hab.ne']
  have hcancel : u*a + v*(-b) = 0 := by change b/(a+b)*a + a/(a+b)*(-b)=0; ring
  have ht₁ : k * (θ * (1/2)) = u := by change k * (2*u/k*(1/2)) = u; field_simp
  have ht₂ : k * ((1-θ) * (1/(p+1))) = v := by
    change k * ((1-2*u/k)*(1/(p+1))) = v
    field_simp
    change 2*u+(p+1)*v-2*u = (p+1)*v
    ring
  let q : ℝ := 2*p*J
  have hq : 0 < q := mul_pos hp2 hJ
  let C : ℝ := q ^ (k/(2*p)) / (A ^ k * (2*u) ^ u * ((p+1)*v) ^ v)
  have hC : 0 < C := by dsimp [C]; positivity
  let F := fun (x y : ℝ) => u * log x + v * log y
  let R := fun (z : ℝ) => (k/(2*p))*log z - k*log A
  let M := fun (x y : ℝ) => (x/(2*u)) ^ u * (y/((p+1)*v)) ^ v
  have hlmul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : log (x*y) = log x + log y := log_mul hx.ne' hy.ne'
  have hmpos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < M x y := by dsimp [M]; positivity
  have hm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : C ≤ M x y ↔ R q ≤ F x y := by
    rw [← log_le_log_iff hC (hmpos x y hx hy)]
    dsimp [C,M,R,F]
    rw [log_div (by positivity) (by positivity), hlmul _ _ (by positivity) (by positivity), hlmul _ _ (by positivity) (by positivity)]
    rw [hlmul _ _ (by positivity) (by positivity)]
    rw [log_rpow hq, log_rpow hA, log_rpow (by positivity : 0 < 2*u), log_rpow (by positivity : 0 < (p+1)*v)]
    rw [log_rpow (by positivity : 0 < x/(2*u)), log_rpow (by positivity : 0 < y/((p+1)*v))]
    rw [log_div hx.ne' (by positivity), log_div hy.ne' (by positivity)]
    constructor <;> intro h <;> linarith
  have hgn (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      z ^ (1/(2*p)) ≤ A * (x ^ (1/2:ℝ)) ^ θ * (y ^ (1/(p+1))) ^ (1-θ) ↔ R z ≤ F x y := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    rw [log_rpow hz, hlmul _ _ (by positivity) (by positivity), hlmul _ _ hA (by positivity)]
    rw [log_rpow (by positivity : 0 < x ^ (1/2:ℝ)), log_rpow (by positivity : 0 < y ^ (1/(p+1))), log_rpow hx, log_rpow hy]
    dsimp [R,F]
    have he : k * ((1/(2*p))*log z) = (k/(2*p))*log z := by ring
    have he₁ : k * (θ * ((1/2)*log x)) = u * log x := by rw [← mul_assoc θ, ← mul_assoc k, ht₁]
    have he₂ : k * ((1-θ) * ((1/(p+1))*log y)) = v * log y := by rw [← mul_assoc (1-θ), ← mul_assoc k, ht₂]
    rw [← mul_le_mul_iff_right₀ hk, mul_add, mul_add, he, he₁, he₂]
    constructor <;> intro h <;> linarith
  have hdF (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
      F (t^a*x) (t^(-b)*y) = F x y := by
    dsimp [F]
    rw [hlmul _ _ (by positivity) hx, hlmul _ _ (by positivity) hy, log_rpow ht, log_rpow ht]
    linear_combination log t * hcancel
  have hamF (x y z s : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s) :
      R (s ^ (2*p)*z) ≤ F (s ^ (2:ℝ)*x) (s ^ (p+1)*y) ↔ R z ≤ F x y := by
    dsimp [R,F]
    rw [hlmul _ _ (by positivity) hx, hlmul _ _ (by positivity) hy, hlmul _ _ (by positivity) hz]
    simp only [log_rpow hs]
    have hh : k / (2*p) * (2*p * log s) = k * log s := by field_simp
    rw [mul_add, hh]
    constructor <;> intro h <;> dsimp [k] at * <;> linarith
  constructor
  · intro H x y z hz he
    obtain ⟨hx,hy,hz0⟩ := hpos x y z hz
    change z = q at he
    subst z
    apply le_trans ((hm x y hx hy).2 ((hgn x y q hx hy hq).1 (H x y q hz)))
    calc M x y ≤ u * (x/(2*u)) + v * (y/((p+1)*v)) := geom_mean_le_arith_mean2_weighted hu.le hv.le (by positivity) (by positivity) huv
         _ = x/2 + y/(p+1) := by field_simp <;> ring
  · intro H x y z hz
    obtain ⟨hx,hy,hz0⟩ := hpos x y z hz
    let s := exp ((log q - log z)/(2*p))
    have hs : 0 < s := exp_pos _
    have hsq : s ^ (2*p)*z = q := by
      apply log_injOn_pos (show 0 < s ^ (2*p)*z by positivity) hq
      rw [hlmul _ _ (by positivity) hz0, log_rpow hs]
      dsimp [s]
      rw [log_exp]
      field_simp
      <;> ring
    let X := s ^ (2:ℝ)*x
    let Y := s ^ (p+1)*y
    have hX : 0 < X := by dsimp [X]; positivity
    have hY : 0 < Y := by dsimp [Y]; positivity
    have hXY : (X,Y,q) ∈ S := by rw [← hsq]; exact hamp x y z hz s hs
    let t := exp ((log (Y/((p+1)*v)) - log (X/(2*u)))/(a+b))
    have ht : 0 < t := exp_pos _
    let U := t^a*X
    let V := t^(-b)*Y
    have hU : 0 < U := by dsimp [U]; positivity
    have hV : 0 < V := by dsimp [V]; positivity
    have hUV : U/(2*u) = V/((p+1)*v) := by
      apply log_injOn_pos (show 0 < U/(2*u) by positivity) (show 0 < V/((p+1)*v) by positivity)
      dsimp [U,V]
      rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
      rw [hlmul _ _ (by positivity) hX, hlmul _ _ (by positivity) hY, log_rpow ht, log_rpow ht]
      dsimp [t]
      rw [log_exp, log_div hX.ne' (by positivity), log_div hY.ne' (by positivity)]
      field_simp
      <;> ring
    have hbal : M U V = U/2 + V/(p+1) := by
      dsimp [M]
      rw [← hUV, ← rpow_add (by positivity : 0 < U/(2*u)), huv, rpow_one]
      have he₁ : u * (U/(2*u)) = U/2 := by field_simp
      have he₂ : v * (V/((p+1)*v)) = V/(p+1) := by field_simp
      rw [← he₁, ← he₂, ← hUV, ← add_mul, huv, one_mul]
    have hh := H U V q (hdil X Y q hXY t ht) rfl
    change C ≤ U/2 + V/(p+1) at hh
    rw [← hbal] at hh
    have hF := (hm U V hU hV).1 hh
    change R q ≤ F (t^a*X) (t^(-b)*Y) at hF
    rw [hdF X Y t hX hY ht, ← hsq] at hF
    exact (hgn x y z hx hy hz0).2 ((hamF x y z s hx hy hz0 hs).1 hF)

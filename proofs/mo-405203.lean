import OMAStatements.S_mo_405203


open OMA.S_mo_405203 Set Filter
open scoped Topology
namespace OpticsODE

theorem general {J : Set ℝ} (hJ : IsOpen J) (f u v u' v' a b : ℝ → ℝ)
    (W : ℝ) (hw : W ≠ 0)
    (base : ∀ x ∈ J, HasDerivAt u (u' x) x ∧ HasDerivAt v (v' x) x ∧
      HasDerivAt u' (-f x*u x) x ∧ HasDerivAt v' (-f x*v x) x ∧ u x*v' x-u' x*v x = W)
    : let P := fun x ↦ a x*u x+b x*v x
      (∀ x ∈ J, P x ≠ 0 ∧ HasDerivAt a (-v x/(W*P x)) x ∧ HasDerivAt b (u x/(W*P x)) x) →
    ∀ x ∈ J, -(1/P x)*deriv (deriv P) x+(1/P x)^2 = f x := by
  dsimp only
  intro cs x hx
  let Q (s : ℝ) := a s*u' s + b s*v' s
  have der (s : ℝ) (hs : s ∈ J) : HasDerivAt (fun t ↦ a t*u t+b t*v t) (Q s) s := by
    obtain ⟨hu,hv,_,_,_⟩ := base s hs
    obtain ⟨hp,ha,hb⟩ := cs s hs
    apply ((ha.mul hu).add (hb.mul hv)).congr_deriv
    dsimp [Q]; field_simp <;> ring
  have eql : deriv (fun s ↦ a s*u s+b s*v s) =ᶠ[𝓝 x] Q := by
    filter_upwards [hJ.mem_nhds hx] with s hs using (der s hs).deriv
  obtain ⟨_,_,hu,hv,wr⟩ := base x hx
  obtain ⟨hp,ha,hb⟩ := cs x hx
  rw [eql.deriv_eq]
  have dq := ((ha.mul hu).add (hb.mul hv)).deriv
  change deriv Q x = _ at dq
  rw [dq]
  dsimp at hp ⊢
  field_simp [hw,hp]
  linear_combination -wr

theorem dh₀ (x : ℝ) : HasDerivAt h₀ (x*Real.cos x) x := by
  apply ((Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))).congr_deriv
  dsimp; ring

theorem dh₁ (x : ℝ) : HasDerivAt h₁ (x*Real.sin x) x := by
  apply ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).congr_deriv
  dsimp; ring

theorem wr (x : ℝ) : h₀ x*Real.sin x-h₁ x*Real.cos x = x := by
  dsimp [h₀,h₁]
  linear_combination x*Real.sin_sq_add_cos_sq x

theorem dh (x : ℝ) (z : ℝ → ℝ×ℝ) {ε : ℝ} (hz : HasDerivAt z (reg ε x (z x)) x) :
    HasDerivAt (fun s ↦ den s (z s)) (x*(Real.cos x*(z x).1+Real.sin x*(z x).2)) x := by
  apply (((dh₀ x).mul hz.fst).add ((dh₁ x).mul hz.snd)).congr_deriv
  dsimp [reg]; ring

theorem pde {ε R k : ℝ} (he : 0 < ε) (hr : 0 < R) (z : ℝ → ℝ×ℝ)
    (z0 : z 0 = (1,k)) (hd : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x)
    (pos : ∀ x, |x| < R → 0 < den x (z x)) : Solves ε R (branch ε z) := by
  have h0 := hd 0 (by simpa using hr)
  have dz : den 0 (z 0) = 1 := by simp [z0,den,h₀,h₁]
  refine ⟨by simp [branch],?_,?_⟩
  · apply (((hasDerivAt_id (0:ℝ)).const_mul ε).div (dh _ _ h0) (by rw [dz]; norm_num)).congr_deriv
    simp [dz]
  intro x hx hn
  let D (s : ℝ) := den s (z s)
  let H (s : ℝ) := Real.cos s*(z s).1+Real.sin s*(z s).2
  let N (s : ℝ) := -Real.sin s*(z s).1+Real.cos s*(z s).2
  have hdx (s : ℝ) (hs : |s| < R) : HasDerivAt D (s*H s) s := dh s z (hd s hs)
  have dhx : HasDerivAt H (N x+ε^2*x/D x) x := by
    have d := hd x hx
    apply (((Real.hasDerivAt_cos x).mul d.fst).add ((Real.hasDerivAt_sin x).mul d.snd)).congr_deriv
    dsimp [N,D,reg]
    field_simp [(pos x hx).ne']
    linear_combination ε^2 * wr x
  have dx : D x ≠ 0 := (pos x hx).ne'
  have yx : branch ε z x ≠ 0 := div_ne_zero (mul_ne_zero he.ne' hn) dx
  refine ⟨yx,?_⟩
  let Q (s : ℝ) := (s^2*H s-D s)/(ε*s^2)
  have derivQ (s : ℝ) (hs : |s| < R) (ns : s ≠ 0) :
      deriv (fun y ↦ 1/branch ε z y) s = Q s := by
    have d := ((hdx s hs).div ((hasDerivAt_id s).const_mul ε) (mul_ne_zero he.ne' ns)).deriv
    have eq : (fun y ↦ 1/branch ε z y) = (fun y ↦ D y/(ε*y)) := by
      funext y; simp [branch,D,div_div_eq_mul_div,one_div,inv_div]
    rw [eq]
    change deriv (fun y ↦ D y/(ε*y)) s = _ at d
    rw [d]
    dsimp [Q]; field_simp <;> ring
  have near : deriv (fun y ↦ 1/branch ε z y) =ᶠ[𝓝 x] Q := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx,
      isOpen_ne.mem_nhds hn] with s hs ns using derivQ s hs ns
  rw [near.deriv_eq]
  have dp := (hasDerivAt_id x).pow 2
  have d2 := (((dp.mul dhx).sub (hdx x hx)).div (dp.const_mul ε) (mul_ne_zero he.ne' (pow_ne_zero 2 hn))).deriv
  change deriv Q x = _ at d2
  rw [d2]
  have idn : D x = H x-x*N x := by dsimp [D,H,N,den,h₀,h₁]; ring
  change -(ε*x/D x)*_+(ε*x/D x)^2 = _
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,id_eq]
  rw [show H x = D x+x*N x by linarith [idn]]
  field_simp [he.ne',hn,dx] <;> ring

end OpticsODE


open OMA.S_mo_405203 Set Metric
open scoped NNReal Topology
namespace OpticsODE

theorem hbounds {R x : ℝ} (hx : |x| ≤ R) : |h₀ x| ≤ 1+R ∧ |h₁ x| ≤ 1+R := by
  have hr := (abs_nonneg x).trans hx
  constructor
  · calc
      _ ≤ |Real.cos x|+|x*Real.sin x| := abs_add_le .. 
      _ ≤ 1+R*1 := by rw [abs_mul]; exact add_le_add (Real.abs_cos_le_one _) (mul_le_mul hx (Real.abs_sin_le_one _) (abs_nonneg _) hr)
      _ = _ := by ring
  · calc
      _ ≤ |Real.sin x|+|x*Real.cos x| := abs_sub _ _
      _ ≤ 1+R*1 := by rw [abs_mul]; exact add_le_add (Real.abs_sin_le_one _) (mul_le_mul hx (Real.abs_cos_le_one _) (abs_nonneg _) hr)
      _ = _ := by ring

theorem denDiff {R x : ℝ} (hx : |x| ≤ R) (z w : ℝ×ℝ) :
    |den x z-den x w| ≤ 2*(1+R)*‖z-w‖ := by
  have hr := (abs_nonneg x).trans hx
  obtain ⟨hb0,hb1⟩ := hbounds hx
  have a0 : |z.1-w.1| ≤ ‖z-w‖ := norm_fst_le (z-w)
  have a1 : |z.2-w.2| ≤ ‖z-w‖ := norm_snd_le (z-w)
  calc
    _ = |h₀ x*(z.1-w.1)+h₁ x*(z.2-w.2)| := by congr 1; dsimp [den]; ring
    _ ≤ _ := abs_add_le .. 
    _ ≤ (1+R)*‖z-w‖+(1+R)*‖z-w‖ := by simp only [abs_mul]; gcongr
    _ = _ := by ring

private noncomputable def truncated (ε m x : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-ε^2*h₁ x /max (den x z) (m/2), ε^2*h₀ x/max (den x z) (m/2))

private theorem scalarDif {c D E m b : ℝ} (hm : 0 < m) (hc : |c| ≤ b) :
    |c/max D (m/2)-c/max E (m/2)| ≤ b*(4/m^2)*|D-E| := by
  have hb := (abs_nonneg _).trans hc
  let d := max D (m/2)
  let e := max E (m/2)
  have hd : m/2 ≤ d := le_max_right _ _
  have he : m/2 ≤ e := le_max_right _ _
  have dp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have ep : 0 < e := lt_of_lt_of_le (by positivity) he
  have de : m^2/4 ≤ d*e := by nlinarith [mul_le_mul hd he (by positivity) dp.le]
  have h : |e-d| ≤ |D-E| := by rw [abs_sub_comm e d]; exact abs_max_sub_max_le_abs _ _ _
  change |c/d-c/e| ≤ _
  rw [show c/d-c/e = c*(e-d)/(d*e) by field_simp <;> ring,abs_div,abs_mul,abs_of_pos (mul_pos dp ep)]
  apply (div_le_iff₀ (mul_pos dp ep)).2
  calc
    _ ≤ b*|D-E| := mul_le_mul hc h (abs_nonneg _) ((abs_nonneg _).trans hc)
    _ = (b*(4/m^2)*|D-E|)*(m^2/4) := by field_simp <;> ring
    _ ≤ _ := by gcongr

private theorem rhsBound {ε m R x : ℝ} (hm : 0 < m) (hx : |x| ≤ R) (z : ℝ×ℝ) :
    ‖truncated ε m x z‖ ≤ 2*ε^2*(1+R)/m := by
  have dm : m/2 ≤ max (den x z) (m/2) := le_max_right _ _
  have hp : 0 < max (den x z) (m/2) := lt_of_lt_of_le (by positivity) dm
  have hr : 0 ≤ R := (abs_nonneg x).trans hx
  have one (u : ℝ) (hu : |u| ≤ 1+R) :
      |ε^2*u/max (den x z) (m/2)| ≤ 2*ε^2*(1+R)/m := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos hp]
    calc
      _ ≤ ε^2*(1+R)/(m/2) := by gcongr
      _ = _ := by ring
  change max |(-ε^2)*h₁ x/max (den x z) (m/2)| |ε^2*h₀ x/max (den x z) (m/2)| ≤ _
  rw [neg_mul,neg_div,abs_neg]
  exact max_le (one _ (hbounds hx).2) (one _ (hbounds hx).1)

theorem constructed {ε k R m : ℝ} (he : 0 < ε) (hr : 0 < R) (hm : 0 < m)
    (base : ∀ x, |x| ≤ R → m ≤ den x (1,k)) (small : 8*ε^2*(1+R)^2*R ≤ m^2) :
    ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧ (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
      ∀ x, |x| ≤ R → m/2 ≤ den x (z x) ∧
      |branch ε z x-approx ε k x| ≤ 8*ε^3*(1+R)^2*|x|^2/m^3 := by
  let L : ℝ≥0 := ⟨2*ε^2*(1+R)/m, by positivity⟩
  let K : ℝ≥0 := ⟨ε^2*(1+R)*(4/m^2)*(2*(1+R)), by positivity⟩
  let radius : ℝ≥0 := ⟨(L:ℝ)*R, by positivity⟩
  let t0 : Icc (-R) R := ⟨0,by constructor <;> linarith⟩
  have bound (x : ℝ) (hx : x ∈ Icc (-R) R) (z : ℝ×ℝ) :
      ‖truncated ε m x z‖ ≤ L := rhsBound hm (abs_le.mpr hx) z
  have pl : IsPicardLindelof (truncated ε m) t0 (1,k) radius 0 L K := by
    constructor
    · intro x hx
      apply LipschitzOnWith.of_dist_le_mul
      intro z _ w _
      rw [dist_eq_norm,dist_eq_norm]
      have h := hbounds (abs_le.mpr hx)
      have each (c : ℝ) (hc : |c| ≤ ε^2*(1+R)) :
          |c/max (den x z) (m/2)-c/max (den x w) (m/2)| ≤ (K:ℝ)*‖z-w‖ := by
        calc
          _ ≤ _ := scalarDif hm hc
          _ ≤ ε^2*(1+R)*(4/m^2)*(2*(1+R)*‖z-w‖) := by gcongr; exact denDiff (abs_le.mpr hx) z w
          _ = _ := by change _ = (ε^2*(1+R)*(4/m^2)*(2*(1+R)))*_; ring
      apply max_le
      · apply each
        rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ε)]; gcongr; exact h.2
      · apply each
        rw [abs_mul,abs_of_nonneg (sq_nonneg ε)]; gcongr; exact h.1
    · intro z hz
      have nz (x : ℝ) : max (den x z) (m/2) ≠ 0 :=
        (lt_of_lt_of_le (by positivity : 0 < m/2) (le_max_right _ _)).ne'
      unfold truncated den h₀ h₁ at *
      fun_prop (disch := solve | exact nz _)
    · exact fun x hx z _ ↦ bound x hx z
    · simp [t0,radius]; rfl
  obtain ⟨z,z0,hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change z 0 = (1,k) at z0
  have near (x : ℝ) (hx : |x| ≤ R) : ‖z x - (1,k)‖ ≤ (L:ℝ)*|x| := by
    simpa [t0,z0,Real.norm_eq_abs] using
      (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun s hs ↦ bound s hs _) t0.2 (abs_le.mp hx)
  have gap (x : ℝ) (hx : |x| ≤ R) :
      |den x (z x)-den x (1,k)| ≤ (2*(1+R))*(L:ℝ)*|x| := by
    calc
      _ ≤ _ := denDiff hx _ _
      _ ≤ (2*(1+R))*((L:ℝ)*|x|) := by gcongr; exact near x hx
      _ = _ := by ring
  have pos (x : ℝ) (hx : |x| ≤ R) : m/2 ≤ den x (z x) := by
    have low := (abs_le.mp (gap x hx)).1
    have len : 2*(1+R)*(L:ℝ)*|x| ≤ m/2 := by
      calc
        _ ≤ 2*(1+R)*(L:ℝ)*R := by gcongr
        _ = (4*ε^2*(1+R)^2*R)/m := by rw [show (L:ℝ) = 2*ε^2*(1+R)/m from rfl]; ring
        _ ≤ _ := (div_le_iff₀ hm).2 (by nlinarith)
    linarith [base x hx]
  refine ⟨z,z0,?_,?_⟩
  · intro x hx
    have mem := abs_lt.mp hx
    simpa only [truncated,max_eq_left (pos x hx.le),reg] using
      (hd x ⟨mem.1.le,mem.2.le⟩).hasDerivAt (Icc_mem_nhds mem.1 mem.2)
  · intro x hx
    have du := pos x hx
    have dv := base x hx
    have up : 0 < den x (z x) := by linarith
    have vp : 0 < den x (1,k) := by linarith
    refine ⟨du,?_⟩
    rw [branch,approx,show ε*x/den x (z x)-ε*x/den x (1,k) =
      ε*x*(den x (1,k)-den x (z x))/(den x (z x)*den x (1,k)) by field_simp <;> ring,
      abs_div,abs_mul,abs_mul,abs_of_pos he,abs_of_pos (mul_pos up vp),abs_sub_comm (den x (1,k))]
    calc
      _ ≤ (ε*|x| *(2*(1+R)*(L:ℝ)*|x|))/((m/2)*m) := by
        gcongr
        exact gap x hx
      _ = _ := by rw [show (L:ℝ) = 2*ε^2*(1+R)/m from rfl]; ring
end OpticsODE


open OMA.S_mo_405203 Set Filter Metric
open scoped Topology
namespace OpticsODE

theorem faithful {ε R k j : ℝ} (he : 0 < ε) (hr : 0 < R)
    {z w : ℝ → ℝ×ℝ} (z0 : z 0 = (1,k)) (w0 : w 0 = (1,j))
    (zd : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x)
    (wd : ∀ x, |x| < R → HasDerivAt w (reg ε x (w x)) x)
    (eq : branch ε z =ᶠ[𝓝 0] branch ε w) : k = j := by
  let D (x : ℝ) := den x (z x)
  let E (x : ℝ) := den x (w x)
  have region : ∀ᶠ x in 𝓝 (0:ℝ), |x| < R :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hr)
  have same : D =ᶠ[𝓝 0] E := by
    filter_upwards [eq] with x hx
    by_cases zero : x=0
    · simp [zero,D,E,z0,w0,den,h₀,h₁]
    · have h : ε*x*(D x)⁻¹ = ε*x*(E x)⁻¹ := by simpa [branch,D,E,div_eq_mul_inv] using hx
      exact inv_injective (mul_left_cancel₀ (mul_ne_zero he.ne' zero) h)
  have dsame : deriv D =ᶠ[𝓝 0] deriv E := same.eventuallyEq_nhds.mono fun _ s ↦ s.deriv_eq
  have nearby : ∀ᶠ x in 𝓝[≠] (0:ℝ), (z x).2 = (w x).2 := by
    filter_upwards [same.filter_mono nhdsWithin_le_nhds, dsame.filter_mono nhdsWithin_le_nhds,
      region.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h q m xne
    have ne : x ≠ 0 := xne
    have dir := ((dh x z (zd x m)).deriv.symm.trans q).trans (dh x w (wd x m)).deriv
    have dir' := mul_left_cancel₀ ne dir
    change h₀ x*(z x).1+h₁ x*(z x).2 = h₀ x*(w x).1+h₁ x*(w x).2 at h
    apply mul_left_cancel₀ ne
    linear_combination h₀ x*dir' - Real.cos x*h -
      ((z x).2-(w x).2)*wr x
  have zc := (zd 0 (by simpa using hr)).continuousAt.snd.continuousWithinAt (s:=({0}ᶜ : Set ℝ))
  have wc := (wd 0 (by simpa using hr)).continuousAt.snd.continuousWithinAt (s:=({0}ᶜ : Set ℝ))
  simpa [z0,w0] using tendsto_nhds_unique_of_eventuallyEq zc wc nearby

theorem family (ε : ℝ) (he : 0 < ε) :
    ∃ (R : ℝ) (Y : ℝ → ℝ → ℝ), 0 < R ∧
      (∀ k ∈ Icc (0:ℝ) 1, Solves ε R (Y k)) ∧
      (∀ k ∈ Icc (0:ℝ) 1, ∀ j ∈ Icc (0:ℝ) 1,
        (∀ᶠ x in 𝓝 0, Y k x = Y j x) → k=j) := by
  have oc : Continuous (fun x ↦ h₀ x-|h₁ x|) := by unfold h₀ h₁; fun_prop
  have first : ∀ᶠ x in 𝓝 (0:ℝ), 1/2 < h₀ x-|h₁ x| :=
    (isOpen_lt continuous_const oc).mem_nhds (by norm_num [h₀,h₁])
  have second : ∀ᶠ x in 𝓝 (0:ℝ), 8*ε^2*(1+x)^2*x < (1/2:ℝ)^2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp (first.and second)
  let R := δ/2
  have hr : 0 < R := by dsimp [R]; positivity
  have inside (x : ℝ) (hx : |x| ≤ R) : dist x 0 < δ := by rw [Real.dist_0_eq_abs]; dsimp [R] at hx; linarith
  have small := (ball (inside R (by rw [abs_of_pos hr]))).2.le
  let f (k : ℝ) := max 0 (min 1 k)
  have mem (k : ℝ) : f k ∈ Icc (0:ℝ) 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have base (k x : ℝ) (hx : |x| ≤ R) : 1/2 ≤ den x (1,f k) := by
    have h := (ball (inside x hx)).1.le
    have hk : |f k| ≤ 1 := by rw [abs_of_nonneg (mem k).1]; exact (mem k).2
    have prod : |h₁ x*f k| ≤ |h₁ x| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hk (abs_nonneg (h₁ x))
    have low := (abs_le.mp prod).1
    dsimp [den]; linarith
  choose z z0 zd zp using fun k ↦ constructed he hr (by norm_num : (0:ℝ) < 1/2) (base k) small
  refine ⟨R,fun k ↦ branch ε (z k),hr,?_,?_⟩
  · intro k _
    exact pde he hr _ (z0 k) (zd k) (fun x hx ↦ lt_of_lt_of_le (by norm_num) (zp k x hx.le).1)
  · intro k hk j hj eq
    have h := faithful he hr (z0 k) (z0 j) (zd k) (zd j) eq
    simpa [f,min_eq_right hk.2,min_eq_right hj.2,max_eq_right hk.1,max_eq_right hj.1] using h

end OpticsODE

open OpticsODE

theorem OMA.solution : type_of% @OMA.S_mo_405203.main := by
  refine ⟨fun _ hJ ↦ general hJ,?_,family⟩
  intro ε k R m he hr hm base small
  obtain ⟨z,z0,hd,bound⟩ := constructed he hr hm base small
  exact ⟨z,z0,hd,pde he hr _ z0 hd (fun x hx ↦ lt_of_lt_of_le (by positivity) (bound x hx.le).1),bound⟩

import OMAReductions.R_mo_168550_R1

/-!
A fixed point on each small surrounding curve, via record growth of inverse iterates.
Source: Kiran Parkhe, https://mathoverflow.net/questions/168550.
The outward ray, inside, homeomorphism power, and final shrinking-curve arguments
are adapted from @UlteriorAI, reductions/mo-168550.R1.lean.
The record-time argument uses the strict determinant gap and the quadratic Taylor
remainders, without a hyperbolicity assumption or a stable manifold theorem.
-/

open Set Filter Function Metric OMA.S_mo_168550
open scoped Topology

namespace Escape
abbrev E := EuclideanSpace ℝ (Fin 2)

theorem quad (f : E → E) (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x : E, ‖x‖ ≤ R → ‖f x - fderiv ℝ f 0 x‖ ≤ C * ‖x‖^2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  obtain ⟨K,s,hs,lip⟩ := (hd.contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨(K:ℝ)+1, by positivity, r, hr, fun x hx => ?_⟩
  have hz : (0:E) ∈ closedBall 0 ‖x‖ := mem_closedBall_self (norm_nonneg _)
  have he : x ∈ closedBall 0 ‖x‖ := by simp
  have incl := (closedBall_subset_closedBall hx (x := (0:E))).trans hsub
  have bound : ∀ y ∈ closedBall (0:E) ‖x‖, ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ K * ‖x‖ := by
    intro y hy
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul _ (incl hy) _ (incl hz)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (by positivity))
  have h := (convex_closedBall (0:E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by decide) z) bound hz he
  rw [h0, sub_zero, sub_zero] at h
  nlinarith [sq_nonneg ‖x‖]

theorem shadow {F : E → E} {D : E →L[ℝ] E} {R K m C : ℝ}
    (loc : ∀ x : E, ‖x‖ ≤ R → ‖F x - D x‖ ≤ K * ‖x‖^2)
    (hk : 0 ≤ K) (hm : 1 < m) (hc : 0 < C)
    (gap : 4*K + ‖D‖ * C ≤ C*m^2)
    (z y : E) (a : ℝ) (ha : 0 ≤ a)
    (init : ‖y - z‖ ≤ C * a^2)
    (n : ℕ) (tr : ∀ j ≤ n, ‖(D^j) z‖ ≤ a*m^j)
    (sm : 2*(a*m^n) ≤ R) (tiny : C*(a*m^n) ≤ 1) :
    ‖F^[n] y - (D^n) z‖ ≤ C*(a*m^n)^2 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hp : 0 < m := by linarith
    have le : a*m^n ≤ a*m^(n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm.le (Nat.le_succ n)) ha
    have H := ih (fun j hj => tr j (hj.trans (Nat.le_succ n))) (by linarith)
      ((mul_le_mul_of_nonneg_left le hc.le).trans tiny)
    let w := F^[n] y
    have hn : ‖w‖ ≤ 2*(a*m^n) := by
      have hh := mul_le_mul_of_nonneg_left le hc.le
      have h := mul_le_mul_of_nonneg_right (hh.trans tiny) (show 0 ≤ a*m^n by positivity)
      unfold w
      nlinarith only [H,h,tr n (Nat.le_succ n),norm_le_norm_sub_add (F^[n] y) ((D^n) z)]
    rw [iterate_succ_apply',pow_succ' D,mul_apply_eq_comp]
    calc
      _ ≤ ‖F w - D w‖ + ‖D w - D ((D^n) z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K*(2*(a*m^n))^2 + ‖D‖ * (C*(a*m^n)^2) := by
        rw [← map_sub]
        exact add_le_add ((loc w (by linarith)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hk))
          ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _)))
      _ ≤ _ := by
        rw [pow_succ m n]
        linarith only [mul_le_mul_of_nonneg_right gap (sq_nonneg (a*m^n))]
end Escape


namespace Escape
variable {F g : E → E} {D : E →L[ℝ] E} {R K m C L b : ℝ}

theorem displacement
    (loc : ∀ x : E, ‖x‖ ≤ R → ‖F x - D x‖ ≤ K * ‖x‖^2)
    (hk : 0 ≤ K) (hm : 1 < m) (hc : 0 < C)
    (gap : 4*K + ‖D‖ * C ≤ C*m^2)
    (hL : 0 ≤ L)
    (lip : ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L*‖x-y‖)
    (comm : Function.Commute F g)
    (z : E) (a : ℝ) (ha : 0 ≤ a)
    (init : ‖g z - z‖ ≤ C * a^2)
    (n : ℕ) (tr : ∀ j ≤ n, ‖(D^j) z‖ ≤ a*m^j)
    (sm : 2*(a*m^n) ≤ R) (tiny : C*(a*m^n) ≤ 1) :
    ‖g (F^[n] z) - F^[n] z‖ ≤ (L/m^2)^n * (C*(a*m^n)^2) := by
  have hp : 0 < m := by linarith
  have bound : ∀ y : E, ‖y-z‖ ≤ C*a^2 → ∀ i ≤ n, ‖F^[i] y‖ ≤ R := by
    intro y hi i hin
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm.le hin) ha
    have small : C * (a*m^i) ≤ 1 := (mul_le_mul_of_nonneg_left le hc.le).trans tiny
    have H := shadow loc hk hm hc gap z y a ha hi i (fun j hj => tr j (hj.trans hin))
      (by linarith) small
    have h := mul_le_mul_of_nonneg_right small (show 0 ≤ a*m^i by positivity)
    linarith only [H,h,tr i hin,norm_le_norm_sub_add (F^[i] y) ((D^i) z),le,sm]
  have est : ∀ i ≤ n, ‖F^[i] (g z) - F^[i] z‖ ≤ L^i * (C*a^2) := by
    intro i hi
    induction i with
    | zero => simpa
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
      exact (lip _ _ (bound _ init i hi') (bound z (by rw [sub_self,norm_zero]; positivity) i hi')).trans
        (mul_le_mul_of_nonneg_left (ih hi') hL)
  rw [← comm.iterate_left n z]
  apply (est n le_rfl).trans
  rw [div_pow,mul_pow a,← pow_mul,← pow_mul, mul_comm 2 n]
  field_simp
  nlinarith
end Escape

namespace Escape
open OMA.S_mo_168550

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem outwardRay (p : Plane) (hp : p ≠ 0) (a : ℝ) :
    IsPreconnected ((fun t : ℝ => t • p) '' Ici a) ∧
      ¬ Bornology.IsBounded ((fun t : ℝ => t • p) '' Ici a) := by
  constructor
  · exact (convex_Ici a).isPreconnected.image _ (by fun_prop)
  · intro h
    obtain ⟨M, hM⟩ := h.exists_norm_le
    let t : ℝ := max (max a 0) (M / ‖p‖ + 1)
    have ha : a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht : 0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have hh := hM (t • p) (mem_image_of_mem _ ha)
    rw [norm_smul, Real.norm_of_nonneg ht] at hh
    have hle : M / ‖p‖ + 1 ≤ t := le_max_right _ _
    have hh' := mul_le_mul_of_nonneg_right hle hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hh'
    linarith

private theorem mapped_mem_inside (e : Plane ≃ₜ Plane) {S : Set Plane} {x : Plane}
    (hx : x ∈ inside S) : e x ∈ inside (e '' S) := by
  refine ⟨fun ⟨y, hy, hey⟩ => hx.1 (e.injective hey ▸ hy), ?_⟩
  rw [← image_compl_eq e.bijective, ← e.image_connectedComponentIn hx.1]
  exact ((hx.2.isCompact_closure.image e.continuous).isBounded).subset
    (image_mono subset_closure)

private theorem inside_subset_closedBall {S : Set Plane} {r : ℝ}
    (hr : 0 ≤ r) (hS : S ⊆ Metric.closedBall 0 r) : inside S ⊆ Metric.closedBall 0 r := by
  intro x hx
  by_contra h
  have hx' : r < ‖x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
  have h0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_lt hx')
  have hray := outwardRay x h0 1
  apply hray.2
  apply hx.2.subset
  refine hray.1.subset_connectedComponentIn ⟨1, mem_Ici.2 le_rfl, one_smul ℝ x⟩ ?_
  rintro _ ⟨t, ht, rfl⟩ htS
  have hb := hS htS
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul] at hb
  have ht' : 1 ≤ t := ht
  rw [Real.norm_of_nonneg (by linarith)] at hb
  linarith [mul_le_mul_of_nonneg_right ht' (norm_nonneg x)]

private theorem coe_homeomorph_pow (f : Plane ≃ₜ Plane) (n : ℕ) :
    ⇑(f ^ n) = (⇑f)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [pow_succ, Homeomorph.mul_apply, Function.iterate_succ_apply]
    exact congrFun ih (f x)


theorem hit {c : Set E} {r : ℝ} (hr : 0 ≤ r) (sub : c ⊆ closedBall 0 r)
    (hin : 0 ∈ inside c) (P : ℝ → E) (hP : Continuous P) (h0 : P 0 = 0)
    (h1 : r < ‖P 1‖) : ∃ t ∈ Icc (0:ℝ) 1, P t ∈ c := by
  by_contra! h
  have hp := (isPreconnected_Icc.image P hP.continuousOn).subset_connectedComponentIn
    (show (0:E) ∈ P '' Icc (0:ℝ) 1 from ⟨0,left_mem_Icc.mpr zero_le_one,h0⟩)
    (show P '' Icc (0:ℝ) 1 ⊆ cᶜ by rintro _ ⟨t,ht,rfl⟩; exact h t ht)
  have he : P 1 ∈ connectedComponentIn cᶜ 0 := hp ⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩
  have hi : P 1 ∈ inside c := by
    refine ⟨h _ (right_mem_Icc.mpr zero_le_one), ?_⟩
    rw [← connectedComponentIn_eq he]
    exact hin.2
  exact h1.not_ge (by simpa using mem_closedBall.mp (inside_subset_closedBall hr sub hi))
end Escape

namespace Escape
def Records (D : E →L[ℝ] E) (m : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ N : ℕ, ∃ n ≥ N, ∃ z : E, ∃ a : ℝ, 0 ≤ a ∧ a*m^n = b ∧
    ‖(D^n) z‖ = b ∧ ∀ j ≤ n, ‖(D^j) z‖ ≤ a*m^j
theorem fixed {F g : E → E} {D : E →L[ℝ] E} {R K m C L b : ℝ}
    (loc : ∀ x : E, ‖x‖ ≤ R → ‖F x - D x‖ ≤ K * ‖x‖^2)
    (tg : ∀ x : E, ‖x‖ ≤ R → ‖g x - x‖ ≤ C * ‖x‖^2)
    (hk : 0 ≤ K) (hm : 1 < m) (hc : 0 < C)
    (gap : 4*K + ‖D‖ * C ≤ C*m^2)
    (hL : 0 ≤ L) (hLm : L < m^2)
    (lip : ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L*‖x-y‖)
    (comm : Function.Commute F g)
    (hF : Continuous F) (h0 : F 0 = 0) (hg : Continuous g)
    (recD : Records D m) (hb : 0 < b) (sm : 2*b ≤ R) (tiny : C*b ≤ 1/2)
    {c : Set E} (comp : IsCompact c) (ne : c.Nonempty) (hin : 0 ∈ inside c)
    (sub : c ⊆ closedBall 0 (b/4)) : ∃ x ∈ c, g x = x := by
  obtain ⟨x,hx,hmin⟩ := comp.exists_isMinOn ne
    (show ContinuousOn (fun x => ‖g x - x‖) c from (hg.sub continuous_id).norm.continuousOn)
  refine ⟨x,hx,?_⟩
  by_contra hne
  have hp : 0 < m := by linarith
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have lim : Tendsto (fun n : ℕ => (L/m^2)^n * (C*b^2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ L/m^2 by positivity) ((div_lt_one (by positivity)).mpr hLm)).mul_const (C*b^2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hpos))
  obtain ⟨n,hn,z,a,ha,hab,hz,tr⟩ := recD b hb N
  have hs : 2*(a*m^n) ≤ R := by rwa [hab]
  have ht : C*(a*m^n) ≤ 1 := by rw [hab]; linarith
  have H := shadow loc hk hm hc gap z z a ha (by rw [sub_self,norm_zero]; positivity) n tr hs ht
  rw [hab] at H
  have he : b/4 < ‖F^[n] z‖ := by
    have h := norm_le_norm_sub_add ((D^n) z) (F^[n] z)
    rw [norm_sub_rev,hz] at h
    linarith only [h,H,mul_le_mul_of_nonneg_right tiny hb.le,hb]
  obtain ⟨t,htt,hitc⟩ := hit (by positivity) sub hin (fun t => F^[n] (t • z))
    ((hF.iterate n).comp (continuous_id.smul continuous_const))
    (by simpa using iterate_fixed h0 n) (by simpa)
  have tr' : ∀ j ≤ n, ‖(D^j) (t • z)‖ ≤ a*m^j := by
    intro j hj
    rw [map_smul,norm_smul,Real.norm_of_nonneg htt.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) htt.2).trans (tr j hj)
  have ha' : ‖t • z‖ ≤ a := by simpa using tr' 0 (Nat.zero_le n)
  have haR : a ≤ R := by
    have h : a ≤ a*m^n := le_mul_of_one_le_right ha (one_le_pow₀ hm.le)
    linarith
  have init := (tg _ (ha'.trans haR)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha' 2) hc.le)
  have hd := displacement loc hk hm hc gap hL lip comm _ a ha init n tr' hs ht
  rw [hab] at hd
  exact (hN n hn).not_ge ((hmin hitc).trans hd)
end Escape

namespace Escape
theorem records {D : E →L[ℝ] E} {r m : ℝ} (hm : 1 < m) (hr : m < r)
    (low : ∀ i : ℕ, 0 < i → r^i ≤ ‖D^i‖) : Records D m := by
  intro b hb N
  have hp : 0 < m := by linarith
  let B := (1+‖D‖)^N
  have hB : 1 ≤ B := one_le_pow₀ (by simp)
  have bp : 0 < B := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt B ((one_lt_div hp).mpr hr)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,pow_zero] at hk; linarith)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  obtain ⟨v,hv⟩ : ∃ v : E, (B*m^k)*‖v‖ < ‖(D^k) v‖ := by
    by_contra! h
    exact (hk.trans_le (low k hk0)).not_ge ((D^k).opNorm_le_bound (by positivity) h)
  let w (j : ℕ) := ‖(D^j) v‖/m^j
  obtain ⟨n,hn,hmax⟩ := Finset.exists_max_image (Finset.range (k+1)) w
    ⟨k,Finset.mem_range.mpr (by omega)⟩
  have hlarge : B*‖v‖ < w n := by
    apply lt_of_lt_of_le _ (hmax k (Finset.mem_range.mpr (by omega)))
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hnN : N ≤ n := by
    by_contra! h
    have hn' : ‖D^n‖ ≤ B := (norm_pow_le D n).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (show ‖D‖ ≤ 1+‖D‖ by linarith) n).trans
        (pow_le_pow_right₀ (by simp) h.le))
    exact hlarge.not_ge ((div_le_self (norm_nonneg _) (one_le_pow₀ hm.le)).trans
      (((D^n).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn' (norm_nonneg _))))
  have hnp : 0 < ‖(D^n) v‖ := by
    have hpw : 0 < w n := lt_of_le_of_lt (by positivity) hlarge
    unfold w at hpw
    rwa [lt_div_iff₀ (by positivity),zero_mul] at hpw
  let t := b / ‖(D^n) v‖
  have ht : 0 < t := by unfold t; positivity
  have eq : t * ‖(D^n) v‖ = b := div_mul_cancel₀ _ hnp.ne'
  refine ⟨n,hnN,t • v,b/m^n,by positivity,div_mul_cancel₀ _ (by positivity),?_,?_⟩
  · rw [map_smul,norm_smul,Real.norm_of_nonneg ht.le,eq]
  intro j hj
  rw [map_smul,norm_smul,Real.norm_of_nonneg ht.le,← div_le_iff₀ (by positivity),mul_div_assoc]
  have jj := hmax j (Finset.mem_range.mpr (hj.trans_lt (Finset.mem_range.mp hn)))
  apply (mul_le_mul_of_nonneg_left jj ht.le).trans
  unfold w
  rw [← mul_div_assoc, eq]
end Escape

namespace Escape
private theorem det_pow (A : E →L[ℝ] E) (i : ℕ) : (A^i).det = A.det ^ i := by
  change LinearMap.det (↑(A^i) : E →ₗ[ℝ] E) = LinearMap.det (↑A : E →ₗ[ℝ] E) ^ i
  rw [ContinuousLinearMap.toLinearMap_pow, map_pow]
private theorem expands (A : E →L[ℝ] E) (h : 1 < |A.det|) : 1 < ‖A‖ := by
  by_contra! hA
  have ct : Continuous (fun X : E →L[ℝ] E => |X.det|) := ContinuousLinearMap.continuous_det.abs
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).bddAbove_image ct.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B h
  have hi : A^n ∈ closedBall (0 : E →L[ℝ] E) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_pow_le A n).trans (pow_le_one₀ (norm_nonneg _) hA)
  exact hn.not_ge (by simpa only [det_pow,abs_pow] using hB (mem_image_of_mem _ hi))
theorem growth (A : E →L[ℝ] E) (h : 1 < |A.det|) :
    ∃ k : ℕ, ∃ m : ℝ, 1 < m ∧ ‖A^k‖ < m^2 ∧ Records (A^k) m := by
  have ct : Continuous (fun t : ℝ => |(t • A).det|) :=
    (ContinuousLinearMap.continuous_det.comp (continuous_id.smul continuous_const)).abs
  have ev : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 1 < |(t • A).det| :=
    (ct.continuousWithinAt).eventually (lt_mem_nhds (by simpa))
  have ev1 : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have ev0 : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,ht1,ht0⟩ := (ev.and (ev1.and ev0)).exists
  let S := {r : ℝ | 0 < r ∧ ∃ i : ℕ, 0 < i ∧ ‖A^i‖ < r^i}
  have ne : S.Nonempty := ⟨‖A‖+1,by positivity,1,by decide,by simp⟩
  have bound : t⁻¹ ∈ lowerBounds S := by
    rintro r ⟨hr,i,hi,hle⟩
    have H := expands ((t • A)^i) (by rw [det_pow,abs_pow]; exact one_lt_pow₀ ht hi.ne')
    have eq : ∀ j : ℕ, (t • A)^j = t^j • (A^j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, ih, pow_succ t, pow_succ A]
        ext x
        simp [mul_apply_eq_comp, mul_smul, mul_left_comm]
    rw [eq,norm_smul,Real.norm_of_nonneg (by positivity)] at H
    by_contra! hlt
    have hh : t*r < 1 := by
      rw [inv_eq_one_div,lt_div_iff₀ ht0] at hlt
      rwa [mul_comm]
    have K := pow_le_one₀ (mul_nonneg ht0.le hr.le) hh.le (n := i)
    rw [mul_pow] at K
    exact H.not_ge ((mul_le_mul_of_nonneg_left hle.le (by positivity)).trans K)
  let l := sInf S
  have hl : 1 < l := (one_lt_inv₀ ht0 |>.mpr ht1).trans_le (le_csInf ne bound)
  let u := (1+l)/2
  have hu : 1 < u := by unfold u; linarith
  have ul : u < l := by unfold u; linarith
  have up : 0 < u := by linarith
  have H : l < u^2 := by unfold u; nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  obtain ⟨r,⟨hr,k,hk,hkr⟩,hru⟩ := exists_lt_of_csInf_lt ne H
  obtain ⟨v,hv,hvl⟩ := exists_between ul
  refine ⟨k,u^k,one_lt_pow₀ hu hk.ne',?_,records (one_lt_pow₀ hu hk.ne')
    (pow_lt_pow_left₀ hv up.le hk.ne') ?_⟩
  · rw [← pow_mul,mul_comm,pow_mul]
    exact hkr.trans (pow_lt_pow_left₀ hru hr.le hk.ne')
  intro i hi
  rw [← pow_mul,← pow_mul]
  by_contra! hlt
  exact hvl.not_ge (csInf_le ⟨_,bound⟩ (show v ∈ S from ⟨up.trans hv,k*i,Nat.mul_pos hk hi,hlt⟩))
end Escape

namespace Escape
theorem localfixed {F g : E → E} {D : E →L[ℝ] E} {m : ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g)
    (h0 : F 0 = 0) (hg0 : g 0 = 0) (hd : fderiv ℝ F 0 = D)
    (ht : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E)
    (comm : Function.Commute F g)
    (hm : 1 < m) (gap : ‖D‖ < m^2) (recD : Records D m) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : Set E, IsCompact c → c.Nonempty → 0 ∈ inside c →
      c ⊆ closedBall 0 r → ∃ x ∈ c, g x = x := by
  obtain ⟨K,hK,R,hR,loc⟩ := quad F hF h0
  rw [hd] at loc
  obtain ⟨J,hJ,S,hS,tg⟩ := quad g hg hg0
  rw [ht] at tg
  obtain ⟨L,hDL,hLm⟩ := exists_between gap
  have hL := (norm_nonneg _).trans hDL.le
  have h1 : ContDiffAt ℝ 1 F 0 := (hF.of_le (by decide)).contDiffAt
  obtain ⟨s,hs,lip⟩ := h1.exists_lipschitzOnWith_of_nnnorm_lt ⟨L,hL⟩
    (by rw [hd]; exact hDL)
  obtain ⟨U,hU,hu⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let C := max J (4*K/(m^2-‖D‖))
  have hjc : J ≤ C := le_max_left _ _
  have hc := hJ.trans_le hjc
  have hgap : 4*K + ‖D‖*C ≤ C*m^2 := by
    have H := (div_le_iff₀ (sub_pos.mpr gap)).mp
      (show 4*K/(m^2-‖D‖) ≤ C from le_max_right _ _)
    linarith
  let T := min R (min S U)
  have htR : T ≤ R := min_le_left _ _
  have htS : T ≤ S := (min_le_right _ _).trans (min_le_left _ _)
  have htU : T ≤ U := (min_le_right _ _).trans (min_le_right _ _)
  have ht0 : 0 < T := by unfold T; positivity
  let b := min (T/2) ((1/2)/C)
  have hb : 0 < b := by unfold b; positivity
  have hsm : 2*b ≤ T := by linarith [show b ≤ T/2 from min_le_left _ _]
  have htiny : C*b ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hc).mp (min_le_right _ _)
  refine ⟨b/4,by positivity,fun c hcp hne hin hsub =>
    fixed (fun x hx => loc x (hx.trans htR)) ?_ hK.le hm hc hgap hL hLm ?_
      comm hF.continuous h0 hg.continuous recD hb hsm htiny hcp hne hin hsub⟩
  · intro x hx
    exact (tg x (hx.trans htS)).trans (mul_le_mul_of_nonneg_right hjc (sq_nonneg _))
  · intro x y hx hy
    rw [← dist_eq_norm,← dist_eq_norm]
    exact lip.dist_le_mul x (hu (by simpa using hx.trans htU)) y (hu (by simpa using hy.trans htU))
end Escape

namespace Escape
theorem bridge : OMA.R_mo_168550_R1.H1 := by
  intro f g hf hfi hg _ hcomm hf0 hg0 ht hdet _ S _ _ _ _ hsmall c hc hc0 hinc hin
  have h0 : f.symm 0 = 0 := f.injective (by rw [f.apply_symm_apply,hf0])
  have heq : |(fderiv ℝ (⇑f.symm) 0).det| * |(fderiv ℝ (⇑f) 0).det| = 1 := by
    have H := fderiv_comp (𝕜 := ℝ) 0 (hfi.differentiable (by decide) (f 0))
      (hf.differentiable (by decide) 0)
    rw [f.symm_comp_self, fderiv_id, hf0] at H
    rw [← abs_mul]
    change |LinearMap.det (fderiv ℝ (⇑f.symm) 0).toLinearMap *
      LinearMap.det (fderiv ℝ (⇑f) 0).toLinearMap| = 1
    rw [← LinearMap.det_comp]
    change |((fderiv ℝ (⇑f.symm) 0).comp (fderiv ℝ (⇑f) 0)).det| = 1
    rw [← H]
    change |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| = 1
    rw [LinearMap.det_id,abs_one]
  have H : 1 < |(fderiv ℝ (⇑f.symm) 0).det| := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h (abs_nonneg (fderiv ℝ (⇑f) 0).det)]
  obtain ⟨k,m,hm,hgap,hrec⟩ := growth _ H
  have hcomm' : Function.Commute (⇑f.symm) (⇑g) := by
    intro x
    apply f.injective
    rw [f.apply_symm_apply,hcomm.eq,f.apply_symm_apply]
  have hi : ∀ i : ℕ, ContDiff ℝ 2 ((⇑f.symm)^[i]) := by
    intro i
    induction i with
    | zero => exact contDiff_id
    | succ i ih => exact ih.comp hfi
  obtain ⟨R,hR,hlocal⟩ := localfixed (hi k) hg (iterate_fixed h0 k) hg0
    (((hfi.differentiable (by decide) 0).hasFDerivAt.iterate h0 k).fderiv)
    ht (hcomm'.iterate_left k) hm hgap hrec
  have hcS : c ⊆ S ∪ inside S := fun _ hx => (hinc hx).1
  obtain ⟨n, hn⟩ := (hsmall R hR).exists
  let F : Plane ≃ₜ Plane := f ^ n
  have hF : ⇑F = (⇑f)^[n] := coe_homeomorph_pow f n
  have hfS : F '' S ⊆ Metric.closedBall 0 R := by
    rw [hF]
    exact hn.trans Metric.ball_subset_closedBall
  have hcB : F '' c ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcS hx with hxS | hxS
    · exact hfS (mem_image_of_mem _ hxS)
    · exact inside_subset_closedBall hR.le hfS (mapped_mem_inside F hxS)
  have hF0 : F 0 = 0 := by
    rw [show F 0 = (⇑f)^[n] 0 from congrFun hF 0, Function.iterate_fixed hf0]
  have hFc0 : 0 ∈ inside (F '' c) := hF0 ▸ mapped_mem_inside F hc0
  obtain ⟨γ,hγ,_,rfl⟩ := hc
  obtain ⟨_,⟨x,hx,rfl⟩,hfix⟩ := hlocal _ ((isCompact_range hγ).image F.continuous)
    ((range_nonempty γ).image F) hFc0 hcB
  have hxg : g x = x := F.injective (by
    rw [show F (g x) = g (F x) from hF ▸ (hcomm.iterate_left n).eq x,hfix])
  exact (hin (mem_image_of_mem g hx)).1 (by rw [hxg]; exact hx)
end Escape

theorem OMA.solution : OMA.R_mo_168550_R1.H1 := Escape.bridge


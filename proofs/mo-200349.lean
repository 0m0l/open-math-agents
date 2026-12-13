import OMAStatements.S_mo_200349

namespace OMA.QuantitativeTorus
open OMA.S_mo_200349


private theorem project_surj (x : Torus) : ∃ v : Plane, project v = x := by
  have h (i : Fin 2) : ∃ t : ℝ, (t : AddCircle (1:ℝ)) = x i :=
    QuotientAddGroup.mk'_surjective _ _
  choose v hv using h
  exact ⟨v,funext hv⟩

private theorem project_integer (v : Plane) (z : Fin 2 → ℤ) :
    project (v+fun i => (z i:ℝ)) = project v := by
  funext i
  have h : ((z i : ℝ) : AddCircle (1:ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨z i,by simp⟩
  change ((v i + (z i:ℝ) : ℝ) : AddCircle (1:ℝ)) = _
  rw [AddCircle.coe_add,h,add_zero]
  rfl

private theorem project_dist (v w : Plane) : dist (project v) (project w) ≤ ‖v-w‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖(v i : AddCircle (1:ℝ))-(w i : AddCircle (1:ℝ))‖ ≤ _
  rw [← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm).trans (norm_le_pi_norm (v-w) i)

private noncomputable def box (k : ℕ) (hk : 0 < k) (v : Plane) (i : Fin 2) : Fin k :=
  ⟨⌊(k:ℝ)*Int.fract (v i)⌋₊,by
    have h : (k:ℝ)*Int.fract (v i) < k := by
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (v i)) (Nat.cast_pos.mpr hk : (0:ℝ)<k)
    exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr h⟩

private theorem same_box {k : ℕ} (hk : 0 < k) {v w : Plane}
    (h : box k hk v = box k hk w) :
    ∃ e : Plane, ∃ z : Fin 2 → ℤ, w-v = e + (fun i => (z i:ℝ)) ∧ ‖e‖ ≤ 1/k := by
  let e : Plane := fun i => Int.fract (w i)-Int.fract (v i)
  let z := fun i => ⌊w i⌋-⌊v i⌋
  refine ⟨e,z,?_,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  · funext i
    simp only [Pi.sub_apply,Pi.add_apply,e,z,Int.fract,Int.cast_sub]; ring
  · intro i
    have hv : 0 ≤ (k:ℝ)*Int.fract (v i) := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
    have hw : 0 ≤ (k:ℝ)*Int.fract (w i) := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
    have hfloor : ⌊(k:ℝ)*Int.fract (v i)⌋₊ = ⌊(k:ℝ)*Int.fract (w i)⌋₊ :=
      congrArg Fin.val (congrFun h i)
    have h1 := Nat.floor_le hv
    have h2 := Nat.lt_floor_add_one ((k:ℝ)*Int.fract (v i))
    have h3 := Nat.floor_le hw
    have h4 := Nat.lt_floor_add_one ((k:ℝ)*Int.fract (w i))
    rw [hfloor] at h1 h2
    change |Int.fract (w i)-Int.fract (v i)| ≤ 1/k
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk), ← abs_of_pos (Nat.cast_pos.mpr hk : (0:ℝ)<k)]
    rw [← abs_mul,abs_le]
    constructor <;> nlinarith

private theorem stable_ratio {a : ℝ} (ha : |a| < 1) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    a^m ≠ 1 ∧ |a^j / (1-a^m)| ≤ 1 / (1-|a|) := by
  have hpow : |a|^m ≤ |a| := by simpa using pow_le_pow_of_le_one (abs_nonneg a) ha.le hm
  have hj : |a|^j ≤ 1 := pow_le_one₀ (abs_nonneg _) ha.le
  have hl : a^m ≤ |a| := (le_abs_self _).trans ((abs_pow a m).le.trans hpow)
  refine ⟨ne_of_lt (hl.trans_lt ha),?_⟩
  rw [abs_div,abs_pow,abs_of_pos (by linarith : 0 < 1-a^m)]
  exact div_le_div₀ (by norm_num) hj (by linarith) (by linarith)

private theorem unstable_ratio {b : ℝ} (hb : 1 < |b|) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    b^m ≠ 1 ∧ |b^j / (1-b^m)| ≤ 1 / (1-|b|⁻¹) := by
  have hb0 : 0 < |b| := by linarith
  have hpow : |b| ≤ |b|^m := by simpa using pow_le_pow_right₀ hb.le hm
  have hu : 0 < 1-|b|⁻¹ := by linarith [(inv_lt_one₀ hb0).mpr hb]
  have hl : |b|^m-1 ≤ |1-b^m| := by
    have hh := abs_sub_abs_le_abs_sub (b^m) 1
    rw [abs_pow,abs_one,abs_sub_comm] at hh
    exact hh
  have hden : 0 < |1-b^m| := by linarith
  refine ⟨fun h => by simp [h] at hden,?_⟩
  rw [abs_div,abs_pow,div_le_div_iff₀ hden hu, one_mul]
  have h1 := pow_le_pow_right₀ hb.le hj
  have h2 := mul_le_mul_of_nonneg_right h1 hu.le
  have h3 : 1 ≤ |b|^m * |b|⁻¹ := by rwa [← div_eq_mul_inv,one_le_div hb0]
  nlinarith


private theorem iter_lift (T : Torus ≃ₜ Torus) (A : Plane →ₗ[ℝ] Plane)
    (h : ∀ v, T (project v) = project (A v)) (m : ℕ) (v : Plane) :
    T^[m] (project v) = project ((A^m) v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,h,pow_succ']
    rfl

private theorem iter_diagonal (A : Plane →ₗ[ℝ] Plane) (B : Plane ≃L[ℝ] Plane) (a b : ℝ)
    (hd : ∀ v i, B (A v) i = (if i = 0 then a else b) * B v i)
    (m : ℕ) (v : Plane) (i : Fin 2) :
    B ((A^m) v) i = (if i = 0 then a else b)^m * B v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,hd,ih,pow_succ']
    ring

private theorem close_segment (T : Torus ≃ₜ Torus) (A : Plane →ₗ[ℝ] Plane)
    (lift : ∀ v, T (project v) = project (A v))
    (B : Plane ≃L[ℝ] Plane) (a b : ℝ) (hs : |a| < 1) (hu : 1 < |b|)
    (hd : ∀ v i, B (A v) i = (if i = 0 then a else b) * B v i)
    (v e : Plane) (z : Fin 2 → ℤ) (m : ℕ) (hm : 0 < m)
    (defect : (A^m) v-v = e+(fun i => (z i:ℝ))) :
    ∃ y : Torus, T^[m] y = y ∧ ∀ j ≤ m,
      dist (T^[j] y) (T^[j] (project v)) ≤ closingConstant B a b * ‖e‖ := by
  let l (i : Fin 2) := if i = 0 then a else b
  let u : Plane := B.symm (fun i => B e i / (1-(l i)^m))
  have hden (i : Fin 2) : 1-(l i)^m ≠ 0 := by
    by_cases h : i = 0
    · simp only [l,h,if_true]; exact sub_ne_zero.mpr (stable_ratio hs hm 0).1.symm
    · simp only [l,h,if_false]; exact sub_ne_zero.mpr (unstable_ratio hu hm (j:=0) (by omega)).1.symm
  have hcoord (j : ℕ) (i : Fin 2) :
      B ((A^j) u) i = (l i)^j / (1-(l i)^m) * B e i := by
    rw [iter_diagonal A B a b hd]
    simp only [u,ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [l]
    ring
  have hu_eq : (A^m) u-u = -e := by
    apply B.injective
    ext i
    simp only [map_sub,map_neg,Pi.sub_apply,Pi.neg_apply,hcoord,u,ContinuousLinearEquiv.apply_symm_apply]
    field_simp [hden i]
    ring
  have hper : (A^m) (v+u) = (v+u) + fun i => (z i:ℝ) := by
    rw [map_add]
    abel_nf at hu_eq defect ⊢
    linear_combination defect + hu_eq
  refine ⟨project (v+u),?_,?_⟩
  · rw [iter_lift T A lift,hper,project_integer]
  · intro j hj
    rw [iter_lift T A lift, iter_lift T A lift]
    apply (project_dist _ _).trans
    rw [map_add,add_sub_cancel_left]
    let D := max (1 / (1 - |a|)) (1 / (1 - |b|⁻¹))
    have hD : 0 ≤ D := (div_nonneg zero_le_one (sub_nonneg.mpr hs.le)).trans (le_max_left _ _)
    have hratio (i : Fin 2) : |(l i)^j/(1-(l i)^m)| ≤ D := by
      by_cases h : i = 0
      · simpa only [l,h,if_true] using ((stable_ratio hs hm j).2.trans (le_max_left _ _))
      · simpa only [l,h,if_false] using ((unstable_ratio hu hm hj).2.trans (le_max_right _ _))
    have hB : ‖B ((A^j) u)‖ ≤ D * ‖B e‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg _))).mpr
      intro i
      rw [hcoord,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hratio i) (norm_le_pi_norm (B e) i) (abs_nonneg _) hD
    calc
      ‖(A^j) u‖ = ‖B.symm (B ((A^j) u))‖ := by rw [B.symm_apply_apply]
      _ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖B ((A^j) u)‖ := B.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖B.symm.toContinuousLinearMap‖ * (D * (‖B.toContinuousLinearMap‖ * ‖e‖)) :=
        mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_left
          (B.toContinuousLinearMap.le_opNorm _) hD)) (norm_nonneg _)
      _ = _ := by unfold closingConstant; dsimp only [D]; ring


private theorem periodic_window (T : Torus ≃ₜ Torus) (A : Plane →ₗ[ℝ] Plane)
    (lift : ∀ v, T (project v) = project (A v))
    (B : Plane ≃L[ℝ] Plane) (a b : ℝ) (hs : |a| < 1) (hu : 1 < |b|)
    (hd : ∀ v i, B (A v) i = (if i = 0 then a else b) * B v i)
    (k : ℕ) (hk : 0 < k) (δ : ℝ) (scale : closingConstant B a b < (k:ℝ)*δ) (x : Torus) :
    ∃ (i m : ℕ) (y : Torus), 0 < m ∧ i+m ≤ k^2 ∧ T^[m] y = y ∧
      ∀ j < m, dist (T^[j] y) (T^[i+j] x) < δ := by
  obtain ⟨v,rfl⟩ := project_surj x
  let label (j : Fin (k^2+1)) := box k hk ((A^(j:ℕ)) v)
  obtain ⟨i,j,hdif,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simp)
  have pair : ∃ i j : Fin (k^2+1), i < j ∧ label i = label j := by
    rcases lt_or_gt_of_ne hdif with h|h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  obtain ⟨s,t,hst,heq⟩ := pair
  have hst' : (s:ℕ) < t := hst
  let m := (t:ℕ)-(s:ℕ)
  have hm : 0 < m := Nat.sub_pos_of_lt hst'
  have ht : m+(s:ℕ) = t := Nat.sub_add_cancel hst'.le
  obtain ⟨e,z,hdef,he⟩ := same_box hk heq
  have hdef' : (A^m) ((A^(s:ℕ)) v) - (A^(s:ℕ)) v = e + fun i => (z i:ℝ) := by
    rw [← Module.End.mul_apply,← pow_add,ht]
    exact hdef
  obtain ⟨y,hy,hclose⟩ := close_segment T A lift B a b hs hu hd _ e z m hm hdef'
  refine ⟨s,m,y,hm,by omega,hy,?_⟩
  intro j hj
  have hit := hclose j hj.le
  rw [← iter_lift T A lift, ← Function.iterate_add_apply, Nat.add_comm j (s:ℕ)] at hit
  apply hit.trans_lt
  have hD : 0 ≤ closingConstant B a b := by
    unfold closingConstant
    apply mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (div_nonneg zero_le_one (sub_nonneg.mpr hs.le)).trans (le_max_left _ _)
  calc
    _ ≤ closingConstant B a b * (1/k) := mul_le_mul_of_nonneg_left he hD
    _ < δ := by
      rw [mul_one_div,div_lt_iff₀ (Nat.cast_pos.mpr hk),mul_comm]
      exact scale

private theorem orbit_index (T : Torus ≃ₜ Torus) {y : Torus} {m : ℕ} (hm : 0 < m)
    (hp : T^[m] y = y) (j : ℤ) : ∃ n < m, T^[n] y = (T.toEquiv^j) y := by
  let d := Function.minimalPeriod (T : Torus → Torus) y
  have hp' : Function.IsPeriodicPt (T : Torus → Torus) m y := hp
  have hd : 0<d := hp'.minimalPeriod_pos hm
  have hdle : d ≤ m := Nat.le_of_dvd hm hp'.minimalPeriod_dvd
  let r := j % (d:ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
  have hr' : r < d := Int.emod_lt_of_pos _ (by exact_mod_cast hd)
  use r.toNat
  constructor
  · omega
  · have h := MulAction.zpow_smul_mod_minimalPeriod T.toEquiv y j
    change (T.toEquiv^r) y = _ at h
    rw [← Int.toNat_of_nonneg hr,zpow_natCast,Equiv.Perm.coe_pow] at h
    exact h

private theorem orbit_bounds (T : Torus ≃ₜ Torus) (f : Torus → ℝ) (hf : Continuous f) :
    (∀ x (j : ℤ), orbitMinimum T f x ≤ f ((T.toEquiv^j) x)) ∧
    (∀ x, orbitMinimum T f x ≤ maximin T f) := by
  obtain ⟨lo,hlo⟩ := (isCompact_range hf).bddBelow
  obtain ⟨hi,hhi⟩ := (isCompact_range hf).bddAbove
  have lower (x : Torus) : BddBelow (Set.range (fun j : ℤ => f ((T.toEquiv^j) x))) :=
    ⟨lo, fun _ ⟨j,hj⟩ => hj ▸ hlo (Set.mem_range_self _)⟩
  have h (x : Torus) (j : ℤ) : orbitMinimum T f x ≤ f ((T.toEquiv^j) x) :=
    ciInf_le (lower x) j
  refine ⟨h,fun x => le_ciSup ?_ x⟩
  exact ⟨hi,fun _ ⟨x,hx⟩ => hx ▸ (h x 0).trans (hhi (Set.mem_range_self _))⟩


private theorem finite_fixed (T : Torus ≃ₜ Torus) (A : Plane →ₗ[ℝ] Plane)
    (lift : ∀ v, T (project v) = project (A v))
    (B : Plane ≃L[ℝ] Plane) (a b : ℝ) (hs : |a| < 1) (hu : 1 < |b|)
    (hd : ∀ v i, B (A v) i = (if i = 0 then a else b) * B v i)
    (m : ℕ) (hm : 0 < m) : {y : Torus | T^[m] y = y}.Finite := by
  classical
  let D : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap (A^m - 1)
  have hD (x : Plane) : D x = (A^m) x - x := rfl
  have hinj : Function.Injective D := by
    intro x y he
    apply B.injective
    ext i
    have hh := congrArg (fun v => B v i) he
    simp only [hD,map_sub,Pi.sub_apply,iter_diagonal A B a b hd] at hh
    have dne : (if i=0 then a else b)^m ≠ 1 := by
      split
      · exact (stable_ratio hs hm 0).1
      · exact (unstable_ratio hu hm (j:=0) (by omega)).1
    exact (mul_eq_zero.mp (show ((if i=0 then a else b)^m-1)*(B x i-B y i)=0 by linarith only [hh])).resolve_left
      (sub_ne_zero.mpr dne) |> sub_eq_zero.mp
  obtain ⟨N,hN⟩ := exists_nat_gt ‖D‖
  let Z : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N:ℤ)) N)
  let castZ : (Fin 2 → ℤ) → Plane := fun z i => (z i : ℝ)
  have hfin := ((Z.finite_toSet.image castZ).preimage hinj.injOn).image project
  apply hfin.subset
  intro y hy
  obtain ⟨w,hw⟩ := project_surj y
  let r : Plane := fun i => Int.fract (w i)
  have hr : project r = y := by
    rw [← hw]
    calc
      project r = project (r+fun i => (⌊w i⌋:ℝ)) := (project_integer r _).symm
      _ = project w := by congr 1; ext i; simp only [Pi.add_apply,r,Int.fract]; ring
  have hn : ‖r‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    change |Int.fract (w i)| ≤ 1
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have he : project ((A^m) r) = project r := by
    rw [← iter_lift T A lift,hr]
    exact hy
  have ints (i : Fin 2) : ∃ z : ℤ, (z:ℝ) = D r i := by
    have h := congrFun he i
    change ((((A^m) r i : ℝ) : AddCircle (1:ℝ))) = (r i : AddCircle (1:ℝ)) at h
    have hz : ((D r i : ℝ) : AddCircle (1:ℝ)) = 0 := by
      change (((A^m) r i-r i:ℝ) : AddCircle (1:ℝ)) = 0
      rw [AddCircle.coe_sub,h,sub_self]
    simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff _).mp hz
  choose z hz using ints
  have hzmem : z ∈ Z := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hval : |(z i:ℝ)| ≤ ‖D‖ := by
      rw [hz]
      exact (norm_le_pi_norm (D r) i).trans ((D.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (mul_one _)))
    rw [Finset.mem_Icc]
    have hab := abs_le.mp (hval.trans hN.le)
    exact_mod_cast hab
  exact ⟨r, ⟨z,hzmem,funext hz⟩, hr⟩

private theorem result : type_of% @OMA.S_mo_200349.main := by
  intro T A lift B a b hs hu hd f hf ε δ hε _hδ modulus k hk scale
  have win := periodic_window T A lift B a b hs hu hd k hk δ scale
  obtain ⟨hlo,hhi⟩ := orbit_bounds T f hf
  have hfin := Set.finite_iUnion (fun n : Fin (k^2) =>
    finite_fixed T A lift B a b hs hu hd (n.val+1) (Nat.succ_pos _))
  refine ⟨hfin.subset ?_,?_⟩
  · rintro y ⟨m,hm,hmk,hp⟩
    exact Set.mem_iUnion.mpr ⟨⟨m-1,by omega⟩,by simpa only [Set.mem_setOf_eq,Nat.sub_add_cancel hm] using hp⟩
  constructor
  · intro x
    obtain ⟨i,m,y,hm,hend,hy,hclose⟩ := win x
    have hlow : orbitMinimum T f y < maximin T f + ε/2 := by linarith [hhi y]
    obtain ⟨q,hq⟩ := exists_lt_of_ciInf_lt hlow
    obtain ⟨j,hj,he⟩ := orbit_index T hm hy q
    have hc := (abs_lt.mp (modulus _ _ (hclose j hj))).1
    refine ⟨i+j,by omega,?_⟩
    rw [← he] at hq
    linarith
  · have hex : maximin T f - ε/2 < maximin T f := by linarith
    obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup hex
    obtain ⟨i,m,y,hm,hend,hy,hclose⟩ := win x
    refine ⟨y,m,hm,by omega,hy,?_,hhi y⟩
    have hmin : orbitMinimum T f x - ε/2 ≤ orbitMinimum T f y := by
      apply le_ciInf
      intro q
      obtain ⟨j,hj,he⟩ := orbit_index T hm hy q
      rw [← he]
      have hc := (abs_lt.mp (modulus _ _ (hclose j hj))).1
      have hl := hlo x ((i+j:ℕ):ℤ)
      rw [zpow_natCast,Equiv.Perm.coe_pow] at hl
      change orbitMinimum T f x ≤ f (T^[i+j] x) at hl
      linarith
    linarith

end OMA.QuantitativeTorus

theorem OMA.solution : type_of% @OMA.S_mo_200349.main := OMA.QuantitativeTorus.result

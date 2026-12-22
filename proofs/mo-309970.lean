import OMAStatements.S_mo_309970

/-!
# Dense spectral-radius bounds

Source: ippiki-ookami, https://mathoverflow.net/questions/309970 (CC BY-SA 4.0).
Credit: @thomasharvey94.
-/
open Matrix Finset Set Unitary WithLp
open scoped BigOperators Matrix.Norms.L2Operator
open OMA.S_mo_309970
noncomputable section
namespace RadiusProof
def doubleSpike {d : ℕ} (c p q : ℝ) (u v : V d) : Mat d :=
  c • 1 + p • vecMulVec u u + q • vecMulVec v v

theorem spike_act {d : ℕ} (c p q : ℝ) (u v x : V d) :
    doubleSpike c p q u v *ᵥ x =
      c • x + (p*(u ⬝ᵥ x)) • u + (q*(v ⬝ᵥ x)) • v := by
  ext i
  simp [doubleSpike,add_mulVec,smul_mulVec,vecMulVec_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mul_assoc]

theorem energyPos {d : ℕ} {v : V d} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  exact Ne.symm (mt dotProduct_self_eq_zero.mp hv)

theorem spike_pd {d : ℕ} {c p q : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (u v : V d) : (doubleSpike c p q u v).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · change (doubleSpike c p q u v)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [doubleSpike, transpose_vecMulVec]
  · intro x hx
    rw [star_trivial,spike_act,dotProduct_add,dotProduct_add,dotProduct_smul,
      dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    rw [dotProduct_comm x u,dotProduct_comm x v]
    nlinarith only [mul_pos hc (energyPos hx),mul_nonneg hp (sq_nonneg (u ⬝ᵥ x)),
      mul_nonneg hq (sq_nonneg (v ⬝ᵥ x))]

theorem matrix_spectrum {d : ℕ} (A : Mat d) (l : ℝ) :
    l ∈ spectrum ℝ A ↔ ∃ x : V d, x ≠ 0 ∧ A *ᵥ x = l • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    exact ⟨x,hx.2,hx.apply_eq_smul⟩
  · rintro ⟨x,hx,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩

theorem spike_eigenvalues {d : ℕ} (c p q : ℝ) (u v : V d) (huv : u ⬝ᵥ v = 0) (l : ℝ)
    (hl : l ∈ spectrum ℝ (doubleSpike c p q u v)) :
    l = c ∨ l = c+p*(u ⬝ᵥ u) ∨ l = c+q*(v ⬝ᵥ v) := by
  obtain ⟨x,hx,he⟩ := (matrix_spectrum _ _).1 hl
  rw [spike_act] at he
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm,huv]
  by_cases hxU : u ⬝ᵥ x = 0
  · by_cases hxV : v ⬝ᵥ x = 0
    · simp [hxU,hxV] at he
      left
      by_contra h
      have hs : (c-l) • x = 0 := by rw [sub_smul,he,sub_self]
      exact hx ((smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (Ne.symm h)))
    · right; right
      have hd := congrArg (fun y => v ⬝ᵥ y) he
      simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hvu,mul_zero,add_zero] at hd
      exact (mul_right_cancel₀ hxV) (show l*(v ⬝ᵥ x) = (c+q*(v ⬝ᵥ v))*(v ⬝ᵥ x) by linarith)
  · right; left
    have hd := congrArg (fun y => u ⬝ᵥ y) he
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,huv,mul_zero,add_zero] at hd
    exact (mul_right_cancel₀ hxU) (show l*(u ⬝ᵥ x) = (c+p*(u ⬝ᵥ u))*(u ⬝ᵥ x) by linarith)

theorem eigU {d : ℕ} (c p q : ℝ) (u v : V d) (hu : u ≠ 0) (huv : u ⬝ᵥ v = 0) :
    c+p*(u ⬝ᵥ u) ∈ spectrum ℝ (doubleSpike c p q u v) := by
  apply (matrix_spectrum _ _).2
  refine ⟨u,hu,?_⟩
  rw [spike_act,dotProduct_comm v u,huv,mul_zero,zero_smul,add_zero,add_smul]

theorem orth_exists {d k : ℕ} (hk : k < d) (vec : Fin k → V d) :
    ∃ v : V d, v ≠ 0 ∧ ∀ i, vec i ⬝ᵥ v = 0 := by
  let A : Matrix (Fin k) (Fin d) ℝ := Matrix.of vec
  have hni : ¬Function.Injective A.mulVecLin := by
    intro h
    have hd := A.mulVecLin.finrank_le_finrank_of_injective h
    simp at hd
    omega
  obtain ⟨x,y,e,ne⟩ := Function.not_injective_iff.mp hni
  refine ⟨x-y,sub_ne_zero.mpr ne,fun i => ?_⟩
  change (A *ᵥ (x-y)) i = 0
  change A *ᵥ x = A *ᵥ y at e
  rw [mulVec_sub,e,sub_self,Pi.zero_apply]

theorem reconstruct {d : ℕ} (A : Mat d) (i j : Fin d) :
    (A *ᵥ Pi.single j 1) i = A i j := by simp [mulVec,dotProduct,Pi.single_apply]



theorem opNorm_radius {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian) :
    IsRadius A ‖A‖ := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hnorm : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply,←Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
    rfl
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |hA.eigenvalues i|)
    Finset.univ_nonempty
  have hm : ‖hA.eigenvalues‖ = |hA.eigenvalues j| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      intro i
      exact hj i (Finset.mem_univ _)
    · exact norm_le_pi_norm hA.eigenvalues j
  rw [hnorm,hm]
  constructor
  · exact ⟨_,hA.eigenvalues_mem_spectrum_real j,rfl⟩
  · rintro _ ⟨l,hl,rfl⟩
    rw [hA.spectrum_real_eq_range_eigenvalues] at hl
    obtain ⟨i,rfl⟩ := hl
    exact hj i (Finset.mem_univ _)

private theorem initial_dense {d : ℕ} (hd : 0<d) {a : ℝ} (ha : 0<a) :
    ∃ A : Mat d, A.PosDef ∧ dense A ∧ IsRadius A a := by
  let u : V d := fun _ => 1
  let c := a/2
  let p := c/(d:ℝ)
  have hp : 0<p := by dsimp [p,c];positivity
  have hc : 0<c := by dsimp [c]; positivity
  let A := doubleSpike c p 0 u (0 : V d)
  have hu : u ≠ 0 := by
    intro h
    have := congrFun h (⟨0,hd⟩ : Fin d)
    simp [u] at this
  have hz : u ⬝ᵥ (0:V d)=0 := by simp
  have htop : c+p*(u ⬝ᵥ u) = a := by
    have hdr : (0:ℝ)<d := by exact_mod_cast hd
    simp [u,dotProduct,p,c,div_mul_cancel₀ _ hdr.ne']
  refine ⟨A,spike_pd hc hp.le (le_refl _) u 0,?_,?_⟩
  · intro i j
    apply ne_of_gt
    simp [A,doubleSpike,Matrix.one_apply,vecMulVec,u]
    split_ifs <;> linarith
  · constructor
    · refine ⟨c+p*(u ⬝ᵥ u), eigU _ _ _ u 0 hu hz, ?_⟩
      rw [htop]; exact abs_of_pos ha
    · rintro _ ⟨l,hl,rfl⟩
      change |l| ≤ a
      rcases spike_eigenvalues c p 0 u 0 hz l hl with rfl | rfl | rfl
      · rw [abs_of_nonneg hc.le]; dsimp [c]; linarith
      · rw [htop,abs_of_pos ha]
      · simp [abs_of_nonneg hc.le]; dsimp [c]; linarith

theorem sharp_oracle {d k : ℕ} (hk : k < d) {a b η : ℝ}
    (ha : 0 < a) (hab : a < b) (hη : 0 < η) (choose : List (V d) → V d) :
    ∃ A B : Mat d, ∃ r : ℝ, A.PosDef ∧ dense A ∧ B.PosDef ∧ dense B ∧
      IsRadius A a ∧ IsRadius B r ∧ max a (b-η) < r ∧ r < b ∧
      history choose A k = history choose B k := by
  have hd : 0<d := by omega
  obtain ⟨A,hpA,hdA,haA⟩ := initial_dense hd ha
  have hnA : ‖A‖ = a := (opNorm_radius hd A hpA.1).unique haA
  let asked := fun i : Fin k => choose (history choose A i.val)
  obtain ⟨v,hv,hov⟩ := orth_exists hk asked
  let D := vecMulVec v v
  have hnD : 0 < ‖D‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hcoord : ∃ i, v i ≠ 0 := by simpa [Function.ne_iff] using hv
    obtain ⟨i,hi⟩ := hcoord
    have e := congrArg (fun M : Mat d => M i i) h
    exact mul_ne_zero hi hi e
  let F := fun t : ℝ => ‖A + t • D‖
  have fc : Continuous F := by dsimp [F]; fun_prop
  have f0 : F 0 = a := by simp [F,hnA]
  let T := (b+a+1)/‖D‖
  have hT : 0<T := div_pos (by linarith) hnD
  have fb : b < F T := by
    have htriangle := norm_sub_le (A + T • D) A
    rw [add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_pos hT,hnA] at htriangle
    have htval : T*‖D‖ = b+a+1 := div_mul_cancel₀ _ hnD.ne'
    dsimp [F]; linarith
  let bad := Finset.univ.image fun ij : Fin d × Fin d => F (-A ij.1 ij.2/(v ij.1*v ij.2))
  obtain ⟨r,hr,hrgood⟩ := (Set.Ioo_infinite (max_lt hab (by linarith : b-η<b))).exists_notMem_finset bad
  have har : a<r := (le_max_left _ _).trans_lt hr.1
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc hT.le fc.continuousOn
    (show r ∈ Set.Icc (F 0) (F T) from ⟨f0 ▸ har.le,hr.2.le.trans fb.le⟩)
  let B := A+t • D
  have hpd : B.PosDef := by
    apply hpA.add_posSemidef
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,fun x => ?_⟩
    · change (t • D)ᴴ = _
      simp [Matrix.conjTranspose_eq_transpose_of_trivial,D,transpose_vecMulVec]
    · rw [star_trivial,smul_mulVec,vecMulVec_mulVec,dotProduct_smul,op_smul_eq_smul]
      change 0 ≤ t * (x ⬝ᵥ ((v ⬝ᵥ x) • v))
      rw [dotProduct_smul,dotProduct_comm x v]
      exact mul_nonneg ht.1 (mul_self_nonneg _)
  have hbd : dense B := by
    intro i j hz
    change A i j + t*(v i*v j)=0 at hz
    by_cases hc : v i*v j=0
    · simp [hc,hdA i j] at hz
    · apply hrgood
      apply Finset.mem_image.mpr
      refine ⟨(i,j),Finset.mem_univ _,?_⟩
      change F (-A i j/(v i*v j)) = r
      rw [show -A i j/(v i*v j) = t by apply (div_eq_iff hc).2; linarith]
      exact hft
  have same (i : Fin k) : B *ᵥ asked i = A *ᵥ asked i := by
    simp [B,D,add_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_comm v (asked i),hov i]
  have histories (j : ℕ) (hj : j≤k) : history choose A j = history choose B j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [history,←ih (by omega)]
      rw [show B *ᵥ choose (history choose A j)=_ from same ⟨j,by omega⟩]
  exact ⟨A,B,r,hpA,hdA,hpd,hbd,haA,hft ▸ opNorm_radius hd B hpd.1,hr.1,hr.2,histories k le_rfl⟩

theorem midpoint {a b r : ℝ} (hr : r ∈ Set.Icc a b) : |(a+b)/2-r| ≤ (b-a)/2 := by
  rcases hr with ⟨hr,hb⟩
  apply abs_le.mpr
  constructor <;> linarith

theorem sharp_error {d k : ℕ} (hk : k < d) {a b δ : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : δ < (b-a)/2) (choose : List (V d) → V d) (answer : List (V d) → ℝ) :
    ∃ A : Mat d, ∃ r ∈ Set.Icc a b, A.PosDef ∧ dense A ∧ IsRadius A r ∧
      δ < |answer (history choose A k) - r| := by
  have hη : 0 < b-a-2*δ := by linarith
  obtain ⟨A,B,r,hA,hAd,hB,hBd,har,hbr,hl,hh,heq⟩ := sharp_oracle hk ha hab hη choose
  by_cases h : δ < |answer (history choose A k)-a|
  · exact ⟨A,a,⟨le_rfl,hab.le⟩,hA,hAd,har,h⟩
  · refine ⟨B,r,⟨(le_max_left _ _).trans hl.le,hh.le⟩,hB,hBd,hbr,?_⟩
    rw [←heq]
    have h1 := (abs_le.mp (le_of_not_gt h)).2
    have h2 := (le_max_right a (b-(b-a-2*δ))).trans_lt hl
    have h3 := neg_le_abs (answer (history choose A k)-r)
    linarith

theorem squareIter_eq {d : ℕ} (A : Mat d) (j : ℕ) : squareIter A j = A^(2^j) := by
  induction j with
  | zero => simp [squareIter]
  | succ j ih => simp [squareIter,ih,pow_succ,←pow_add, Nat.mul_two]

theorem trace_power_eq {d : ℕ} (A : Mat d) (hA : A.IsHermitian) (p : ℕ) :
    (A^p).trace = ∑ i, hA.eigenvalues i ^ p := by
  conv_lhs => rw [hA.spectral_theorem,←map_pow,diagonal_pow,conjStarAlgAut_apply,
    trace_mul_cycle,coe_star_mul_self,one_mul,trace_diagonal]
  simp

theorem trace_bracket {d : ℕ} (A : Mat d) (hA : A.IsHermitian) (r : ℝ) (hr : IsRadius A r)
    (p : ℕ) (he : Even p) : r^p ≤ (A^p).trace ∧ (A^p).trace ≤ (d:ℝ)*r^p := by
  obtain ⟨l,hl,hlr⟩ := hr.1
  change |l|=r at hlr
  rw [hA.spectrum_real_eq_range_eigenvalues] at hl
  obtain ⟨j,rfl⟩ := hl
  have heq (i : Fin d) : |hA.eigenvalues i|^p = hA.eigenvalues i ^ p := he.pow_abs _
  rw [trace_power_eq]
  constructor
  · rw [←hlr,heq]
    exact Finset.single_le_sum (f := fun i => hA.eigenvalues i ^ p)
      (fun i _ => he.pow_nonneg _) (Finset.mem_univ j)
  · calc
      _ ≤ ∑ _i : Fin d, r^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [←heq i]
        exact pow_le_pow_left₀ (abs_nonneg _) (hr.2 ⟨_, hA.eigenvalues_mem_spectrum_real i,rfl⟩) p
      _ = _ := by simp

theorem trace_error {d : ℕ} (A : Mat d) (hA : A.IsHermitian) (r b e : ℝ) (hr : IsRadius A r)
    (hrb : r ≤ b) (hb : 0<b) (he : 0 ≤ e) (p : ℕ) (hp : 0<p) (hev : Even p)
    (hsize : (d:ℝ) ≤ (1+e/b)^p) :
    r ≤ min b (upperTrace A p) ∧ min b (upperTrace A p) ≤ r+e := by
  obtain ⟨hlo,hhi⟩ := trace_bracket A hA r hr p hev
  obtain ⟨l,hl,hlr⟩ := hr.1
  have hr0 : 0 ≤ r := hlr ▸ abs_nonneg l
  have hp' : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
  have hT : 0 ≤ (A^p).trace := (pow_nonneg hr0 _).trans hlo
  have hupper : (A^p).trace ≤ ((1+e/b)*r)^p := by
    rw [mul_pow]
    exact hhi.trans (mul_le_mul_of_nonneg_right hsize (pow_nonneg hr0 _))
  have hlower := Real.rpow_le_rpow (pow_nonneg hr0 _) hlo hp'
  have hest := Real.rpow_le_rpow hT hupper hp'
  rw [Real.pow_rpow_inv_natCast hr0 hp.ne'] at hlower
  rw [Real.pow_rpow_inv_natCast (by positivity) hp.ne'] at hest
  refine ⟨le_min hrb hlower,(min_le_right _ _).trans (hest.trans ?_)⟩
  have hdiv : 0 ≤ e/b := div_nonneg he hb.le
  have hmul := mul_le_mul_of_nonneg_left hrb hdiv
  rw [div_mul_cancel₀ _ hb.ne'] at hmul
  linarith

def flip {d : ℕ} (j : Fin d) (z : Signs d) : Signs d := Function.update z j (!(z j))

theorem flip_twice {d : ℕ} (j : Fin d) (z : Signs d) : flip j (flip j z) = z := by
  funext i
  by_cases h : i=j <;> simp [flip,Function.update_apply,h]

theorem dot_flip {d : ℕ} (j : Fin d) (z : Signs d) (u : V d) :
    u ⬝ᵥ signVector z - u ⬝ᵥ signVector (flip j z) = 2*u j*signVector z j := by
  have heq : signVector z - signVector (flip j z) = Pi.single j (2*signVector z j) := by
    ext i
    by_cases h : i=j
    · subst i
      cases hb : z j <;> norm_num [signVector,flip,hb]
    · simp [signVector,flip,Function.update_of_ne h,h,Pi.single_eq_of_ne h]
  rw [←dotProduct_sub,heq,dotProduct_single]
  ring

theorem sign_energy {d : ℕ} (z : Signs d) : energy (signVector z) = d := by
  have hx (i : Fin d) : signVector z i * signVector z i = 1 := by
    cases h : z i <;> simp [signVector,h]
  simp [energy,dotProduct,hx]

theorem half_good {d : ℕ} (hd : 0<d) (u : V d) :
    2 * (Finset.univ.filter (fun z : Signs d =>
      (d:ℝ)*(u ⬝ᵥ signVector z)^2 < energy u)).card ≤ 2^d := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => (u i)^2) Finset.univ_nonempty
  have hr : energy u ≤ (d:ℝ)*(u j)^2 := by
    calc
      _ = ∑ i,(u i)^2 := by simp [energy,dotProduct,pow_two]
      _ ≤ ∑ _ : Fin d,(u j)^2 := Finset.sum_le_sum hmax
      _ = _ := by simp
  let fail := fun z : Signs d => (d:ℝ)*(u ⬝ᵥ signVector z)^2 < energy u
  have paired (z) (hz : fail z) : ¬fail (flip j z) := by
    intro ho
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    have h1 : (u ⬝ᵥ signVector z)^2 < (u j)^2 := (mul_lt_mul_iff_right₀ hd').1 (hz.trans_le hr)
    have h2 : (u ⬝ᵥ signVector (flip j z))^2 < (u j)^2 :=
      (mul_lt_mul_iff_right₀ hd').1 (ho.trans_le hr)
    have hs : (signVector z j)^2 = 1 := by cases h : z j <;> simp [signVector,h]
    have h3 := congrArg (fun y : ℝ => y^2) (dot_flip j z u)
    simp only [mul_pow,hs,mul_one] at h3
    nlinarith only [h1,h2,h3,sq_nonneg (u ⬝ᵥ signVector z + u ⬝ᵥ signVector (flip j z))]
  have hsize : (Finset.univ.filter fail).card ≤ (Finset.univ.filter (fun z => ¬fail z)).card := by
    apply Finset.card_le_card_of_injOn (flip j)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,paired _ (Finset.mem_filter.mp hz).2⟩
    · exact (show Function.Involutive (flip j) from flip_twice j).injective.injOn
  have htotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Signs d))) fail
  have hcard : (Finset.univ : Finset (Signs d)).card=2^d := by simp [Signs]
  rw [hcard] at htotal
  change 2*(Finset.univ.filter fail).card ≤ _
  omega

private theorem en_nonneg {d : ℕ} (u : V d) : 0 ≤ energy u := by
  unfold energy dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

private theorem en_eq {d : ℕ} (u : V d) :
    ‖(toLp 2 u : EuclideanSpace ℝ (Fin d))‖^2 = energy u := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [energy,dotProduct,pow_two]

theorem sample_upper_energy {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian)
    (r : ℝ) (hr : IsRadius A r) (q : ℕ) (z : Signs d) :
    energy ((A^q) *ᵥ signVector z) ≤ (d:ℝ)*r^(2*q) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hnorm : ‖A‖=r := (opNorm_radius hd A hA).unique hr
  have h := (A^q).l2_opNorm_mulVec (toLp 2 (signVector z))
  change ‖(toLp 2 ((A^q) *ᵥ signVector z) : EuclideanSpace ℝ (Fin d))‖ ≤
    ‖A^q‖ * ‖(toLp 2 (signVector z) : EuclideanSpace ℝ (Fin d))‖ at h
  have hp := h.trans (mul_le_mul_of_nonneg_right (norm_pow_le A q) (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow,en_eq,en_eq,sign_energy,hnorm,←pow_mul,Nat.mul_comm q 2,mul_comm] at h2
  exact h2

private theorem pow_eig {d : ℕ} (A : Mat d) (l : ℝ) (u : V d) (h : A*ᵥu=l • u) (q : ℕ) :
    A^q *ᵥ u = l^q • u := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,←mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ,mul_comm l]

theorem sample_lower_energy {d : ℕ} (A : Mat d) (hA : A.IsHermitian)
    (l : ℝ) (u : V d) (hu : u≠0) (heig : A *ᵥ u = l • u)
    (q : ℕ) (z : Signs d) (hz : energy u ≤ (d:ℝ)*(u ⬝ᵥ signVector z)^2) :
    |l|^(2*q) ≤ (d:ℝ)*energy ((A^q) *ᵥ signVector z) := by
  let w := signVector z
  let y := (A^q) *ᵥ w
  have hs : Aᵀ=A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have ht := dotProduct_transpose_mulVec (A^q) u w
  rw [transpose_pow,hs,pow_eig A l u heig,dotProduct_smul,dotProduct_comm w u,
    smul_eq_mul] at ht
  have cs : (u ⬝ᵥ y)^2 ≤ energy u * energy y := by
    simpa [dotProduct,energy,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u y
  change u ⬝ᵥ y = l^q*(u ⬝ᵥ w) at ht
  rw [ht,mul_pow,←pow_mul,Nat.mul_comm q 2] at cs
  have hEven : Even (2*q) := even_two_mul q
  rw [hEven.pow_abs]
  have hp := mul_le_mul_of_nonneg_left hz (hEven.pow_nonneg l)
  have hq := mul_le_mul_of_nonneg_left cs (show (0:ℝ)≤d by positivity)
  change l^(2*q) ≤ (d:ℝ)*energy y
  have hupos : 0<energy u := energyPos hu
  apply (le_of_mul_le_mul_right _ hupos)
  dsimp only [w] at cs hp hq
  linarith only [hp,hq]

theorem sample_interval {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian)
    (r b e : ℝ) (hr : IsRadius A r) (hrb : r≤b) (hb : 0<b) (he : 0≤e)
    (q : ℕ) (hq : 0<q) (hsize : (d:ℝ)^2 ≤ (1+e/b)^(2*q))
    (z : Signs d) :
    powerSample A q z ≤ r ∧
    (r^(2*q) ≤ (d:ℝ)*energy ((A^q) *ᵥ signVector z) → r-e ≤ powerSample A q z) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have ppos : 0<2*q := by omega
  have hrpos : 0≤r := by obtain ⟨l,_,hl⟩ := hr.1;exact hl ▸ abs_nonneg l
  let E := energy ((A^q) *ᵥ signVector z)
  have hE : 0≤E := en_nonneg _
  have hEu : E/(d:ℝ) ≤ r^(2*q) := (div_le_iff₀ hd').2 (by
    simpa [E,mul_comm] using sample_upper_energy hd A hA r hr q z)
  have hupper : powerSample A q z ≤ r := by
    have h := Real.rpow_le_rpow (div_nonneg hE hd'.le) hEu
      (inv_nonneg.mpr (show 0≤((2*q:ℕ):ℝ) by positivity))
    rwa [Real.pow_rpow_inv_natCast hrpos ppos.ne'] at h
  refine ⟨hupper,fun hlo => ?_⟩
  have hF : 0≤1+e/b := by positivity
  have hsamp : 0≤powerSample A q z := Real.rpow_nonneg (div_nonneg hE hd'.le) _
  have hcalc : r^(2*q) ≤ ((1+e/b)*powerSample A q z)^(2*q) := by
    rw [mul_pow]
    change _ ≤ _ * ((E/(d:ℝ))^(((2*q:ℕ):ℝ)⁻¹))^(2*q)
    rw [Real.rpow_inv_natCast_pow (div_nonneg hE hd'.le) ppos.ne']
    calc
      _ ≤ (d:ℝ)*E := hlo
      _ = (d:ℝ)^2*(E/(d:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize (div_nonneg hE hd'.le)
  have hw := (pow_le_pow_iff_left₀ hrpos (mul_nonneg hF hsamp) ppos.ne').1 hcalc
  have hmul := mul_le_mul_of_nonneg_left (hupper.trans hrb) (div_nonneg he hb.le)
  rw [div_mul_cancel₀ _ hb.ne'] at hmul
  linarith

theorem confidence {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian)
    (r b e : ℝ) (hr : IsRadius A r) (hrb : r≤b) (hb : 0<b) (he : 0≤e)
    (q : ℕ) (hq : 0<q) (hsize : (d:ℝ)^2 ≤ (1+e/b)^(2*q)) (m : ℕ) :
    (∀ z : Signs d, powerSample A q z ≤ r) ∧
    2^m * (Finset.univ.filter (fun starts : Fin m → Signs d =>
      ∀ i, powerSample A q (starts i) < r-e)).card ≤ (2^d)^m := by
  classical
  let bad := Finset.univ.filter (fun z : Signs d => powerSample A q z < r-e)
  obtain ⟨l,hl,hrl⟩ := hr.1
  obtain ⟨u,hu,heu⟩ := (matrix_spectrum A l).1 hl
  let low := Finset.univ.filter (fun z : Signs d => (d:ℝ)*(u ⬝ᵥ signVector z)^2 < energy u)
  have hbsub : bad ⊆ low := by
    intro z hz
    have hfail := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! hgood
    have hs := sample_lower_energy A hA l u hu heu q z hgood
    change |l|=r at hrl
    rw [hrl] at hs
    exact (not_lt_of_ge ((sample_interval hd A hA r b e hr hrb hb he q hq hsize z).2 hs)) hfail
  have hhalf : 2*bad.card ≤ 2^d :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hbsub)).trans (half_good hd u)
  have htuples : (Finset.univ.filter (fun s : Fin m → Signs d =>
      ∀ i, powerSample A q (s i) < r-e)) = Fintype.piFinset (fun _ : Fin m => bad) := by
    ext s
    simp [bad]
  refine ⟨fun z => (sample_interval hd A hA r b e hr hrb hb he q hq hsize z).1,?_⟩
  rw [htuples,Fintype.card_piFinset_const,←mul_pow]
  exact Nat.pow_le_pow_left hhalf _
end RadiusProof

theorem OMA.solution : type_of% @OMA.S_mo_309970.main :=
  ⟨fun _ _ _ hi => RadiusProof.midpoint hi,
   fun _ _ hk _ _ _ ha hab hd c f => RadiusProof.sharp_error hk ha hab hd c f,
   fun _ A i j => RadiusProof.reconstruct A i j,
   fun _ A j => RadiusProof.squareIter_eq A j,
   fun _ A h r b e hr hb hb' he p hp hev hs => RadiusProof.trace_error A h r b e hr hb hb' he p hp hev hs,
   fun _ hd A h r b e hr hb hb' he q hq hs m => RadiusProof.confidence hd A h r b e hr hb hb' he q hq hs m⟩

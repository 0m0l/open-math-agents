import OMAReductions.R_mo_438764_R1

/-!
# A single row collectively pins each finite harmonic prefix

Put disk i on a horizontal floor, beside disk i+1. The horizontal step is
twice the square root of the product of their radii, hence the chord slopes
are negative and strictly increase. For a feasible velocity (uᵢ,wᵢ) the
floor gives wᵢ ≥ 0, and a slope-corrected horizontal velocity must increase
unless wᵢ = 0. An oblique stop on the first disk and a vertical stop on the
last prevent any increase. This proves first-order rigidity with the outward
window needed for the independent infinite tail.

The finite companion question is https://math.stackexchange.com/questions/4618607.
The width of these frames is unbounded as the prefix grows; this is not a
proof that a single compact frame holds the full infinite family.
-/
namespace HarmonicPrefix
open OMA.S_mo_438764
open scoped InnerProductSpace
private def pt (x y : ℝ) : Plane := !₂[x,y]
private lemma dotXY (p q : Plane) : ⟪p,q⟫_ℝ = p 0*q 0+p 1*q 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
private lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl
private lemma coord_sq (p : Plane) : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
private lemma ptsq (x y a b : ℝ) : dist (pt x y) (pt a b)^2 = (x-a)^2+(y-b)^2 := by
  rw [dist_eq_norm,coord_sq]; rfl
private lemma radpos (i : ℕ) : 0 < radius i := by unfold radius; positivity
private lemma radzero : radius 0 = 1 := by norm_num [radius]
private lemma raddec : StrictAnti radius := by
  intro i j hij
  unfold radius
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
private lemma raddiff (i : ℕ) : radius (i+1)-radius i = -(radius i*radius (i+1)) := by
  unfold radius
  push_cast
  field_simp
  ring
private noncomputable def Dx (i : ℕ) : ℝ := 2*Real.sqrt (radius i*radius (i+1))
private lemma dx_pos (i : ℕ) : 0 < Dx i := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (radpos _) (radpos _)))
private lemma dx_sq (i : ℕ) : (Dx i)^2 = 4*radius i*radius (i+1) := by
  rw [Dx,mul_pow,Real.sq_sqrt (mul_nonneg (radpos _).le (radpos _).le)]; ring
private lemma dx_dec : StrictAnti Dx := by
  intro i j hij
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ) < 2)
  exact Real.sqrt_lt_sqrt (mul_nonneg (radpos _).le (radpos _).le)
    (mul_lt_mul (raddec hij) (raddec (Nat.add_lt_add_right hij 1)).le (radpos _) (radpos _).le)
private noncomputable def absc : ℕ → ℝ
  | 0 => 0
  | i+1 => absc i+Dx i
private lemma absc_mono : Monotone absc := monotone_nat_of_le_succ (fun i => by
  change absc i ≤ absc i+Dx i; linarith [dx_pos i])
private lemma xmax_mono : Monotone (fun i => absc i+radius i) := by
  apply monotone_nat_of_le_succ
  intro i
  have hr₁ := raddec.antitone (Nat.zero_le i)
  have hr₂ := raddec.antitone (Nat.zero_le (i+1))
  rw [radzero] at hr₁ hr₂
  have hD : Dx i ≤ 2 := by
    nlinarith only [dx_sq i,dx_pos i,(mul_le_mul hr₁ hr₂ (radpos _).le zero_le_one)]
  change absc i+radius i ≤ absc i+Dx i+radius (i+1)
  nlinarith only [raddiff i,dx_sq i,mul_nonneg (dx_pos i).le (sub_nonneg.mpr hD)]
private noncomputable def rc (i : ℕ) := pt (absc i) (radius i-1)
private lemma rc_sep' {i j : ℕ} (hij : i < j) : radius i+radius j ≤ dist (rc i) (rc j) := by
  have h := absc_mono (Nat.succ_le_of_lt hij)
  change absc i+Dx i ≤ absc j at h
  have hsq : (Dx i)^2 ≤ (absc j-absc i)^2 := by nlinarith only [h,dx_pos i,sq_nonneg (absc j-absc i-Dx i),mul_nonneg (dx_pos i).le (show 0 ≤ absc j-absc i-Dx i by linarith)]
  have hr := raddec.antitone (Nat.succ_le_of_lt hij)
  have hdist := ptsq (absc i) (radius i-1) (absc j) (radius j-1)
  change dist (rc i) (rc j)^2 = _ at hdist
  nlinarith only [hsq,dx_sq i,mul_le_mul_of_nonneg_left hr (radpos i).le,hdist,(dist_nonneg : 0 ≤ dist (rc i) (rc j)),radpos i,radpos j]
private lemma rc_sep {i j : ℕ} (hij : i ≠ j) : radius i+radius j ≤ dist (rc i) (rc j) := by
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · exact rc_sep' h
  · simpa [add_comm,dist_comm] using rc_sep' h
private lemma rc_touch (i : ℕ) : dist (rc i) (rc (i+1)) = radius i+radius (i+1) := by
  have hd := ptsq (absc i) (radius i-1) (absc (i+1)) (radius (i+1)-1)
  change dist (rc i) (rc (i+1))^2 = (absc i-(absc i+Dx i))^2+_ at hd
  nlinarith only [hd,dx_sq i,radpos i,radpos (i+1),(dist_nonneg : 0 ≤ dist (rc i) (rc (i+1)))]
private noncomputable def prev : ℕ → ℝ
  | 0 => -1/2
  | i+1 => -Dx i/4
private lemma pneg (i : ℕ) : prev i < 0 := by
  cases i with
  | zero => norm_num [prev]
  | succ i => change -Dx i/4 < 0; linarith [dx_pos i]
private lemma pmono : StrictMono prev := by
  apply strictMono_nat_of_lt_succ; intro i
  cases i with
  | zero =>
    change -(1:ℝ)/2 < -Dx 0/4
    have h := dx_sq 0
    norm_num [radius] at h
    nlinarith only [h,dx_pos 0]
  | succ i =>
    change -Dx i/4 < -Dx (i+1)/4
    linarith [dx_dec (Nat.lt_succ_self i)]
private lemma Xpos (i : ℕ) : 0 ≤ absc i := absc_mono (Nat.zero_le i)
private lemma rcone : rc 0 = 0 := by
  ext j; fin_cases j <;> norm_num [rc,absc,pt,radius]
private lemma smallR (i : ℕ) : radius i ≤ 1 := by simpa [radzero] using raddec.antitone (Nat.zero_le i)
private lemma pt_unit {x y : ℝ} (h : x^2+y^2 = 1) : ‖pt x y‖=1 := by
  have hh := coord_sq (pt x y)
  rw [pt0,pt1,h] at hh
  nlinarith [norm_nonneg (pt x y)]
private lemma leftBound (i : ℕ) (w : Plane) (hw : ‖w‖=1) (hx : w 0 ≤ 0) :
    ⟪w,rc i⟫_ℝ+radius i ≤ 1 := by
  have h := coord_sq w; rw [hw] at h
  have hy : -1 ≤ w 1 := by nlinarith [sq_nonneg (w 0)]
  have h1 := mul_nonpos_of_nonpos_of_nonneg hx (Xpos i)
  have h2 := mul_le_mul_of_nonpos_right hy (sub_nonpos.mpr (smallR i))
  rw [dotXY]; change w 0*absc i+w 1*(radius i-1)+radius i ≤ 1
  linarith
private lemma scalar_row (L : ℕ) (u w s : ℕ → ℝ)
    (hmono : StrictMono s) (hneg : ∀ i, s i < 0) (hy : ∀ i ≤ L, 0 ≤ w i)
    (hleft : 0 ≤ u 0+s 0*w 0) (hright : u L ≤ 0)
    (hcontact : ∀ i < L, 0 ≤ u (i+1)-u i+s (i+1)*(w (i+1)-w i)) :
    ∀ i ≤ L, u i = 0 ∧ w i = 0 := by
  let f (i : ℕ) := u i+s i*w i
  have hstep (i : ℕ) (hi : i < L) : f i+(s (i+1)-s i)*w i ≤ f (i+1) := by
    unfold f; linarith [hcontact i hi]
  have hle (i : ℕ) (hi : i < L) : f i ≤ f (i+1) := by
    linarith [hstep i hi,mul_nonneg (sub_nonneg.mpr (hmono (Nat.lt_succ_self i)).le) (hy i hi.le)]
  have mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) : f i ≤ f j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hle j (by omega))
  have hz (i : ℕ) (hi : i ≤ L) : f i = 0 := by
    have last : f L ≤ 0 := by
      unfold f; linarith [mul_nonpos_of_nonpos_of_nonneg (hneg L).le (hy L le_rfl)]
    exact le_antisymm ((mono hi le_rfl).trans last) (hleft.trans (mono (Nat.zero_le i) hi))
  intro i hi
  have zeroY : w i = 0 := by
    apply le_antisymm _ (hy i hi)
    by_contra! h
    rcases hi.eq_or_lt with rfl|hil
    · have hlast := hz i le_rfl
      unfold f at hlast
      linarith [mul_neg_of_neg_of_pos (hneg i) h]
    · have hinc := hstep i hil
      rw [hz i hi,hz _ hil] at hinc
      linarith [mul_pos (sub_pos.mpr (hmono (Nat.lt_succ_self i))) h]
  have hzero := hz i hi
  unfold f at hzero
  simpa [zeroY] using And.intro hzero zeroY
private theorem row_prefix : OMA.R_mo_438764_R1.H1 := by
  classical
  intro M
  let L := M+1
  let west := pt (-1) 0
  let floor := pt 0 (-1)
  let left := pt (-4/5) (3/5)
  let east := pt 1 0
  let b (w : Plane) : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (L+1) => ⟪w,rc i.val⟫_ℝ+radius i.val)
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (L+1) => ‖rc i.val‖+radius i.val)
  have ge' (i : Fin (L+1)) (w : Plane) : ⟪w,rc i.val⟫_ℝ+radius i.val ≤ b w :=
    Finset.le_sup' (fun j : Fin (L+1) => ⟪w,rc j.val⟫_ℝ+radius j.val) (Finset.mem_univ i)
  have top (w : Plane) (T : ℝ) (h : ∀ i : Fin (L+1), ⟪w,rc i.val⟫_ℝ+radius i.val ≤ T) :
      b w ≤ T := by
    unfold b; rw [Finset.sup'_le_iff]; exact fun i _ => h i
  have nw : ‖west‖=1 := pt_unit (by norm_num)
  have nf : ‖floor‖=1 := pt_unit (by norm_num)
  have nl : ‖left‖=1 := pt_unit (by norm_num)
  have ne : ‖east‖=1 := pt_unit (by norm_num)
  have floor_eq (i : Fin (L+1)) : ⟪floor,rc i.val⟫_ℝ+radius i.val = 1 := by
    rw [dotXY]; change 0*absc i + (-1)*(radius i-1)+radius i = 1; ring
  have bf : b floor = 1 := le_antisymm (top _ _ (fun i => (floor_eq i).le))
    (by simpa only [floor_eq] using ge' 0 floor)
  have bl : b left = 1 := le_antisymm (top _ _ (fun i => leftBound _ _ nl (by norm_num [left,pt])))
    (by simpa [rcone,radzero] using ge' 0 left)
  let last : Fin (L+1) := ⟨L,Nat.lt_succ_self L⟩
  have east_eq (i : Fin (L+1)) : ⟪east,rc i.val⟫_ℝ+radius i.val = absc i+radius i := by
    rw [dotXY]; change 1*absc i + 0*(radius i-1)+radius i = absc i+radius i; ring
  have be : b east = absc L+radius L := le_antisymm
    (top _ _ (fun i => (east_eq i).le.trans (xmax_mono (Nat.le_of_lt_succ i.isLt))))
    (by have hg := ge' last east; rw [east_eq last] at hg; exact hg)
  refine ⟨L+1,by omega,by omega,rc,west,b,R,rcone,nw,?_,?_,?_,?_,?_,?_⟩
  · intro i hi; exact Finset.le_sup' (fun j : Fin (L+1) => ‖rc j.val‖+radius j.val) (Finset.mem_univ (⟨i,hi⟩ : Fin (L+1)))
  · intro i hi w hw; exact ge' ⟨i,hi⟩ w
  · intro i hi w hw hnear
    apply leftBound i w hw
    rw [dotXY] at hnear; change (9:ℝ)/10 < -1*w 0+0*w 1 at hnear; linarith
  · intro i hi hiz
    have hh := raddec.antitone (show 1 ≤ i by omega)
    have rr : radius 1 = 1/2 := by norm_num [radius]
    rw [rr] at hh
    rw [dotXY]; change -1*absc i+0*(radius i-1)+radius i ≤ 3/4
    linarith [Xpos i]
  · intro i hi j hj hne; exact rc_sep hne
  · intro v hv
    by_contra nodir
    have hwall (i : Fin (L+1)) (w : Plane) (hw : ‖w‖=1) (hd : ⟪west,w⟫_ℝ ≤ (9:ℝ)/10)
        (he : ⟪w,rc i.val⟫_ℝ+radius i.val = b w) : ⟪w,v i⟫_ℝ ≤ 0 :=
      le_of_not_gt (fun h => nodir (Or.inr ⟨i,w,hw,hd,he,h⟩))
    let V (i : ℕ) : Plane := if h : i < L+1 then v ⟨i,h⟩ else 0
    have val (i : Fin (L+1)) : V i.val = v i := dif_pos i.isLt
    have hy (i : ℕ) (hi : i ≤ L) : 0 ≤ V i 1 := by
      let z : Fin (L+1) := ⟨i,by omega⟩
      have h := hwall z floor nf (by norm_num [dotXY,west,floor,pt]) ((floor_eq z).trans bf.symm)
      rw [←val z,dotXY] at h
      change 0*V i 0 + -1*V i 1 ≤ 0 at h
      linarith
    have hleft : 0 ≤ V 0 0+prev 0*V 0 1 := by
      have h := hwall 0 left nl (by norm_num [dotXY,west,left,pt]) (by simp [rcone,radzero,bl])
      rw [←val (0 : Fin (L+1)),dotXY] at h
      change (-4/5:ℝ)*V 0 0+(3/5)*V 0 1 ≤ 0 at h
      change 0 ≤ V 0 0+(-1/2)*V 0 1
      linarith [hy 0 (Nat.zero_le _)]
    have hright : V L 0 ≤ 0 := by
      have h := hwall last east ne (by norm_num [dotXY,west,east,pt]) ((east_eq last).trans be.symm)
      rw [←val last,dotXY] at h
      change 1*V L 0+0*V L 1 ≤ 0 at h
      simpa using h
    have hc (i : ℕ) (hi : i < L) :
        0 ≤ V (i+1) 0-V i 0+prev (i+1)*(V (i+1) 1-V i 1) := by
      let I : Fin (L+1) := ⟨i,by omega⟩
      let J : Fin (L+1) := ⟨i+1,by omega⟩
      have he : 0 ≤ ⟪rc i-rc (i+1),v I-v J⟫_ℝ := le_of_not_gt fun h =>
        nodir (Or.inl ⟨I,J,by change i ≠ i+1; omega,rc_touch i,h⟩)
      rw [←val I,←val J,dotXY] at he
      change 0 ≤ (absc i-(absc i+Dx i))*(V i 0-V (i+1) 0)+
        ((radius i-1)-(radius (i+1)-1))*(V i 1-V (i+1) 1) at he
      have hr : radius i-radius (i+1) = (Dx i)^2/4 := by nlinarith [raddiff i,dx_sq i]
      have he' : (radius i-1)-(radius (i+1)-1) = (Dx i)^2/4 := by linarith
      rw [he'] at he
      apply nonneg_of_mul_nonneg_right (a := Dx i) _ (dx_pos i)
      change 0 ≤ Dx i*(V (i+1) 0-V i 0+(-Dx i/4)*(V (i+1) 1-V i 1))
      linarith only [he]
    have hz := scalar_row L (fun i => V i 0) (fun i => V i 1) prev pmono pneg hy hleft hright hc
    have hv0 : v = 0 := by
      funext i; ext j
      have hh := hz i.val (Nat.le_of_lt_succ i.isLt)
      rw [val] at hh
      fin_cases j
      · exact hh.1
      · exact hh.2
    simp [hv0] at hv


end HarmonicPrefix

theorem OMA.solution : OMA.R_mo_438764_R1.H1 := HarmonicPrefix.row_prefix

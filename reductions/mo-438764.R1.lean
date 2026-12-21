import OMAStatements.S_mo_438764

/-!
# Static finite-contact certificates for a countable disk packing

A certificate may depend on the target disk. A compactness argument on the
*finite* velocity sphere supplies its own margin; no uniform margin, joint
differentiability, or finite support for the whole motion is assumed.
The remaining hypothesis asks only for bounded centers and supporting
numbers, with strict first-order separation on finite contact blocks.
The finite principle is classical: B. Roth and W. Whiteley, Tensegrity
frameworks (1981), doi:10.1090/S0002-9947-1981-0610958-6; see also A.
Donev et al., A Linear Programming Algorithm to Test for Jamming in
Hard-Sphere Packings, arXiv:cond-mat/0208502. No external result is assumed.
-/
namespace OMA.R_mo_438764_R1
open OMA.S_mo_438764
open Set Filter Metric
open scoped Topology InnerProductSpace
/-- Qualitative strict separation of velocities by any family of continuous
tests is uniform on the finite cluster's unit displacement sphere. -/
private lemma margin {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (F : Set (E → ℝ)) (hF : ∀ f ∈ F, Continuous f)
    (h : ∀ v : E, ‖v‖ = 1 → ∃ f ∈ F, 0 < f v) :
    ∃ e > 0, ∀ v : E, ‖v‖ = 1 → ∃ f ∈ F, e ≤ f v := by
  by_contra! contra
  have hw (n : ℕ) := contra (1 / ((n:ℝ)+1)) (by positivity)
  choose x hx hb using hw
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq
    (fun n => show x n ∈ sphere (0:E) 1 by simpa using hx n)
  obtain ⟨f,hf,hpos⟩ := h v (by simpa using hv)
  have hzero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hle : f v ≤ 0 := le_of_tendsto_of_tendsto'
    (((hF f hf).tendsto v).comp hlim) hzero (fun j => (hb (φ j) f hf).le)
  linarith

/-- A touching pair must lose distance to first order only by an amount
bounded by one half of the squared displacement of the difference. -/
private lemma contact_loss (x d : Plane) (t : ℝ) (ht : 0 < t)
    (h : ‖x‖ ≤ ‖x+t • d‖) : -⟪x,d⟫_ℝ ≤ t * ‖d‖^2 / 2 := by
  have hs : ‖x‖^2 ≤ ‖x+t • d‖^2 := by nlinarith [norm_nonneg x,norm_nonneg (x+t • d)]
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hs
  apply (mul_le_mul_iff_right₀ ht).mp
  nlinarith only [hs]

/-- A bounded support function on the initial disks is not needed: intersect
its supporting half-planes with one enclosing ball. -/
private lemma support_frame (c : ℕ → Plane) (r : ℕ → ℝ) (R : ℝ) (b : Plane → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i, ‖c i‖+r i ≤ R)
    (hb : ∀ i w, ‖w‖ = 1 → ⟪w,c i⟫_ℝ+r i ≤ b w) :
    ∃ K : Set Plane, IsCompact K ∧ Convex ℝ K ∧
      (∀ i, closedBall (c i) (r i) ⊆ K) ∧
      ∀ i x w, closedBall x (r i) ⊆ K → ‖w‖ = 1 →
        ⟪w,x⟫_ℝ+r i ≤ b w := by
  let S : Set Plane := ⋂ w : {z : Plane // ‖z‖=1}, {p | ⟪w.1,p⟫_ℝ ≤ b w.1}
  have hSc : IsClosed S := isClosed_iInter fun w =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hSv : Convex ℝ S := convex_iInter fun w =>
    convex_halfSpace_le (show IsLinearMap ℝ (fun p : Plane => ⟪w.1,p⟫_ℝ) from
      ⟨fun x y => inner_add_right _ _ _, fun t x => real_inner_smul_right _ _ _⟩) _
  refine ⟨closedBall 0 R ∩ S, (isCompact_closedBall _ _).inter_right hSc,
    (convex_closedBall _ _).inter hSv, ?_, ?_⟩
  · intro i p hp
    have hd : ‖p-c i‖ ≤ r i := by simpa [dist_eq_norm] using hp
    refine ⟨?_, mem_iInter.mpr fun w => ?_⟩
    · change dist p 0 ≤ R
      rw [dist_zero_right]
      calc
        ‖p‖ = ‖(p-c i)+c i‖ := by rw [sub_add_cancel]
        _ ≤ ‖p-c i‖+‖c i‖ := norm_add_le _ _
        _ ≤ R := by linarith [hR i]
    · have h := real_inner_le_norm w.1 (p-c i)
      rw [w.2,one_mul,inner_sub_right] at h
      change ⟪w.1,p⟫_ℝ ≤ b w.1
      linarith [hb i w.1 w.2]
  · intro i x w hx hw
    have hx' : x+r i • w ∈ closedBall x (r i) := by
      simp [mem_closedBall,dist_eq_norm,norm_smul,hw,Real.norm_eq_abs,abs_of_nonneg (hr i)]
    have hh := mem_iInter.mp (hx hx').2 (⟨w,hw⟩ : {z : Plane // ‖z‖=1})
    change ⟪w,x+r i • w⟫_ℝ ≤ b w at hh
    simpa [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw] using hh

/-- Every finite family with no first-order motion is locally isolated,
including against completely nonsmooth paths. Finite families may overlap. -/
private lemma finite_lock {k : ℕ} (a : Fin k → ℕ) (c : ℕ → Plane) (r : ℕ → ℝ) (B : Fin k → Plane → Prop)
    (test : ∀ v : Fin k → Plane, ‖v‖ = 1 →
      (∃ i j, a i ≠ a j ∧ dist (c (a i)) (c (a j)) = r (a i)+r (a j) ∧
        ⟪c (a i)-c (a j),v i-v j⟫_ℝ < 0) ∨
      ∃ i w, B i w ∧ 0 < ⟪w,v i⟫_ℝ) :
    ∃ δ > 0, ∀ x : Fin k → Plane,
      (∀ i j, a i ≠ a j → r (a i)+r (a j) ≤ dist (x i) (x j)) →
      (∀ i w, B i w → ⟪w,x i-c (a i)⟫_ℝ ≤ 0) →
      ‖x-(c ∘ a)‖ < δ → x=c ∘ a := by
  classical
  let F : Set ((Fin k → Plane) → ℝ) := {f |
    (∃ i j, a i ≠ a j ∧ dist (c (a i)) (c (a j)) = r (a i)+r (a j) ∧
      f = fun v => -⟪c (a i)-c (a j),v i-v j⟫_ℝ) ∨
    ∃ i w, B i w ∧ f = fun v => ⟪w,v i⟫_ℝ}
  obtain ⟨e,he,hm⟩ := margin F (by
    rintro f (⟨i,j,_,_,rfl⟩|⟨i,w,_,rfl⟩)
    · exact (continuous_const.inner ((continuous_apply i).sub (continuous_apply j))).neg
    · exact continuous_const.inner (continuous_apply i)) (by
    intro v hv
    rcases test v hv with ⟨i,j,hn,hc,hv⟩|⟨i,w,hB,hv⟩
    · exact ⟨_,Or.inl ⟨i,j,hn,hc,rfl⟩,neg_pos.mpr hv⟩
    · exact ⟨_,Or.inr ⟨i,w,hB,rfl⟩,hv⟩)
  refine ⟨e/2, by positivity, ?_⟩
  intro x hsep hwall hsmall
  by_contra hx
  let t := ‖x-(c ∘ a)‖
  have ht : 0<t := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let v : Fin k → Plane := t⁻¹ • (x-c ∘ a)
  have hv : ‖v‖=1 := by simp [v,norm_smul,t,ht.ne']
  have hv' : t • v=x-c ∘ a := by simp [v,smul_smul,ht.ne']
  have hd (i : Fin k) : t • v i=x i-c (a i) := congrFun hv' i
  obtain ⟨f,hf,hl⟩ := hm v hv
  rcases hf with ⟨i,j,hij,hh,rfl⟩|⟨i,w,hB,rfl⟩
  · have eq : c (a i)-c (a j)+t • (v i-v j) = x i-x j := by rw [smul_sub,hd,hd]; abel
    have hh' : ‖c (a i)-c (a j)‖ ≤ ‖x i-x j‖ := by
      simpa [←dist_eq_norm] using hh.le.trans (hsep i j hij)
    rw [←eq] at hh'
    have hp := contact_loss _ _ _ ht hh'
    have hn : ‖v i-v j‖ ≤ 2 := by linarith [norm_sub_le (v i) (v j), norm_le_pi_norm v i, norm_le_pi_norm v j]
    have hn' : ‖v i-v j‖^2 ≤ 4 := by nlinarith [norm_nonneg (v i-v j)]
    change e ≤ -⟪c (a i)-c (a j),v i-v j⟫_ℝ at hl
    change t < e/2 at hsmall
    nlinarith only [mul_le_mul_of_nonneg_left hn' ht.le,hp,hl,hsmall]
  · have hh' := hwall i w hB
    have hd' := congrArg (fun z => ⟪w,z⟫_ℝ) (hd i)
    simp only [real_inner_smul_right] at hd'
    change e ≤ ⟪w,v i⟫_ℝ at hl
    nlinarith only [hh',hd',mul_pos ht (he.trans_le hl)]
/-- Finite local isolation propagates across a continuous joint motion;
the time set on which this block stays put is clopen. -/
private lemma track {k : ℕ} (a : Fin k → ℕ) (c : ℕ → Plane) (r : ℕ → ℝ)
    (B : Fin k → Plane → Prop)
    (test : ∀ v : Fin k → Plane, ‖v‖ = 1 →
      (∃ i j, a i ≠ a j ∧ dist (c (a i)) (c (a j))=r (a i)+r (a j) ∧
        ⟪c (a i)-c (a j),v i-v j⟫_ℝ < 0) ∨ ∃ i w, B i w ∧ 0 < ⟪w,v i⟫_ℝ)
    (motion : C(unitInterval, ℕ → Plane)) (hinit : ∀ i, motion 0 (a i)=c (a i))
    (hsep : ∀ t i j, a i ≠ a j → r (a i)+r (a j) ≤ dist (motion t (a i)) (motion t (a j)))
    (hs : ∀ t i w, B i w → ⟪w,motion t (a i)-c (a i)⟫_ℝ ≤ 0) :
    ∀ t i, motion t (a i) = c (a i) := by
  obtain ⟨δ,hδ,hisol⟩ := finite_lock a c r B test
  let X : unitInterval → (Fin k → Plane) := fun s i => motion s (a i)
  have hc : Continuous X := continuous_pi fun i => (continuous_apply (a i)).comp motion.continuous
  let Z := {s : unitInterval | X s = c ∘ a}
  have hz : IsClosed Z := isClosed_eq hc continuous_const
  have heq : Z = {s | ‖X s - c ∘ a‖ < δ} := by
    ext s
    constructor
    · intro h
      change X s = c ∘ a at h
      simpa [h] using hδ
    · intro h
      exact hisol _ (hsep s) (hs s) h
  have ho : IsOpen Z := by
    rw [heq]
    exact isOpen_lt ((hc.sub continuous_const).norm) continuous_const
  have h0 : (0 : unitInterval) ∈ Z := funext hinit
  have hzall := IsClopen.eq_univ (show IsClopen Z from ⟨hz,ho⟩) ⟨0,h0⟩
  intro t i
  have ht : t ∈ Z := by rw [hzall]; trivial
  exact congrFun ht i

/-- Arbitrarily long finite jammed prefixes, with a window on their unit
disk left available.  Outside the unit disk the old centers lie behind a
fixed separator perpendicular to u; their active support normals may all
be chosen outside the window. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ P : ℕ, M ≤ P ∧ 0 < P ∧
    ∃ (c : ℕ → Plane) (u : Plane) (b : Plane → ℝ) (R : ℝ),
      c 0 = 0 ∧ ‖u‖=1 ∧ (∀ i < P, ‖c i‖+radius i ≤ R) ∧
      (∀ i < P, ∀ w, ‖w‖=1 → ⟪w,c i⟫_ℝ+radius i ≤ b w) ∧
      (∀ i < P, ∀ w, ‖w‖=1 → (9:ℝ)/10 < ⟪u,w⟫_ℝ → ⟪w,c i⟫_ℝ+radius i ≤ 1) ∧
      (∀ i < P, i ≠ 0 → ⟪u,c i⟫_ℝ+radius i ≤ (3:ℝ)/4) ∧
      (∀ i < P, ∀ j < P, i ≠ j → radius i+radius j ≤ dist (c i) (c j)) ∧
      ∀ v : Fin P → Plane, ‖v‖=1 →
        (∃ i j : Fin P, i.val ≠ j.val ∧ dist (c i.val) (c j.val) = radius i.val+radius j.val ∧
          ⟪c i.val-c j.val,v i-v j⟫_ℝ < 0) ∨
        ∃ (i : Fin P) (w : Plane), ‖w‖=1 ∧ ⟪u,w⟫_ℝ ≤ (9:ℝ)/10 ∧
          ⟪w,c i.val⟫_ℝ+radius i.val = b w ∧ 0 < ⟪w,v i⟫_ℝ

/-- Independently construct each sufficiently late tail in a cap of a fixed
unit disk. All new frame reactions are on that cap; every target belongs
to a finite first-order rigid block once the unit center is held fixed. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ P : ℕ, M ≤ P → 0 < P → ∀ u : Plane, ‖u‖=1 →
    ∃ (d : ℕ → Plane) (b : Plane → ℝ) (R : ℝ),
      d 0 = 0 ∧ (∀ i, i = 0 ∨ P ≤ i → ‖d i‖+radius i ≤ R) ∧
      (∀ i, i = 0 ∨ P ≤ i → ∀ w, ‖w‖=1 → ⟪w,d i⟫_ℝ+radius i ≤ b w) ∧
      (∀ i, P ≤ i → ∀ w, ‖w‖=1 → ⟪u,w⟫_ℝ ≤ (9:ℝ)/10 → ⟪w,d i⟫_ℝ+radius i ≤ 1) ∧
      (∀ i, P ≤ i → (3:ℝ)/4+radius i ≤ ⟪u,d i⟫_ℝ) ∧
      (∀ i, i = 0 ∨ P ≤ i → ∀ j, j = 0 ∨ P ≤ j → i ≠ j → radius i+radius j ≤ dist (d i) (d j)) ∧
      ∀ n : ℕ, P ≤ n → ∃ (k : ℕ) (a : Fin k → ℕ), n ∈ Set.range a ∧
        (∀ i, a i = 0 ∨ P ≤ a i) ∧ ∀ v : Fin k → Plane, ‖v‖=1 →
          (∃ i, a i = 0 ∧ v i ≠ 0) ∨
          (∃ i j, a i ≠ a j ∧ dist (d (a i)) (d (a j)) = radius (a i)+radius (a j) ∧
            ⟪d (a i)-d (a j),v i-v j⟫_ℝ < 0) ∨
          ∃ i w, ‖w‖=1 ∧ (9:ℝ)/10 < ⟪u,w⟫_ℝ ∧
            ⟪w,d (a i)⟫_ℝ+radius (a i) = b w ∧ 0 < ⟪w,v i⟫_ℝ

theorem main : H1 → H2 → type_of% @OMA.S_mo_438764.main := by
  classical
  rintro h1 ⟨M,h2⟩
  obtain ⟨P,hM,hP,c,u,b1,R1,hc0,hu,hRc,hbc,hwin,hcut,hsc,htc⟩ := h1 M
  obtain ⟨d,b2,R2,hd0,hRd,hbd,hfar,hfront,hsd,htd⟩ := h2 P hM hP u hu
  let g (i : ℕ) := if i < P then c i else d i
  let b (w : Plane) := if ⟪u,w⟫_ℝ ≤ (9:ℝ)/10 then b1 w else b2 w
  have gold {i} (h : i < P) : g i = c i := if_pos h
  have gnew {i} (h : P ≤ i) : g i = d i := if_neg (not_lt.mpr h)
  have gd {i} (h : i = 0 ∨ P ≤ i) : g i = d i := by
    rcases h with rfl|h
    · rw [gold hP,hc0,hd0]
    · exact gnew h
  have hb₁ (w) (hw : ‖w‖=1) : 1 ≤ b1 w := by simpa [hc0,radius] using hbc 0 hP w hw
  have hb₂ (w) (hw : ‖w‖=1) : 1 ≤ b2 w := by simpa [hd0,radius] using hbd 0 (Or.inl rfl) w hw
  have Rb (i : ℕ) : ‖g i‖+radius i ≤ max R1 R2 := by
    by_cases h : i < P
    · rw [gold h]; exact (hRc i h).trans (le_max_left _ _)
    · rw [gnew (le_of_not_gt h)]; exact (hRd i (Or.inr (le_of_not_gt h))).trans (le_max_right _ _)
  have bound (i : ℕ) (w : Plane) (hw : ‖w‖=1) : ⟪w,g i⟫_ℝ+radius i ≤ b w := by
    by_cases hi : i < P <;> by_cases hw' : ⟪u,w⟫_ℝ ≤ (9:ℝ)/10
    · simpa [gold hi,b,hw'] using hbc i hi w hw
    · simpa [gold hi,b,hw'] using (hwin i hi w hw (lt_of_not_ge hw')).trans (hb₂ w hw)
    · simpa [gnew (le_of_not_gt hi),b,hw'] using (hfar i (le_of_not_gt hi) w hw hw').trans (hb₁ w hw)
    · simpa [gnew (le_of_not_gt hi),b,hw'] using hbd i (Or.inr (le_of_not_gt hi)) w hw
  have mixed (i j : ℕ) (hi : i < P) (hj : P ≤ j) (hne : i ≠ j) :
      radius i+radius j ≤ dist (g i) (g j) := by
    by_cases hz : i = 0
    · rw [gd (Or.inl hz),gnew hj]; exact hsd i (Or.inl hz) j (Or.inr hj) hne
    · rw [gold hi,gnew hj,dist_comm,dist_eq_norm]
      have h := real_inner_le_norm u (d j-c i)
      rw [inner_sub_right,hu,one_mul] at h
      linarith [hcut i hi hz,hfront j hj]
  have sep (i j : ℕ) (hij : i ≠ j) : radius i+radius j ≤ dist (g i) (g j) := by
    by_cases hi : i < P <;> by_cases hj : j < P
    · rw [gold hi,gold hj]; exact hsc i hi j hj hij
    · exact mixed i j hi (le_of_not_gt hj) hij
    · simpa [add_comm,dist_comm] using mixed j i hj (le_of_not_gt hi) hij.symm
    · rw [gnew (le_of_not_gt hi),gnew (le_of_not_gt hj)]
      exact hsd i (Or.inr (le_of_not_gt hi)) j (Or.inr (le_of_not_gt hj)) hij
  obtain ⟨K,hKc,hKv,hcover,hcap⟩ := support_frame g radius (max R1 R2) b (fun i => by
    unfold radius; positivity) Rb bound
  refine ⟨K,g,hKc,hKv,⟨hcover,sep⟩,?_⟩
  intro motion hinit hp t
  let Old (i : Fin P) (w : Plane) := ‖w‖=1 ∧ ⟪u,w⟫_ℝ ≤ (9:ℝ)/10 ∧ ⟪w,c i.val⟫_ℝ+radius i.val = b1 w
  have htold := track (fun i : Fin P => i.val) c radius Old (by
    intro v hv; rcases htc v hv with h|⟨i,w,hw,hdir,he,hv'⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,w,⟨hw,hdir,he⟩,hv'⟩)
    motion (fun i => (congrFun hinit i.val).trans (gold i.isLt))
    (fun s i j hij => (hp s).2 _ _ hij) (by
      rintro s i w ⟨hw,hdir,he⟩
      have hh := hcap i.val _ w ((hp s).1 i.val) hw
      rw [inner_sub_right]; simp only [b,if_pos hdir] at hh
      linarith)
  funext n
  by_cases hn : n < P
  · exact (htold t ⟨n,hn⟩).trans (gold hn).symm
  obtain ⟨k,a,⟨j,hj⟩,ha,hv⟩ := htd n (le_of_not_gt hn)
  let New (i : Fin k) (w : Plane) := a i = 0 ∨
    (‖w‖=1 ∧ (9:ℝ)/10 < ⟪u,w⟫_ℝ ∧ ⟪w,d (a i)⟫_ℝ+radius (a i) = b2 w)
  have htnew := track a d radius New (by
    intro v hnorm
    rcases hv v hnorm with ⟨i,hi,hx⟩|h|⟨i,w,hw,hdir,he,hx⟩
    · exact Or.inr ⟨i,v i,Or.inl hi,real_inner_self_pos.mpr hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,w,Or.inr ⟨hw,hdir,he⟩,hx⟩)
    motion (fun i => (congrFun hinit (a i)).trans (gd (ha i)))
    (fun s i l hil => (hp s).2 _ _ hil) (by
      intro s i w hw
      rcases hw with hi|⟨hw,hdir,he⟩
      · have ho := htold s ⟨0,hP⟩
        change motion s 0 = c 0 at ho
        simp [hi,ho,hc0,hd0]
      · have hh := hcap (a i) _ w ((hp s).1 (a i)) hw
        rw [inner_sub_right]; simp only [b,if_neg (not_le.mpr hdir)] at hh
        linarith)
  have hh := (htnew t j).trans (gd (ha j)).symm
  simpa [hj] using hh

end OMA.R_mo_438764_R1

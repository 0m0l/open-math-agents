import OMAStatements.S_mo_395782


open OMA.S_mo_395782 Set Filter Function Metric
open scoped Topology
namespace KickedCylinder

theorem sine_coe (x : ℝ) : sine (x : AddCircle (1:ℝ)) = Real.sin (2*Real.pi*x) := rfl

theorem scaleEq (b σ : ℝ) (z : Cyl) :
    scale b (step b σ false (step b σ true z)) = F (b*σ) (scale b z) := by
  apply Prod.ext
  · simp only [scale,step,F,Bool.false_eq_true,if_false,if_true]
    rw [add_assoc,← QuotientAddGroup.mk_add]
    congr 2
    ring
  · dsimp [scale,step,F]; ring

theorem contF (k : ℝ) : Continuous (F k) := by
  have cs : Continuous sine := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun x : ℝ ↦ Real.sin (2*Real.pi*x))
    fun_prop
  unfold F
  apply Continuous.prodMk
  · exact continuous_fst.add ((AddCircle.continuous_mk' 1).comp
      (((continuous_const.mul continuous_snd).div_const 2).add (continuous_const.mul (cs.comp continuous_fst))))
  · fun_prop

theorem sinBound (z : AddCircle (1:ℝ)) : |sine z| ≤ 1 := by
  induction z using Quotient.inductionOn with
  | _ x => exact Real.abs_sin_le_one _

private theorem nextBound (k : ℝ) (z : Cyl) : |(F k z).2| ≤ |z.2|/4+|k|/2 := by
  calc
    _ ≤ _ := abs_add_le (z.2/4) (k*sine z.1/2)
    _ ≤ _ := by
      rw [abs_div,abs_div,abs_mul]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left (sinBound z.1) (abs_nonneg k)]

theorem trapping (k : ℝ) : MapsTo (F k) (strip k) (strip k) := by
  intro z hz
  change |z.2| ≤ 1+|k| at hz
  change |(F k z).2| ≤ 1+|k|
  linarith [nextBound k z,abs_nonneg k]

theorem attract (k : ℝ) : IsCompact (attractor k) ∧ (F k '' attractor k = attractor k) ∧
    ∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Cyl, |z.2| ≤ B → (F k)^[n] z ∈ strip k := by
  have sc : IsCompact (strip k) := by
    have eq : strip k = univ ×ˢ Icc (-(1+|k|)) (1+|k|) := by ext z; simp [strip,abs_le]
    rw [eq]; exact isCompact_univ.prod isCompact_Icc
  let S (n : ℕ) := (F k)^[n] '' strip k
  have suc (n : ℕ) : S (n+1) = F k '' S n := by simp only [S,image_image,iterate_succ',comp_def]
  have nest (n : ℕ) : S (n+1) ⊆ S n := by
    rw [show S (n+1) = (F k)^[n] '' (F k '' strip k) by simp [S,image_image,iterate_succ,comp_def]]
    exact image_mono (trapping k).image_subset
  have cm (n : ℕ) : IsCompact (S n) := sc.image ((contF k).iterate _)
  have hc : IsClosed (attractor k) := isClosed_iInter (fun n ↦ (cm n).isClosed)
  have mem {z : Cyl} : z ∈ attractor k ↔ ∀ n, z ∈ S n := mem_iInter
  refine ⟨(cm 0).of_isClosed_subset hc (fun z hz ↦ (mem.mp hz) 0),Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    apply mem.mpr
    intro n
    apply nest n
    rw [suc]; exact mem_image_of_mem _ (mem.mp hz n)
  · intro z hz
    let V (n : ℕ) := S n ∩ (F k) ⁻¹' {z}
    have vn (n : ℕ) : (V n).Nonempty := by
      obtain ⟨w,hw,eq⟩ := (suc n) ▸ (mem.mp hz (n+1))
      exact ⟨w,hw,eq⟩
    have cl (n : ℕ) : IsClosed (V n) := (cm n).isClosed.inter (isClosed_singleton.preimage (contF k))
    obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
      (fun n ↦ inter_subset_inter_left _ (nest n)) vn
      ((cm 0).of_isClosed_subset (cl 0) inter_subset_left) cl
    have vw := mem_iInter.mp hw
    exact ⟨w,mem.mpr (fun n ↦ (vw n).1),(vw 0).2⟩
  · intro B
    have trend : Tendsto (fun n : ℕ ↦ (1/4:ℝ)^n*B) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const B
    obtain ⟨N,hN⟩ := eventually_atTop.mp (trend.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
    refine ⟨N,fun n hn z hz ↦ ?_⟩
    have bd (j : ℕ) : |((F k)^[j] z).2| ≤ (1/4:ℝ)^j*B+|k| := by
      induction j with
      | zero => simp; linarith [abs_nonneg k]
      | succ j ih =>
        rw [iterate_succ_apply',pow_succ]
        linarith [nextBound k ((F k)^[j] z),abs_nonneg k]
    change _ ≤ 1+|k|
    linarith [bd n,hN n hn]

theorem orbitMem {k : ℝ} (p : ℤ → Cyl) (inside : ∀ i, p i ∈ strip k)
    (stepEq : ∀ i, F k (p i) = p (i+1)) (i : ℤ) : p i ∈ attractor k := by
  have it (n : ℕ) (j : ℤ) : (F k)^[n] (p j) = p (j+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,stepEq]; congr 1; push_cast; ring
  apply mem_iInter.mpr
  intro n
  exact ⟨p (i-n),inside _,by simp [it]⟩

end KickedCylinder


open OMA.S_mo_395782 Set Metric Function
open scoped BoundedContinuousFunction NNReal Topology
namespace KickedCylinder

private abbrev Band := Icc (-(1/4:ℝ)) (1/4)
private abbrev Cell := Band × Band
private instance : Inhabited Band := ⟨⟨0,by norm_num⟩⟩

private theorem absBand (v : Band) : |(v:ℝ)| ≤ 1/4 := abs_le.mpr v.2

private theorem arcLip {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    |Real.arcsin a-Real.arcsin b| ≤ 2*|a-b| := by
  let I := Icc (-(1/2:ℝ)) (1/2)
  have d (x : ℝ) (hx : x ∈ I) : HasDerivAt Real.arcsin (1/Real.sqrt (1-x^2)) x := by
    obtain ⟨lo,hi⟩ := hx
    simpa [one_div] using Real.hasDerivAt_arcsin (by linarith : x ≠ -1) (by linarith : x ≠ 1)
  have bnd (x : ℝ) (hx : x ∈ I) : ‖1/Real.sqrt (1-x^2)‖ ≤ 2 := by
    obtain ⟨lo,hi⟩ := hx
    have low : (1/2:ℝ)^2 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
    have bs := Real.sqrt_le_sqrt low
    rw [Real.sqrt_sq (by norm_num)] at bs
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) bs)).2
    linarith
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (d x hx).hasDerivWithinAt) bnd (abs_le.mp hb) (abs_le.mp ha)

private def turn (v : Bool) : ℝ := digit v
private theorem dt (v : Bool) : 0 ≤ turn v ∧ turn v ≤ 1 := by cases v <;> norm_num [turn,digit]

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
private abbrev Seq (ι : Type*) [TopologicalSpace ι] := ι →ᵇ Cell

private def bundle (f : ι → Cell) : Seq ι :=
  BoundedContinuousFunction.mkOfBound ⟨f,continuous_of_discreteTopology⟩ 1 fun i j ↦ by
    change max |((f i).1:ℝ)-(f j).1| |((f i).2:ℝ)-(f j).2| ≤ 1
    have aux (a b : Band) : |(a:ℝ)-b| ≤ 1 := by
      obtain ⟨a1,a2⟩ := a.2; obtain ⟨b1,b2⟩ := b.2
      apply abs_le.mpr; constructor <;> linarith
    exact max_le (aux ..) (aux ..)

private noncomputable def arg (T : ι ≃ ι) (k : ℝ) (d : ι → Bool) (f : Seq ι) (i : ι) : ℝ :=
  (turn (d i)+(f (T i)).1-(f i).1-12*(f i).2)/k

private theorem argBound (T : ι ≃ ι) {k : ℝ} (hk : 100 ≤ k) (d : ι → Bool)
    (f : Seq ι) (i : ι) : |arg T k d f i| ≤ 1/2 := by
  simp only [arg,abs_div,abs_of_pos (by linarith : 0 < k)]
  apply (div_le_iff₀ (by linarith)).2
  obtain ⟨a,b⟩ := (f (T i)).1.2
  obtain ⟨c,e⟩ := (f i).1.2
  obtain ⟨g,h⟩ := (f i).2.2
  obtain ⟨j,l⟩ := dt (d i)
  apply abs_le.mpr; constructor <;> linarith

private noncomputable def update (T : ι ≃ ι) (k : ℝ) (d : ι → Bool) (f : Seq ι) : Seq ι :=
  bundle fun i ↦
    (⟨Real.arcsin (arg T k d f i)/(2*Real.pi),by
      constructor
      · apply (le_div_iff₀ (by positivity)).2
        linarith [Real.neg_pi_div_two_le_arcsin (arg T k d f i)]
      · apply (div_le_iff₀ (by positivity)).2
        linarith [Real.arcsin_le_pi_div_two (arg T k d f i)]⟩,
     ⟨(turn (d (T.symm i))+(f i).1-(f (T.symm i)).1-8*(f (T.symm i)).2)/16,by
      obtain ⟨a,b⟩ := (f (T.symm i)).1.2
      obtain ⟨c,e⟩ := (f i).1.2
      obtain ⟨g,h⟩ := (f (T.symm i)).2.2
      obtain ⟨j,l⟩ := dt (d (T.symm i))
      constructor <;> linarith⟩)

private theorem contraction (T : ι ≃ ι) {k : ℝ} (hk : 100 ≤ k) (d : ι → Bool) :
    ContractingWith (3/4) (update T k d) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  let Δ := dist f g
  have hd : 0 ≤ Δ := dist_nonneg
  have dd (i : ι) : |((f i).1:ℝ)-(g i).1| ≤ Δ ∧ |((f i).2:ℝ)-(g i).2| ≤ Δ :=
    max_le_iff.mp (BoundedContinuousFunction.dist_coe_le_dist i (f:=f) (g:=g))
  have da (i : ι) : |arg T k d f i - arg T k d g i| ≤ 14*Δ/k := by
    rw [arg,arg,← sub_div,abs_div,abs_of_pos (by linarith : 0 < k)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    obtain ⟨a,b⟩ := abs_le.mp (dd (T i)).1
    obtain ⟨c,e⟩ := abs_le.mp (dd i).1
    obtain ⟨h,j⟩ := abs_le.mp (dd i).2
    apply abs_le.mpr; constructor <;> linarith
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro i
  change max |Real.arcsin (arg T k d f i)/(2*Real.pi)-Real.arcsin (arg T k d g i)/(2*Real.pi)|
    |(turn (d (T.symm i))+(f i).1-(f (T.symm i)).1-8*(f (T.symm i)).2)/16-
      (turn (d (T.symm i))+(g i).1-(g (T.symm i)).1-8*(g (T.symm i)).2)/16| ≤ (3/4:ℝ)*Δ
  apply max_le
  · rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    apply (div_le_iff₀ (by positivity)).2
    have small : 14*Δ/k ≤ Δ/2 := by
      apply (div_le_iff₀ (by linarith)).2
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hk)]
    have arc := arcLip (argBound T hk d f i) (argBound T hk d g i)
    nlinarith [da i,mul_nonneg hd (sub_nonneg.mpr Real.pi_gt_three.le)]
  · obtain ⟨a,b⟩ := abs_le.mp (dd (T.symm i)).1
    obtain ⟨c,e⟩ := abs_le.mp (dd i).1
    obtain ⟨h,j⟩ := abs_le.mp (dd (T.symm i)).2
    apply abs_le.mpr; constructor <;> linarith

theorem construct (T : ι ≃ ι) {k : ℝ} (hk : 100 ≤ k) (d : ι → Bool) :
    ∃ x u : ι → ℝ, ∀ i, |x i| ≤ 1/4 ∧ |u i| ≤ 2 ∧
      x i+3*u i/2+k*Real.sin (2*Real.pi*x i) = digit (d i)+x (T i) ∧
      u (T i) = u i/4+k*Real.sin (2*Real.pi*x i)/2 := by
  let f := ContractingWith.fixedPoint (update T k d) (contraction T hk d)
  have fixed : update T k d f = f := ContractingWith.fixedPoint_isFixedPt ..
  let x (i : ι) : ℝ := (f i).1
  let u (i : ι) : ℝ := 8*(f i).2
  refine ⟨x,u,fun i ↦ ⟨absBand _,?_,?_,?_⟩⟩
  · obtain ⟨a,b⟩ := (f i).2.2
    dsimp [u]; apply abs_le.mpr; constructor <;> linarith
  all_goals
    have ex := congrArg (fun s : Seq ι ↦ ((s i).1:ℝ)) fixed
    change Real.arcsin (arg T k d f i)/(2*Real.pi) = x i at ex
    have e := congrArg Real.sin (show 2*Real.pi*x i = Real.arcsin (arg T k d f i) by
      rw [← ex]; field_simp)
    have h := abs_le.mp (argBound T hk d f i)
    rw [Real.sin_arcsin (by linarith) (by linarith)] at e
    have m := (eq_div_iff (by linarith : k ≠ 0)).mp e
    change Real.sin (2*Real.pi*x i)*k = digit (d i)+x (T i)-x i-12*((f i).2:ℝ) at m
  · dsimp [u]; linarith
  · have ey := congrArg (fun s : Seq ι ↦ ((s (T i)).2:ℝ)) fixed
    change (turn (d (T.symm (T i)))+(f (T i)).1-(f (T.symm (T i))).1-8*(f (T.symm (T i))).2)/16 = ((f (T i)).2:ℝ) at ey
    simp only [T.symm_apply_apply,turn] at ey
    change (digit (d i)+x (T i)-x i-8*((f i).2:ℝ))/16 = ((f (T i)).2:ℝ) at ey
    dsimp [u]; linarith

end KickedCylinder


open OMA.S_mo_395782 Set Function Metric
open scoped Topology
namespace KickedCylinder

private theorem dropDigit (d : Bool) (x : ℝ) :
    (((digit d+x : ℝ) : AddCircle (1:ℝ))) = (x : AddCircle (1:ℝ)) := by
  cases d
  · simp [digit]
  · simp only [digit,if_true,QuotientAddGroup.mk_add]
    rw [show ((1:ℝ) : AddCircle (1:ℝ)) = 0 from AddCircle.coe_period 1,zero_add]

theorem projects {k x u y v : ℝ} {d : Bool}
    (h : x+3*u/2+k*Real.sin (2*Real.pi*x) = digit d+y)
    (q : v = u/4+k*Real.sin (2*Real.pi*x)/2) :
    F k ((x : AddCircle (1:ℝ)),u) = ((y : AddCircle (1:ℝ)),v) := by
  apply Prod.ext
  · change (x : AddCircle (1:ℝ))+((3*u/2+k*Real.sin (2*Real.pi*x) : ℝ) : AddCircle (1:ℝ)) = _
    rw [← QuotientAddGroup.mk_add,← add_assoc,h,dropDigit]
  · exact q.symm

theorem codesAll {k : ℝ} (hk : 100 ≤ k) (d : ℤ → Bool) :
    ∃ x u : ℤ → ℝ, Codes k d x u ∧ ∀ n, (((x n : ℝ) : AddCircle (1:ℝ)),u n) ∈ attractor k := by
  obtain ⟨x,u,h⟩ := construct (Equiv.addRight (1:ℤ)) hk d
  refine ⟨x,u,h,orbitMem _ ?_ ?_⟩
  · intro j
    change |u j| ≤ 1+|k|
    rw [abs_of_pos (by linarith : 0 < k)]
    linarith [(h j).2.1]
  · exact fun i ↦ projects (h i).2.2.1 (h i).2.2.2

private theorem coordinateDist {x y u v : ℝ} (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    dist ((x : AddCircle (1:ℝ)),u) ((y : AddCircle (1:ℝ)),v) = max |x-y| |u-v| := by
  change max (dist (x : AddCircle (1:ℝ)) (y : AddCircle (1:ℝ))) |u-v| = _
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2]
  norm_num
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,e⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem separate {k : ℝ} (hk : 100 ≤ k) {a b u v x y : ℝ} {d e : Bool} (ne : d ≠ e)
    (p : a+3*u/2+k*Real.sin (2*Real.pi*a) = digit d+x)
    (q : b+3*v/2+k*Real.sin (2*Real.pi*b) = digit e+y)
    {δ : ℝ} (size : (4+2*Real.pi*k)*δ < 1)
    (da : |a-b| < δ) (dv : |u-v| < δ) (dx : |x-y| < δ) : False := by
  have ds := Real.abs_sin_sub_sin_le (2*Real.pi*a) (2*Real.pi*b)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at ds
  have h := abs_le.mp ds
  have hs : k*|Real.sin (2*Real.pi*a)-Real.sin (2*Real.pi*b)| < k*(2*Real.pi*δ) :=
    mul_lt_mul_of_pos_left (ds.trans_lt (mul_lt_mul_of_pos_left da (by positivity))) (by linarith)
  have both := abs_lt.mp da
  have vboth := abs_lt.mp dv
  have xboth := abs_lt.mp dx
  have ctrl := abs_le.mp (show |k*(Real.sin (2*Real.pi*a)-Real.sin (2*Real.pi*b))| ≤ k*(2*Real.pi*δ) by
    rw [abs_mul,abs_of_pos (by linarith : 0 < k)]; exact hs.le)
  have δpos := lt_of_le_of_lt (abs_nonneg _) da
  cases d <;> cases e <;> simp_all only [digit,Bool.false_eq_true,if_false,if_true,ne_eq,not_true_eq_false,False.elim]
  all_goals nlinarith [ctrl.1,ctrl.2,both.1,both.2,vboth.1,vboth.2,xboth.1,xboth.2]

theorem periodicCodes {k : ℝ} (hk : 100 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∃ P : (Fin n → Bool) → Cyl,
      (∀ w, P w ∈ attractor k ∧ (F k)^[n] (P w) = P w) ∧
      ∀ v w, v ≠ w → ∃ j < n, δ ≤ dist ((F k)^[j] (P v)) ((F k)^[j] (P w)) := by
  have kp : 0 < k := by linarith
  let δ := 1/(5+2*Real.pi*k)
  have δp : 0 < δ := by dsimp [δ]; positivity
  have size : (4+2*Real.pi*k)*δ < 1 := by
    dsimp [δ]; rw [mul_one_div]; apply (div_lt_one (by positivity)).2; linarith
  refine ⟨δ,δp,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  let E := ZMod.finEquiv n
  let encode (w : Fin n → Bool) (i : ZMod n) := w (E.symm i)
  choose x u h using fun w : Fin n → Bool ↦ construct (Equiv.addRight (1:ZMod n)) hk (encode w)
  let p (w : Fin n → Bool) (i : ZMod n) : Cyl := (((x w i : ℝ) : AddCircle (1:ℝ)),u w i)
  have stepP (w : Fin n → Bool) (i : ZMod n) : F k (p w i) = p w (i+1) :=
    projects (h w i).2.2.1 (h w i).2.2.2
  have it (w : Fin n → Bool) (j : ℕ) : (F k)^[j] (p w 0) = p w (j:ZMod n) := by
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply',ih,stepP,Nat.cast_succ]
  refine ⟨fun w ↦ p w 0,?_,?_⟩
  · intro w
    have mem := orbitMem (k:=k) (fun j : ℤ ↦ p w (j:ZMod n)) (fun j ↦
      show |u w (j:ZMod n)| ≤ 1+|k| by rw [abs_of_pos kp]; linarith [(h w (j:ZMod n)).2.1])
      (fun j ↦ by push_cast; exact stepP w _) 0
    exact ⟨by simpa using mem,by simp [it]⟩
  · intro v w ne
    by_contra! no
    have close (i : ZMod n) : |x v i-x w i| < δ ∧ |u v i-u w i| < δ := by
      have m := no i.val i.val_lt
      simp only [it,ZMod.natCast_zmod_val] at m
      rw [show dist (p v i) (p w i) = _ from coordinateDist (h v i).1 (h w i).1] at m
      exact max_lt_iff.mp m
    apply ne
    funext j
    by_contra diff
    have neq : encode v (E j) ≠ encode w (E j) := by simpa [encode] using diff
    exact separate hk neq (h v (E j)).2.2.1 (h w (E j)).2.2.1 size
      (close _).1 (close _).2 (close (E j+1)).1

end KickedCylinder


open OMA.S_mo_395782 Set Function
namespace KickedCylinder

theorem attraction (k : ℝ) (U : Set Cyl) (op : IsOpen U) (covers : attractor k ⊆ U) (B : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : Cyl, |z.2| ≤ B → (F k)^[n] z ∈ U := by
  let S (n : ℕ) := (F k)^[n] '' strip k
  have sc : IsCompact (strip k) := by
    have eq : strip k = univ ×ˢ Icc (-(1+|k|)) (1+|k|) := by ext z; simp [strip,abs_le]
    rw [eq]; exact isCompact_univ.prod isCompact_Icc
  have nest (n : ℕ) : S (n+1) ⊆ S n := by
    rw [show S (n+1) = (F k)^[n] '' (F k '' strip k) by simp [S,image_image,iterate_succ,comp_def]]
    exact image_mono (trapping k).image_subset
  have cm (n : ℕ) : IsCompact (S n) := sc.image ((contF k).iterate _)
  have ex : ∃ n, S n ⊆ U := by
    by_contra! h
    let V (n : ℕ) := S n ∩ Uᶜ
    have nonempty (n : ℕ) : (V n).Nonempty := by
      obtain ⟨z,hz,hout⟩ := Set.not_subset.mp (h n)
      exact ⟨z,hz,hout⟩
    have cl (n : ℕ) : IsClosed (V n) := (cm n).isClosed.inter op.isClosed_compl
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
      (fun n ↦ inter_subset_inter_left _ (nest n)) nonempty
      ((cm 0).of_isClosed_subset (cl 0) inter_subset_left) cl
    have vz := mem_iInter.mp hz
    exact (vz 0).2 (covers (mem_iInter.mpr (fun n ↦ (vz n).1)))
  obtain ⟨m,hm⟩ := ex
  obtain ⟨L,hL⟩ := (attract k).2.2 B
  refine ⟨m+L,fun n hn z hz ↦ hm ?_⟩
  have h := hL (n-m) (by omega) z hz
  exact ⟨_,h,by rw [← iterate_add_apply,show m+(n-m) = n by omega]⟩

end KickedCylinder


open OMA.S_mo_395782 Set Function Dynamics Filter ExpGrowth
open scoped Topology SetRel ENNReal
namespace KickedCylinder

theorem entropy {k : ℝ} (hk : 100 ≤ k) :
    ENNReal.log 2 ≤ coverEntropy (F k) (attractor k) := by
  classical
  obtain ⟨δ,dp,sep⟩ := periodicCodes hk
  let U : SetRel Cyl Cyl := {p | dist p.1 p.2 < δ/3}
  have ent : U ∈ uniformity Cyl := Metric.dist_mem_uniformity (by positivity)
  have bd (n : ℕ) (hn : 0 < n) :
      (2:ℕ∞)^n ≤ netMaxcard (F k) (attractor k) U n := by
    obtain ⟨P,mem,apart⟩ := sep n hn
    have pin : Injective P := by
      intro v w eq
      by_contra ne
      obtain ⟨j,hj,h⟩ := apart v w ne
      simp [eq] at h
      linarith
    let e : (Fin n → Bool) ↪ Cyl := ⟨P,pin⟩
    let s := Finset.univ.map e
    have net : IsDynNetIn (F k) (attractor k) U n s := by
      constructor
      · intro x hx
        obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
        exact (mem v).1
      · intro x hx y hy dxy
        obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨j,hj,far⟩ := apart v w (fun h ↦ dxy (congrArg e h))
        apply disjoint_left.mpr
        intro z h1 h2
        have h1' := mem_dynEntourage.mp h1 j hj
        have h2' := mem_dynEntourage.mp h2 j hj
        change dist ((F k)^[j] (P v)) ((F k)^[j] z) < δ/3 at h1'
        change dist ((F k)^[j] (P w)) ((F k)^[j] z) < δ/3 at h2'
        have tr := dist_triangle_right ((F k)^[j] (P v)) ((F k)^[j] (P w)) ((F k)^[j] z)
        linarith
    simpa [s] using net.card_le_netMaxcard
  rw [coverEntropy_eq_iSup_netEntropyEntourage]
  apply le_iSup₂_of_le U ent
  rw [← ExpGrowth.expGrowthSup_pow]
  apply ExpGrowth.expGrowthSup_eventually_monotone
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa using ENat.toENNReal_mono (bd n hn)

end KickedCylinder


open OMA.S_mo_395782 Set Function Metric Filter
open scoped NNReal Topology
namespace KickedCylinder

private abbrev E := ℝ×ℝ

private theorem covers {G : E → E} {c : ℝ} (hc : 1 < c) (fix0 : G 0 = 0)
    (diff : HasStrictFDerivAt G (c • ContinuousLinearMap.id ℝ E) 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ closedBall (0:E) r ⊆ G '' closedBall 0 r := by
  let t : ℝ≥0 := ⟨(c-1)/2,by linarith⟩
  have ht : 0 < t := by change 0 < (c-1)/2; linarith
  obtain ⟨s,hs,ap⟩ := diff.approximates_deriv_on_nhds (Or.inr ht)
  obtain ⟨R,Rp,hR⟩ := Metric.mem_nhds_iff.mp hs
  let r := min 1 (R/2)
  have rp : 0 < r := lt_min (by norm_num) (by positivity)
  have inS : closedBall (0:E) r ⊆ s := fun z hz ↦
    hR (lt_of_le_of_lt (mem_closedBall.mp hz) (show r < R from (min_le_right 1 (R/2)).trans_lt (by linarith)))
  have cp : 0 < c := by linarith
  let inv : (c • ContinuousLinearMap.id ℝ E).NonlinearRightInverse :=
    { toFun := fun x ↦ c⁻¹ • x
      nnnorm := ⟨c⁻¹, by positivity⟩
      bound' := fun x ↦ by change ‖c⁻¹ • x‖ ≤ c⁻¹*‖x‖; simp [norm_smul,abs_of_pos cp]
      right_inv' := fun x ↦ by simp [smul_smul,cp.ne'] }
  have m := ap.surjOn_closedBall_of_nonlinearRightInverse inv rp.le inS
  have scalar : ((inv.nnnorm:ℝ)⁻¹-(t:ℝ))*r ≥ r := by
    change (c⁻¹⁻¹-(c-1)/2)*r ≥ r
    rw [inv_inv]; nlinarith [mul_pos (sub_pos.mpr hc) rp]
  rw [fix0] at m
  exact ⟨r,rp,min_le_left _ _,(closedBall_subset_closedBall scalar).trans m⟩

private noncomputable def centered (k t : ℝ) (z : E) : E :=
  let s := k*(Real.sin (2*Real.pi*(t+z.1))-Real.sin (2*Real.pi*t))
  (z.1+3*z.2/2+s,z.2/4+s/2)

private noncomputable def lin (h : ℝ) : E →L[ℝ] E :=
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((1-h) • a + (3/2:ℝ) • b).prod ((-h/2) • a + (1/4:ℝ) • b)

private theorem derivCenter {k t h : ℝ} (slope : k*(2*Real.pi)*Real.cos (2*Real.pi*t) = -h) :
    HasStrictFDerivAt (centered k t) (lin h) 0 := by
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  have da : HasStrictFDerivAt (fun z : E ↦ z.1) a 0 := a.hasStrictFDerivAt
  have db : HasStrictFDerivAt (fun z : E ↦ z.2) b 0 := b.hasStrictFDerivAt
  let f (z : E) := Real.sin (2*Real.pi*(t+z.1))
  have angle := (da.const_add t).const_smul (2*Real.pi)
  have ds := (Real.hasStrictDerivAt_sin _).comp_hasStrictFDerivAt (0:E) angle
  have dd := (ds.sub_const (Real.sin (2*Real.pi*t))).const_smul k
  have d := ((da.add (db.const_smul (3/2:ℝ))).add dd).prodMk ((db.const_smul (1/4:ℝ)).add (dd.const_smul (1/2:ℝ)))
  convert! d using 1
  · funext z; dsimp [centered,Function.comp_def]; congr 1 <;> ring
  · apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · simp [lin,a,b]; linear_combination -z.1*slope
    · simp [lin,a,b]; linear_combination -(z.1/2)*slope

private theorem cube {h : ℝ} (eq : 16*h^2-48*h+21 = 0) :
    (lin h).comp ((lin h).comp (lin h)) =
      ((h-5/4)*(1/4+h/2)) • ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · change (1-h)*((1-h)*((1-h)*z.1+3/2*z.2)+3/2*((-h/2)*z.1+1/4*z.2))+
      3/2*((-h/2)*((1-h)*z.1+3/2*z.2)+1/4*((-h/2)*z.1+1/4*z.2)) =
        ((h-5/4)*(1/4+h/2))*z.1
    linear_combination (((1-h)*z.1+3/2*z.2)/16)*eq
  · change (-h/2)*((1-h)*((1-h)*z.1+3/2*z.2)+3/2*((-h/2)*z.1+1/4*z.2))+
      1/4*((-h/2)*((1-h)*z.1+3/2*z.2)+1/4*((-h/2)*z.1+1/4*z.2)) =
        ((h-5/4)*(1/4+h/2))*z.2
    linear_combination (((-h/2)*z.1+1/4*z.2)/16)*eq

private theorem chooseParam (A : ℝ) {h : ℝ} (hp : 0 < h) :
    ∃ (m : ℕ) (k t : ℝ), A ≤ k ∧ 100 ≤ k ∧ (m:ℝ)/2 ≤ k ∧
      2*k*Real.sin (2*Real.pi*t) = m ∧ k*(2*Real.pi)*Real.cos (2*Real.pi*t) = -h := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(max A 100))
  have mA := le_max_left A 100
  have m100 := le_max_right A 100
  have mp : 0 < (m:ℝ) := by linarith
  let a := Real.arctan (Real.pi*m/h)
  let t := (Real.pi-a)/(2*Real.pi)
  have aθ : 2*Real.pi*t = Real.pi-a := by dsimp [t]; field_simp
  have sinp : 0 < Real.sin a := Real.sin_arctan_pos.mpr (by positivity)
  have cosP : 0 < Real.cos a := Real.cos_arctan_pos _
  let k := (m:ℝ)/(2*Real.sin a)
  have mk : (m:ℝ)/2 ≤ k := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one a) mp.le]
  have ratio : Real.sin a / Real.cos a = Real.pi*m/h := by
    rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan _
  have mul := (div_eq_div_iff cosP.ne' hp.ne').mp ratio
  refine ⟨m,k,t,by linarith,by linarith,mk,?_,?_⟩
  · rw [aθ,Real.sin_pi_sub]
    dsimp [k]; field_simp
  · rw [aθ,Real.cos_pi_sub]
    dsimp [k]; field_simp; linarith

theorem interiorBox (A : ℝ) : ∃ k t u r : ℝ, A ≤ k ∧ 100 ≤ k ∧ 0 < r ∧
    ∀ x v : ℝ, |x| ≤ r → |v| ≤ r → (((t+x : ℝ) : AddCircle (1:ℝ)),u+v) ∈ attractor k := by
  let h := (6+Real.sqrt 15)/4
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  have root : 3 < Real.sqrt 15 := by nlinarith [Real.sqrt_nonneg (15:ℝ)]
  have hp : 9/4 < h := by dsimp [h]; linarith
  have eq : 16*h^2-48*h+21 = 0 := by dsimp [h]; nlinarith
  obtain ⟨m,k,t,hA,hk,mk,si,co⟩ := chooseParam A (lt_trans (by norm_num) hp)
  let u := (m:ℝ)/3
  let G := centered k t
  have g0 : G 0 = 0 := by ext <;> simp [G,centered]
  have dg := derivCenter co
  have d : HasStrictFDerivAt (G^[3]) (((h-5/4)*(1/4+h/2)) • ContinuousLinearMap.id ℝ E) 0 := by
    rw [← cube eq]
    have df : HasStrictFDerivAt G (lin h) (G 0) := g0.symm ▸ dg
    have dff : HasStrictFDerivAt G (lin h) (G (G 0)) := by simpa [g0] using dg
    change HasStrictFDerivAt (fun x ↦ G (G (G x))) _ 0
    exact dff.comp (f:=fun x ↦ G (G x)) 0 (df.comp (f:=G) 0 dg)
  have cp : 1 < (h-5/4)*(1/4+h/2) := by nlinarith [mul_pos (sub_pos.mpr hp) (by linarith : 0 < h-1)]
  obtain ⟨r,rp,r1,covers3⟩ := covers cp (show (G^[3]) 0 = 0 by simp [iterate_succ_apply',g0]) d
  let chart (z : E) : Cyl := (((t+z.1 : ℝ) : AddCircle (1:ℝ)),u+z.2)
  have wrap : (((m:ℝ) : AddCircle (1:ℝ))) = 0 := by
    have q := AddCircle.coe_zsmul (p:=(1:ℝ)) (n:=(m:ℤ)) (x:=(1:ℝ))
    simpa [zsmul_eq_mul,AddCircle.coe_period] using q
  have semi (z : E) : chart (G z) = F k (chart z) := by
    apply Prod.ext
    · change (((t+_ : ℝ) : AddCircle (1:ℝ))) = ((t+z.1 : ℝ) : AddCircle (1:ℝ))+_
      rw [← QuotientAddGroup.mk_add]
      change (((t+(z.1+3*z.2/2+k*(Real.sin (2*Real.pi*(t+z.1))-Real.sin (2*Real.pi*t))) : ℝ) : AddCircle (1:ℝ))) =
        (((t+z.1+(3*(u+z.2)/2+k*Real.sin (2*Real.pi*(t+z.1))) : ℝ) : AddCircle (1:ℝ)))
      rw [show t+z.1+(3*(u+z.2)/2+k*Real.sin (2*Real.pi*(t+z.1))) =
          (t+(z.1+3*z.2/2+k*(Real.sin (2*Real.pi*(t+z.1))-Real.sin (2*Real.pi*t))))+m by
          dsimp [u]; linarith [si]]
      simp only [AddCircle.coe_add,wrap,add_zero]
    · change u+(z.2/4+k*(Real.sin _-Real.sin _)/2) = (u+z.2)/4+k*Real.sin _/2
      dsimp [u]; linarith [si]
  have semiN (j : ℕ) (z : E) : chart (G^[j] z) = (F k)^[j] (chart z) := (show Semiconj chart G (F k) from semi).iterate_right j z
  let B := closedBall (0:E) r
  have coverN (j : ℕ) : B ⊆ (G^[3*j]) '' B := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        B ⊆ (G^[3]) '' B := covers3
        _ ⊆ (G^[3]) '' ((G^[3*j]) '' B) := image_mono ih
        _ = _ := by rw [image_image,Nat.mul_succ,Nat.add_comm,iterate_add]; rfl
  have ctrap (z : E) (hz : z ∈ B) : chart z ∈ strip k := by
    have vn : |z.2| ≤ r := (norm_snd_le z).trans (by simpa [B,mem_closedBall,dist_zero_right] using hz)
    change |u+z.2| ≤ 1+|k|
    rw [abs_of_pos (by linarith : 0 < k)]
    calc
      |u+z.2| ≤ |u|+|z.2| := abs_add_le _ _
      _ ≤ 1+k := by
        rw [abs_of_nonneg (show 0 ≤ u by dsimp [u]; positivity)]
        dsimp [u]; linarith
  refine ⟨k,t,u,r,hA,hk,rp,?_⟩
  intro x v hx hv
  have zB : (x,v) ∈ B := by change dist (x,v) 0 ≤ r; rw [dist_zero_right]; exact max_le hx hv
  apply mem_iInter.mpr
  intro n
  obtain ⟨w,hw,eqw⟩ := coverN n zB
  refine ⟨(F k)^[2*n] (chart w), (trapping k).iterate _ (ctrap w hw),?_⟩
  rw [← iterate_add_apply,show n+2*n = 3*n by omega,← semiN,eqw]

end KickedCylinder


open OMA.S_mo_395782 KickedCylinder Set

theorem OMA.solution : type_of% @OMA.S_mo_395782.main := by
  refine ⟨scaleEq,attract,attraction,fun k hk ↦ ⟨codesAll hk,periodicCodes hk,entropy hk⟩,?_⟩
  intro A
  obtain ⟨k,t,u,r,hA,hk,rp,box⟩ := interiorBox A
  refine ⟨k,hA,hk,?_,t,u,r,rp,box⟩
  let I := Ioo (t-r) (t+r)
  let J := Ioo (u-r) (u+r)
  let Q : Set (AddCircle (1:ℝ)) := (fun x : ℝ ↦ (x : AddCircle (1:ℝ))) '' I
  have op : IsOpen Q := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have sub : Q ×ˢ J ⊆ attractor k := by
    rintro ⟨a,b⟩ ⟨⟨x,hx,rfl⟩,hb⟩
    obtain ⟨x1,x2⟩ := hx
    obtain ⟨b1,b2⟩ := hb
    simpa only [add_sub_cancel] using box (x-t) (b-u)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨((t : AddCircle (1:ℝ)),u),(op.prod isOpen_Ioo).subset_interior_iff.mpr sub ?_⟩
  exact ⟨⟨t,⟨by linarith,by linarith⟩,rfl⟩,⟨by linarith,by linarith⟩⟩

import OMAStatements.S_mo_375221
open Filter Topology Set OMA.S_mo_375221
open scoped ContDiff
noncomputable section
lemma halfProper (K : Set ℝ) (h : IsCompact K) :
    IsCompact {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ∈ K} := by
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ((isCompact_Icc : IsCompact (Icc (-(b + 1)) (b + 1))).prod
    (isCompact_Icc : IsCompact (Icc 0 b))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (show Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) from continuous_const)
        (show Continuous (fun p : ℝ × ℝ => p.2) from continuous_snd)).inter
      (h.isClosed.preimage (show Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2) by fun_prop))
  · rintro p ⟨hy, hk⟩
    have hu : p.1 ^ 2 + p.2 ≤ b := hb hk
    exact ⟨⟨by nlinarith [sq_nonneg (p.1 + 1)], by nlinarith [sq_nonneg (p.1 - 1)]⟩,
      hy, by nlinarith [sq_nonneg p.1]⟩

lemma halfSub (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2) p v = 2 * p.1 * v.1 + v.2 := by
  have hf := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add hasFDerivAt_snd
  change fderiv ℝ ((fun q : ℝ × ℝ => q.1 ^ 2) + Prod.snd) p v = _
  rw [hf.fderiv]
  norm_num [nsmul_eq_mul, smul_eq_mul]

open scoped ContDiff

/-- The left derivative along each level parabola forces the horizontal
second derivative at the vertex to vanish. -/
lemma obstruction (r : ℝ × ℝ → ℝ) (hs : ContDiffAt ℝ ∞ r 0)
    (hz : fderiv ℝ r 0 = 0)
    (hp : 0 < fderiv ℝ (fun p => fderiv ℝ r p (1,0)) 0 (1,0))
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[<] x, r (t, x^2-t^2) = r (x,0)) :
    False := by
  have h1 : ContDiffAt ℝ 1 r 0 := by simpa using contDiffAt_infty.mp hs 1
  have h2 : ContDiffAt ℝ (1 + 1) r 0 := by
    norm_num
    simpa using contDiffAt_infty.mp hs 2
  have hD := h2.fderiv_right_succ
  have hA : ContDiffAt ℝ 1 (fun p => fderiv ℝ r p (1,0)) 0 :=
    hD.clm_apply contDiffAt_const
  have hB : ContDiffAt ℝ 1 (fun p => fderiv ℝ r p (0,1)) 0 :=
    hD.clm_apply contDiffAt_const
  have ht : Tendsto (fun x : ℝ => (x,(0 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact h.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  have hb : Tendsto (fun x : ℝ => 2 * fderiv ℝ r (x,0) (0,1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, hz] using
      (hB.continuousAt.tendsto.comp ht).const_mul (2 : ℝ)
  have ha := (hA.differentiableAt_one.hasFDerivAt.hasLineDerivAt (1,0)).tendsto_slope_zero_right
  apply hp.ne'
  refine tendsto_nhds_unique (ha.congr' ?_) hb
  filter_upwards [he, ht.eventually (h1.eventually (by simp)), self_mem_nhdsWithin]
    with x hx hd hxpos
  have hx0 : 0 < x := hxpos
  have hc : HasDerivAt (fun t : ℝ => (t, x^2 - t^2)) (1, -(2*x)) x := by
    have hi := hasDerivAt_id' x
    simpa using hi.prodMk ((hi.fun_pow 2).const_sub (x^2))
  have hd' := hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq x hc (by simp)
  have heq : HasDerivWithinAt (r ∘ (fun t : ℝ => (t, x^2 - t^2))) 0 (Iio x) x :=
    (hasDerivAt_const x (r (x,0))).hasDerivWithinAt.congr_of_eventuallyEq hx (by simp)
  have hv := (uniqueDiffWithinAt_Iio x).eq_deriv _ hd'.hasDerivWithinAt heq
  have hvect : ((1, -(2*x)) : ℝ × ℝ) = (1,0) - (2*x) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hvect, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv
  simp only [zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, hz,
    zero_apply, sub_zero, hv]
  field_simp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma flatReg (s : Set E) (L : Submodule ℝ E)
    (h : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, q ∈ s ↔ q ∈ L) :
    OMA.S_mo_375221.Regular s (fun _ => ↑L) := by
  intro p hp
  have hl := (h p hp).self_of_nhds.mp hp
  refine ⟨L, fun q => q-p, fun v => v+p, by fun_prop, by fun_prop, sub_self _, ?_, ?_, ?_⟩
  · filter_upwards [h p hp] with q hq
    exact ⟨sub_add_cancel _ _, hq.trans (L.sub_mem_iff_left hl).symm⟩
  · simp
  · have hd := ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add_const p).fderiv
    simp only [id_eq] at hd
    rw [hd]
    ext
    simp

lemma flatB (s t : Set E) (L : Submodule ℝ E) (ht : t ⊆ L)
    (hs : s ⊆ closure t) : WhitneyB s t (fun _ => ↑L) := by
  have hl : s ⊆ L := hs.trans (closure_minimal ht L.closed_of_finiteDimensional)
  intro p _ ε hε
  apply Eventually.of_forall
  intro z h1 h2
  refine ⟨z.2 - z.1, L.sub_mem (ht h2) (hl h1), ?_⟩
  simpa using mul_nonneg hε.le (norm_nonneg (z.2-z.1))
end

abbrev P := ℝ × ℝ
inductive Face | vertex | edge | abovePlane deriving DecidableEq
instance : Finite Face := by
  apply Finite.of_surjective (fun i : Fin 3 => ![Face.vertex,Face.edge,Face.abovePlane] i)
  rintro (_|_|_)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
open Face

def faces : Face → Set P
  | vertex => {0}
  | edge => {p | p.1 ≠ 0 ∧ p.2 = 0}
  | abovePlane => {p | 0 < p.2}

def planes : Face → Submodule ℝ P
  | vertex => ⊥
  | edge => LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  | abovePlane => ⊤

lemma edgeLim : faces vertex ⊆ closure (faces edge) := by
  rintro p (rfl : p = 0)
  have ht : Tendsto (fun x : ℝ => (x,(0 : ℝ))) (𝓝[>] 0) (𝓝 (0 : P)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ⟨ne_of_gt (show 0 < x from hx),rfl⟩

lemma abovePlaneLim (p : P) (hp : p.2 = 0) : p ∈ closure (faces abovePlane) := by
  have ht : Tendsto (fun x : ℝ => (p.1,x)) (𝓝[>] 0) (𝓝 (p.1,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ep : (p.1,(0 : ℝ)) = p := Prod.ext rfl hp.symm
  rw [ep] at ht
  exact mem_closure_of_tendsto ht self_mem_nhdsWithin

def Xs : Strat P Face where
  s := faces
  T := fun i _ => ↑(planes i)
  inhabited := by
    rintro (_|_|_)
    · exact ⟨0,rfl⟩
    · exact ⟨(1,0),one_ne_zero,rfl⟩
    · exact ⟨(0,1),(zero_lt_one : (0 : ℝ) < 1)⟩
  separate := by
    rintro (_|_|_) (_|_|_) ⟨x,y⟩ <;> simp [faces, Prod.ext_iff] <;> grind
  finiteNear := fun _ _ => ⟨univ, univ_mem, Set.toFinite _⟩
  regular := by
    intro i
    apply flatReg
    cases i with
    | vertex => simp [faces,planes]
    | edge =>
      intro p hp
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_ne_nhds (show p.1 ≠ 0 from hp.1))] with q hq
      simp [faces,planes,hq]
    | abovePlane =>
      intro p hp
      filter_upwards [(isOpen_lt continuous_const continuous_snd).eventually_mem
        (show (0 : ℝ) < p.2 from hp)] with q hq
      exact iff_of_true hq (Submodule.mem_top)
  dimension := fun _ _ _ _ _ => rfl
  frontier := by
    rintro i j ⟨p,hi,hj⟩
    cases j with
    | vertex =>
      have h0 : p = 0 := by simpa [faces] using hj
      subst p
      cases i <;> simp_all [faces]
    | edge =>
      have h0 : p.2 = 0 := closure_minimal (show faces edge ⊆ {q : P | q.2 = 0} from
        fun _ h => h.2) (isClosed_eq continuous_snd continuous_const) hj
      cases i with
      | vertex => exact edgeLim
      | edge => exact subset_closure
      | abovePlane => exact False.elim ((ne_of_gt (show 0 < p.2 from hi)) h0)
    | abovePlane =>
      cases i with
      | vertex => exact fun q h => abovePlaneLim q (by rw [show q = 0 from h]; rfl)
      | edge => exact fun q h => abovePlaneLim q h.2
      | abovePlane => exact subset_closure
  whitney := by
    intro i j _ h
    apply flatB _ _ (planes j) _ h
    cases j <;> simp [faces,planes,Set.subset_def]

lemma cover (p : P) : (∃ i, p ∈ Xs.s i) ↔ 0 ≤ p.2 := by
  constructor
  · rintro ⟨(_|_|_),h⟩
    · change p = 0 at h
      simp [h]
    · exact le_of_eq h.2.symm
    · exact le_of_lt h
  · intro h
    rcases h.eq_or_lt with e|l
    · by_cases hx : p.1 = 0
      · exact ⟨vertex, Prod.ext hx e.symm⟩
      · exact ⟨edge,hx,e.symm⟩
    · exact ⟨abovePlane,l⟩

def ray : Bool → Set ℝ
  | false => {0}
  | true => Ioi 0

def linesR : Bool → Submodule ℝ ℝ
  | false => ⊥
  | true => ⊤

def Ys : Strat ℝ Bool where
  s := ray
  T := fun i _ => ↑(linesR i)
  inhabited := by
    rintro (_|_)
    · exact ⟨0,rfl⟩
    · exact ⟨1,(zero_lt_one : (0 : ℝ) < 1)⟩
  separate := by rintro (_|_) (_|_) x <;> simp [ray] <;> grind
  finiteNear := fun _ _ => ⟨univ,univ_mem,Set.toFinite _⟩
  regular := by
    intro i
    apply flatReg
    cases i with
    | false => simp [ray,linesR]
    | true =>
      intro p hp
      filter_upwards [isOpen_Ioi.eventually_mem (show p ∈ Ioi (0 : ℝ) from hp)] with q hq
      exact iff_of_true hq Submodule.mem_top
  dimension := fun _ _ _ _ _ => rfl
  frontier := by
    rintro (_|_) (_|_) ⟨p,hp,h⟩ <;> simp_all [ray,closure_Ioi]
  whitney := by
    intro i j _ h
    apply flatB _ _ (linesR j) _ h
    cases j <;> simp [ray,linesR]

lemma dSq (x v : ℝ) : fderiv ℝ (fun t : ℝ => t^2) x v = 2*x*v := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).pow 2).fderiv
  change fderiv ℝ (fun t : ℝ => id t ^ 2) x v = _
  rw [h]
  norm_num [nsmul_eq_mul, smul_eq_mul]

def originTube : Tube (Ys.s false) (Ys.T false) where
  u := univ
  proj := fun _ => 0
  r := fun x => x^2
  op := isOpen_univ
  contains := subset_univ _
  into := fun _ _ => rfl
  fixes := fun _ h => Eq.symm h
  smooth := by intros; constructor <;> fun_prop
  radius := by simp [Ys,ray,sq_nonneg]
  critical := by
    rintro p (rfl : p = 0)
    ext
    simp
  normal := by
    rintro p (rfl : p = 0) v hv
    have hn : v ≠ 0 := by simpa [Ys,linesR] using hv
    simp only [dSq]
    have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const v).hasFDerivAt.fderiv
    rw [hd]
    simp
    nlinarith [sq_pos_of_ne_zero hn]

def rayTube : Tube (Ys.s true) (Ys.T true) where
  u := Ioi 0
  proj := id
  r := fun _ => 0
  op := isOpen_Ioi
  contains := Subset.rfl
  into := mapsTo_id _
  fixes := fun _ _ => rfl
  smooth := by intros; constructor <;> fun_prop
  radius := by simp [Ys,ray]
  critical := by simp
  normal := by simp [Ys,linesR]

def B : Control Ys where
  tube := fun i => match i with
    | false => originTube
    | true => rayTube
  commute := by
    rintro (_|_) (_|_) h hsub p hp hq
    · contradiction
    · exact ⟨rfl,rfl⟩
    · have : (1 : ℝ) ∈ closure (Ys.s false) := hsub (show 1 ∈ Ys.s true from (zero_lt_one : (0 : ℝ) < 1))
      simp [Ys,ray] at this
    · contradiction

def fMap (p : P) := p.1^2 + p.2
def idx : Face → Bool
  | vertex => false
  | _ => true

lemma isMorph : Morph Xs Ys fMap idx where
  smooth := by intros; unfold fMap; fun_prop
  maps := by
    rintro (_|_|_) p hp
    · change p = 0 at hp
      change fMap p = 0
      simp [hp,fMap]
    · change 0 < p.1^2 + p.2
      rw [hp.2,add_zero]
      exact sq_pos_of_ne_zero hp.1
    · exact add_pos_of_nonneg_of_pos (sq_nonneg p.1) (show 0 < p.2 from hp)
  sub := by
    rintro (_|_|_) p hp w hw
    · have h : w = 0 := by simpa [Ys,idx,linesR] using hw
      exact ⟨0, Submodule.zero_mem _, by simp [h]⟩
    · refine ⟨(w/(2*p.1),0), ?_, ?_⟩
      · exact show (0 : ℝ) = 0 from rfl
      · unfold fMap
        rw [halfSub]
        have hn : p.1 ≠ 0 := hp.1
        dsimp
        field_simp
        simp
    · refine ⟨(0,w),Submodule.mem_top,?_⟩
      unfold fMap
      simp [halfSub]
  proper := by
    intro j K _ h
    simp only [cover]
    exact halfProper K h

/-- Near a positive boundary point the edge projection must be the positive
endpoint of the level parabola. Control then forces a constant vertex radius
along the adjacent arc, even when the edge tube shrinks toward the vertex. -/
lemma noLift (A : Control Xs) (hc : Compatible fMap idx A B) : False := by
  let V := A.tube vertex
  let D := A.tube edge
  have hv : (0 : P) ∈ Xs.s vertex := rfl
  have h0 := V.contains hv
  apply obstruction V.r (V.smooth 0 h0).2 (V.critical 0 hv)
    (V.normal 0 hv (1,0) (by simp [Xs,planes]))
  have ht : Tendsto (fun x : ℝ => (x,(0 : ℝ))) (𝓝[>] 0) (𝓝 (0 : P)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (V.op.eventually_mem h0), self_mem_nhdsWithin] with x hx hx'
  have xp : 0 < x := hx'
  have hd : (x,0) ∈ Xs.s edge := ⟨xp.ne',rfl⟩
  have hu := D.contains hd
  let c : ℝ → P := fun t => (t,x^2-t^2)
  have hct : Tendsto c (𝓝[<] x) (𝓝 (x,0)) := by
    have h : Continuous c := by unfold c; fun_prop
    simpa [c] using (h.continuousWithinAt (x := x) (s := Iio x)).tendsto
  have hpos : ∀ᶠ q in 𝓝 (x,(0 : ℝ)), 0 < (D.proj q).1 := by
    have h := (D.smooth _ hu).1.continuousAt.fst
    exact h.eventually (lt_mem_nhds (by simpa [D.fixes hd] using xp))
  filter_upwards [hct.eventually (V.op.eventually_mem hx), hct.eventually (D.op.eventually_mem hu),
    hct.eventually hpos, self_mem_nhdsWithin, (lt_mem_nhds xp).filter_mono
      (nhdsWithin_le_nhds : 𝓝[<] x ≤ 𝓝 x)] with t tv td tp tx t0
  have hh : 0 < t := t0
  have hl : t < x := tx
  have hm : ∃ k, c t ∈ Xs.s k := (cover _).mpr (by
    change 0 ≤ x^2 - t^2
    nlinarith)
  have he : fMap (c t) = x^2 := by simp [fMap,c]
  have hb : fMap (c t) ∈ (B.tube (idx edge)).u := by
    rw [he]
    exact sq_pos_of_ne_zero xp.ne'
  have hf : fMap (D.proj (c t)) = fMap (c t) := hc edge _ td hm hb
  rw [he] at hf
  have hy : (D.proj (c t)).2 = 0 := (D.into td).2
  unfold fMap at hf
  rw [hy,add_zero] at hf
  have eq : D.proj (c t) = (x,0) := by
    refine Prod.ext ?_ hy
    change (D.proj (c t)).1 = x
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hf with h|h
    · exact h
    · linarith
  have hv' : D.proj (c t) ∈ V.u := eq.symm ▸ hx
  have h := (A.commute vertex edge (by decide) edgeLim _ ⟨tv,td⟩ hv').2
  change V.r (D.proj (c t)) = V.r (c t) at h
  rw [eq] at h
  exact h.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375221.main) := by
  intro h
  obtain ⟨A,hA⟩ := h P ℝ Face Bool Xs Ys fMap idx isMorph B
  exact noLift A hA

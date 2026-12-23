import OMAStatements.S_mo_62934
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
open UpperHalfPlane Filter Topology OMA.S_mo_62934
open scoped MatrixGroups
namespace HypAux
noncomputable section
abbrev G := SL(2, ℝ)
abbrev H := UpperHalfPlane
abbrev D (g : G) := hypGroupDist g 1
variable {L : Type} {T U V : HypPattern L} {g h : G} {r s : ℝ}

lemma rigid (hg : D g = 0) (z : H) : g • z = z := by
  simp [D, hypGroupDist] at hg
  have a : g • I = I := dist_eq_zero.mp (by linarith [dist_nonneg (x := g • I) (y := I), dist_nonneg (x := g • hypRef2) (y := hypRef2)])
  have b : g • hypRef2 = hypRef2 := dist_eq_zero.mp (by rw [a, dist_self, zero_add] at hg; exact hg)
  simp only [MulAction.compHom_smul_def, gl_smul_eq_iff_num_eq] at a b ⊢
  simp [σ, num, denom, Complex.ext_iff, hypRef2] at a b ⊢
  have c : g 1 0 = 0 := by linarith [a.1,b.1]
  simp [a.1,a.2,c,mul_comm]

lemma compactD (r : ℝ) : IsCompact {g : G | dist (g • I) I ≤ r} := by
  have k := (ProperSMul.isProperMap_smul_pair (G := G) (X := H)).isCompact_preimage
    ((isCompact_closedBall I r).prod (isCompact_singleton (x := I)))
  convert k.image continuous_fst using 1
  ext g
  simp [Set.mem_image, Metric.mem_closedBall]

lemma iso (g : G) (x y : H) : dist (g • x) (g • y) = dist x y := by
  exact (isometry_smul H g).dist_eq x y

lemma dc : Continuous D := by unfold D hypGroupDist; fun_prop

lemma base (g : G) : dist (g • I) I ≤ D g := by
  simp [D,hypGroupDist,dist_nonneg]

lemma di (g : G) : D g⁻¹ = D g := by
  have e (x : H) : dist (g⁻¹ • x) x = dist (g • x) x := by
    rw [← iso g, smul_inv_smul, dist_comm]
  simp [D,hypGroupDist,e]

lemma move (g : G) (z : H) : dist (g • z) I ≤ dist z I + D g :=
  (dist_triangle _ (g • I) _).trans (add_le_add (iso g z I).le (base g))

lemma dm (g h : G) : D (g*h) ≤ D g + D h := by
  have e (x : H) := dist_triangle (g • h • x) (g • x) x
  simp only [iso] at e
  simp only [D,hypGroupDist,one_smul,mul_smul]
  linarith [e I,e hypRef2]

lemma small {f : G → ℝ} (hf : Continuous f) (hz : ∀ g, D g = 0 → f g = 0)
    (hr : 0 < r) : ∃ δ > 0, ∀ g, D g < δ → f g < r := by
  by_contra! h
  have k := (compactD 1).inter_right (isClosed_le (continuous_const (y := r)) hf)
  obtain ⟨g,hg,hf'⟩ := h 1 one_pos
  obtain ⟨x,hx,hm⟩ := k.exists_isMinOn ⟨g,(base g).trans hg.le,hf'⟩ dc.continuousOn
  have xp : 0 < D x := lt_of_le_of_ne (dist_nonneg.trans (base x)) (by
    intro e
    exact hr.not_ge ((show r ≤ f x from hx.2).trans_eq (hz x e.symm)))
  obtain ⟨y,hy,fy⟩ := h _ (lt_min xp one_pos)
  exact (not_le.mpr (lt_min_iff.mp hy).1) (hm (show y ∈ _ from ⟨(base y).trans (lt_min_iff.mp hy).2.le,fy⟩))

lemma act (g h : G) (T : HypPattern L) :
    actPattern g (actPattern h T) = actPattern (g*h) T := by
  simp [actPattern,mul_smul]

lemma one (T : HypPattern L) : actPattern 1 T = T := by simp [actPattern]

def F (r : ℝ) (g : G) (T U : HypPattern L) :=
  ∀ z : H, dist z I < 1/r → ∀ l, (z,l) ∈ T.val ↔ (g • z,l) ∈ U.val
def W (r : ℝ) (g : G) (T U : HypPattern L) :=
  D g < r ∧ F r g T U ∧ F r g⁻¹ U T

lemma rev (w : W r g T U) : W r g⁻¹ U T := by
  simpa only [W,di,inv_inv] using And.intro w.1 (And.intro w.2.2 w.2.1)

def S (T U : HypPattern L) := {(1 : ℝ)} ∪ {r | 0 < r ∧ r < 1 ∧ ∃ g, W r g T U}

lemma td (T U : HypPattern L) : tilingDist T U = sInf (S T U) := by
  simp only [tilingDist,S,W,F,D,actPattern,Set.mem_ofPred_eq,inv_inv]
  simp_rw [iff_comm (a := _ ∈ U.val)]
  congr 1
  ext x
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  grind

lemma low (T U : HypPattern L) : ∀ x ∈ S T U, 0 ≤ x := by
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.le

lemma cap (T U : HypPattern L) : tilingDist T U ≤ 1 := by
  rw [td]
  exact csInf_le ⟨0,low T U⟩ (Or.inl rfl)

lemma upper (hr : 0 < r) (w : W r g T U) : tilingDist T U ≤ r := by
  by_cases a : r < 1
  · rw [td]
    exact csInf_le ⟨0,low T U⟩ (Or.inr ⟨hr,a,g,w⟩)
  exact (cap T U).trans (le_of_not_gt a)

lemma monoF (a : 0 < r) (b : r ≤ s) (w : F r g T U) : F s g T U :=
  fun z hz => w z (hz.trans_le (one_div_le_one_div_of_le a b))

lemma wit (e : tilingDist T U < r) (b : r ≤ 1) : ∃ g, W r g T U := by
  rw [td] at e
  obtain ⟨x,hx,hxr⟩ := exists_lt_of_csInf_lt (show (S T U).Nonempty from ⟨1,Or.inl rfl⟩) e
  rcases hx with hx | ⟨a,_,g,d,p,q⟩
  · exact False.elim ((hxr.trans_le b).ne (show x = 1 from hx))
  exact ⟨g,d.trans hxr,monoF a hxr.le p,monoF a hxr.le q⟩

lemma nn (T U : HypPattern L) : 0 ≤ tilingDist T U := by
  rw [td]
  exact le_csInf ⟨1,Or.inl rfl⟩ (low T U)

lemma bound (a : 0 < r) (b : 0 < s) (c : r+s ≤ 1) :
    1/(r+s) + r ≤ 1/s := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show s * (r+s) ≤ 1 by nlinarith [mul_le_mul_of_nonneg_left c b.le]) a.le]

lemma joinF (a : 0 < r) (b : 0 < s) (c : r+s ≤ 1) (d : D g < r)
    (p : F r g T U) (q : F s h U V) : F (r+s) (h*g) T V := by
  intro z hz l
  rw [mul_smul]
  exact (monoF a (by linarith : r ≤ r+s) p z hz l).trans
    (q _ ((move g z).trans_lt ((add_lt_add hz d).trans_le (bound a b c))) l)

lemma tri (T U V : HypPattern L) :
    tilingDist T V ≤ tilingDist T U + tilingDist U V := by
  by_contra! e
  let δ := (tilingDist T V - (tilingDist T U + tilingDist U V))/3
  let r := tilingDist T U + δ
  let s := tilingDist U V + δ
  have x := nn T U
  have y := nn U V
  have t := cap T V
  have dp : 0 < δ := by unfold δ; linarith
  have a : 0 < r := by unfold r; linarith
  have b : 0 < s := by unfold s; linarith
  have lt : r+s < tilingDist T V := by unfold r s δ; linarith
  have c := (lt.trans_le t).le
  obtain ⟨g,p⟩ := wit (show tilingDist T U < r by unfold r; linarith) (by linarith)
  obtain ⟨h,q⟩ := wit (show tilingDist U V < s by unfold s; linarith) (by linarith)
  apply lt.not_ge
  apply upper (g := h*g) (add_pos a b)
  refine ⟨by linarith [dm h g,p.1,q.1],joinF a b c p.1 p.2.1 q.2.1,?_⟩
  rw [mul_inv_rev,add_comm]
  exact joinF b a (by linarith) (rev q).1 q.2.2 p.2.2

lemma symle (T U : HypPattern L) : tilingDist T U ≤ tilingDist U T := by
  rw [td U T]
  refine le_csInf (show (S U T).Nonempty from ⟨1,Or.inl rfl⟩) ?_
  rintro x (hx | ⟨a,_,g,w⟩)
  · exact (show x = 1 from hx).symm ▸ cap T U
  exact upper a (rev w)

lemma far (z : H) (a : 0 < r) (b : r ≤ 1/(dist z I + 1)) : dist z I < 1/r :=
  (lt_add_one _).trans_le (by simpa using one_div_le_one_div_of_le a b)

lemma sub (e : tilingDist T U ≤ 0) : T.val ⊆ U.val := by
  rintro ⟨z,l⟩ hz
  change z ∈ {x : H | (x,l) ∈ U.val}
  rw [← (U.isClosed_slice l).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,hd,f⟩ := small (f := fun g => dist (g • z) z) (by fun_prop)
    (fun g hg => by simp [rigid hg z]) he
  let r := min 1 (min δ (1/(dist z I + 1)))
  have a : 0 < r := by unfold r; positivity
  obtain ⟨g,w⟩ := wit (e.trans_lt a) (min_le_left _ _)
  exact ⟨g • z,(w.2.1 z (far z a ((min_le_right _ _).trans (min_le_right _ _))) l).mp hz,
    by rw [dist_comm]; exact f g (w.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩

instance met : MetricSpace (HypPattern L) where
  dist := tilingDist
  dist_self T := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_) (nn T T)
    exact upper (g := 1) hr (by simp [W,D,hypGroupDist,F,hr])
  dist_comm T U := le_antisymm (symle T U) (symle U T)
  dist_triangle := tri
  eq_of_dist_eq_zero := by
    intro T U e
    have eq := Set.Subset.antisymm (sub e.le) (sub ((symle U T).trans e.le))
    cases T; cases U; congr

lemma orbitBound (g h : G) (T : HypPattern L) :
    dist (actPattern g T) (actPattern h T) ≤ D (h*g⁻¹) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have a := (dist_nonneg.trans (base _)).trans_lt hr
  apply upper (g := h*g⁻¹) a
  refine ⟨hr,?_,?_⟩ <;> intro z hz l <;> simp [actPattern,mul_smul]

lemma transport (b : 1/r + D h ≤ 1/s) (p : F s g T U) :
    F r (h*g*h⁻¹) (actPattern h T) (actPattern h U) := by
  intro z hz l
  have t := move h⁻¹ z
  rw [di] at t
  simpa [actPattern,mul_smul] using p (h⁻¹ • z) (by linarith) l

lemma fixed (h : G) : Continuous (actPattern (Λ := L) h) := by
  apply Metric.continuous_iff.mpr
  intro T ε he
  let r := ε/2
  have a : 0 < r := half_pos he
  obtain ⟨δ,hd,f⟩ := small (f := fun g => D (h*g*h⁻¹))
    (dc.comp (by fun_prop)) (fun g hg => by simp [D,hypGroupDist,mul_smul,rigid hg]) a
  let s := min 1 (min δ (1/(1/r + D h + 1)))
  have dh := dist_nonneg.trans (base h)
  have sp : 0 < s := by unfold s; positivity
  refine ⟨s,sp,fun U hu => ?_⟩
  obtain ⟨g,w⟩ := wit (T := U) (U := T) hu (min_le_left _ _)
  have b : 1/r + D h ≤ 1/s := by
    have e : s ≤ 1/(1/r + D h + 1) := (min_le_right _ _).trans (min_le_right _ _)
    exact (lt_add_one _).le.trans (by simpa using one_div_le_one_div_of_le sp e)
  refine lt_of_le_of_lt (upper (g := h*g*h⁻¹) a ?_) (half_lt_self he)
  refine ⟨f g (w.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    transport b w.2.1,?_⟩
  simpa [mul_assoc] using transport b w.2.2

lemma joint : Continuous (fun p : G × HypPattern L => actPattern p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have f : Continuous (fun q : G × HypPattern L => D (p.1*q.1⁻¹)) :=
    dc.comp (by fun_prop)
  have h := f.continuousAt (x := p) (gt_mem_nhds
    (show D (p.1*p.1⁻¹) < ε/2 by simpa [D,hypGroupDist] using half_pos he))
  filter_upwards [h, Metric.tendsto_nhds.mp ((fixed p.1).comp continuous_snd).continuousAt
    (ε/2) (half_pos he)] with q hq hq'
  change D (p.1*q.1⁻¹) < ε/2 at hq
  exact (dist_triangle _ (actPattern p.1 q.2) _).trans_lt
    ((add_lt_add ((orbitBound _ _ _).trans_lt hq) hq').trans_eq (add_halves ε))

def closeP (P : Set (H × L)) : HypPattern L where
  val := {p | p.1 ∈ closure {z | (z,p.2) ∈ P}}
  isClosed_slice l := isClosed_closure (s := {z : H | (z,l) ∈ P})

lemma localClose {P : Set (H × L)} {R : ℝ}
    (p : ∀ z : H, dist z I < R → ∀ l, (z,l) ∈ P ↔ (z,l) ∈ T.val)
    (z : H) (hz : dist z I < R) (l : L) :
    (z,l) ∈ (closeP P).val ↔ (z,l) ∈ T.val := by
  change z ∈ closure {x | (x,l) ∈ P} ↔ _
  refine ⟨fun h => ?_,fun h => subset_closure ((p z hz l).mpr h)⟩
  apply isClosed_iff_frequently.mp (T.isClosed_slice l) z
  exact ((mem_closure_iff_frequently.mp h).and_eventually
    (Metric.ball_mem_nhds z (show 0 < R - dist z I by linarith))).mono
      fun x hx => (p x (by
        have := Metric.mem_ball.mp hx.2
        linarith [dist_triangle x z I]) l).mp hx.1

lemma agree (a : 0 < r)
    (p : ∀ z : H, dist z I < 1/r → ∀ l, (z,l) ∈ T.val ↔ (z,l) ∈ U.val) :
    dist T U ≤ r := by
  apply upper (g := 1) a
  simp only [W,F,D,hypGroupDist,one_smul,dist_self,add_zero,inv_one]
  exact ⟨a,p,fun z hz l => (p z hz l).symm⟩

lemma tb {X : Set (HypPattern L)} (fl : HasFLC X) : TotallyBounded X := by
  obtain ⟨B,hB,f⟩ := fl
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  let r := ε/3
  have a : 0 < r := by unfold r; positivity
  obtain ⟨P,hP,p⟩ := f (1/r+B) (by positivity)
  have k := ((compactD B).prod (hP.image closeP).isCompact).image
    (show Continuous (fun q : G × HypPattern L => actPattern q.1⁻¹ q.2) from
      joint.comp (continuous_fst.inv.prodMk continuous_snd))
  obtain ⟨t,ht,cover⟩ := Metric.totallyBounded_iff.mp k.totallyBounded r a
  refine ⟨t,ht,fun T hT => ?_⟩
  obtain ⟨g,b,c⟩ := p T hT
  let A := {x : H × L | x ∈ (actPattern g T).val ∧ dist x.1 I < 1/r+B}
  let U := actPattern g⁻¹ (closeP A)
  obtain ⟨V,hv,d⟩ := Set.mem_iUnion₂.mp (cover (show U ∈ _ from
    ⟨(g,closeP A),⟨b,A,c,rfl⟩,rfl⟩))
  apply Set.mem_iUnion₂.mpr
  refine ⟨V,hv,Metric.mem_ball.mpr ?_⟩
  have u : dist U T ≤ r := by
    apply agree a
    intro z hz l
    have hz' : dist (g • z) I < 1/r+B := by
      linarith [dist_triangle (g • z) (g • I) I, iso g z I]
    have w := localClose (P := A) (T := actPattern g T) (R := 1/r+B)
      (fun x hx m => and_iff_left hx) _ hz' l
    simpa [U,actPattern] using w
  have dv : dist U V < r := Metric.mem_ball.mp d
  rw [dist_comm] at u
  linarith [dist_triangle T U V,show 3*r = ε by unfold r; ring]

lemma stabilized (v : ℕ → HypPattern L)
    (hv : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ z : H, dist z I < R →
      ∀ l, (z,l) ∈ (v n).val ↔ (z,l) ∈ (v (n+1)).val) :
    ∃ T, Tendsto v atTop (𝓝 T) := by
  let P := {p : H × L | ∀ᶠ n in atTop, p ∈ (v n).val}
  refine ⟨closeP P,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let r := ε/2
  have a : 0 < r := half_pos he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv (1/r) (by positivity))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_comm]
  refine lt_of_le_of_lt (agree a (localClose ?_)) (half_lt_self he)
  intro z hz l
  have eq (m : ℕ) (hm : n ≤ m) : (z,l) ∈ (v n).val ↔ (z,l) ∈ (v m).val := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ih.trans (hN m (hn.trans hm) z hz l)
  change (∀ᶠ m in atTop, (z,l) ∈ (v m).val) ↔ _
  constructor
  · intro h
    obtain ⟨m,hm,h'⟩ := (h.and (eventually_ge_atTop n)).exists
    exact (eq m h').mpr hm
  · intro h
    exact (eventually_ge_atTop n).mono fun m hm => (eq m hm).mp h

lemma complete : CompleteSpace (HypPattern L) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let b := fun n : ℕ => (1/2 : ℝ)^n
  have bp (n) : 0 < b n := by unfold b; positivity
  have bz : Tendsto b atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨f,hf,hb⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu b bp
  let t := u ∘ f
  have w (n : ℕ) : ∃ g, W (b n) g (t (n+1)) (t n) :=
    wit (hb n _ (hf.monotone (Nat.le_succ n))) (pow_le_one₀ (by norm_num) (by norm_num))
  choose g hg using w
  let p : ℕ → G := Nat.rec 1 (fun n x => x * g n)
  have step (n) : p (n+1) = p n * g n := rfl
  have bd (n) : D (p n) ≤ 2 - 2*b n := by
    induction n with
    | zero => simp [p,D,hypGroupDist,b]
    | succ n ih =>
      rw [step]
      have e : b (n+1) = b n * (1/2) := pow_succ _ _
      linarith [dm (p n) (g n),(hg n).1]
  let v := fun n => actPattern (p n) (t n)
  have hv : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ z : H, dist z I < R →
      ∀ l, (z,l) ∈ (v n).val ↔ (z,l) ∈ (v (n+1)).val := by
    intro R hR
    filter_upwards [bz.eventually (gt_mem_nhds (show 0 < 1/(R+2) by positivity))] with n hn
    intro z hz l
    have d := move (p n)⁻¹ z
    rw [di] at d
    have a : R+2 ≤ 1/b n := by simpa using one_div_le_one_div_of_le (bp n) hn.le
    have e : dist ((p n)⁻¹ • z) I < 1/b n := by linarith [bd n,bp n]
    simpa [v,step,actPattern,mul_smul] using (hg n).2.2 _ e l
  obtain ⟨T,hT⟩ := stabilized v hv
  let : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : FirstCountableTopology G :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  obtain ⟨x,_,φ,hφ,hx⟩ := (compactD 2).tendsto_subseq (x := p)
    (fun n => (base _).trans (by linarith [bd n,bp n]))
  refine ⟨actPattern x⁻¹ T,tendsto_nhds_of_cauchySeq_of_subseq hu
    (hf.tendsto_atTop.comp hφ.tendsto_atTop) ?_⟩
  have e := joint.continuousAt.tendsto.comp
    (hx.inv.prodMk_nhds (hT.comp hφ.tendsto_atTop))
  simpa [Function.comp_def,v,t,act,one] using e

end
end HypAux

open HypAux

theorem OMA.solution : type_of% @OMA.S_mo_62934.main := by
  intro L
  let : CompleteSpace (HypPattern L) := complete
  refine ⟨met,fun _ _ => rfl,complete,?_,?_,joint⟩
  · intro X hX fl
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨tb fl,hX.isComplete⟩
  intro T fl
  refine ⟨isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(tb fl).closure,isClosed_closure.isComplete⟩,?_⟩
  intro g U hU
  apply closure_minimal (t := (actPattern g) ⁻¹' closure (patternOrbit T))
    _ (isClosed_closure.preimage (fixed g)) hU
  rintro V ⟨h,rfl⟩
  exact subset_closure (show actPattern g (actPattern h T) ∈ patternOrbit T from
    ⟨g*h,act g h T⟩)

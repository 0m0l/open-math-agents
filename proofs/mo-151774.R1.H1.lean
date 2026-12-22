import OMAReductions.R_mo_151774_R1

-- Step mo-151774.R1.H1: hypothesis H1 of reduction mo-151774.R1
-- Credit: @vavo

noncomputable section
open OMA.S_mo_151774
open scoped ENNReal
namespace KernelCorner
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
variable {G Q : Type} [Group G] [Group Q]
abbrev Op (G : Type) := Hilbert G →L[ℂ] Hilbert G

private lemma hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num

-- Coordinate evaluation is continuous, so the graph of any well-defined pullback is closed.
private def pull {A B : Type} (u : B → A)
    (hu : ∀ f : Hilbert A, Summable (fun b => ‖f (u b)‖ ^ (2 : ℝ≥0∞).toReal)) :
    Hilbert A →L[ℂ] Hilbert B := by
  let L : Hilbert A →ₗ[ℂ] Hilbert B :=
    { toFun := fun f => ⟨fun b => f (u b), (memℓp_gen_iff hp).2 (hu f)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L,L.continuous_of_isClosed_graph ?_⟩
  have he : (L.graph : Set (Hilbert A × Hilbert B)) =
      ⋂ b : B, {z | z.1 (u b) = z.2 b} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change z ∈ L.graph ↔ _
    rw [LinearMap.mem_graph_iff,eq_comm]
    exact ⟨fun h b => congrArg (fun f : Hilbert B => f b) h,
      fun h => lp.ext (funext h)⟩
  rw [he]
  apply isClosed_iInter
  intro b
  apply isClosed_eq
  · exact (lp.evalCLM ℂ (fun _ => ℂ) 2 (u b)).continuous.comp continuous_fst
  · exact (lp.evalCLM ℂ (fun _ => ℂ) 2 b).continuous.comp continuous_snd

private def tr (g : G) : Op G :=
  pull (fun x => g⁻¹ * x) fun f =>
    ((lp.memℓp f).summable hp).comp_injective (mul_right_injective _)

private lemma tr_apply (g : G) (f : Hilbert G) (x : G) :
    tr g f x = f (g⁻¹ * x) := rfl

private lemma tr_mul (g h : G) : tr (g*h) = tr g * tr h := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change f ((g*h)⁻¹*x) = f (h⁻¹*(g⁻¹*x))
  rw [mul_inv_rev,mul_assoc]

variable (q : G →* Q) (s : Q → G) (hs : Function.RightInverse s q)
-- A section identifies every fibre with the kernel.
private def coords (hs : Function.RightInverse s q) : q.ker × Q ≃ G where
  toFun z := z.1.val * s z.2
  invFun x := (⟨x * (s (q x))⁻¹, by simp [MonoidHom.mem_ker,hs (q x)]⟩, q x)
  right_inv x := by simp
  left_inv := by
    rintro ⟨k,y⟩
    have h : q k.val = 1 := k.property
    simp [h,hs y]

variable [Fintype q.ker]
private def liftQ (hs : Function.RightInverse s q) : Hilbert Q →L[ℂ] Hilbert G :=
  pull q fun f => by
    apply (coords q s hs).summable_iff.mp
    have h : (fun g : G => ‖f (q g)‖ ^ (2 : ℝ≥0∞).toReal) ∘ coords q s hs =
        fun z : q.ker × Q => ‖f z.2‖ ^ (2 : ℝ≥0∞).toReal := by
      funext z
      have hk : q z.1.val = 1 := z.1.property
      simp [Function.comp,coords,hk,hs z.2]
    rw [h]
    exact (summable_prod_of_nonneg (fun _ => by positivity)).mpr
      ⟨fun _ => (lp.memℓp f).summable hp, (hasSum_fintype _).summable⟩

private def restrictQ (hs : Function.RightInverse s q) : Hilbert G →L[ℂ] Hilbert Q :=
  pull s fun f => ((lp.memℓp f).summable hp).comp_injective hs.injective

private def avg : Op G := (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, tr k.val

private lemma avg_apply (f : Hilbert G) (x : G) :
    avg q f x = (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f (k.val⁻¹*x) := by
  rw [avg,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  simp only [lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sum,Finset.sum_apply,tr_apply]

private lemma avg_left (k : q.ker) : tr k.val * avg q = avg q := by
  unfold avg
  rw [mul_smul_comm,Finset.mul_sum]
  congr 1
  simp_rw [← tr_mul]
  exact Equiv.sum_comp (Equiv.mulLeft k) (fun j : q.ker => tr j.val)

private lemma avg_right (k : q.ker) : avg q * tr k.val = avg q := by
  unfold avg
  rw [smul_mul_assoc,Finset.sum_mul]
  congr 1
  simp_rw [← tr_mul]
  exact Equiv.sum_comp (Equiv.mulRight k) (fun j : q.ker => tr j.val)

private lemma avg_comm (g : G) : avg q * tr g = tr g * avg q := by
  let e : q.ker ≃ q.ker :=
    { toFun k := ⟨g⁻¹*k.val*g, by simp [MonoidHom.mem_ker,show q k.val = 1 from k.property]⟩
      invFun k := ⟨g*k.val*g⁻¹, by simp [MonoidHom.mem_ker,show q k.val = 1 from k.property]⟩
      left_inv := by intro k; ext; simp [mul_assoc]
      right_inv := by intro k; ext; simp [mul_assoc] }
  unfold avg
  rw [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp e (fun j : q.ker => tr g * tr j.val)]
  apply Finset.sum_congr rfl
  intro k _
  rw [← tr_mul,← tr_mul]
  simp [e,← mul_assoc]

private lemma tr_mem (g : G) : tr g ∈ reducedGroupAlgebra G :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨g,tr_apply g⟩)

private lemma avg_mem : avg q ∈ reducedGroupAlgebra G :=
  (reducedGroupAlgebra G).smul_mem (sum_mem fun k _ => tr_mem k.val) _

-- Pass a closed linear condition from translations to the reduced algebra.
private lemma extend {P : Op G → Prop} (closed : IsClosed {x | P x})
    (gen : ∀ g : G, P (tr g)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a)) {x : Op G}
    (hx : x ∈ reducedGroupAlgebra G) : P x := by
  let S := {T : Op G | ∃ g : G, ∀ f y, T f y = f (g⁻¹ * y)}
  change x ∈ closure (Algebra.adjoin ℂ S : Set (Op G)) at hx
  refine closure_minimal ?_ closed hx
  intro a ha
  have ha' : a ∈ (Algebra.adjoin ℂ S).toSubmodule := ha
  rw [show (Algebra.adjoin ℂ S).toSubmodule = _ from OMA.R_mo_151774_R1.translation_span G] at ha'
  change P a
  clear ha
  induction ha' using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g,hg⟩ := ha
    have he : a = tr g := ContinuousLinearMap.ext fun f => lp.ext (funext (hg f))
    exact he.symm ▸ gen g
  | zero => exact zero
  | add a b _ _ ih jh => exact add a b ih jh
  | smul r a _ ih => exact smul r a ih

private lemma central {x : Op G} (hx : x ∈ reducedGroupAlgebra G) :
    avg q * x = x * avg q := by
  refine extend (P := fun t => avg q * t = t * avg q)
    (isClosed_eq (by fun_prop) (by fun_prop)) (avg_comm q) (by simp) ?_ ?_ hx
  · intro a b ha hb; rw [mul_add,add_mul,ha,hb]
  · intro r a ha; rw [mul_smul_comm,smul_mul_assoc,ha]

private lemma tr_one : tr (1 : G) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  rw [tr_apply]
  simp

private lemma avg_lift (hs : Function.RightInverse s q) :
    (avg q).comp (liftQ q s hs) = liftQ q s hs := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  rw [ContinuousLinearMap.comp_apply,avg_apply]
  have he (k : q.ker) : liftQ q s hs f (k.val⁻¹*x) = f (q x) := by
    change f (q (k.val⁻¹*x)) = _
    simp [show q k.val = 1 from k.property]
  simp_rw [he]
  change (Nat.card q.ker : ℂ)⁻¹ • (∑ _k : q.ker, f (q x)) = f (q x)
  have hn : (Nat.card q.ker : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ hn]

private lemma lift_restrict (hs : Function.RightInverse s q) :
    (liftQ q s hs).comp ((restrictQ q s hs).comp (avg q)) = avg q := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  let k : q.ker := ⟨x*(s (q x))⁻¹,by simp [MonoidHom.mem_ker,hs (q x)]⟩
  have hh := congrArg (fun T : Op G => T f x) (avg_left q k)
  change avg q f (k.val⁻¹*x) = avg q f x at hh
  change avg q f (s (q x)) = avg q f x
  simpa [k,mul_assoc] using hh

private lemma intertwine (hs : Function.RightInverse s q) (g : G) :
    (liftQ q s hs).comp (tr (q g)) = (tr g).comp (liftQ q s hs) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change f ((q g)⁻¹*q x) = f (q (g⁻¹*x))
  simp

private lemma sandwich (L : Hilbert Q →L[ℂ] Hilbert G) (R : Hilbert G →L[ℂ] Hilbert Q)
    (h : ∀ y : Q, L.comp ((tr y).comp R) ∈ reducedGroupAlgebra G)
    {x : Op Q} (hx : x ∈ reducedGroupAlgebra Q) :
    L.comp (x.comp R) ∈ reducedGroupAlgebra G := by
  have hc : IsClosed (reducedGroupAlgebra G : Set (Op G)) := isClosed_closure
  refine extend (P := fun t => L.comp (t.comp R) ∈ reducedGroupAlgebra G)
    (hc.preimage (show Continuous (fun t : Op Q => L.comp (t.comp R)) by fun_prop)) h
    (by simp) ?_ ?_ hx
  · intro a b ha hb
    rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
    exact add_mem ha hb
  · intro r a ha
    rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]
    exact (reducedGroupAlgebra G).smul_mem ha r

end KernelCorner

open KernelCorner in
theorem OMA.solution : OMA.R_mo_151774_R1.H1 := by
  intro G Q _ _ _ _ q hq hfin
  let _ := Fintype.ofFinite q.ker
  obtain ⟨s,hs⟩ := hq.hasRightInverse
  let L := liftQ q s hs
  let R := restrictQ q s hs
  let P := avg q
  -- D averages before restricting. Then L D = P and D L = 1.
  let D := R.comp P
  have hLD : L.comp D = P := lift_restrict q s hs
  have hDL : D.comp L = ContinuousLinearMap.id ℂ (Hilbert Q) := by
    rw [show D = R.comp P from rfl,ContinuousLinearMap.comp_assoc,show P.comp L = L from avg_lift q s hs]
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext y
    exact congrArg f (hs y)
  have hP : P ∈ reducedGroupAlgebra G := avg_mem q
  have hPP : P*P = P := by
    change P.comp P = P
    conv_lhs => rhs; rw [← hLD]
    rw [← ContinuousLinearMap.comp_assoc,show P.comp L = L from avg_lift q s hs,hLD]
  refine ⟨⟨P,hP⟩,avg_apply q,Subtype.ext hPP,fun a => Subtype.ext (central q a.property),?_,?_⟩
  · intro hk
    apply Subtype.ext
    change avg q = 1
    let _ : Unique q.ker := uniqueOfSubsingleton 1
    rw [avg, Fintype.sum_unique, show (default : q.ker) = 1 from Subsingleton.elim _ _]
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hk,inferInstance⟩]
    simp [tr_one]
  · -- Sandwiching by L and D sends each quotient translation to a lifted
    -- translation times P. In the opposite direction use R and L.
    have forward (y : Q) : L.comp ((tr y).comp D) ∈ reducedGroupAlgebra G := by
      obtain ⟨g,rfl⟩ := hq y
      rw [← ContinuousLinearMap.comp_assoc,show L.comp (tr (q g)) = (tr g).comp L from
        intertwine q s hs g,ContinuousLinearMap.comp_assoc,hLD]
      exact mul_mem (tr_mem g) hP
    have back (g : G) : R.comp ((tr g).comp L) ∈ reducedGroupAlgebra Q := by
      have hr : R.comp L = ContinuousLinearMap.id ℂ (Hilbert Q) := by
        apply ContinuousLinearMap.ext
        intro f
        apply lp.ext
        funext y
        exact congrArg f (hs y)
      rw [← show L.comp (tr (q g)) = (tr g).comp L from intertwine q s hs g,
        ← ContinuousLinearMap.comp_assoc,hr,ContinuousLinearMap.id_comp]
      exact tr_mem _
    let F : ↥(reducedGroupAlgebra Q) → ↥(reducedGroupAlgebra G) :=
      fun a => ⟨L.comp (a.val.comp D),sandwich L D forward a.property⟩
    refine ⟨F,Continuous.subtype_mk (by fun_prop) _,Subtype.ext hLD,?_,?_⟩
    · intro a b
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro f
      change L (a.val (b.val (D f))) = L (a.val (D (L (b.val (D f)))))
      have he (y : Hilbert Q) : D (L y) = y := DFunLike.congr_fun hDL y
      rw [he]
    · intro x hx
      have hpx : P*x.val = x.val := congrArg Subtype.val hx
      have hxp : x.val*P = x.val := (central q x.property).symm.trans hpx
      refine ⟨⟨R.comp (x.val.comp L),sandwich R L back x.property⟩,?_⟩
      apply Subtype.ext
      change L.comp ((R.comp (x.val.comp L)).comp D) = x.val
      have hxr : x.val.comp P = x.val := hxp
      rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,hLD,hxr]
      have hpx' : P.comp x.val = x.val := hpx
      conv_lhs => arg 2; arg 2; rw [← hpx']
      rw [← ContinuousLinearMap.comp_assoc R P,← ContinuousLinearMap.comp_assoc,hLD,hpx']

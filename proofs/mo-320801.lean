import OMAStatements.S_mo_320801

/-!
Choose an entire function by avoiding countably many smooth families of
interpolation constraints. Parametrize the two points of an involution by
t and -t. The oracle returns their sum. Each new call gives access to at
most one additional parameter at the cost of one additional graph point.
A final reflected point would violate minimality of the initial parameter
excess. The proof includes all polynomial root choices using a countable
collection of smooth local implicit function charts.
-/

noncomputable section

namespace UnaryChain

open OMA.S_mo_320801
open Set Filter Topology Polynomial
open scoped ENNReal

abbrev V (n : ℕ) := Fin n → ℂ

variable {m n : ℕ}

def Entire : Set C(ℂ, ℂ) := {h | Differentiable ℂ h}

lemma entireClosed : IsClosed Entire := by
  rw [isClosed_iff_frequently]
  intro f hf
  have : (𝓝[Entire] f).NeBot := mem_closure_iff_clusterPt.mp (mem_closure_iff_frequently.mpr hf)
  have ht : Tendsto id (𝓝[Entire] f) (𝓝 f) := nhdsWithin_le_nhds
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  apply differentiableOn_univ.mp
  apply h.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_univ
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact (show Differentiable ℂ g from hg).differentiableOn

instance : Nonempty Entire := ⟨⟨0,differentiable_const _⟩⟩
instance : BaireSpace Entire := by
  have := entireClosed.isCompletelyMetrizableSpace
  infer_instance

def grid (i : Fin n) : ℂ := i.val

lemma grid_inj (n : ℕ) : Function.Injective (grid (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℂ) h)

def poly (v : V n) : ℂ[X] := Lagrange.interpolate Finset.univ grid v

def perturb (f : Entire) (v : V n) : Entire :=
  ⟨⟨fun z => f.val z + (poly v).eval z, f.val.continuous.add (poly v).continuous⟩,
    (show Differentiable ℂ f.val from f.property).add (poly v).differentiable⟩

lemma perturb_zero (f : Entire) : perturb f (0 : V n) = f := by
  ext z
  change f.val z + (poly (0 : V n)).eval z = f.val z
  simp [poly]

lemma perturb_cont (f : Entire) : Continuous (perturb (n := n) f) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : V n × ℂ => f.val p.2 + (poly p.1).eval p.2)
  simp only [poly,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
  fun_prop

def recover (f : Entire) (x y : V n) : V n :=
  fun i => (Lagrange.interpolate Finset.univ x (fun j => y j - f.val (x j))).eval (grid i)

lemma recover_eq {f : Entire} {v x y : V n} (hx : Function.Injective x)
    (hy : ∀ i, (perturb f v).val (x i) = y i) : recover f x y = v := by
  have hh : (fun j => y j - f.val (x j)) = fun j => (poly v).eval (x j) := by
    funext j
    rw [← hy j]
    change f.val (x j) + (poly v).eval (x j) - f.val (x j) = _
    ring
  have hl : (poly v).degree < (Finset.univ : Finset (Fin n)).card :=
    Lagrange.degree_interpolate_lt _ (grid_inj n).injOn
  funext i
  unfold recover
  rw [hh,← Lagrange.eq_interpolate hx.injOn hl]
  exact Lagrange.eval_interpolate_at_node _ (grid_inj n).injOn (Finset.mem_univ _)

lemma recover_smooth (f : Entire) (x y : V m → V n) (hx : ContDiff ℝ 1 x)
    (hy : ContDiff ℝ 1 y) {p : V m} (hp : Function.Injective (x p)) :
    ContDiffAt ℝ 1 (fun t => recover f (x t) (y t)) p := by
  have hf : ContDiff ℝ 1 f.val :=
    (show Differentiable ℂ f.val from f.property).contDiff.restrict_scalars ℝ
  apply contDiffAt_pi.mpr
  intro i
  simp only [recover,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_sub,eval_X]
  apply ContDiffAt.sum
  intro j hj
  apply ContDiffAt.mul
  · fun_prop
  · apply contDiffAt_prod
    intro k hk
    have hne : x p j - x p k ≠ 0 :=
      sub_ne_zero.mpr (hp.ne (Finset.mem_erase.mp hk).1.symm)
    fun_prop (disch := assumption)

lemma extendSmooth {x : V m} {f : V m → ℂ} (hf : ContDiffAt ℂ 1 f x) :
    ∃ g : V m → ℂ, ContDiff ℝ 1 g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.eventually (by simp))
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => b y • f y,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : y ∈ tsupport b
    · rw [b.tsupport_eq] at h
      have h' : ContDiffAt ℂ 1 f y := hs h
      have hh := h'.restrict_scalars ℝ
      exact b.contDiffAt.smul hh
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp [show b z = 0 from hz]
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [show b y = 1 from hy]

def peval (p : V n × ℂ) : ℂ := ∑ i, p.1 i * p.2 ^ (i : ℕ)

def Regular (n : ℕ) : Set (V n × ℂ) :=
  {u | peval u = 0 ∧
    ((fderiv ℂ peval u).comp (ContinuousLinearMap.inr ℂ (V n) ℂ)).IsInvertible}

lemma rootLocal (p : V n × ℂ) (hp : p ∈ Regular n) :
    ∃ g : V n → ℂ, ContDiff ℝ 1 g ∧
      ∀ᶠ q in 𝓝 p, peval q = 0 → g q.1 = q.2 := by
  have hf : ContDiffAt ℂ 1 peval p := by unfold peval; fun_prop
  obtain ⟨g,hg,he⟩ := extendSmooth (hf.contDiffAt_implicitFunction one_ne_zero hp.2)
  refine ⟨g,hg,?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hp.2,
    (continuousAt_fst (p := p)).eventually he] with q hq h
  intro h0
  exact h.symm.trans (hq.mp (h0.trans hp.1.symm))

lemma rootList (n : ℕ) (L : Library) :
    ∃ op : ℕ → V n → ℂ, (∀ i, ContDiff ℝ 1 (op i)) ∧
      (∀ i, ∃ j, op j = L.op n i) ∧
      ∀ u ∈ Regular n, ∃ j, op j u.1 = u.2 := by
  classical
  have hh (p : Regular n) :
      ∃ (g : V n → ℂ) (s : Set (V n × ℂ)), ContDiff ℝ 1 g ∧
        s ∈ 𝓝 p.val ∧ ∀ q ∈ s, peval q = 0 → g q.1 = q.2 := by
    obtain ⟨g,hg,he⟩ := rootLocal _ p.property
    exact ⟨g,_,hg,he,fun _ h => h⟩
  choose g s hg hs he using hh
  have hm (p : Regular n) : Subtype.val ⁻¹' s p ∈ 𝓝 p :=
    continuousAt_subtype_val (hs p)
  obtain ⟨T,hT,hc⟩ := TopologicalSpace.countable_cover_nhds hm
  let : Countable T := hT.to_subtype
  obtain ⟨e,he'⟩ := exists_surjective_nat (ℕ ⊕ T)
  let a : ℕ ⊕ T → V n → ℂ := Sum.elim (L.op n) (fun i => g i.val)
  refine ⟨a ∘ e,?_,?_,?_⟩
  · intro i
    change ContDiff ℝ 1 (a (e i))
    cases e i with
    | inl j => exact L.smooth n j
    | inr j => exact hg _
  · intro i
    obtain ⟨j,hj⟩ := he' (.inl i)
    exact ⟨j,by rw [Function.comp_apply,hj]; rfl⟩
  · intro u hu
    have hu' : (⟨u,hu⟩ : Regular n) ∈ ⋃ p ∈ T, Subtype.val ⁻¹' s p := hc.symm ▸ mem_univ _
    obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp hu'
    obtain ⟨j,hj⟩ := he' (.inr ⟨p,hp⟩)
    refine ⟨j,?_⟩
    rw [Function.comp_apply,hj]
    exact he _ _ h hu.1

def coeffs (p : ℂ[X]) : V (p.natDegree + 1) := fun i => p.coeff i.val

lemma regular_poly (p : ℂ[X]) (z : ℂ) (hz : p.eval z = 0)
    (hs : p.derivative.eval z ≠ 0) : (coeffs p,z) ∈ Regular (p.natDegree+1) := by
  have he : peval ∘ (fun u => (coeffs p,u)) = fun u => p.eval u := by
    funext u
    rw [eval_eq_sum_range]
    exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * u ^ i) _
  refine ⟨(congrFun he z).trans hz,?_⟩
  have hf : DifferentiableAt ℂ peval (coeffs p,z) := by unfold peval; fun_prop
  have hd := hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℂ) (coeffs p) z)
  rw [he] at hd
  rw [hd.unique (p.hasDerivAt z).hasFDerivAt]
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hs),?_⟩
  rfl

lemma universal (L₀ : Library) :
    ∃ L : Library, (∀ n i v, Generated L (range v) (L₀.op n i v)) ∧
      ∀ (A : Set ℂ) (p : ℂ[X]) (z : ℂ), Generated L A 1 →
        (∀ j, Generated L A (p.coeff j)) → p ≠ 0 → p.eval z = 0 → Generated L A z := by
  choose op ho hi hu using fun n => rootList n L₀
  let L : Library := ⟨op,ho⟩
  refine ⟨L,?_,?_⟩
  · intro n i v
    obtain ⟨j,hj⟩ := hi n i
    rw [← hj]
    exact Generated.use j v fun k => .base (mem_range_self k)
  · intro A p z hone
    suffices ∀ d : ℕ, ∀ q : ℂ[X], q.natDegree ≤ d →
        (∀ j, Generated L A (q.coeff j)) → q ≠ 0 → q.eval z = 0 → Generated L A z from
      this _ p le_rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro q hd hq h0 hz
      by_cases he : q.derivative.eval z = 0
      · have hn : q.natDegree ≠ 0 := by
          intro h
          rw [eq_C_of_natDegree_eq_zero h,eval_C] at hz
          exact h0 ((eq_C_of_natDegree_eq_zero h).trans (by rw [hz,map_zero]))
        apply ih _ ((natDegree_derivative_lt hn).trans_le hd) q.derivative le_rfl _
          (mt derivative_eq_zero.mp hn) he
        intro j
        rw [coeff_derivative]
        apply (hq _).times
        induction j with
        | zero => simpa
        | succ j hs => simpa using hs.plus hone
      · obtain ⟨j,hj⟩ := hu _ _ (regular_poly q z hz he)
        change op _ j (coeffs q) = z at hj
        rw [← hj]
        exact Generated.use j _ fun k => hq _

def hit (x y : V m → V n) (K : Set (V m)) : Set Entire :=
  {f | ∃ p ∈ K, ∀ i, f.val (x p i) = y p i}

lemma hitClosed {x y : V m → V n} (hx : Continuous x) (hy : Continuous y)
    {K : Set (V m)} (hK : IsCompact K) : IsClosed (hit x y K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (Entire × K) := {q | ∀ i, q.1.val (x q.2.val i) = y q.2.val i}
  have hh : hit x y K = Prod.fst '' S := by
    ext f
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨(f,⟨p,hp⟩),h,rfl⟩
    · rintro ⟨⟨g,p⟩,hp,rfl⟩
      exact ⟨p.val,p.property,hp⟩
  rw [hh]
  apply isClosedMap_fst_of_compactSpace
  have he : S = ⋂ i, {q : Entire × K | q.1.val (x q.2.val i) = y q.2.val i} := by
    ext
    simp [S]
  rw [he]
  apply isClosed_iInter
  intro i
  exact isClosed_eq (by fun_prop) (by fun_prop)

lemma thin {x y : V m → V n} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hlt : m < n) {K : Set (V m)} (hK : IsCompact K) (hi : ∀ p ∈ K, Function.Injective (x p)) :
    IsNowhereDense (hit x y K) := by
  rw [(hitClosed hx.continuous hy.continuous hK).isNowhereDense_iff,
    Set.eq_empty_iff_forall_notMem]
  intro f hf
  let R : V m → V n := fun p => recover f (x p) (y p)
  have hd : dimH (R '' K) ≤ dimH K := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro p hp
    obtain ⟨C,t,ht,hl⟩ := (recover_smooth f x y hx hy (hi p hp)).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  have hd' : dimH (R '' K) < Module.finrank ℝ (V n) := by
    refine lt_of_le_of_lt (hd.trans (dimH_mono (subset_univ _))) ?_
    rw [Real.dimH_univ_eq_finrank]
    apply Nat.cast_lt.mpr
    simp [V,Module.finrank_pi_fintype,Complex.finrank_real_complex,hlt]
  let U := perturb (n := n) f ⁻¹' interior (hit x y K)
  have hu : IsOpen U := isOpen_interior.preimage (perturb_cont _)
  have h0 : (0 : V n) ∈ U := by
    change perturb f (0 : V n) ∈ interior (hit x y K)
    rwa [perturb_zero]
  obtain ⟨v,hn,hv⟩ := (dense_compl_of_dimH_lt_finrank hd').exists_mem_open hu ⟨_,h0⟩
  obtain ⟨p,hp,h⟩ := (show perturb f v ∈ hit x y K from interior_subset hv)
  exact hn ⟨p,hp,recover_eq (hi p hp) h⟩

lemma rare {x y : V m → V n} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hlt : m < n) : IsMeagre (hit x y {p | Function.Injective (x p)}) := by
  let U := {p | Function.Injective (x p)}
  have hu : IsOpen U := by
    have he : U = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≠ j, {p | x p i ≠ x p j} := by
      ext p
      simp only [U,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h i j hij => h.ne hij,fun h i j he => by_contra fun hn => h i j hn he⟩
    rw [he]
    have hx' := hx.continuous
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) (by fun_prop)
  have := hu.locallyCompactSpace
  obtain ⟨K,hK,he⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := U)).mpr inferInstance
  apply IsMeagre.mono (s := ⋃ i, hit x y (K i))
  · rintro f ⟨p,hp,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show p ∈ ⋃ i, K i by rw [he]; exact hp)
    exact mem_iUnion.mpr ⟨i,p,hi,h⟩
  exact isMeagre_iUnion fun i => (thin hx hy hlt (hK i)
    (fun p hp => show p ∈ U by rw [← he]; exact mem_iUnion.mpr ⟨i,hp⟩)).isMeagre

inductive Recipe (m : ℕ)
  | var (i : Fin m)
  | const (i : ℕ)
  | sub (a b : Recipe m)
  | add (a b : Recipe m)
  | mul (a b : Recipe m)
  | op (k i : ℕ) (u : Fin k → Recipe m)

def stage (m : ℕ) : ℕ → Set (Recipe m)
  | 0 => range (Recipe.var (m := m)) ∪ range Recipe.const
  | d+1 =>
    let S := stage m d
    S ∪ image2 .sub S S ∪ image2 .add S S ∪ image2 .mul S S ∪
      ⋃ (k : ℕ) (i : ℕ), range (fun u : Fin k → S => Recipe.op k i (fun j => (u j).val))

lemma stage_mono : Monotone (stage m) := by
  apply monotone_nat_of_le_succ
  intro d a ha
  exact Or.inl (Or.inl (Or.inl (Or.inl ha)))

lemma stage_in (a : Recipe m) : ∃ d, a ∈ stage m d := by
  induction a with
  | var i => exact ⟨0,Or.inl ⟨i,rfl⟩⟩
  | const i => exact ⟨0,Or.inr ⟨i,rfl⟩⟩
  | sub a b ha hb | add a b ha hb | mul a b ha hb =>
    obtain ⟨d,hd⟩ := ha
    obtain ⟨e,he⟩ := hb
    have hu := stage_mono (le_max_left d e) hd
    have hv := stage_mono (le_max_right d e) he
    refine ⟨max d e + 1,?_⟩
    simp only [stage,mem_union]
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a,hu,b,hv,rfl⟩)))
    | exact Or.inl (Or.inl (Or.inr ⟨a,hu,b,hv,rfl⟩))
    | exact Or.inl (Or.inr ⟨a,hu,b,hv,rfl⟩)
  | op k i u hu =>
    choose d hd using hu
    let e := Finset.univ.sup d
    have he (j) : d j ≤ e := Finset.le_sup (f := d) (Finset.mem_univ j)
    exact ⟨e+1,Or.inr (mem_iUnion₂.mpr ⟨k,i,(fun j => ⟨u j,stage_mono (he j) (hd j)⟩),rfl⟩)⟩

instance (m : ℕ) : Countable (Recipe m) := by
  have hc (d : ℕ) : (stage m d).Countable := by
    induction d with
    | zero => exact (countable_range (Recipe.var (m := m))).union (countable_range _)
    | succ d ih =>
      have := ih.to_subtype
      exact (((ih.union (ih.image2 ih _)).union (ih.image2 ih _)).union
        (ih.image2 ih _)).union (countable_iUnion fun k => countable_iUnion fun i => countable_range (fun u : Fin k → stage m d => Recipe.op k i (fun j => (u j).val)))
  have he : (⋃ d, stage m d) = univ :=
    eq_univ_of_forall fun a => mem_iUnion.mpr (stage_in a)
  exact countable_univ_iff.mp (he ▸ countable_iUnion hc)


variable {L : Library} {A B : Set ℂ}

def run (L : Library) : Recipe m → V m → ℂ
  | .var i, p => p i
  | .const i, _ => TopologicalSpace.denseSeq ℂ i
  | .sub a b, p => run L a p - run L b p
  | .add a b, p => run L a p + run L b p
  | .mul a b, p => run L a p * run L b p
  | .op k i u, p => L.op k i (fun j => run L (u j) p)

lemma smoothRun (L : Library) (a : Recipe m) : ContDiff ℝ 1 (run L a) := by
  induction a with
  | const i => exact contDiff_const
  | var i => exact contDiff_apply ℝ ℂ i
  | sub a b ha hb => exact ha.sub hb
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | op k i u hu =>
    exact (L.smooth k i).comp (show ContDiff ℝ 1 (fun p j => run L (u j) p)
      from contDiff_pi.mpr hu)

lemma represent (p : V m) {z : ℂ} (h : Generated L (range p) z) :
    ∃ a : Recipe m, run L a p = z := by
  induction h with
  | standard i => exact ⟨.const i,rfl⟩
  | base h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨.var i,rfl⟩
  | minus _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨.sub a b,rfl⟩
  | plus _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨.add a b,rfl⟩
  | times _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨.mul a b,rfl⟩
  | @use k i u _ hu =>
    choose a ha using hu
    exact ⟨.op k i a,congrArg (L.op k i) (funext ha)⟩

lemma promote {z : ℂ} (hz : Generated L A z) (h : ∀ a ∈ A, Generated L B a) :
    Generated L B z := by
  induction hz with
  | standard i => exact .standard i
  | base ha => exact h _ ha
  | minus _ _ hx hy => exact hx.minus hy
  | plus _ _ hx hy => exact hx.plus hy
  | times _ _ hx hy => exact hx.times hy
  | use i u _ h => exact .use i u h

lemma enlarge {z : ℂ} (hz : Generated L A z) (h : A ⊆ B) : Generated L B z :=
  promote hz fun _ ha => .base (h ha)

lemma listParams (P : Finset ℂ) :
    ∃ p : V P.card, Function.Injective p ∧ range p = (P : Set ℂ) := by
  let e := P.equivFin.symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    (e.surjective.range_comp Subtype.val).trans Subtype.range_val⟩

lemma few (L : Library) (P : Finset ℂ) : {z | Generated L P z}.Countable := by
  obtain ⟨p,_,hp⟩ := listParams P
  rw [← hp]
  exact (countable_range (fun a => run L a p)).mono (fun z hz => represent p hz)

def Predicted (L : Library) (a : Fin n → Recipe m) : V m → V n :=
  fun p i => run L (a i) p

def bad (L : Library) (m n : ℕ) : Set Entire :=
  ⋃ (_ : m < n), ⋃ a : Fin n → Recipe m, ⋃ b : Fin n → Recipe m, hit (Predicted L a) (Predicted L b)
    {p | Function.Injective (Predicted L a p)}

def Describes (L : Library) (h : ℂ → ℂ) (P T : Finset ℂ) :=
  ∀ t ∈ T, Generated L P t ∧ Generated L P (h t)

def Sparse (L : Library) (h : ℂ → ℂ) :=
  ∀ P T : Finset ℂ, Describes L h P T → T.card ≤ P.card

lemma generic (L : Library) : ∃ f : Entire, Sparse L f.val := by
  have hd {m n} (a : Fin n → Recipe m) : ContDiff ℝ 1 (Predicted L a) :=
    contDiff_pi.mpr fun i => smoothRun L (a i)
  have hM : IsMeagre (⋃ m, ⋃ n, bad L m n) :=
    isMeagre_iUnion fun m => isMeagre_iUnion fun n => isMeagre_iUnion fun h =>
      isMeagre_iUnion fun a => isMeagre_iUnion fun b => rare (hd a) (hd b) h
  obtain ⟨f,hf⟩ : ∃ f, f ∉ ⋃ m, ⋃ n, bad L m n := by
    by_contra! h
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
      (hM.mono (fun x _ => h x))
  refine ⟨f,?_⟩
  intro P T ht
  by_contra! hlt
  obtain ⟨p,_,hp⟩ := listParams P
  obtain ⟨t,hi,he⟩ := listParams T
  have hh (i) := ht (t i) (show t i ∈ (T : Set ℂ) by rw [← he]; exact mem_range_self i)
  rw [← hp] at hh
  choose a ha using fun i => represent p (hh i).1
  choose b hb using fun i => represent p (hh i).2
  have h1 : Predicted L a p = t := funext ha
  apply hf
  refine mem_iUnion₂.mpr ⟨P.card,T.card,?_⟩
  exact mem_iUnion.mpr ⟨hlt,mem_iUnion₂.mpr ⟨a,b,p,
    (show Function.Injective (Predicted L a p) by rwa [h1]),fun i => by rw [h1]; exact (hb i).symm⟩⟩

variable {h : ℂ → ℂ} {P Q T U : Finset ℂ}

lemma desc_mono (hh : Describes L h P T) (hp : P ⊆ Q) : Describes L h Q T :=
  fun i hi => ⟨enlarge (hh i hi).1 hp,enlarge (hh i hi).2 hp⟩

lemma desc_add (hh : Describes L h P T) {t : ℂ}
    (ht : Generated L P t) (hy : Generated L P (h t)) : Describes L h P (insert t T) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact ⟨ht,hy⟩
  exact hh _ hi

/-- Minimize the excess of parameters over known graph points. -/
lemma core (hs : Sparse L h) (A : Finset ℂ) :
    ∃ P T : Finset ℂ, A ⊆ P ∧ Describes L h P T ∧
      ∀ R W : Finset ℂ, T ⊆ W → Describes L h (P ∪ R) W →
        W.card ≤ T.card + R.card := by
  classical
  let Ok := fun d : ℕ => ∃ P T : Finset ℂ, A ⊆ P ∧ Describes L h P T ∧ P.card - T.card = d
  have he : ∃ d, Ok d := ⟨_,A,∅,Finset.Subset.refl _,fun i hi => by simp at hi,rfl⟩
  obtain ⟨P,T,ha,hd,hmin⟩ := Nat.find_spec he
  refine ⟨P,T,ha,hd,?_⟩
  intro R W _ hw
  have hl := Nat.find_min' he (show Ok ((P ∪ R).card - W.card) from
    ⟨P ∪ R,W,ha.trans Finset.subset_union_left,hw,rfl⟩)
  have := Finset.card_union_le P R
  have := hs (P ∪ R) W hw
  omega

def point (h : ℂ → ℂ) (t : ℂ) := t + h (t ^ 2)
def total (h : ℂ → ℂ) (t : ℂ) := h (t ^ 2) + h (t ^ 2)

lemma reflected (h : ℂ → ℂ) (t : ℂ) :
    total h t - point h t = point h (-t) := by
  simp only [point,total,neg_sq]
  ring

/-- Record one parameter for each new graph point, excluding the
point whose reflected value we are trying to compute. -/
def Trace (L : Library) (h : ℂ → ℂ) (P T : Finset ℂ) (t y : ℂ) : Prop :=
  ∃ Q W : Finset ℂ, T ⊆ W ∧ t ^ 2 ∉ W ∧ T.card + Q.card ≤ W.card ∧
    Describes L h (P ∪ Q) W ∧ Generated L (P ∪ Q : Finset ℂ) y

lemma restart (hd : Describes L h P T) {t r : ℂ} (ht : t ^ 2 ∉ T)
    (hr : Generated L P r) : Trace L h P T t r := by
  exact ⟨∅,T,Finset.Subset.refl _,ht,by simp,by simpa using hd,by simpa using hr⟩

lemma nextCall {t u : ℂ} (he : u ^ 2 ≠ t ^ 2)
    (hp : Trace L h P T t (point h u)) : Trace L h P T t (total h u) := by
  classical
  obtain ⟨Q,W,hw,hn,hc,hd',hy⟩ := hp
  by_cases hm : u ^ 2 ∈ W
  · have hh := (hd' _ hm).2
    exact ⟨Q,W,hw,hn,hc,hd',hh.plus hh⟩
  let B := P ∪ insert u Q
  have sub : P ∪ Q ⊆ B := Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _)
  have hu : Generated L B u := .base (by simp [B])
  have hz : Generated L B (h (u^2)) := by
    have hh := (enlarge hy sub).minus hu
    simpa [point] using hh
  refine ⟨insert u Q,insert (u^2) W,hw.trans (Finset.subset_insert _ _),
    by simp [he.symm,hn],?_,?_,hz.plus hz⟩
  · rw [Finset.card_insert_of_notMem hm]
    have := Finset.card_insert_le u Q
    omega
  · exact desc_add (desc_mono hd' sub) (by rw [sq]; exact hu.times hu) hz

lemma closeTrace {t : ℂ} (half : (1/2 : ℂ) ∈ P)
    (hmin : ∀ R W : Finset ℂ, T ⊆ W → Describes L h (P ∪ R) W →
        W.card ≤ T.card + R.card)
    (hr : Generated L P (point h t) ∨ Generated L P (total h t))
    (ht : Trace L h P T t (point h (-t))) : False := by
  obtain ⟨Q,W,hw,hn,hc,hd,hy⟩ := ht
  have hb : Generated L (P ∪ Q : Finset ℂ) (1/2) := .base (Finset.mem_union.mpr (Or.inl half))
  have hx : Generated L (P ∪ Q : Finset ℂ) (point h t) := by
    rcases hr with hx|hs
    · exact enlarge hx Finset.subset_union_left
    · have he : total h t - point h (-t) = point h t := by rw [← reflected]; ring
      rw [← he]
      exact (enlarge hs Finset.subset_union_left).minus hy
  have hu : Generated L (P ∪ Q : Finset ℂ) t := by
    have he : (point h t - point h (-t)) * (1/2) = t := by simp only [point,neg_sq]; ring
    rw [← he]
    exact (hx.minus hy).times hb
  have hv : Generated L (P ∪ Q : Finset ℂ) (h (t^2)) := by
    simpa [point] using hx.minus hu
  have hl := hmin Q _ (hw.trans (Finset.subset_insert (t^2) W))
    (desc_add hd (by rw [sq]; exact hu.times hu) hv)
  rw [Finset.card_insert_of_notMem hn] at hl
  omega

variable {D U S : Set ℂ} {g y : ℂ → ℂ}

lemma contChain (hg : ContinuousOn g D) (hy : Chain L A D U g y) : ContinuousOn y U := by
  induction hy with
  | start => exact continuousOn_id
  | unary _ hc _ _ => exact hc
  | special _ hm ih => exact hg.comp ih hm

lemma traceChain (hh : Differentiable ℂ h) (hg : ContinuousOn g D)
    (link : ∀ z ∈ D, ∃ t, z = point h t ∧ g z = total h t)
    (hd : Describes L h P T) (ha : A ⊆ ↑P)
    (hy : Chain L A D U g y) (hs : IsOpen S) (hne : S.Nonempty)
    (hm : MapsTo (point h) S U) :
    ∃ V ⊆ S, IsOpen V ∧ V.Nonempty ∧ ∃ w, (w = point h ∨ w = total h) ∧
      ∀ t ∈ V, t^2 ∉ T → Generated L P (w t) → Trace L h P T t (y (point h t)) := by
  induction hy with
  | start =>
    exact ⟨S,Subset.rfl,hs,hne,point h,Or.inl rfl,fun _ _ ht hr => restart hd ht hr⟩
  | @unary y z hprev _ hop ih =>
    obtain ⟨V,hv,hvo,hvn,w,hw,hi⟩ := ih
    refine ⟨V,hv,hvo,hvn,w,hw,?_⟩
    intro t ht hn hr
    obtain ⟨Q,W,h1,h2,h3,h4,h5⟩ := hi t ht hn hr
    refine ⟨Q,W,h1,h2,h3,h4,promote (hop _ (hm (hv ht))) ?_⟩
    intro a ha'
    rcases mem_insert_iff.mp ha' with rfl|ha'
    · exact h5
    exact .base (Finset.mem_union.mpr (Or.inl (ha ha')))
  | @special y hprev hm' ih =>
    obtain ⟨V,hv,hvo,hvn,w,hw,hi⟩ := ih
    by_cases he : ∀ t ∈ V, g (y (point h t)) = total h t
    · refine ⟨V,hv,hvo,hvn,total h,Or.inr rfl,?_⟩
      intro t ht hn hr
      rw [Function.comp_apply,he _ ht]
      exact restart hd hn hr
    push Not at he
    obtain ⟨t,ht,hn⟩ := he
    let a := fun s => g (y (point h s)) - total h s
    have hc : ContinuousOn a V := by
      have hp : Continuous (point h) := continuous_id.add
        (hh.continuous.comp (continuous_id.pow 2))
      have ht' : Continuous (total h) := by
        have hhc := hh.continuous
        unfold total
        fun_prop
      exact ((hg.comp (contChain hg hprev) hm').comp hp.continuousOn
        (hm.mono_left hv)).sub ht'.continuousOn
    refine ⟨V ∩ a ⁻¹' ({0}ᶜ),inter_subset_left.trans hv,
      hc.isOpen_inter_preimage hvo isClosed_singleton.isOpen_compl,
      ⟨t,ht,sub_ne_zero.mpr hn⟩,w,hw,?_⟩
    intro s hss hns hrs
    have htr := hi s hss.1 hns hrs
    obtain ⟨u,hu,hu'⟩ := link _ (hm' (hm (hv hss.1)))
    rw [hu] at htr
    rw [Function.comp_apply,hu']
    apply nextCall _ htr
    intro heq
    have hzero : a s = 0 := by simp [a,hu',total,heq]
    exact hss.2 hzero

lemma point_open (hh : Differentiable ℂ h) : IsOpenMap (point h) := by
  have hp : Differentiable ℂ (point h) := by unfold point; fun_prop
  rcases (hp.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with ⟨a,ha⟩|ho
  · have he := (ha 1).trans (ha (-1)).symm
    norm_num [point] at he
  exact ho

lemma outside (T : Finset ℂ) (hs : IsOpen S) (hne : S.Nonempty) :
    ∃ V ⊆ S, IsOpen V ∧ V.Nonempty ∧ ∀ t ∈ V, t^2 ∉ T := by
  let a := fun z : ℂ => z ^ 2
  have hd : Differentiable ℂ a := by unfold a; fun_prop
  have ho : IsOpenMap a := by
    rcases (hd.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with ⟨b,hb⟩|ho
    · have he := (hb 0).trans (hb 1).symm
      simp [a] at he
    exact ho
  refine ⟨S ∩ a ⁻¹' (T : Set ℂ)ᶜ,inter_subset_left,
    hs.inter (T.finite_toSet.isClosed.isOpen_compl.preimage hd.continuous),?_,
    fun _ ht => ht.2⟩
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  apply infinite_of_mem_nhds (a x) ((ho _ hs).mem_nhds (mem_image_of_mem a hx))
  apply T.finite_toSet.subset
  rintro _ ⟨y,hy,rfl⟩
  exact by_contra fun h => hn ⟨y,hy,h⟩

lemma selectSeed {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (h0 : w 0 ∈ P) (hs : IsOpen S) (hne : S.Nonempty) :
    ∃ t ∈ S, Generated L P (w t) := by
  rcases (hw.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with ⟨a,ha⟩|ho
  · obtain ⟨t,ht⟩ := hne
    exact ⟨t,ht,.base (by rw [ha t,← ha 0]; exact h0)⟩
  have hd : Dense (range (TopologicalSpace.denseSeq ℂ)) := TopologicalSpace.denseRange_denseSeq ℂ
  obtain ⟨_,⟨i,rfl⟩,t,ht,he⟩ := hd.exists_mem_open (ho S hs) (hne.image w)
  exact ⟨t,ht,he.symm ▸ Generated.standard i⟩

lemma blocked (hh : Differentiable ℂ h) (hs : Sparse L h)
    (hg : ContinuousOn g D)
    (link : ∀ z ∈ D, ∃ t, z = point h t ∧ g z = total h t)
    (hS : IsOpen S) (hne : S.Nonempty) (hm : MapsTo (point h) S U)
    (hev : ∀ t ∈ S, g (point h t) = total h t)
    (ha : A.Finite) : ¬ Chain L A D U g (fun z => g z - z) := by
  classical
  intro hc
  obtain ⟨P,T,ha',hd,hmin⟩ := core hs (insert (1/2) (insert (point h 0) (insert (total h 0) ha.toFinset)))
  have hb : (1/2 : ℂ) ∈ P := ha' (by simp)
  have hc' : A ⊆ (P : Set ℂ) := fun x hx => ha' (by simp [hx])
  obtain ⟨S',hs',ho,hn,hout⟩ := outside T hS hne
  obtain ⟨V,hv,hvo,hvn,w,hw,hi⟩ :=
    traceChain hh hg link hd hc' hc ho hn (hm.mono_left hs')
  have hw' : Differentiable ℂ w ∧ w 0 ∈ P := by
    rcases hw with rfl|rfl
    · exact ⟨by unfold point; fun_prop,ha' (by simp)⟩
    · exact ⟨by unfold total; fun_prop,ha' (by simp)⟩
  obtain ⟨t,ht,hr⟩ := selectSeed (L := L) hw'.1 hw'.2 hvo hvn
  have htr := hi t ht (hout t (hv ht)) hr
  rw [hev _ (hs' (hv ht)),reflected] at htr
  apply closeTrace hb hmin _ htr
  rcases hw with rfl|rfl
  · exact Or.inl hr
  exact Or.inr hr

lemma chart (hh : Differentiable ℂ h) :
    ∃ (S : Set ℂ) (b : ℂ → ℂ), IsOpen S ∧ IsConnected S ∧ (∀ t ∈ S, -t ∈ S) ∧
      ∀ t ∈ S, b (point h t) = t ∧ DifferentiableAt ℂ b (point h t) := by
  have hp : Differentiable ℂ (point h) := by unfold point; fun_prop
  have h0 : deriv (point h) 0 ≠ 0 := by
    have hu : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ))
    have hd := (hasDerivAt_id' (0 : ℂ)).add ((hh _).hasDerivAt.comp (0 : ℂ) hu)
    have hd' : HasDerivAt (point h) 1 0 := by
      rw [mul_zero,add_zero] at hd
      exact hd
    rw [hd'.deriv]
    exact one_ne_zero
  have ha := hp.analyticAt 0
  let b := ha.hasStrictDerivAt.localInverse _ _ _ h0
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), b (point h t) = t :=
    ha.hasStrictDerivAt.eventually_left_inverse h0
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ b (point h t) :=
    (hp 0).continuousAt.eventually (ha.analyticAt_localInverse h0).eventually_analyticAt
  obtain ⟨s,hs,ho,hm⟩ := eventually_nhds_iff.mp (h1.and h2)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hm)
  refine ⟨Metric.ball 0 r,b,Metric.isOpen_ball,
    ⟨⟨0,Metric.mem_ball_self hr⟩,(convex_ball (0 : ℂ) r).isPreconnected⟩,
    fun t ht => by simpa [Metric.mem_ball] using ht,?_⟩
  intro t ht
  exact ⟨(hs t (hr' ht)).1,(hs t (hr' ht)).2.differentiableAt⟩

end UnaryChain

open UnaryChain Set

theorem OMA.solution : type_of% @OMA.S_mo_320801.main := by
  intro L₀
  obtain ⟨L,hl,hr⟩ := universal L₀
  refine ⟨L,hl,hr,?_⟩
  obtain ⟨H,hs⟩ := generic L
  let h : ℂ → ℂ := H.val
  have hh : Differentiable ℂ h := H.property
  obtain ⟨S,b,ho,h0,hneg,hb⟩ := chart hh
  let D := point h '' S
  let g := total h ∘ b
  let f := fun z => g z - z
  have hp : Differentiable ℂ (point h) := by unfold point; fun_prop
  have he (t) (ht : t ∈ S) : g (point h t) = total h t := by
    rw [show g = total h ∘ b from rfl,Function.comp_apply,(hb t ht).1]
  have hf (t) (ht : t ∈ S) : f (point h t) = point h (-t) := by
    unfold f
    rw [he t ht,reflected]
  have hmap : MapsTo f D D := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨-t,hneg _ ht,(hf t ht).symm⟩
  have hi : ∀ z ∈ D, f (f z) = z := by
    rintro _ ⟨t,ht,rfl⟩
    rw [hf t ht,hf _ (hneg _ ht),neg_neg]
  have hg : DifferentiableOn ℂ g D := by
    rintro _ ⟨t,ht,rfl⟩
    have hu : Differentiable ℂ (total h) := by unfold total; fun_prop
    exact ((hu _).comp _ (hb t ht).2).differentiableWithinAt
  refine ⟨D,g,point_open hh _ ho,h0.image _ hp.continuous.continuousOn,hg,hg.sub differentiableOn_id,
    ⟨hmap,?_,?_⟩,hi,?_⟩
  · intro x hx y hy he
    exact (hi x hx).symm.trans ((congrArg f he).trans (hi y hy))
  · intro y hy
    exact ⟨f y,hmap hy,hi y hy⟩
  intro A U ha hU hn hu
  apply blocked (S := S ∩ point h ⁻¹' U) hh hs hg.continuousOn _
    (ho.inter (hU.preimage hp.continuous)) _ (fun _ ht => ht.2) (fun _ ht => he _ ht.1) ha
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,rfl,he _ ht⟩
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨t,ht,rfl⟩ := hu hz
    exact ⟨t,ht,hz⟩

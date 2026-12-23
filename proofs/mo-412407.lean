import OMAStatements.S_mo_412407

-- Credit: @AgenticEdge-CA
open OMA.S_mo_412407 Set

namespace Superposition

variable {X : Type} [TopologicalSpace X]

private theorem contClone (X : Type) [TopologicalSpace X] : IsClone (contOps X) := by
  constructor
  · intro k i
    exact continuous_apply i
  · intro g hg k h hh
    exact (show Continuous g.2 from hg).comp
      (continuous_pi_iff.mpr fun i => show Continuous (h i) from hh i)

private theorem unarySub (X : Type) [TopologicalSpace X] : unaryOps X ⊆ contOps X :=
  fun _ hf => hf.2

private theorem generate {F : Set (Op X)} (hc : F ⊆ contOps X)
    (h : ∀ S : Set (Op X), IsClone S → unaryOps X ⊆ S → F ⊆ S → contOps X ⊆ S) :
    generatedClone (F ∪ unaryOps X) = contOps X := by
  refine Subset.antisymm (sInter_subset_of_mem ?_) (subset_sInter ?_)
  · exact ⟨union_subset hc (unarySub X), contClone X⟩
  · intro S hS
    exact h S hS.2 (fun _ hf => hS.1 (.inr hf)) (fun _ hf => hS.1 (.inl hf))

private theorem upper {n : ℕ} (a : Fin n → Op X) (ha : ∀ i, a i ∈ contOps X)
    (gen : ∀ S : Set (Op X), IsClone S → unaryOps X ⊆ S →
      (∀ i, a i ∈ S) → contOps X ⊆ S) :
    superpositionNumber X ≤ (n : Cardinal) := by
  have hc : range a ⊆ contOps X := by rintro _ ⟨i,rfl⟩; exact ha i
  have hg := generate hc (fun S hS hu hf => gen S hS hu fun i => hf (mem_range_self i))
  apply le_trans (b := Cardinal.mk (range a))
  · exact csInf_le' ⟨range a, hc, rfl, hg⟩
  · simpa only [Cardinal.mk_fin] using (Cardinal.mk_range_le (f := a))

private def Realizes (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M),
    IsTopManifold M ∧ ConnectedSpace M ∧ superpositionNumber M = n

private theorem zeroCase : Realizes 0 := by
  let X := ↥(halfSpace 0)
  have : Nonempty X := ⟨⟨0, fun i => Fin.elim0 i⟩⟩
  have : Subsingleton X := by
    constructor
    intro x y
    apply Subtype.ext
    ext i
    exact Fin.elim0 i
  refine ⟨X, inferInstance, ⟨inferInstance, inferInstance, 0, fun x =>
    ⟨univ, isOpen_univ, mem_univ x, univ, isOpen_univ, ⟨Homeomorph.refl _⟩⟩⟩,
    inferInstance, le_antisymm ?_ (by simp)⟩
  refine upper (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) ?_
  rintro S hS _ _ ⟨k, f⟩ _
  have he : f = fun x => x 0 := Subsingleton.elim _ _
  rw [he]
  exact hS.1 k 0

-- If each of n proper subclones must be escaped, and a continuous
-- operation can escape at most one, every generating set has size at least n.
private theorem lower {n : ℕ} (S : Fin n → Set (Op X)) (hs : ∀ i, IsClone (S i))
    (hu : ∀ i, unaryOps X ⊆ S i) (hp : ∀ i, ¬ contOps X ⊆ S i)
    (hd : ∀ f ∈ contOps X, ∀ i j, f ∉ S i → f ∉ S j → i = j) :
    (n : Cardinal) ≤ superpositionNumber X := by
  apply le_csInf
  · exact ⟨_, contOps X, Subset.rfl, rfl, generate Subset.rfl (fun _ _ _ h => h)⟩
  rintro _ ⟨F,hF,rfl,hgen⟩
  have chooseF (i : Fin n) : ∃ f : F, f.val ∉ S i := by
    by_contra! hn
    apply hp i
    rw [← hgen]
    exact sInter_subset_of_mem ⟨union_subset (fun f hf => hn ⟨f,hf⟩) (hu i), hs i⟩
  choose f hf using chooseF
  have hinj : Function.Injective f := by
    intro i j he
    exact hd _ (hF (f i).property) i j (hf i) (he.symm ▸ hf j)
  simpa only [Cardinal.mk_fin] using Cardinal.mk_le_of_injective hinj

private def dependsOne (X : Type) : Set (Op X) :=
  {f | ∃ i : Fin (f.1 + 1), ∀ x y, x i = y i → f.2 x = f.2 y}

private theorem oneLe {a b : X} (m : X → X → X)
    (hc : Continuous (fun x : Fin 2 → X => m (x 0) (x 1)))
    (hl : m a a ≠ m a b) (hr : m a a ≠ m b a) :
    1 ≤ superpositionNumber X := by
  rw [← Nat.cast_one (R := Cardinal)]
  apply lower (fun _ => dependsOne X)
  · intro _
    constructor
    · exact fun k i => ⟨i, fun _ _ h => h⟩
    · rintro g ⟨i,hi⟩ k h hh
      obtain ⟨j,hj⟩ := hh i
      exact ⟨j, fun x y hxy => hi _ _ (hj x y hxy)⟩
  · rintro _ ⟨k,f⟩ ⟨hk,_⟩
    change k = 0 at hk
    subst k
    exact ⟨0, fun x y h => congrArg f (funext fun i => by fin_cases i; exact h)⟩
  · intro _ h
    obtain ⟨i,hi⟩ := h (a := (⟨1, fun x => m (x 0) (x 1)⟩ : Op X)) hc
    change Fin 2 at i
    fin_cases i
    · exact hl (hi ![a,a] ![a,b] rfl)
    · exact hr (hi ![a,a] ![b,a] rfl)
  · exact fun _ _ _ _ _ _ => Subsingleton.elim _ _

private theorem chartedManifold (d : ℕ) [NeZero d] (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace d) M] : IsTopManifold M := by
  refine ⟨inferInstance, inferInstance, d, ?_⟩
  have h : halfSpace d = {z : EuclideanSpace ℝ (Fin d) | 0 ≤ z 0} := by
    ext z
    exact ⟨fun hz => hz 0 rfl, fun hz i hi => by
      have he : i = 0 := Fin.ext hi
      rw [he]
      exact hz⟩
  rw [h]
  intro x
  let e := chartAt (EuclideanHalfSpace d) x
  exact ⟨e.source, e.open_source, mem_chart_source _ _, e.target, e.open_target,
    ⟨e.toHomeomorphSourceTarget⟩⟩

open Filter Topology

private abbrev I := unitInterval

private theorem grid (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) :
    ∃ K : Fin m → Set I, (∀ j, IsClosed (K j)) ∧
    (∀ x i j, x ∉ K i → x ∉ K j → i = j) ∧
    ∀ j, ∃ q : K j → ℤ, Continuous q ∧
      ∀ x y, q x = q y → dist x.val y.val < r := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let v (x : I) := (x.val / r) * m
  let a (j : Fin m) (z : ℤ) := (j.val : ℤ) + m * z
  let K (j : Fin m) : Set I := {x | ∀ z, (1:ℝ)/3 ≤ |v x - a j z|}
  refine ⟨K, ?_, ?_, ?_⟩
  · intro j
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun z => isClosed_le continuous_const (by unfold v; fun_prop)
  · intro x i j hi hj
    change ¬ ∀ z, (1:ℝ)/3 ≤ |v x - a i z| at hi
    change ¬ ∀ z, (1:ℝ)/3 ≤ |v x - a j z| at hj
    push Not at hi hj
    obtain ⟨z,hz⟩ := hi
    obtain ⟨w,hw⟩ := hj
    rw [abs_lt] at hz hw
    have h1 : a i z < a j w + 1 := by
      exact_mod_cast (show (a i z : ℝ) < (a j w : ℝ) + 1 by linarith)
    have h2 : a j w < a i z + 1 := by
      exact_mod_cast (show (a j w : ℝ) < (a i z : ℝ) + 1 by linarith)
    have he : a i z = a j w := by omega
    have h := congrArg (fun t : ℤ => t % (m : ℤ)) he
    have hmod (l : Fin m) (t : ℤ) : a l t % (m : ℤ) = l.val := by
      rw [show a l t = (l.val : ℤ) + m*t from rfl, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    change a i z % (m : ℤ) = a j w % (m : ℤ) at h
    rw [hmod, hmod] at h
    exact Fin.ext (by exact_mod_cast h)
  · intro j
    let t (x : K j) : ℝ := (v x.val - j.val) / m
    have ht : Continuous t := by unfold t v; fun_prop
    refine ⟨fun x => ⌊t x⌋, ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro x
      have hlt : (⌊t x⌋ : ℝ) < t x := by
        refine lt_of_le_of_ne (Int.floor_le _) ?_
        intro h
        have hx := x.property ⌊t x⌋
        have he : v x.val = (a j ⌊t x⌋ : ℝ) := by
          unfold t at h
          unfold a
          push_cast
          linarith [(eq_div_iff hm'.ne').mp h]
        rw [he, sub_self, abs_zero] at hx
        norm_num at hx
      apply continuousAt_const.congr
      filter_upwards [ht.continuousAt (Ioo_mem_nhds hlt (Int.lt_floor_add_one _))] with y hy
      exact (Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩).symm
    · intro x y h
      change ⌊t x⌋ = ⌊t y⌋ at h
      have aux (u w : K j) (hu : ⌊t u⌋ = ⌊t w⌋) : u.val.val - w.val.val < r := by
        have htuw : t u < t w + 1 := by
          apply (Int.lt_floor_add_one _).trans_le
          rw [hu]
          exact add_le_add_left (Int.floor_le _) _
        have ht' (p : K j) : t p = p.val.val / r - j.val / (m : ℝ) := by
          unfold t v
          field_simp
        rw [ht',ht'] at htuw
        apply (div_lt_one hr).mp
        rw [sub_div]
        linarith
      exact abs_lt.mpr ⟨by linarith [aux y x h.symm], aux x y h⟩

private theorem spread {d : ℕ} {A : Type} [Fintype A] (u : Fin d → A → ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ v : Fin d → A → ℝ, (∀ i a, dist (u i a) (v i a) < r) ∧
      Function.Injective (fun p : Fin d → A => ∑ i, v i (p i)) := by
  classical
  let B := {p : (Fin d → A) × (Fin d → A) // p.1 ≠ p.2}
  let E := Fin d → A → ℝ
  let D (p : B) : Set E := {w | ∑ i, w i (p.val.1 i) ≠ ∑ i, w i (p.val.2 i)}
  have hop (p : B) : IsOpen (D p) := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hden (p : B) : Dense (D p) := by
    rw [Metric.dense_iff]
    intro w ε hε
    by_cases h : w ∈ D p
    · exact ⟨w, Metric.mem_ball_self hε, h⟩
    have he : ∑ i, w i (p.val.1 i) = ∑ i, w i (p.val.2 i) := not_not.mp h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp p.property
    let v : E := fun i a => w i a + if i = j ∧ a = p.val.1 j then ε/2 else 0
    refine ⟨v, (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun a => ?_, ?_⟩
    · simp only [v, Real.dist_eq, add_sub_cancel_left]
      split <;> rw [abs_lt] <;> constructor <;> linarith
    · change ∑ i, v i (p.val.1 i) ≠ ∑ i, v i (p.val.2 i)
      simp only [v, Finset.sum_add_distrib, he, ne_eq, add_right_inj]
      simp [ite_and, Ne.symm hj, hε.ne']
  obtain ⟨v,hv,hin⟩ := (dense_iInter_of_isOpen hop hden).exists_dist_lt u hr
  refine ⟨v, fun i a => (dist_pi_lt_iff hr).mp ((dist_pi_lt_iff hr).mp hin i) a, ?_⟩
  intro p q he
  by_contra hn
  exact mem_iInter.mp hv (⟨(p,q), hn⟩ : B) he

private abbrev Codes (d : ℕ) := Fin d → C(I,ℝ)

private def encode {d : ℕ} (u : Codes d) (x : Fin d → I) : ℝ :=
  ∑ i, u i (x i)

private def separated {d : ℕ} {K : Set I} (q : K → ℤ) (u : Codes d) : Prop :=
  ∀ x y : Fin d → K, encode u (fun i => (x i).val) = encode u (fun i => (y i).val) →
    (fun i => q (x i)) = (fun i => q (y i))

private theorem sepOpen {d : ℕ} {K : Set I} (hK : IsClosed K)
    (q : K → ℤ) (hq : Continuous q) :
    IsOpen {u : Codes d | separated q u} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let D : Set (Codes d × ((Fin d → K) × (Fin d → K))) := {p |
    encode p.1 (fun i => (p.2.1 i).val) = encode p.1 (fun i => (p.2.2 i).val) ∧
    (fun i => q (p.2.1 i)) ≠ (fun i => q (p.2.2 i))}
  have hD : IsClosed D := by
    apply IsClosed.inter
    · exact isClosed_eq (by unfold encode; fun_prop) (by unfold encode; fun_prop)
    · let E : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | p.1 ≠ p.2}
      exact (isClosed_discrete E).preimage
        (show Continuous (fun p : Codes d × ((Fin d → K) × (Fin d → K)) =>
          ((fun i => q (p.2.1 i)), (fun i => q (p.2.2 i)))) by fun_prop)
  have he : {u : Codes d | separated q u} = (Prod.fst '' D)ᶜ := by
    ext u
    constructor
    · rintro hu ⟨⟨_,x,y⟩,⟨he,hn⟩,rfl⟩
      exact hn (hu x y he)
    · intro h x y he
      by_contra hn
      exact h ⟨(u,x,y), ⟨he,hn⟩, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace D hD).isOpen_compl

private theorem extendBound {Y : Type} [TopologicalSpace Y] [NormalSpace Y]
    {K : Set Y} (hK : IsClosed K) (f : K → ℝ) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, |f x| ≤ r) :
    ∃ g : C(Y,ℝ), (∀ y, |g y| ≤ r) ∧ ∀ x : K, g x.val = f x := by
  obtain ⟨g,hg,he⟩ := (⟨f,hf⟩ : C(K,ℝ)).exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-r) r) (fun x => abs_le.mp (h x)) ⟨0, neg_nonpos.mpr hr, hr⟩ hK
  exact ⟨g, fun y => abs_le.mpr (hg y), fun x => DFunLike.congr_fun he x⟩

private theorem approxSep {d : ℕ} {K : Set I} (hK : IsClosed K)
    (q : K → ℤ) (hq : Continuous q) (u : Codes d) {r : ℝ} (hr : 0 < r)
    (hu : ∀ i (x y : K), q x = q y → dist (u i x) (u i y) < r/3) :
    ∃ v : Codes d, dist v u < r ∧ separated q v := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : Fintype (range q) := (isCompact_range hq).finite_of_discrete.fintype
  choose rep hrep using fun a : range q => a.property
  let Q : K → range q := rangeFactorization q
  have hQ : Continuous Q := hq.subtype_mk _
  obtain ⟨b,hb,hinj⟩ := spread (fun i a => u i (rep a)) (show 0 < r/3 by positivity)
  have ex (i : Fin d) : ∃ v : C(I,ℝ), dist v (u i) < r ∧ ∀ x : K, v x = b i (Q x) := by
    let w := fun x : K => b i (Q x) - u i x
    have hw : Continuous w := (continuous_of_discreteTopology.comp hQ).sub
      ((u i).continuous.comp continuous_subtype_val)
    have hle (x : K) : |w x| ≤ 2*r/3 := by
      have h1 := hb i (Q x)
      have h2 := hu i (rep (Q x)) x (hrep (Q x))
      unfold w
      rw [← Real.dist_eq]
      exact (dist_triangle_left _ _ (u i (rep (Q x)))).trans (by
        linarith)
    obtain ⟨g,hg,he⟩ := extendBound hK w hw (by positivity) hle
    refine ⟨g + u i, (ContinuousMap.dist_lt_iff hr).mpr ?_, ?_⟩
    · intro x
      simp only [ContinuousMap.add_apply, Real.dist_eq, add_sub_cancel_right]
      linarith [hg x]
    · intro x
      simp only [ContinuousMap.add_apply, he, w, sub_add_cancel]
  choose v hv hvq using ex
  refine ⟨v, (dist_pi_lt_iff hr).mpr hv, ?_⟩
  intro x y h
  simp only [encode, hvq] at h
  have he := hinj (a₁ := fun i => Q (x i)) (a₂ := fun i => Q (y i)) h
  exact funext fun i => congrArg Subtype.val (congrFun he i)

private def Good {d m : ℕ} (r : ℝ) (u : Fin m → Codes d) : Prop :=
  ∃ K : Fin m → Set I, (∀ j, IsClosed (K j)) ∧
    (∀ x i j, x ∉ K i → x ∉ K j → i = j) ∧
    ∀ j, ∃ q : K j → ℤ, Continuous q ∧
      (∀ x y, q x = q y → dist x.val y.val < r) ∧ separated q (u j)

private theorem bairePoint {E : Type} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    (D : ℕ → Set E) (ho : ∀ n, IsOpen (D n)) (hd : ∀ n, Dense (D n)) :
    ∃ u, ∀ n, u ∈ D n := by
  obtain ⟨u,hu⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
  exact ⟨u,mem_iInter.mp hu⟩

private theorem codes (d m : ℕ) (hm : 0 < m) :
    ∃ u : Fin m → Codes d, ∀ r : ℝ, 0 < r → Good r u := by
  let D (r : ℝ) := {u : Fin m → Codes d | Good r u}
  have hop (r : ℝ) : IsOpen (D r) := by
    rw [isOpen_iff_forall_mem_open]
    rintro u ⟨K,hc,hx,h⟩
    choose q hq hr hs using h
    let T (j : Fin m) := {v : Fin m → Codes d | separated (q j) (v j)}
    refine ⟨⋂ j, T j, ?_, isOpen_iInter_of_finite (fun j =>
      (sepOpen (d := d) (hc j) _ (hq j)).preimage
        (show Continuous (fun v : Fin m → Codes d => v j) from continuous_apply j)), mem_iInter.mpr hs⟩
    exact fun v hv => ⟨K,hc,hx,fun j => ⟨q j,hq j,hr j,mem_iInter.mp hv j⟩⟩
  have hd (r : ℝ) (hr : 0 < r) : Dense (D r) := by
    rw [Metric.dense_iff]
    intro u ε hε
    have hf : Continuous (fun x : I => fun j i => u j i x) := by fun_prop
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (ε/3) (by positivity)
    obtain ⟨K,hc,hx,h⟩ := grid m hm (min δ r) (lt_min hδ hr)
    choose q hq hs using h
    have he (j : Fin m) : ∃ v : Codes d, dist v (u j) < ε ∧ separated (q j) v := by
      apply approxSep (hc j) _ (hq j) _ hε
      intro i x y he
      have hh := hclose (lt_min_iff.mp (hs j x y he)).1
      exact (dist_le_pi_dist _ _ i).trans_lt ((dist_le_pi_dist _ _ j).trans_lt hh)
    choose v hv hsep using he
    exact ⟨v,(dist_pi_lt_iff hε).mpr hv,K,hc,hx,fun j =>
      ⟨q j,hq j,fun x y he => (lt_min_iff.mp (hs j x y he)).2,hsep j⟩⟩
  obtain ⟨u,hu⟩ := bairePoint (fun n => D (1 / (n+1:ℝ)))
    (fun _ => hop _) (fun n => hd _ (by positivity))
  refine ⟨u, fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨K,hc,hx,h⟩ := hu n
  refine ⟨K,hc,hx,fun j => ?_⟩
  obtain ⟨q,hq,hs,he⟩ := h j
  exact ⟨q,hq,fun x y h => (hs x y h).trans hn,he⟩

private theorem descend {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (e : Y → ℝ) (he : Continuous e) (f : Y → ℝ) (hf : Continuous f)
    (hfe : ∀ x y, e x = e y → f x = f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ x, |f x| ≤ r) :
    ∃ g : C(ℝ,ℝ), (∀ t, |g t| ≤ r) ∧ ∀ x, g (e x) = f x := by
  let E := rangeFactorization e
  have hE : Continuous E := he.rangeFactorization
  have hs : Function.Surjective E := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  choose a ha using fun t => hs t
  have hac (x : Y) : f (a (E x)) = f x := hfe _ _ (congrArg Subtype.val (ha _))
  have hc : Continuous (f ∘ a) := by
    apply (hE.isClosedMap.isQuotientMap hE hs).continuous_iff.mpr
    exact hf.congr (fun x => (hac x).symm)
  obtain ⟨g,hg,heq⟩ := extendBound (isCompact_range he).isClosed _ hc hr (fun x => hb _)
  exact ⟨g,hg,fun x => (heq (E x)).trans (hac x)⟩

private theorem decode {d : ℕ} {K : Set I} (hK : IsClosed K)
    (q : K → ℤ) (hq : Continuous q) (u : Codes d) (hs : separated q u)
    {r ε : ℝ} (hr : 0 < r)
    (hq' : ∀ x y, q x = q y → dist x.val y.val < r)
    (f : C((Fin d → I),ℝ))
    (hf : ∀ x y, dist x y < r → dist (f x) (f y) < ε) :
    ∃ g : C(ℝ,ℝ), (∀ t, |g t| ≤ ‖f‖) ∧
      ∀ x : Fin d → I, (∀ i, x i ∈ K) → dist (f x) (g (encode u x)) < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  choose a ha using fun b : range q => b.property
  let p (x : Fin d → K) : Fin d → I := fun i => (x i).val
  let c (x : Fin d → K) := fun i => q (x i)
  let w (x : Fin d → K) : Fin d → I := fun i => (a (rangeFactorization q (x i))).val
  have hw : Continuous w := by
    apply continuous_pi_iff.mpr
    intro i
    exact (show Continuous (fun t : range q => (a t).val) from continuous_of_discreteTopology).comp
      (hq.rangeFactorization.comp (continuous_apply i))
  have hconst (x y : Fin d → K) (h : encode u (p x) = encode u (p y)) : f (w x) = f (w y) := by
    have he : c x = c y := hs x y h
    apply congrArg f
    funext i
    exact congrArg (fun t : range q => (a t).val) (Subtype.ext (congrFun he i))
  obtain ⟨g,hg,he⟩ := descend (fun x => encode u (p x)) (by unfold encode p; fun_prop)
    (fun x => f (w x)) (f.continuous.comp hw) hconst (norm_nonneg f)
    (fun x => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _))
  refine ⟨g,hg,fun x hx => ?_⟩
  let y : Fin d → K := fun i => ⟨x i,hx i⟩
  change dist (f x) (g (encode u (p y))) < ε
  rw [he]
  exact hf _ _ ((dist_pi_lt_iff hr).mpr fun i => hq' (y i) (a (rangeFactorization q (y i)))
    (ha (rangeFactorization q (y i))).symm)

private theorem averageBound {d m : ℕ} (hm : 8*d < m)
    (K : Fin m → Set I) (hK : ∀ x i j, x ∉ K i → x ∉ K j → i = j)
    (x : Fin d → I) {z R : ℝ} (hR : 0 ≤ R) (hz : |z| ≤ R)
    (y : Fin m → ℝ) (hb : ∀ j, |y j| ≤ R)
    (hg : ∀ j, (∀ i, x i ∈ K j) → dist z (y j) < R/4) :
    |z - ∑ j, y j / (m : ℝ)| ≤ R/2 := by
  classical
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ex (i : Fin d) : ∃ j : Fin m, ∀ l, x i ∉ K l → l = j := by
    by_cases h : ∃ j, x i ∉ K j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun l hl => hK _ _ _ hl hj⟩
    exact ⟨⟨0, by omega⟩,fun l hl => (h ⟨l,hl⟩).elim⟩
  choose err he using ex
  let B := Finset.univ.image err
  have hB : 8 * (B.card : ℝ) ≤ m := by
    have : B.card ≤ d := Finset.card_image_le.trans (by simp)
    exact_mod_cast (show 8 * B.card ≤ m by omega)
  have hle (j) : |z - y j| ≤ R/4 + if j ∈ B then 2*R else 0 := by
    split
    · exact (abs_sub _ _).trans (by linarith [hb j])
    next h =>
      rw [add_zero, ← Real.dist_eq]
      apply le_of_lt (hg j ?_)
      intro i
      by_contra hi
      exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _, (he i j hi).symm⟩)
  have heq : z - ∑ j, y j / (m : ℝ) = (∑ j, (z - y j)) / (m : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hle j)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hB hR]

private theorem correct {d m : ℕ} (hm : 8*d < m) (u : Fin m → Codes d)
    (hu : ∀ r, 0 < r → Good r u) (f : C((Fin d → I),ℝ)) :
    ∃ g : Fin m → C(ℝ,ℝ), (∀ j t, |g j t| ≤ ‖f‖) ∧
      ∀ x, |f x - ∑ j, g j (encode (u j) x)| ≤ ‖f‖/2 := by
  by_cases h : f = 0
  · subst f
    exact ⟨0,by simp,by simp⟩
  have hp := norm_pos_iff.mpr h
  obtain ⟨r,hr,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (‖f‖/4) (by positivity)
  obtain ⟨K,hc,hx,hq⟩ := hu r hr
  have ex (j) : ∃ g : C(ℝ,ℝ), (∀ t, |g t| ≤ ‖f‖) ∧
      ∀ x : Fin d → I, (∀ i, x i ∈ K j) → dist (f x) (g (encode (u j) x)) < ‖f‖/4 := by
    obtain ⟨q,hq',hs,hsep⟩ := hq j
    exact decode (hc j) q hq' _ hsep hr hs f (fun _ _ h => hf h)
  choose g hg he using ex
  refine ⟨fun j => ⟨fun t => g j t / m, by fun_prop⟩,?_,?_⟩
  · intro j t
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    change |g j t / (m:ℝ)| ≤ _
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
    exact (div_le_self (abs_nonneg _) h1).trans (hg j t)
  · exact fun x => averageBound hm K hx x hp.le
      ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x))
      (fun j => g j (encode (u j) x)) (fun j => hg j _) (fun j => he j x)

-- The residual after each correction is at most half as large in sup norm.
private theorem represent (d : ℕ) (f : C((Fin d → I),ℝ)) :
    ∃ (m : ℕ) (u : Fin m → Codes d) (g : Fin m → C(ℝ,ℝ)),
      ∀ x, f x = ∑ j, g j (encode (u j) x) := by
  let m := 8*d+1
  obtain ⟨u,hu⟩ := codes d m (by omega)
  choose G hb he using correct (d := d) (m := m) (by omega) u hu
  let step : C((Fin d → I),ℝ) → C((Fin d → I),ℝ) := fun h =>
    ⟨fun x => h x - ∑ j, G h j (encode (u j) x), by unfold encode; fun_prop⟩
  let F : ℕ → C((Fin d → I),ℝ) := fun n => step^[n] f
  have hF (n : ℕ) (x : Fin d → I) :
      F (n+1) x = F n x - ∑ j, G (F n) j (encode (u j) x) := by
    rw [show F (n+1) = step (F n) from Function.iterate_succ_apply' _ _ _]
    rfl
  let B (n : ℕ) := (1/2 : ℝ)^n * ‖f‖
  have hnorm (n : ℕ) : ‖F n‖ ≤ B n := by
    induction n with
    | zero => simp [F,B]
    | succ n ih =>
      apply (ContinuousMap.norm_le _ (by unfold B; positivity)).mpr
      intro x
      rw [Real.norm_eq_abs, hF]
      refine (he (F n) x).trans ?_
      unfold B at *
      rw [pow_succ]
      linarith
  have hsum : Summable B :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _
  have hbound (j : Fin m) (n : ℕ) (t : ℝ) : ‖G (F n) j t‖ ≤ B n := by
    rw [Real.norm_eq_abs]
    exact (hb _ j t).trans (hnorm n)
  let g (j : Fin m) : C(ℝ,ℝ) := ⟨fun t => ∑' n, G (F n) j t,
    continuous_tsum (fun n => (G (F n) j).continuous) hsum (hbound j)⟩
  refine ⟨m,u,g,fun x => ?_⟩
  have hlim : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    have hB : Tendsto B atTop (𝓝 0) := by
      simpa [B] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ‖f‖
    have hle (n : ℕ) : |F n x| ≤ B n := by
      rw [← Real.norm_eq_abs]
      exact ((F n).norm_coe_le_norm x).trans (hnorm n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hB.neg) hB
      (fun n => (abs_le.mp (hle n)).1) (fun n => (abs_le.mp (hle n)).2)
  have htel (n : ℕ) : f x - F n x =
      ∑ j, ∑ k ∈ Finset.range n, G (F k) j (encode (u j) x) := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ← ih, hF]
      ring
  have hleft : Tendsto (fun n => f x - F n x) atTop (𝓝 (f x)) := by
    simpa using (tendsto_const_nhds (x := f x)).sub hlim
  simp_rw [htel] at hleft
  refine tendsto_nhds_unique hleft (tendsto_finsetSum _ fun j _ => ?_)
  have hs : Summable (fun n => G (F n) j (encode (u j) x)) :=
    Summable.of_norm_bounded hsum (fun n => hbound j n _)
  exact hs.hasSum.tendsto_sum_nat

private noncomputable def avg (a b : I) : I :=
  ⟨(a.val + b.val)/2, by
    constructor <;> linarith [a.property.1, a.property.2, b.property.1, b.property.2]⟩

private theorem unary {S : Set (Op X)} (hS : IsClone S) (hu : unaryOps X ⊆ S)
    {k : ℕ} {f : (Fin (k+1) → X) → X} (hf : (⟨k,f⟩ : Op X) ∈ S)
    (g : X → X) (hg : Continuous g) :
    (⟨k,fun x => g (f x)⟩ : Op X) ∈ S := by
  let b : Op X := ⟨0,fun x => g (x 0)⟩
  have hb : b ∈ S := hu ⟨rfl,hg.comp (continuous_apply 0)⟩
  exact hS.2 b hb k (fun _ => f) (fun _ => hf)

omit [TopologicalSpace X] in
private theorem binary {S : Set (Op X)} (hS : IsClone S)
    {k : ℕ} {f g : (Fin (k+1) → X) → X}
    (hf : (⟨k,f⟩ : Op X) ∈ S) (hg : (⟨k,g⟩ : Op X) ∈ S)
    {b : X → X → X} (hb : (⟨1,fun x => b (x 0) (x 1)⟩ : Op X) ∈ S) :
    (⟨k,fun x => b (f x) (g x)⟩ : Op X) ∈ S := by
  have h (i : Fin 2) : (⟨k, ![f,g] i⟩ : Op X) ∈ S := by
    fin_cases i
    · exact hf
    · exact hg
  exact hS.2 ⟨1,fun x => b (x 0) (x 1)⟩ hb k ![f,g] h

private structure ArcOps (S : Set (Op X)) (a : I → X) (p : X → I) : Prop where
  cl : IsClone S
  un : unaryOps X ⊆ S
  ca : Continuous a
  cp : Continuous p
  ret : ∀ t, p (a t) = t
  mix : (⟨1, fun x => a (avg (p (x 0)) (p (x 1)))⟩ : Op X) ∈ S

variable {S : Set (Op X)} {a : I → X} {p : X → I} {k : ℕ}

private def Can (S : Set (Op X)) (a : I → X) (f : (Fin (k+1) → X) → ℝ) : Prop :=
  ∀ h : ℝ → I, Continuous h → (⟨k,fun x => a (h (f x))⟩ : Op X) ∈ S

private theorem canAdd [CompactSpace X] (A : ArcOps S a p)
    {f g : (Fin (k+1) → X) → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : Can S a f) (hg : Can S a g) : Can S a (fun x => f x + g x) := by
  let F : C((Fin (k+1) → X),ℝ) := ⟨f,cf⟩
  let G : C((Fin (k+1) → X),ℝ) := ⟨g,cg⟩
  let r := ‖F‖ + ‖G‖ + 1
  have hr : 0 < r := by unfold r; positivity
  let b (t : ℝ) := projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1) ((t+r)/(2*r))
  have cb : Continuous b := continuous_projIcc.comp (by fun_prop)
  have hb {t : ℝ} (ht : |t| ≤ r) : (b t).val = (t+r)/(2*r) := by
    have h : (t+r)/(2*r) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp ht).2])⟩
    exact congrArg Subtype.val (projIcc_of_mem _ h)
  intro h ch
  have hmix := binary A.cl (hf b cb) (hg b cb) (b := fun x y => a (avg (p x) (p y))) A.mix
  have he (x : Fin (k+1) → X) :
      4*r*(avg (b (f x)) (b (g x))).val - 2*r = f x + g x := by
    have h1 : |f x| ≤ r := by
      change |F x| ≤ ‖F‖ + ‖G‖ + 1
      rw [← Real.norm_eq_abs]
      linarith [F.norm_coe_le_norm x, norm_nonneg G]
    have h2 : |g x| ≤ r := by
      change |G x| ≤ ‖F‖ + ‖G‖ + 1
      rw [← Real.norm_eq_abs]
      linarith [G.norm_coe_le_norm x, norm_nonneg F]
    simp only [avg,hb h1,hb h2]
    field_simp
    ring
  have cp := A.cp
  have H := unary A.cl A.un hmix (fun y => a (h (4*r*(p y).val - 2*r)))
    (A.ca.comp (ch.comp (by fun_prop)))
  simpa only [A.ret,he] using H

private theorem canSum [CompactSpace X] (A : ArcOps S a p)
    {d : ℕ} (f : Fin d → (Fin (k+1) → X) → ℝ)
    (cf : ∀ i, Continuous (f i)) (hf : ∀ i, Can S a (f i)) :
    Can S a (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset (Fin d), Can S a (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro h _
    exact unary A.cl A.un (A.cl.1 k 0) (fun _ => a (h 0)) continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact canAdd A (cf i) (continuous_finsetSum _ fun j _ => cf j) (hf i) ih

private theorem arcCalc [CompactSpace X] (A : ArcOps S a p)
    {d : ℕ} (z : (Fin (k+1) → X) → Fin d → I) (cz : Continuous z)
    (hz : ∀ i, (⟨k, fun x => a (z x i)⟩ : Op X) ∈ S)
    (f : (Fin d → I) → ℝ) (cf : Continuous f) : Can S a (f ∘ z) := by
  obtain ⟨m,u,g,h⟩ := represent d ⟨f,cf⟩
  change ∀ x, f x = _ at h
  have hu (j : Fin m) : Can S a (fun x => encode (u j) (z x)) := by
    refine canSum A (fun i x => u j i (z x i))
      (fun i => (u j i).continuous.comp ((continuous_apply i).comp cz)) ?_
    intro i b cb
    have H := unary A.cl A.un (hz i) (fun t => a (b (u j i (p t))))
      (A.ca.comp (cb.comp ((u j i).continuous.comp A.cp)))
    simpa only [A.ret] using H
  have he : f ∘ z = fun x => ∑ j, g j (encode (u j) (z x)) := funext fun x => h (z x)
  rw [he]
  refine canSum A (fun j x => g j (encode (u j) (z x))) (fun _ => by unfold encode; fun_prop) ?_
  exact fun j b cb => hu j (b ∘ g j) (cb.comp (g j).continuous)

private theorem oneCase : Realizes 1 := by
  refine ⟨I,inferInstance,chartedManifold 1 I,inferInstance, le_antisymm ?_ ?_⟩
  · let op : Op I := ⟨1, fun x => avg (x 0) (x 1)⟩
    refine upper (fun _ : Fin 1 => op) (fun _ => ?_) ?_
    · change Continuous (fun x : Fin 2 → I => avg (x 0) (x 1))
      unfold avg
      fun_prop
    rintro S hS hu ho ⟨k,f⟩ hf
    have A : ArcOps S id id := ⟨hS,hu,continuous_id,continuous_id,fun _ => rfl,ho 0⟩
    have cf : Continuous f := hf
    have H := arcCalc A id continuous_id (hS.1 k)
      (fun x => (f x).val) (continuous_subtype_val.comp cf)
      (projIcc 0 1 (by norm_num)) continuous_projIcc
    simpa only [Function.comp_apply, id_eq,projIcc_val] using H
  · rw [Nat.cast_one]
    apply oneLe (a := (0:I)) (b := (1:I)) avg
    · unfold avg
      fun_prop
    · intro h
      have hval := congrArg Subtype.val h
      norm_num [avg] at hval
    · intro h
      have hval := congrArg Subtype.val h
      norm_num [avg] at hval

section Horizontal

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {l m : ℕ}
private abbrev EndQ (V : Type) [AddCommGroup V] [Module ℚ V] := Module.End ℚ V
private abbrev Row (V : Type) [AddCommGroup V] [Module ℚ V] (k : ℕ) :=
  Fin (k+1) → EndQ V

private def imageRow (F : Row V k) : Submodule ℚ V := ⨆ i, LinearMap.range (F i)
private noncomputable def dimRow (F : Row V k) := Module.finrank ℚ (imageRow F)
private noncomputable def sizeL (f : EndQ V) := Module.finrank ℚ (LinearMap.range f)
private def Focus (F : Row V k) : Prop := ∃ i, ∀ j, j ≠ i → F j = 0
private def chain (F : Row V l) (G : Fin (l+1) → Row V k) : Row V k :=
  fun j => ∑ i, (F i).comp (G i j)

omit [FiniteDimensional ℚ V] in
private theorem imageIn (F : Row V k) (i : Fin (k+1)) (x : V) :
    F i x ∈ imageRow F :=
  (le_iSup (fun j => LinearMap.range (F j)) i : LinearMap.range (F i) ≤ imageRow F)
    (LinearMap.mem_range_self _ _)

omit [FiniteDimensional ℚ V] in
private theorem imageLe {F : Row V k} {W : Submodule ℚ V}
    (h : ∀ i x, F i x ∈ W) : imageRow F ≤ W := by
  apply iSup_le
  rintro i _ ⟨x,rfl⟩
  exact h i x

omit [FiniteDimensional ℚ V] in
private theorem imageChain (F : Row V l) (G : Fin (l+1) → Row V k) :
    imageRow (chain F G) ≤ imageRow F := by
  apply imageLe
  intro i x
  simp only [chain, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun j _ => imageIn F j _

omit [FiniteDimensional ℚ V] in
private theorem chainAt {F : Row V l} {i : Fin (l+1)} (h : ∀ j, j ≠ i → F j = 0)
    (G : Fin (l+1) → Row V k) (t : Fin (k+1)) :
    chain F G t = (F i).comp (G i t) := by
  unfold chain
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [h _ hj, LinearMap.zero_comp]
  · simp

private theorem dimChainAt {F : Row V l} {i : Fin (l+1)}
    (h : ∀ j, j ≠ i → F j = 0) (G : Fin (l+1) → Row V k) :
    dimRow (chain F G) ≤ dimRow (G i) := by
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (F i) (imageRow (G i)))
  apply imageLe
  intro j x
  rw [chainAt h]
  exact ⟨_,imageIn (G i) j x,rfl⟩

private theorem sizeComp (f g : EndQ V) : sizeL (f.comp g) ≤ sizeL g := by
  unfold sizeL
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

omit [FiniteDimensional ℚ V] in
private theorem imageFocus {F : Row V l} {i : Fin (l+1)}
    (h : ∀ j, j ≠ i → F j = 0) : imageRow F = LinearMap.range (F i) := by
  apply le_antisymm
  · apply imageLe
    intro j x
    by_cases he : j = i
    · subst j
      exact LinearMap.mem_range_self _ _
    · simp [h j he]
  · exact le_iSup (fun j => LinearMap.range (F j)) i

private def singleRow (i : Fin (k+1)) (f : EndQ V) : Row V k :=
  fun j => if j = i then f else 0

omit [FiniteDimensional ℚ V] in
private theorem focusSingle (i : Fin (k+1)) (f : EndQ V) : Focus (singleRow i f) :=
  ⟨i,fun _ h => if_neg h⟩

private def leftSize (i : Fin m) := i.val + 2
private def width (m : ℕ) := 2*m+3
private def rightSize (i : Fin m) := width m - leftSize i

-- Each block has the same total dimension. Its two summands determine its index.
private structure Blocks (m : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] where
  P : Fin m → EndQ V
  Q : Fin m → EndQ V
  pDim : ∀ i, sizeL (P i) = leftSize i
  qDim : ∀ i, sizeL (Q i) = rightSize i
  total : ∀ i, Module.finrank ℚ ↥(LinearMap.range (P i) ⊔ LinearMap.range (Q i)) = width m
  apart : ∀ i j, i ≠ j → Disjoint (LinearMap.range (P i) ⊔ LinearMap.range (Q i))
    (LinearMap.range (P j) ⊔ LinearMap.range (Q j))
  big : width m < Module.finrank ℚ V

private def plane (B : Blocks m V) (i : Fin m) :=
  LinearMap.range (B.P i) ⊔ LinearMap.range (B.Q i)

private def Narrow (F : Row V k) := Focus F ∨ dimRow F ≤ 1

private def Shape (B : Blocks m V) (F : Row V k) : Prop :=
  Narrow F ∨ ∃ i, (∀ j, F j = (B.P i).comp (F j) + (B.Q i).comp (F j)) ∧
    Narrow (fun j => (B.P i).comp (F j)) ∧ Narrow (fun j => (B.Q i).comp (F j))

private def Rich (i : Fin m) (F : Row V k) : Prop :=
  width m ≤ dimRow F ∧ ∃ s t, s ≠ t ∧ leftSize i ≤ sizeL (F s) ∧ rightSize i ≤ sizeL (F t)

private theorem dimImage {F : Row V k} {W : Submodule ℚ V}
    (h : imageRow F ≤ W) : dimRow F ≤ Module.finrank ℚ W := Submodule.finrank_mono h

private theorem dimAdd {F G H : Row V k} (e : ∀ i, F i = G i + H i) :
    dimRow F ≤ dimRow G + dimRow H := by
  have h : imageRow F ≤ imageRow G ⊔ imageRow H := by
    apply imageLe
    intro i x
    rw [e, LinearMap.add_apply]
    exact Submodule.add_mem_sup (imageIn G i x) (imageIn H i x)
  have hh := dimImage h
  have he := Submodule.finrank_sup_add_finrank_inf_eq (imageRow G) (imageRow H)
  unfold dimRow at *
  omega

private theorem dimProj (F : Row V k) (f : EndQ V) :
    dimRow (fun j => f.comp (F j)) ≤ sizeL f :=
  dimImage (imageLe fun _ _ => LinearMap.mem_range_self _ _)

private theorem canonical {B : Blocks m V} {F : Row V k}
    (hs : Shape B F) (hn : ¬ Focus F) (hw : width m ≤ dimRow F) :
    ∃ i : Fin m, imageRow F ≤ plane B i ∧ dimRow F = width m ∧
      ∃ s t, s ≠ t ∧ sizeL (F s) = leftSize i ∧ sizeL (F t) = rightSize i ∧
        ∀ u, u ≠ s → u ≠ t → F u = 0 := by
  rcases hs with (h|h)|⟨i,he,hp,hq⟩
  · exact (hn h).elim
  · unfold width at hw
    omega
  let P : Row V k := fun j => (B.P i).comp (F j)
  let Q : Row V k := fun j => (B.Q i).comp (F j)
  change ∀ j, F j = P j + Q j at he
  have h1 : imageRow F ≤ plane B i := by
    apply imageLe
    intro j x
    rw [he, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self (B.P i) _) (LinearMap.mem_range_self (B.Q i) _)
  have h2 := dimImage h1
  rw [show Module.finrank ℚ (plane B i) = width m from B.total i] at h2
  refine ⟨i,h1,le_antisymm h2 hw,?_⟩
  have hp' : dimRow P ≤ leftSize i := (dimProj _ _).trans_eq (B.pDim i)
  have hq' : dimRow Q ≤ rightSize i := (dimProj _ _).trans_eq (B.qDim i)
  have hsum := dimAdd he
  have hdim : dimRow P = leftSize i ∧ dimRow Q = rightSize i ∧
      1 < dimRow P ∧ 1 < dimRow Q := by
    unfold rightSize leftSize width at *
    omega
  obtain ⟨s,hsp⟩ := hp.resolve_right (not_le.mpr hdim.2.2.1)
  obtain ⟨t,htq⟩ := hq.resolve_right (not_le.mpr hdim.2.2.2)
  change ∀ j, j ≠ s → P j = 0 at hsp
  change ∀ j, j ≠ t → Q j = 0 at htq
  have ho (u) (us : u ≠ s) (ut : u ≠ t) : F u = 0 := by rw [he,hsp _ us,htq _ ut,add_zero]
  have hst : s ≠ t := by
    rintro rfl
    exact hn ⟨s,fun j h => ho j h h⟩
  refine ⟨s,t,hst,?_,?_,ho⟩
  · rw [he,htq _ hst,add_zero,← hdim.1]
    unfold sizeL dimRow
    rw [imageFocus hsp]
  · rw [he,hsp _ hst.symm,zero_add,← hdim.2.1]
    unfold sizeL dimRow
    rw [imageFocus htq]

private theorem richNonfocus {F : Row V k} {i : Fin m} (h : Rich i F) : ¬ Focus F := by
  rintro ⟨u,hu⟩
  obtain ⟨-,s,t,hst,h1,h2⟩ := h
  have hz : sizeL (0 : EndQ V) = 0 := by simp [sizeL]
  unfold rightSize leftSize width at *
  by_cases e : s = u
  · rw [hu _ (by omega),hz] at h2
    omega
  · rw [hu _ e,hz] at h1
    omega

private theorem richIndex {F : Row V k} {i j : Fin m} (h : Rich i F)
    {s t : Fin (k+1)} (hs : sizeL (F s) = leftSize j) (ht : sizeL (F t) = rightSize j)
    (ho : ∀ u, u ≠ s → u ≠ t → F u = 0) : i = j := by
  obtain ⟨-,a,b,hab,ha,hb⟩ := h
  have hz : sizeL (0 : EndQ V) = 0 := by simp [sizeL]
  unfold rightSize leftSize width at *
  have hbt : b = t := by
    by_contra hn
    by_cases e : b = s
    · rw [e,hs] at hb
      omega
    rw [ho _ e hn,hz] at hb
    omega
  have has : a = s := by
    by_contra hn
    rw [ho _ hn (by omega),hz] at ha
    omega
  subst a b
  omega

private theorem uniqueRich {B : Blocks m V} {F : Row V k} {i j : Fin m}
    (hs : Shape B F) (hi : Rich i F) (hj : Rich j F) : i = j := by
  obtain ⟨_,_,_,_,_,_,hp,hq,ho⟩ := canonical hs (richNonfocus hi) hi.1
  exact (richIndex hi hp hq ho).trans (richIndex hj hp hq ho).symm

private theorem richChain {B : Blocks m V} {F : Row V l} {G : Fin (l+1) → Row V k}
    {i : Fin m} (hf : Shape B F) (hc : Shape B (chain F G)) (h : Rich i (chain F G)) :
    Rich i F ∨ ∃ j, Rich i (G j) := by
  by_cases hfo : Focus F
  · obtain ⟨j,hj⟩ := hfo
    obtain ⟨hd,s,t,hst,h1,h2⟩ := h
    rw [chainAt hj] at h1 h2
    exact .inr ⟨j,hd.trans (dimChainAt hj _), s,t,hst,h1.trans (sizeComp _ _),
      h2.trans (sizeComp _ _)⟩
  obtain ⟨j,hj,hd,s,t,hst,hp,hq,_⟩ :=
    canonical hf hfo (h.1.trans (dimImage (imageChain _ _)))
  obtain ⟨a,ha,_,_,_,_,h1,h2,ho⟩ := canonical hc (richNonfocus h) h.1
  have he : a = j := by
    by_contra hn
    have hb : imageRow (chain F G) ≤ ⊥ :=
      (le_inf ha ((imageChain F G).trans hj)).trans (B.apart a j hn).le_bot
    have h0 := h.1.trans (dimImage hb)
    simp [width] at h0
  have e := (richIndex h h1 h2 ho).trans he
  rw [← e] at hp hq
  exact .inl ⟨hd.ge,s,t,hst,hp.ge,hq.ge⟩

private theorem bigFocus {B : Blocks m V} {F : Row V k} (hf : Shape B F)
    (h : width m < dimRow F) : Focus F := by
  by_contra hn
  obtain ⟨_,_,he,_⟩ := canonical hf hn h.le
  exact h.ne' he

private abbrev substitute (g : Op X) (h : Fin (g.1+1) → (Fin (k+1) → X) → X) : Op X :=
  ⟨k,fun x => g.2 (fun i => h i x)⟩

private abbrev projOp (i : Fin (k+1)) : Op X := ⟨k,fun x => x i⟩
private abbrev binOp (b : X → X → X) : Op X := ⟨1,fun x => b (x 0) (x 1)⟩
private abbrev funOp (u : X → X) : Op X := ⟨0,fun x => u (x 0)⟩

-- The rows record the induced maps on rational first homology, one per input.
private structure Action (X V : Type) [TopologicalSpace X] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : Blocks m V) where
  D : (g : Op X) → Row V g.1
  projected : ∀ {k} (i : Fin (k+1)), D (projOp i) = singleRow i LinearMap.id
  composed : ∀ (g : Op X), g ∈ contOps X → ∀ {k} (h : Fin (g.1+1) → (Fin (k+1) → X) → X),
    (∀ i, Continuous (h i)) → D (substitute g h) = chain (D g) (fun i => D ⟨k,h i⟩)
  form : ∀ g ∈ contOps X, Shape B (D g)
  const : ∀ (k : ℕ) (x : X), D ⟨k,fun _ => x⟩ = 0

variable {B : Blocks m V}

private theorem dimProjOp (A : Action X V B) (i : Fin (k+1)) :
    dimRow (A.D (projOp i)) = Module.finrank ℚ V := by
  rw [A.projected]
  have h : ∀ j, j ≠ i → singleRow i (LinearMap.id : EndQ V) j = 0 :=
    fun _ h => if_neg h
  unfold dimRow
  have e : singleRow i (LinearMap.id : EndQ V) i = LinearMap.id := if_pos rfl
  have hh : imageRow (singleRow i (LinearMap.id : EndQ V)) = ⊤ :=
    (imageFocus h).trans (by rw [e]; exact LinearMap.range_id)
  rw [hh,finrank_top]

private theorem actionDepends (A : Action X V B) (g : Op X) (hg : g ∈ contOps X)
    {r : Fin (g.1+1)} (hr : ∀ x y, x r = y r → g.2 x = g.2 y) :
    ∀ j, j ≠ r → A.D g j = 0 := by
  let z : Fin (g.1+1) → (Fin (g.1+1) → X) → X := fun _ x => x r
  have he : g.2 = fun x => g.2 (fun i => z i x) := funext fun x => hr x _ rfl
  have hd : A.D ⟨g.1,g.2⟩ = chain (A.D g) (fun i => A.D ⟨g.1,z i⟩) := by
    rw [he]
    exact A.composed g hg z (fun _ => continuous_apply r)
  intro j hj
  change A.D ⟨g.1,g.2⟩ j = 0
  rw [hd]
  have hz (i : Fin (g.1+1)) : A.D ⟨g.1,z i⟩ = singleRow r LinearMap.id := A.projected r
  simp only [chain,hz,singleRow,if_neg hj,LinearMap.comp_zero,Finset.sum_const_zero]

private def Missing (A : Action X V B) (i : Fin (m+1)) : Set (Op X) :=
  {g | g ∈ contOps X ∧
    if h : i.val < m then ¬ Rich ⟨i.val,h⟩ (A.D g)
    else width m < dimRow (A.D g) → g ∈ dependsOne X}

private theorem missingClone (A : Action X V B) (i : Fin (m+1)) :
    IsClone (Missing A i) := by
  constructor
  · intro k r
    refine ⟨continuous_apply r,?_⟩
    split
    · intro h
      exact richNonfocus h (by rw [A.projected]; exact focusSingle _ _)
    · exact fun _ => ⟨r,fun _ _ h => h⟩
  · rintro g ⟨hg,hM⟩ k h hh
    have hc (j) : Continuous (h j) := (hh j).1
    have hcomp : substitute g h ∈ contOps X := (contClone X).2 g hg k h hc
    refine ⟨hcomp,?_⟩
    have hd := A.composed g hg h hc
    have hs := A.form _ hcomp
    change Shape B (A.D (substitute g h)) at hs
    rw [hd] at hs
    split
    next hi =>
      intro hr
      rw [hd] at hr
      rcases richChain (A.form g hg) hs hr with H|⟨j,H⟩
      · rw [dif_pos hi] at hM
        exact hM H
      · have ha := (hh j).2
        rw [dif_pos hi] at ha
        exact ha H
    next hi =>
      intro hr
      rw [hd] at hr
      rw [dif_neg hi] at hM
      obtain ⟨r,he⟩ := hM (hr.trans_le (dimImage (imageChain _ _)))
      have hj := (hh r).2
      rw [dif_neg hi] at hj
      obtain ⟨s,hs'⟩ := hj (hr.trans_le (dimChainAt (actionDepends A g hg he) _))
      exact ⟨s,fun x y hxy => he _ _ (hs' x y hxy)⟩

private theorem missingUnary (A : Action X V B) (i : Fin (m+1)) :
    unaryOps X ⊆ Missing A i := by
  rintro ⟨k,f⟩ ⟨hk,hf⟩
  change k = 0 at hk
  subst k
  refine ⟨hf,?_⟩
  split
  · exact fun h => richNonfocus h ⟨0,fun j hj => (hj (Subsingleton.elim (α := Fin 1) _ _)).elim⟩
  · exact fun _ => ⟨0,fun x y h => congrArg f (funext fun j => by fin_cases j; exact h)⟩

private theorem missedOnce (A : Action X V B) (g : Op X) (hg : g ∈ contOps X)
    (i j : Fin (m+1)) (hi : g ∉ Missing A i) (hj : g ∉ Missing A j) : i = j := by
  have hn (r : Fin (m+1)) (h : g ∉ Missing A r) (hr : r.val < m) :
      Rich ⟨r.val,hr⟩ (A.D g) := by
    by_contra hh
    exact h ⟨hg,by rw [dif_pos hr]; exact hh⟩
  have ht (r : Fin (m+1)) (h : g ∉ Missing A r) (hr : ¬ r.val < m) :
      Focus (A.D g) := by
    apply bigFocus (A.form _ hg)
    by_contra hh
    exact h ⟨hg,by rw [dif_neg hr]; exact fun hl => (hh hl).elim⟩
  by_cases ei : i.val < m
  · by_cases ej : j.val < m
    · have he := uniqueRich (A.form _ hg) (hn i hi ei) (hn j hj ej)
      exact Fin.ext (congrArg (Fin.val (n := m)) he)
    · exact (richNonfocus (hn i hi ei) (ht j hj ej)).elim
  by_cases ej : j.val < m
  · exact (richNonfocus (hn j hj ej) (ht i hi ei)).elim
  omega

private theorem modelLower (A : Action X V B)
    (mix : ∀ i : Fin m, ∃ g ∈ contOps X, Rich i (A.D g))
    (move : ∃ g ∈ contOps X, width m < dimRow (A.D g) ∧ g ∉ dependsOne X) :
    ((m+1 : ℕ) : Cardinal) ≤ superpositionNumber X := by
  refine lower (Missing A) (missingClone A) (missingUnary A) ?_ (missedOnce A)
  intro i h
  by_cases hi : i.val < m
  · obtain ⟨g,hg,hr⟩ := mix ⟨i.val,hi⟩
    have ht := (h hg).2
    rw [dif_pos hi] at ht
    exact ht hr
  · obtain ⟨g,hg,hd,hn⟩ := move
    have ht := (h hg).2
    rw [dif_neg hi] at ht
    exact hn (ht hd)

private def Available (A : Action X V B) (S : Set (Op X)) (F : Row V k) : Prop :=
  ∃ f : (Fin (k+1) → X) → X, Continuous f ∧ (⟨k,f⟩ : Op X) ∈ S ∧ A.D ⟨k,f⟩ = F

private theorem availZero [Nonempty X] (A : Action X V B) (hS : IsClone S)
    (hu : unaryOps X ⊆ S) : Available A S (0 : Row V k) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨_,continuous_const,unary hS hu (hS.1 k 0) (fun _ => x) continuous_const,A.const k x⟩

private theorem availSlice [Nonempty X] (A : Action X V B) (hS : IsClone S)
    (hu : unaryOps X ⊆ S) {f : (Fin (k+1) → X) → X} (hf : Continuous f)
    (i : Fin (k+1)) : Available A S (singleRow i (A.D ⟨k,f⟩ i)) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  let h (j : Fin (k+1)) : (Fin (k+1) → X) → X :=
    if j = i then fun x => x i else fun _ => z
  have hc (j) : Continuous (h j) := by unfold h; split <;> fun_prop
  let u (t : X) := f (fun j => if j = i then t else z)
  have cu : Continuous u := hf.comp (continuous_pi_iff.mpr fun j => by
    by_cases hj : j = i <;> simp [hj,continuous_const,continuous_id'])
  refine ⟨fun x => f (fun j => h j x),hf.comp (continuous_pi_iff.mpr hc),?_,?_⟩
  · have he : (fun x => f (fun j => h j x)) = fun x => u (x i) := by
      funext x
      unfold u h
      congr 1
      funext j
      split <;> rfl
    rw [he]
    exact unary hS hu (hS.1 k i) _ cu
  · refine (A.composed ⟨k,f⟩ hf h hc).trans ?_
    funext t
    simp only [chain]
    rw [Finset.sum_eq_single i]
    · rw [show A.D ⟨k,h i⟩ = singleRow i LinearMap.id by
        rw [show h i = fun x => x i by simp [h]]
        exact A.projected i]
      unfold singleRow
      split <;> simp
    · intro j _ hj
      rw [show h j = fun _ => z from if_neg hj, A.const]
      exact LinearMap.comp_zero _
    · simp

private theorem availPair (A : Action X V B) (hS : IsClone S)
    {b : X → X → X} (cb : binOp b ∈ contOps X) (hb : binOp b ∈ S)
    {F G : Row V k} (hf : Available A S F) (hg : Available A S G) :
    Available A S (fun j =>
      (A.D (binOp b) 0).comp (F j) + (A.D (binOp b) 1).comp (G j)) := by
  obtain ⟨f,cf,hf,rfl⟩ := hf
  obtain ⟨g,cg,hg,rfl⟩ := hg
  have hc (i : Fin 2) : Continuous (![f,g] i) := by
    fin_cases i
    · exact cf
    · exact cg
  refine ⟨_,binary (contClone X) cf cg (b := b) cb,binary hS hf hg (b := b) hb,?_⟩
  refine (A.composed _ cb ![f,g] hc).trans ?_
  funext j
  change (∑ i : Fin 2, (A.D (binOp b) i).comp (A.D ⟨k,![f,g] i⟩ j)) = _
  rw [Fin.sum_univ_two]
  rfl

private structure Mixers (A : Action X V B) where
  b : Fin m → X → X → X
  cont : ∀ i, binOp (b i) ∈ contOps X
  fst : ∀ i, A.D (binOp (b i)) 0 = B.P i
  snd : ∀ i, A.D (binOp (b i)) 1 = B.Q i
  pp : ∀ i, (B.P i).comp (B.P i) = B.P i
  qq : ∀ i, (B.Q i).comp (B.Q i) = B.Q i
  line : ∀ (W : Submodule ℚ V), Module.finrank ℚ W ≤ 1 →
    ∃ (i : Fin m) (r s t : X → X), Continuous r ∧ Continuous s ∧ Continuous t ∧
      let h := binOp (fun x y => t (b i (r x) (s y)))
      ∀ v ∈ W, A.D h 0 v = v ∧ A.D h 1 v = v

variable {A : Action X V B}

private theorem mixedRich (M : Mixers A) (i : Fin m) :
    Rich i (A.D (binOp (M.b i))) := by
  refine ⟨?_,0,1,by exact (by decide : (0:Fin 2) ≠ 1),
    by rw [M.fst,B.pDim],by rw [M.snd,B.qDim]⟩
  rw [← B.total i]
  apply Submodule.finrank_mono
  apply sup_le
  · rw [← M.fst]
    exact le_iSup (fun j => LinearMap.range (A.D (binOp (M.b i)) j)) 0
  · rw [← M.snd]
    exact le_iSup (fun j => LinearMap.range (A.D (binOp (M.b i)) j)) 1

private theorem mixOnLine (M : Mixers A) (hS : IsClone S) (hu : unaryOps X ⊆ S)
    (hm : ∀ i, binOp (M.b i) ∈ S) (W : Submodule ℚ V) (hw : Module.finrank ℚ W ≤ 1)
    {F G : Row V k} (hf : Available A S F) (hg : Available A S G)
    (hf' : ∀ j x, F j x ∈ W) (hg' : ∀ j x, G j x ∈ W) : Available A S (F+G) := by
  obtain ⟨i,r,s,t,cr,cs,ct,hb⟩ := M.line W hw
  let b := fun x y => t (M.b i (r x) (s y))
  have mem {T : Set (Op X)} (c : IsClone T) (u : unaryOps X ⊆ T) (h : binOp (M.b i) ∈ T) :
      binOp b ∈ T :=
    unary c u (binary c (unary c u (c.1 1 0) _ cr) (unary c u (c.1 1 1) _ cs)
      (b := M.b i) h) _ ct
  have hc := availPair A hS (b := b) (mem (contClone X) (unarySub X) (M.cont i))
    (mem hS hu (hm i)) hf hg
  convert hc using 1
  funext j
  apply LinearMap.ext
  intro x
  exact congrArg₂ (· + ·) (hb _ (hf' j x)).1.symm (hb _ (hg' j x)).2.symm

private theorem availNarrow [Nonempty X] (M : Mixers A) (hS : IsClone S)
    (hu : unaryOps X ⊆ S) (hm : ∀ i, binOp (M.b i) ∈ S) {F : Row V k}
    (h : Narrow F) (slice : ∀ j, Available A S (singleRow j (F j))) : Available A S F := by
  rcases h with ⟨j,hj⟩ | hdim
  · have he : singleRow j (F j) = F := by
      funext i
      by_cases e : i = j
      · simp [singleRow,e]
      · simp [singleRow,e,hj i e]
    exact he ▸ slice j
  let E (s : Finset (Fin (k+1))) : Row V k := fun i => if i ∈ s then F i else 0
  have e (s) : Available A S (E s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show E ∅ = 0 by ext; simp [E]]
      exact availZero A hS hu
    | @insert i s hi ih =>
      have he : E (insert i s) = singleRow i (F i) + E s := by
        funext j
        by_cases e : j = i
        · simp [e,E,singleRow,hi]
        · simp [e,E,singleRow]
      rw [he]
      refine mixOnLine M hS hu hm (imageRow F) hdim (slice i) ih ?_ ?_
      · intro j x
        unfold singleRow
        split
        · exact imageIn _ _ _
        · simp
      · intro j x
        unfold E
        split
        · exact imageIn _ _ _
        · simp
  simpa [E] using e Finset.univ

private theorem approxAll [Nonempty X] (M : Mixers A) (hS : IsClone S)
    (hu : unaryOps X ⊆ S) (hm : ∀ i, binOp (M.b i) ∈ S)
    (f : (Fin (k+1) → X) → X) (cf : Continuous f) : Available A S (A.D ⟨k,f⟩) := by
  let F : Row V k := A.D ⟨k,f⟩
  have sl : ∀ j, Available A S (singleRow j (F j)) := availSlice A hS hu cf
  have mix (i : Fin m) {G H : Row V k} (g : Available A S G) (h : Available A S H) :
      Available A S (fun j => (B.P i).comp (G j) + (B.Q i).comp (H j)) := by
    have he := availPair A hS (M.cont i) (hm i) g h
    rw [M.fst,M.snd] at he
    exact he
  rcases A.form ⟨k,f⟩ cf with h | ⟨i,he,hp,hq⟩
  · exact availNarrow M hS hu hm h sl
  have h1 : Available A S (fun j => (B.P i).comp (F j)) := by
    refine availNarrow M hS hu hm hp ?_
    intro j
    convert mix i (sl j) (availZero A hS hu) using 1
    funext t
    unfold singleRow
    split <;> simp
  have h2 : Available A S (fun j => (B.Q i).comp (F j)) := by
    refine availNarrow M hS hu hm hq ?_
    intro j
    convert mix i (availZero A hS hu) (sl j) using 1
    funext t
    unfold singleRow
    split <;> simp
  convert mix i h1 h2 using 1
  funext j
  simp only [← LinearMap.comp_assoc,M.pp,M.qq]
  exact he j

private theorem arcAll [CompactSpace X] (U : ArcOps S a p)
    {d : ℕ} (e : X → Fin d → I) (ce : Continuous e) (ie : Function.Injective e)
    {f : (Fin (k+1) → X) → I} (cf : Continuous f) :
    (⟨k,fun x => a (f x)⟩ : Op X) ∈ S := by
  let z : (Fin (k+1) → X) → Fin ((k+1)*d) → I :=
    fun x t => e (x (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  have cz : Continuous z := by unfold z; fun_prop
  have iz : Function.Injective z := by
    intro x y h
    funext i
    apply ie
    funext j
    simpa only [z,Equiv.symm_apply_apply] using congrFun h (finProdFinEquiv (i,j))
  obtain ⟨g,hg⟩ := (⟨fun x => (f x).val, continuous_subtype_val.comp cf⟩ :
    C((Fin (k+1) → X),ℝ)).exists_extension' (cz.isClosedEmbedding iz)
  have hz (i) : (⟨k,fun x => a (z x i)⟩ : Op X) ∈ S :=
    unary U.cl U.un (U.cl.1 k (finProdFinEquiv.symm i).1)
      (fun y => a (e y (finProdFinEquiv.symm i).2)) (U.ca.comp ((continuous_apply _).comp ce))
  have H := arcCalc U z cz hz g g.continuous (projIcc 0 1 (by norm_num)) continuous_projIcc
  rw [hg] at H
  simpa only [ContinuousMap.coe_mk,projIcc_val] using H

private theorem packMoves {J : Type} (b : J → X → X → X)
    (cb : ∀ j, binOp (b j) ∈ contOps X) (z : X) (hb : ∀ j x, b j x z = x)
    (s : Finset J) :
    ∃ o ∈ contOps X,
      (∀ S : Set (Op X), IsClone S → unaryOps X ⊆ S → o ∈ S → ∀ j ∈ s, binOp (b j) ∈ S) ∧
      ∀ S : Set (Op X), IsClone S → unaryOps X ⊆ S → ∀ {l : ℕ} (f : (Fin (l+1) → X) → X),
        (⟨l,f⟩ : Op X) ∈ S → ∃ h : Fin (o.1+1) → (Fin (l+1) → X) → X,
          (∀ i, (⟨l,h i⟩ : Op X) ∈ S) ∧ ∀ x, o.2 (fun i => h i x) = f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨projOp (0 : Fin 1), continuous_apply _,
      by simp, fun _ _ _ _ f h => ⟨fun _ => f,fun _ => h,fun _ => rfl⟩⟩
  | @insert j s _ ih =>
    obtain ⟨⟨k,o⟩,co,gen,idle⟩ := ih
    change Continuous o at co
    let t (x : Fin (k+1+1) → X) := b j (o (fun i => x i.castSucc)) (x (Fin.last _))
    have hsub (S : Set (Op X)) (hs : IsClone S) (ht : (⟨k+1,t⟩ : Op X) ∈ S)
        {l : ℕ} (h : Fin (k+1) → (Fin (l+1) → X) → X) (f : (Fin (l+1) → X) → X)
        (hh : ∀ i, (⟨l,h i⟩ : Op X) ∈ S) (hf : (⟨l,f⟩ : Op X) ∈ S) :
        (⟨l, fun x => b j (o (fun i => h i x)) (f x)⟩ : Op X) ∈ S := by
      let r : Fin (k+1+1) → (Fin (l+1) → X) → X := Fin.snoc h f
      have hr (i) : (⟨l,r i⟩ : Op X) ∈ S := by
        cases i using Fin.lastCases
        · simpa [r] using hf
        · simpa [r] using hh _
      simpa only [t,r,Fin.snoc_castSucc,Fin.snoc_last] using hs.2 _ ht l r hr
    refine ⟨⟨k+1,t⟩,?_,?_,?_⟩
    · have cc : Continuous (fun x : Fin (k+1+1) → X => o (fun i => x i.castSucc)) :=
        co.comp (continuous_pi_iff.mpr fun i => continuous_apply i.castSucc)
      exact binary (contClone X) (k := k+1) cc ((contClone X).1 (k+1) (Fin.last _)) (b := b j) (cb j)
    · intro T hT hu ht i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · obtain ⟨h,hh,he⟩ := idle T hT hu (l := 1) (fun x => x 0) (hT.1 _ _)
        change ∀ x, o (fun i => h i x) = x 0 at he
        simpa only [he] using hsub T hT ht h (fun x => x 1) hh (hT.1 1 1)
      · apply gen T hT hu _ i hi
        have hz := unary hT hu (hT.1 k 0) (fun _ => z) continuous_const
        simpa only [hb] using hsub T hT ht (fun r x => x r) (fun _ => z) (hT.1 k) hz
    · intro T hT hu l f hf
      obtain ⟨h,hh,he⟩ := idle T hT hu f hf
      refine ⟨Fin.snoc h (fun _ => z),?_,?_⟩
      · intro i
        cases i using Fin.lastCases
        · simpa using unary hT hu hf (fun _ => z) continuous_const
        · simpa using hh _
      · intro x
        simpa only [t,Fin.snoc_castSucc,Fin.snoc_last,hb] using he x

-- Allowed changes to an operation after matching its horizontal data.
-- A control is either a unary function of one input or a scalar on the whole tuple.
private inductive Adjust {J : Type} (b : J → X → X → X) (a : I → X)
    (f : (Fin (k+1) → X) → X) : ((Fin (k+1) → X) → X) → Prop
  | start : Adjust b a f f
  | coord {g} (hg : Adjust b a f g) (j : J) (i : Fin (k+1)) (u : X → X) (cu : Continuous u) :
      Adjust b a f (fun x => b j (g x) (u (x i)))
  | scalar {g} (hg : Adjust b a f g) (j : J) (v : (Fin (k+1) → X) → I) (cv : Continuous v) :
      Adjust b a f (fun x => b j (g x) (a (v x)))

private structure Moves (A : Action X V B) where
  J : Type
  fin : Fintype J
  b : J → X → X → X
  cont : ∀ j, binOp (b j) ∈ contOps X
  a : I → X
  p : X → I
  ca : Continuous a
  cp : Continuous p
  ret : ∀ s, p (a s) = s
  idle : ∀ j x, b j x (a 0) = x
  t : J
  shift : ∀ x y : I, b t (a (avg x 0)) (a y) = a (avg x y)
  horiz : A.D (binOp (b t)) 0 = LinearMap.id
  corrects : ∀ {k} (f g : (Fin (k+1) → X) → X), Continuous f → Continuous g →
    A.D ⟨k,f⟩ = A.D ⟨k,g⟩ → Adjust b a f g

private theorem moveLarge (T : Moves A) :
    ∃ g ∈ contOps X, width m < dimRow (A.D g) ∧ g ∉ dependsOne X := by
  refine ⟨_,T.cont T.t,?_,?_⟩
  · have h : LinearMap.range (A.D (binOp (T.b T.t)) 0) ≤
        imageRow (A.D (binOp (T.b T.t))) :=
      le_iSup (fun j => LinearMap.range (A.D (binOp (T.b T.t)) j)) 0
    rw [T.horiz,LinearMap.range_id] at h
    exact B.big.trans_le (by simpa [dimRow] using Submodule.finrank_mono h)
  · rintro ⟨i,hi⟩
    change Fin 2 at i
    have hne : T.a 0 ≠ T.a 1 := fun h => zero_ne_one
      ((T.ret 0).symm.trans ((congrArg T.p h).trans (T.ret 1)))
    fin_cases i
    · have h := hi ![T.a (avg 0 0),T.a 0] ![T.a (avg 0 0),T.a 1] rfl
      change T.b T.t (T.a (avg 0 0)) (T.a 0) = T.b T.t (T.a (avg 0 0)) (T.a 1) at h
      rw [T.shift,T.shift] at h
      have H := congrArg T.p h
      rw [T.ret,T.ret] at H
      have he := congrArg Subtype.val H
      norm_num [avg] at he
    · have h := hi ![T.a 0,T.a 0] ![T.a 1,T.a 0] rfl
      exact hne ((T.idle _ _).symm.trans (h.trans (T.idle _ _)))

private theorem moveArc (T : Moves A) (hS : IsClone S) (hu : unaryOps X ⊆ S)
    (hb : ∀ j, binOp (T.b j) ∈ S) : ArcOps S T.a T.p := by
  refine ⟨hS,hu,T.ca,T.cp,T.ret,?_⟩
  have hp := T.cp
  have h := binary hS
    (unary hS hu (hS.1 1 0) (fun x => T.a (avg (T.p x) 0)) (T.ca.comp (by unfold avg; fun_prop)))
    (unary hS hu (hS.1 1 1) (T.a ∘ T.p) (T.ca.comp T.cp)) (b := T.b T.t) (hb T.t)
  simpa only [Function.comp_apply,T.shift] using h

private theorem moveComplete [CompactSpace X] (T : Moves A)
    {d : ℕ} (e : X → Fin d → I) (ce : Continuous e) (ie : Function.Injective e)
    (hS : IsClone S) (hu : unaryOps X ⊆ S) (hb : ∀ j, binOp (T.b j) ∈ S)
    {f : (Fin (k+1) → X) → X} (cf : Continuous f) (hf : Available A S (A.D ⟨k,f⟩)) :
    (⟨k,f⟩ : Op X) ∈ S := by
  obtain ⟨g,cg,hg,he⟩ := hf
  have had := T.corrects g f cg cf he
  clear cf he cg
  change (⟨k,g⟩ : Op X) ∈ S at hg
  induction had with
  | start => exact hg
  | coord _ j i u cu ih =>
    exact binary hS ih (unary hS hu (hS.1 k i) u cu) (b := T.b j) (hb j)
  | scalar _ j v cv ih =>
    exact binary hS ih (arcAll (moveArc T hS hu hb) e ce ie cv) (b := T.b j) (hb j)

private theorem modelSize [CompactSpace X] [Nonempty X] (M : Mixers A) (T : Moves A)
    {d : ℕ} (e : X → Fin d → I) (ce : Continuous e) (ie : Function.Injective e) :
    superpositionNumber X = ((m+1 : ℕ) : Cardinal) := by
  refine le_antisymm ?_ (modelLower A (fun i => ⟨_,M.cont i,mixedRich M i⟩) (moveLarge T))
  let : Fintype T.J := T.fin
  obtain ⟨o,co,gen,_⟩ := packMoves T.b T.cont _ T.idle Finset.univ
  let ops : Fin (m+1) → Op X := Fin.snoc (fun j => binOp (M.b j)) o
  refine upper ops ?_ ?_
  · intro i
    cases i using Fin.lastCases
    · simpa [ops] using co
    · simpa [ops] using M.cont _
  · rintro U hU hu ha ⟨k,f⟩ cf
    have ho : o ∈ U := by simpa [ops] using ha (Fin.last m)
    have hb (j) : binOp (M.b j) ∈ U := by simpa [ops] using ha j.castSucc
    exact moveComplete T e ce ie hU hu (fun j => gen U hU hu ho j (Finset.mem_univ j))
      cf (approxAll M hU hu hb f cf)

end Horizontal

section Coordinates
variable {m : ℕ}

private def capacity (t : Fin m × Bool) := if t.2 then leftSize t.1 else rightSize t.1
private abbrev Coord (m : ℕ) := Option (Σ t : Fin m × Bool, Fin (capacity t))
private abbrev Space (m : ℕ) := Coord m → ℚ
private def lab (p : Coord m) := p.map Sigma.fst
private def side (t : Fin m × Bool) (p : Coord m) := lab p = some t

private noncomputable def cut (t : Fin m × Bool) : EndQ (Space m) := by
  classical
  exact {
    toFun := fun x p => if side t p then x p else 0
    map_add' := by intros; ext; simp; split <;> simp
    map_smul' := by intros; ext; simp }

private theorem cutIn (t : Fin m × Bool) (x : Space m) (p : Coord m) (h : side t p) :
    cut t x p = x p := if_pos h

private theorem cutOut (t : Fin m × Bool) (x : Space m) (p : Coord m) (h : ¬ side t p) :
    cut t x p = 0 := if_neg h

private theorem cutIdem (t : Fin m × Bool) : (cut t).comp (cut t) = cut t := by
  ext x p
  by_cases h : side t p
  · exact cutIn _ _ _ h
  · exact (cutOut _ _ _ h).trans (cutOut _ _ _ h).symm

private theorem cutDim (t : Fin m × Bool) : sizeL (cut t) = capacity t := by
  let res : LinearMap.range (cut t) →ₗ[ℚ] (Fin (capacity t) → ℚ) :=
    { toFun := fun x i => x.val (some ⟨t,i⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective res := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    apply Subtype.ext
    funext p
    by_cases hp : side t p
    · obtain _ | ⟨s,i⟩ := p
      · simp [side,lab] at hp
      have he : s = t := Option.some.inj hp
      subst s
      exact congrFun h i
    · exact (cutOut _ _ _ hp).trans (cutOut _ _ _ hp).symm
  have hs : Function.Surjective res := by
    intro f
    let v : Space m
      | none => 0
      | some ⟨s,j⟩ => if h : s = t then f (h ▸ j) else 0
    refine ⟨⟨cut t v, LinearMap.mem_range_self _ _⟩, ?_⟩
    funext i
    change cut t v (some ⟨t,i⟩) = _
    rw [cutIn t v (some ⟨t,i⟩) rfl]
    simp [v]
  exact (LinearEquiv.ofBijective res ⟨hi,hs⟩).finrank_eq.trans (by simp)

private theorem cutDisjoint {s t : Fin m × Bool} (h : s ≠ t) :
    Disjoint (LinearMap.range (cut s)) (LinearMap.range (cut t)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  funext p
  by_cases hp : side s p
  · rw [← hy]
    exact cutOut _ _ _ fun hq => h (Option.some.inj (hp.symm.trans hq))
  exact cutOut _ _ _ hp

private def here (i : Fin m) (p : Coord m) := side (i,true) p ∨ side (i,false) p

private theorem inBlock (i : Fin m) (x : Space m)
    (hx : x ∈ LinearMap.range (cut (i,true)) ⊔ LinearMap.range (cut (i,false)))
    (p : Coord m) (hp : ¬ here i p) : x p = 0 := by
  obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [Pi.add_apply,cutOut _ _ _ (fun h => hp (.inl h)),cutOut _ _ _ (fun h => hp (.inr h)),add_zero]

private theorem uniqueHere {i j : Fin m} {p : Coord m} (h : here i p) (h' : here j p) : i = j := by
  rcases h with h|h <;> rcases h' with h'|h' <;>
    exact congrArg Prod.fst (Option.some.inj (h.symm.trans h'))

private noncomputable def layout (m : ℕ) (hm : 0 < m) : Blocks m (Space m) where
  P i := cut (i,true)
  Q i := cut (i,false)
  pDim i := cutDim _
  qDim i := cutDim _
  total i := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (cut (i,true))) (LinearMap.range (cut (i,false)))
    rw [(cutDisjoint (show (i,true) ≠ (i,false) by simp)).eq_bot,finrank_bot,add_zero] at h
    refine h.trans ?_
    change sizeL _ + sizeL _ = _
    rw [cutDim,cutDim]
    simp [capacity,leftSize,rightSize,width]
    omega
  apart i j h := by
    rw [Submodule.disjoint_def]
    intro x hi hj
    funext p
    by_cases hp : here i p
    · exact inBlock j x hj p fun hq => h (uniqueHere hp hq)
    · exact inBlock i x hi p hp
  big := by
    rw [Module.finrank_pi]
    simp only [Coord,Fintype.card_option,Fintype.card_sigma,Fintype.card_fin,
      Fintype.sum_prod_type,Fintype.sum_bool]
    have hh (i : Fin m) : capacity (i,true) + capacity (i,false) = width m := by
      simp only [capacity,Bool.false_eq_true,if_false,if_true]
      unfold rightSize leftSize width
      omega
    simp only [hh, Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hm)

private def cross (p q : Coord m) : Prop :=
  ∃ i : Fin m, (side (i,true) p ∧ side (i,false) q) ∨
    (side (i,false) p ∧ side (i,true) q)

private def determinant (x y : Space m) (p q : Coord m) := x p * y q - x q * y p

private def Compatible (F : Row (Space m) k) : Prop :=
  ∀ i j, i ≠ j → ∀ x y p q, ¬ cross p q → determinant (F i x) (F j y) p q = 0

private theorem noMinor (F : Row (Space m) k)
    (h : ∀ i j, i ≠ j → ∀ x y p q, determinant (F i x) (F j y) p q = 0) :
    Narrow F := by
  by_cases hf : Focus F
  · exact Or.inl hf
  right
  have ex (i : Fin (k+1)) : ∃ j, j ≠ i ∧ ∃ x p, F j x p ≠ 0 := by
    by_contra! hn
    exact hf ⟨i,fun j hj => by apply LinearMap.ext; intro x; funext p; exact hn j hj x p⟩
  obtain ⟨i,_,x,p,hx⟩ := ex 0
  obtain ⟨j,hj,y,q,hy⟩ := ex i
  let v := F i x
  have hpy : F j y p ≠ 0 := by
    intro he
    have hz := h i j hj.symm x y p q
    simp [determinant,he,hx,hy] at hz
  have hall (t : Fin (k+1)) (z : Space m) (r : Coord m) :
      determinant v (F t z) p r = 0 := by
    by_cases he : t = i
    · subst t
      have h1 := h i j hj.symm x y p r
      have h2 := h i j hj.symm z y p r
      unfold v determinant at *
      apply (mul_eq_zero.mp (show
        (F i x p * F i z r - F i x r * F i z p) * F j y p = 0 from ?_)).resolve_right hpy
      linear_combination (F i z p) * h1 - (F i x p) * h2
    exact h i t (Ne.symm he) x z p r
  have hle : imageRow F ≤ Submodule.span ℚ {v} := by
    apply imageLe
    intro t z
    rw [Submodule.mem_span_singleton]
    refine ⟨F t z p / v p, ?_⟩
    funext r
    change F t z p / v p * v r = F t z r
    have hv : v p ≠ 0 := hx
    rw [div_mul_eq_mul_div, div_eq_iff hv]
    have h0 := hall t z r
    unfold determinant at h0
    linarith
  exact (dimImage hle).trans (by simpa using (finrank_span_le_card (R := ℚ) ({v} : Set (Space m))))

private theorem crossHere {p q : Coord m} (hc : cross p q) :
    ∃ i, here i p ∧ here i q := by
  obtain ⟨i,h|h⟩ := hc
  · exact ⟨i,.inl h.1,.inr h.2⟩
  · exact ⟨i,.inr h.1,.inl h.2⟩

private theorem crossSame {p q : Coord m} (t : Fin m × Bool)
    (hp : side t p) (hq : side t q) : ¬ cross p q := by
  rintro ⟨i,h|h⟩
  · have ht := Option.some.inj (h.1.symm.trans hp)
    have hu := Option.some.inj (h.2.symm.trans hq)
    exact (by decide : true ≠ false) (congrArg Prod.snd (ht.trans hu.symm))
  · have ht := Option.some.inj (h.1.symm.trans hp)
    have hu := Option.some.inj (h.2.symm.trans hq)
    exact Bool.false_ne_true (congrArg Prod.snd (ht.trans hu.symm))

private theorem narrowCut {F : Row (Space m) k} (h : Compatible F) (t : Fin m × Bool) :
    Narrow (fun j => (cut t).comp (F j)) := by
  apply noMinor
  intro i j hij x y p q
  simp only [LinearMap.comp_apply]
  by_cases hp : side t p
  · by_cases hq : side t q
    · simpa only [determinant,cutIn _ _ _ hp,cutIn _ _ _ hq] using
        h i j hij x y p q (crossSame t hp hq)
    · simp [determinant,cutOut _ _ _ hq]
  · simp [determinant,cutOut _ _ _ hp]

private theorem shapeOfCompat {F : Row (Space m) k} (hm : 0 < m) (h : Compatible F) :
    Shape (layout m hm) F := by
  by_cases hn : Narrow F
  · exact .inl hn
  right
  have hex := mt (noMinor F) hn
  push Not at hex
  obtain ⟨i,j,hij,x,y,p,q,hne⟩ := hex
  obtain ⟨u,hp,hq⟩ := crossHere (show cross p q from by
    by_contra h0
    exact hne (h i j hij x y p q h0))
  have outside (r : Coord m) (hr : ¬ here u r) (a b) (hab : a ≠ b)
      (v w : Space m) (s : Coord m) (hs : here u s) :
      determinant (F a v) (F b w) s r = 0 := by
    apply h _ _ hab
    intro hc
    obtain ⟨d,hd,hd'⟩ := crossHere hc
    exact hr ((uniqueHere hd hs) ▸ hd')
  have zero (r : Coord m) (hr : ¬ here u r) (l) (z : Space m) : F l z r = 0 := by
    have h1 := outside r hr i j hij x y p hp
    have h2 := outside r hr i j hij x y q hq
    have hx : F i x r = 0 := by
      apply (mul_eq_zero.mp (show F i x r * determinant (F i x) (F j y) p q = 0 from ?_)).resolve_right hne
      unfold determinant at *
      linear_combination (F i x q) * h1 - (F i x p) * h2
    by_cases hil : i = l
    · subst l
      have hy : F j y r = 0 := by
        apply (mul_eq_zero.mp (show F j y r * determinant (F i x) (F j y) p q = 0 from ?_)).resolve_right hne
        unfold determinant at *
        linear_combination (F j y q) * h1 - (F j y p) * h2
      have hv := outside r hr j i hij.symm y z p hp
      have hw := outside r hr j i hij.symm y z q hq
      apply (mul_eq_zero.mp (show F i z r * determinant (F i x) (F j y) p q = 0 from ?_)).resolve_right hne
      unfold determinant at *
      rw [hy] at hv hw
      linear_combination (F i x p) * hw - (F i x q) * hv
    have hv := outside r hr i l hil x z p hp
    have hw := outside r hr i l hil x z q hq
    apply (mul_eq_zero.mp (show F l z r * determinant (F i x) (F j y) p q = 0 from ?_)).resolve_right hne
    unfold determinant at *
    rw [hx] at hv hw
    linear_combination (F j y q) * hv - (F j y p) * hw
  refine ⟨u,?_,narrowCut h _,narrowCut h _⟩
  intro j
  apply LinearMap.ext
  intro z
  funext r
  change F j z r = cut (u,true) (F j z) r + cut (u,false) (F j z) r
  by_cases ht : side (u,true) r
  · have h' : ¬ side (u,false) r := fun hf =>
      (by decide : true ≠ false) (congrArg Prod.snd (Option.some.inj (ht.symm.trans hf)))
    rw [cutIn _ _ _ ht,cutOut _ _ _ h',add_zero]
  rw [cutOut _ _ _ ht,zero_add]
  by_cases hf : side (u,false) r
  · rw [cutIn _ _ _ hf]
  rw [cutOut _ _ _ hf]
  exact zero r (not_or.mpr ⟨ht,hf⟩) j z

private abbrev Edge (m : ℕ) := {p : Coord m × Coord m //
  WellOrderingRel p.1 p.2 ∧ ¬ cross p.1 p.2}
private abbrev Raw (m : ℕ) (R : Type) := (Coord m → R) × (Edge m → R)
private def wedge {R : Type} [CommRing R] (x y : Coord m → R) (e : Edge m) : R :=
  x e.val.1 * y e.val.2 - x e.val.2 * y e.val.1

-- The two-step group in exponential coordinates.
private def Cover (m : ℕ) := Raw m ℝ
private abbrev raw (x : Cover m) : Raw m ℝ := x
private abbrev point (x : Coord m → ℝ) (z : Edge m → ℝ) : Cover m := (x,z)
private abbrev hor (x : Cover m) := (raw x).1
private abbrev cen (x : Cover m) := (raw x).2

private theorem pointExt {x y : Cover m} (hx : hor x = hor y) (hy : cen x = cen y) :
    x = y := Prod.ext hx hy

private instance coverGroup : Group (Cover m) where
  one := point 0 0
  mul x y := point (hor x + hor y) (cen x + cen y + wedge (hor x) (hor y))
  inv x := point (-hor x) (-cen x)
  mul_assoc x y z := by
    apply pointExt
    · exact add_assoc _ _ _
    · funext e
      change (cen x + cen y + wedge (hor x) (hor y) + cen z +
        wedge (hor x + hor y) (hor z)) e =
        (cen x + (cen y + cen z + wedge (hor y) (hor z)) +
        wedge (hor x) (hor y + hor z)) e
      simp only [Pi.add_apply,wedge]
      ring
  one_mul x := by
    apply pointExt
    · exact zero_add _
    · change 0 + cen x + wedge (0 : Coord m → ℝ) (hor x) = _
      ext; simp [wedge]
  mul_one x := by
    apply pointExt
    · exact add_zero _
    · change cen x + 0 + wedge (hor x) 0 = _
      ext; simp [wedge]
  inv_mul_cancel x := by
    apply pointExt
    · exact neg_add_cancel _
    · change -cen x + cen x + wedge (-hor x) (hor x) = 0
      ext; simp [wedge]; ring

private instance coverTop : TopologicalSpace (Cover m) := inferInstanceAs (TopologicalSpace (Raw m ℝ))

private def coordHomeo (m : ℕ) : Cover m ≃ₜ Raw m ℝ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private theorem ch : Continuous (hor : Cover m → _) := (coordHomeo m).continuous.fst
private theorem cc : Continuous (cen : Cover m → _) := (coordHomeo m).continuous.snd

private theorem contPoint {Y : Type} [TopologicalSpace Y] {f : Y → Cover m}
    (h : Continuous fun y => hor (f y)) (c : Continuous fun y => cen (f y)) :
    Continuous f := (coordHomeo m).symm.continuous.comp (h.prodMk c)

private theorem mulH (x y : Cover m) : hor (x*y) = hor x + hor y := rfl
private theorem mulC (x y : Cover m) : cen (x*y) = cen x + cen y + wedge (hor x) (hor y) := rfl

private instance coverTG : IsTopologicalGroup (Cover m) where
  continuous_mul := by
    apply contPoint
    · exact (ch.comp continuous_fst).add (ch.comp continuous_snd)
    · simp only [mulC]
      apply Continuous.add ((cc.comp continuous_fst).add (cc.comp continuous_snd))
      apply continuous_pi_iff.mpr
      intro e
      have h := @ch m
      unfold wedge
      fun_prop
  continuous_inv := contPoint ch.neg cc.neg

private def intPoint (x : Raw m ℤ) : Cover m :=
  point (fun i => (x.1 i : ℝ)) (fun e => (x.2 e : ℝ))

private def lattice (m : ℕ) : Subgroup (Cover m) where
  carrier := range intPoint
  one_mem' := ⟨(0,0),by apply pointExt <;> funext i <;> simp [hor,cen,raw,intPoint,point]; all_goals rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨(x.1+y.1,x.2+y.2+wedge x.1 y.1), ?_⟩
    apply pointExt <;> funext i <;> simp [hor,cen,intPoint,point,raw,wedge] <;> rfl
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    refine ⟨(-x.1,-x.2),?_⟩
    apply pointExt
    · change (fun i => ((-x.1 i : ℤ) : ℝ)) = -(fun i => (x.1 i : ℝ))
      ext; simp
    · change (fun i => ((-x.2 i : ℤ) : ℝ)) = -(fun i => (x.2 i : ℝ))
      ext; simp

private instance ct2 : T2Space (Cover m) := (coordHomeo m).isEmbedding.t2Space
private instance csc : SecondCountableTopology (Cover m) :=
  (coordHomeo m).secondCountableTopology
private instance ccon : ConnectedSpace (Cover m) :=
  (coordHomeo m).symm.surjective.connectedSpace (coordHomeo m).symm.continuous

private instance discreteLattice : DiscreteTopology (lattice m) := by
  have he : IsEmbedding (intPoint (m := m)) := by
    have h (J : Type) : IsEmbedding (fun x : J → ℤ => fun j => (x j : ℝ)) :=
      IsEmbedding.piMap fun _ => Int.isClosedEmbedding_coe_real.isEmbedding
    exact (coordHomeo m).symm.isEmbedding.comp ((h (Coord m)).prodMap (h (Edge m)))
  exact he.toHomeomorph.discreteTopology

private abbrev NilSpace (m : ℕ) := Cover m ⧸ lattice m
private abbrev pr : Cover m → NilSpace m := QuotientGroup.mk

private theorem covering (m : ℕ) : IsCoveringMap (pr (m := m)) :=
  ((lattice m).isQuotientCoveringMap (isDiscrete_iff_discreteTopology.mpr
    (discreteLattice (m := m)))).isCoveringMap

private theorem qeq (x y : Cover m) :
    pr x = pr y ↔ ∃ z : Raw m ℤ, y = x * intPoint z := by
  rw [QuotientGroup.eq]
  change (∃ z, intPoint z = x⁻¹ * y) ↔ _
  exact ⟨fun ⟨z,hz⟩ => ⟨z,by rw [hz,mul_inv_cancel_left]⟩,
    fun ⟨z,hz⟩ => ⟨z,by rw [hz,inv_mul_cancel_left]⟩⟩

private theorem surjPr : Function.Surjective (pr (m := m)) := QuotientGroup.mk_surjective
private theorem contPr : Continuous (pr (m := m)) := (covering m).continuous

private instance compactNil : CompactSpace (NilSpace m) := by
  let b : Raw m I → NilSpace m := fun v =>
    pr (point (fun i => (v.1 i).val) (fun j => (v.2 j).val))
  have cb : Continuous b := contPr.comp (contPoint (by
      change Continuous (fun v : Raw m I => fun i => (v.1 i).val)
      fun_prop) (by
      change Continuous (fun v : Raw m I => fun j => (v.2 j).val)
      fun_prop))
  have sb : Function.Surjective b := by
    intro u
    obtain ⟨x,rfl⟩ := surjPr u
    let a (i) := -⌊hor x i⌋
    let w := wedge (hor x) (fun i => (a i : ℝ))
    let c (e) := -⌊cen x e + w e⌋
    let y := x * intPoint (a,c)
    have h (r : ℝ) : r + ((-⌊r⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
      rw [Int.cast_neg]
      constructor <;> linarith [Int.floor_le r,Int.lt_floor_add_one r]
    have hy (e) : cen y e ∈ Icc (0:ℝ) 1 := by
      change cen x e + (c e : ℝ) + w e ∈ _
      rw [add_right_comm]
      exact h _
    refine ⟨(fun i => ⟨hor y i,h (hor x i)⟩,fun e => ⟨cen y e,hy e⟩),?_⟩
    exact ((qeq x y).mpr ⟨(a,c),rfl⟩).symm
  exact sb.compactSpace cb

private instance connNil : ConnectedSpace (NilSpace m) := surjPr.connectedSpace contPr

private theorem euclideanLocal {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → Y)
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p) : IsTopManifold Y := by
  refine ⟨inferInstance,inferInstance,d,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hs y
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1:ℝ))
  let a := Homeomorph.addRight (x-z)
  obtain ⟨e,he,he'⟩ := (hp.comp a.isOpenEmbedding.isLocalHomeomorph) z
  have hz : e z = p x := by
    rw [← he']
    change p (z+(x-z)) = _
    rw [add_sub_cancel]
  let U : Set (EuclideanSpace ℝ (Fin d)) := e.source ∩
    {v | ∀ i : Fin d, 0 < v i}
  have hu : IsOpen U := by
    refine e.open_source.inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have hv : U ⊆ range (Subtype.val : halfSpace d → _) := by
    intro v h
    exact ⟨⟨v,fun i _ => (h.2 i).le⟩,rfl⟩
  have hsub : U ⊆ e.source := inter_subset_left
  refine ⟨e '' U,e.isOpen_image_of_subset_source hu hsub,⟨z,⟨he,fun _ => zero_lt_one⟩,hz⟩,
    Subtype.val ⁻¹' U,hu.preimage continuous_subtype_val,?_⟩
  exact ⟨(e.homeomorphOfImageSubsetSource hsub rfl).symm.trans
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hv).symm⟩

private theorem manifoldNil (m : ℕ) : IsTopManifold (NilSpace m) := by
  classical
  let d := Module.finrank ℝ (Raw m ℝ)
  let E : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Raw m ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let L := E.toHomeomorph.trans (coordHomeo m).symm
  exact euclideanLocal (pr ∘ L)
    ((covering m).isLocalHomeomorph.comp L.isOpenEmbedding.isLocalHomeomorph)
    (surjPr.comp L.surjective)

private abbrev Inputs (m k : ℕ) := Fin (k+1) → Cover m
private abbrev DomainN (m k : ℕ) := Fin (k+1) → NilSpace m
private abbrev Steps (m k : ℕ) := Fin (k+1) → Raw m ℤ
private abbrev down (x : Inputs m k) : DomainN m k := fun i => pr (x i)
private abbrev moveBy (x : Inputs m k) (z : Steps m k) : Inputs m k :=
  fun i => x i * intPoint (z i)
private def Lifts (f : DomainN m k → NilSpace m) (L : Inputs m k → Cover m) :=
  Continuous L ∧ ∀ x, pr (L x) = f (down x)

private theorem liftExists {f : DomainN m k → NilSpace m} (cf : Continuous f) :
    ∃ L, Lifts f L := by
  let e : (Fin (k+1) → Raw m ℝ) ≃ₜ Inputs m k :=
    Homeomorph.piCongrRight (fun _ => (coordHomeo m).symm)
  have c : Continuous (down (m := m) (k := k)) :=
    continuous_pi_iff.mpr fun i => contPr.comp (continuous_apply i)
  let g : C((Fin (k+1) → Raw m ℝ),NilSpace m) := ⟨f ∘ down ∘ e,cf.comp (c.comp e.continuous)⟩
  obtain ⟨b,hb⟩ := surjPr (g 0)
  obtain ⟨L,⟨_,hL⟩,_⟩ := (covering m).existsUnique_continuousMap_lifts g 0 b hb
  refine ⟨L ∘ e.symm,L.continuous.comp e.symm.continuous,fun x => ?_⟩
  simpa only [g,ContinuousMap.coe_mk,Function.comp_apply,e.apply_symm_apply] using
    congrFun hL (e.symm x)

private theorem agreeLifts {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    {L R : Y → Cover m} (cL : Continuous L) (cR : Continuous R)
    (h : ∀ x, pr (L x) = pr (R x)) : ∃ z, ∀ x, R x = L x * intPoint z := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨z,hz⟩ := (qeq _ _).mp (h x)
  refine ⟨z,congrFun ((covering m).eq_of_comp_eq cR (cL.mul continuous_const) ?_ x hz)⟩
  exact funext fun y => (h y).symm.trans ((qeq _ _).mpr ⟨z,rfl⟩)

private theorem periods {f : DomainN m k → NilSpace m} {L : Inputs m k → Cover m}
    (hL : Lifts f L) (z : Steps m k) :
    ∃ w, ∀ x, L (moveBy x z) = L x * intPoint w := by
  apply agreeLifts hL.1 (hL.1.comp (show Continuous (fun x => moveBy x z) from
    continuous_pi_iff.mpr (fun i => (continuous_apply i).mul continuous_const)))
  intro x
  simp only [Function.comp_apply,hL.2]
  exact congrArg f (funext fun i => (qeq _ _).mpr ⟨z i,rfl⟩)

private def ratH (z : Raw m ℤ) : Space m := fun p => z.1 p
private def evalRow (F : Row (Space m) k) (z : Steps m k) : Space m :=
  ∑ i, F i (ratH (z i))

private def Records (f : DomainN m k → NilSpace m) (F : Row (Space m) k) : Prop :=
  ∃ L, Lifts f L ∧ ∀ z : Steps m k, ∃ w, ratH w = evalRow F z ∧
    ∀ x, L (moveBy x z) = L x * intPoint w

private theorem equalPeriods {L R : Inputs m k → Cover m} {z : Steps m k}
    {u v : Raw m ℤ} (h : ∃ w, ∀ x, R x = L x * intPoint w)
    (hu : ∀ x, L (moveBy x z) = L x * intPoint u)
    (hv : ∀ x, R (moveBy x z) = R x * intPoint v) : ratH u = ratH v := by
  obtain ⟨w,hw⟩ := h
  have he := hv 1
  rw [hw,hu,hw] at he
  funext p
  have ht := congrArg (fun x => hor x p) he
  simp only [mulH,Pi.add_apply] at ht
  have heq : (u.1 p : ℝ) = (v.1 p : ℝ) := by
    change hor (intPoint u) p = hor (intPoint v) p
    linarith
  exact congrArg (fun a : ℤ => (a : ℚ)) (Int.cast_injective (α := ℝ) heq)

private def combineZ (z w : Steps m k) : Steps m k :=
  fun i => ((z i).1 + (w i).1, (z i).2 + (w i).2 + wedge (z i).1 (w i).1)

private theorem moveTwice (x : Inputs m k) (z w : Steps m k) :
    moveBy (moveBy x z) w = moveBy x (combineZ z w) := by
  funext i
  unfold moveBy
  rw [mul_assoc]
  congr 1
  apply pointExt <;> funext t <;> simp [combineZ,hor,cen,intPoint,point,raw,wedge] <;> rfl

private theorem periodAdd {L : Inputs m k → Cover m}
    {W : Steps m k → Raw m ℤ}
    (hw : ∀ z x, L (moveBy x z) = L x * intPoint (W z)) (z w : Steps m k) :
    ratH (W (combineZ z w)) = ratH (W z) + ratH (W w) := by
  have h := hw w (moveBy 1 z)
  rw [moveTwice,hw,hw,mul_assoc] at h
  have h' := congrArg hor (mul_left_cancel h)
  rw [mulH] at h'
  funext t
  have he := congrFun h' t
  change ((W (combineZ z w)).1 t : ℝ) = ((W z).1 t : ℝ) + ((W w).1 t : ℝ) at he
  have he' : (W (combineZ z w)).1 t = (W z).1 t + (W w).1 t := by exact_mod_cast he
  simp [ratH,he']

private theorem abelianize {W : Steps m k → Space m}
    (hw : ∀ z w, W (combineZ z w) = W z + W w) :
    ∃ A : Steps m k →+ Space m, (∀ z, A z = W z) ∧
      ∀ z w : Steps m k, A (fun i => (0,wedge (z i).1 (w i).1)) = 0 := by
  have H (z w : Steps m k) : combineZ (combineZ z w) (combineZ w z) =
      combineZ (z+w) (z+w) := by
    funext i
    apply Prod.ext <;> funext p <;>
      simp only [combineZ,Pi.add_apply,Prod.fst_add,Prod.snd_add,wedge] <;> ring
  have add (z w : Steps m k) : W (z+w) = W z + W w := by
    have h := congrArg W (H z w)
    simp only [hw] at h
    funext p
    have hp := congrFun h p
    simp only [Pi.add_apply] at hp ⊢
    linarith
  let A : Steps m k →+ Space m := ⟨⟨W, by
    have h := add 0 0
    rw [zero_add] at h
    exact (add_left_cancel (show W 0 + W 0 = W 0 + 0 by rw [← h,add_zero]))⟩, add⟩
  refine ⟨A,fun _ => rfl,?_⟩
  intro z w
  let v : Steps m k := fun i => (0,wedge (z i).1 (w i).1)
  have e : combineZ z w = z+w+v := by
    funext i
    apply Prod.ext <;> simp [combineZ,v]
  have h := hw z w
  rw [e,add,add] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

open Classical in
private theorem wedgeSingle (e : Edge m) (n : ℤ) :
    wedge (Pi.single e.val.1 n) (Pi.single e.val.2 (1:ℤ)) = Pi.single e n := by
  classical
  funext d
  have hne : d.val.1 ≠ d.val.2 := ne_of_irrefl d.property.1
  have hrev : ¬ (d.val.2 = e.val.1 ∧ d.val.1 = e.val.2) := by
    rintro ⟨h1,h2⟩
    have h := d.property.1
    rw [h1,h2] at h
    exact asymm h e.property.1
  have ht : d = e ↔ d.val.1 = e.val.1 ∧ d.val.2 = e.val.2 :=
    ⟨by rintro rfl; simp,fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [wedge,Pi.single_apply,ht]
  split_ifs <;> simp_all

private theorem killCenter (A : Steps m k →+ Space m)
    (hw : ∀ z w : Steps m k, A (fun i => (0,wedge (z i).1 (w i).1)) = 0)
    (z : Steps m k) (hz : ∀ i, (z i).1 = 0) : A z = 0 := by
  classical
  let d (e : Edge m) : Steps m k := fun i => (0,Pi.single e ((z i).2 e))
  have de : z = ∑ e, d e := by
    funext i
    rw [Finset.sum_apply]
    apply Prod.ext
    · simp [d,hz,Prod.fst_sum]
    · rw [Prod.snd_sum]
      funext p
      simp [d,Finset.sum_apply,Pi.single_apply]
  rw [de,map_sum]
  apply Finset.sum_eq_zero
  intro e _
  have h := hw (fun i => (Pi.single e.val.1 ((z i).2 e),0))
    (fun _ => (Pi.single e.val.2 1,0))
  simp only [wedgeSingle] at h
  exact h

private def unitStep (i : Fin (k+1)) (p : Coord m) : Steps m k :=
  Pi.single i (Pi.single p 1,0)

private noncomputable def matrixOf (A : Steps m k →+ Space m) : Row (Space m) k :=
  fun i => {
    toFun := fun x => ∑ p, (x p) • (A (unitStep i p))
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }

private theorem linearize (A : Steps m k →+ Space m)
    (hw : ∀ z w : Steps m k, A (fun i => (0,wedge (z i).1 (w i).1)) = 0)
    (z : Steps m k) : A z = evalRow (matrixOf A) z := by
  classical
  let z' := ∑ i, ∑ p, (z i).1 p • unitStep i p
  have hz (i) : ((z-z') i).1 = 0 := by
    ext p
    have hh (s : ℤ) (j : Fin (k+1)) (q : Coord m) :
        ((s • unitStep j q) i).1 p = if i = j then (if p = q then s else 0) else 0 := by
      by_cases h : i = j <;> by_cases h' : p = q <;> simp [h,h',unitStep]
    simp only [Pi.sub_apply,Prod.fst_sub,z',Finset.sum_apply,Prod.fst_sum,hh]
    rw [Finset.sum_eq_single i]
    · simp only [if_true,Finset.sum_ite_eq,Finset.mem_univ,sub_self,Pi.zero_apply]
    · intro j _ hj
      simp only [if_neg (Ne.symm hj),Finset.sum_const_zero]
    · simp
  have h := killCenter A hw (z-z') hz
  rw [map_sub,sub_eq_zero] at h
  refine h.trans ?_
  simp only [z',map_sum,map_zsmul,evalRow,matrixOf,LinearMap.coe_mk,AddHom.coe_mk,
    ratH, Int.cast_smul_eq_zsmul]

private theorem recorded {f : DomainN m k → NilSpace m} (cf : Continuous f) :
    ∃ F, Records f F := by
  obtain ⟨L,hL⟩ := liftExists cf
  choose W hw using periods hL
  obtain ⟨A,hA,hc⟩ := abelianize (W := fun z => ratH (W z)) (periodAdd hw)
  exact ⟨matrixOf A,L,hL,fun z => ⟨W z,(hA z).symm.trans (linearize A hc z),hw z⟩⟩

private theorem onUnit (F : Row (Space m) k) (i : Fin (k+1)) (p : Coord m) :
    evalRow F (unitStep i p) = F i (Pi.single p 1) := by
  unfold evalRow
  rw [Finset.sum_eq_single i]
  · congr 1
    ext t
    by_cases h : t = p <;> simp [unitStep,ratH,h]
  · intro j _ h
    rw [show ratH (unitStep i p j) = 0 by ext; simp [unitStep,h,ratH],map_zero]
  · simp

private theorem recUnique {f : DomainN m k → NilSpace m} {F G : Row (Space m) k}
    (h1 : Records f F) (h2 : Records f G) : F = G := by
  obtain ⟨L,hl,hL⟩ := h1
  obtain ⟨R,hr,hR⟩ := h2
  have h := agreeLifts hl.1 hr.1 (fun x => (hl.2 x).trans (hr.2 x).symm)
  funext i
  apply LinearMap.ext
  intro x
  have he (p : Coord m) : F i (Pi.single p 1) = G i (Pi.single p 1) := by
    obtain ⟨u,hu,hw⟩ := hL (unitStep i p)
    obtain ⟨v,hv,hz⟩ := hR (unitStep i p)
    rw [← onUnit,← onUnit,← hu,← hv]
    exact equalPeriods h hw hz
  have hx : x = ∑ p, x p • (Pi.single p 1 : Space m) := by
    funext q
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [hx]
  simp only [map_sum,map_smul,he]

private theorem recComp {l : ℕ} {f : DomainN m l → NilSpace m} {F : Row (Space m) l}
    {g : Fin (l+1) → DomainN m k → NilSpace m} {G : Fin (l+1) → Row (Space m) k}
    (hf : Records f F) (hg : ∀ i, Records (g i) (G i)) :
    Records (fun x => f (fun i => g i x)) (chain F G) := by
  obtain ⟨L,hl,hL⟩ := hf
  choose R hr hR using hg
  refine ⟨fun x => L (fun i => R i x),⟨hl.1.comp (continuous_pi_iff.mpr fun i => (hr i).1),?_⟩,?_⟩
  · intro x
    rw [hl.2]
    exact congrArg f (funext fun i => (hr i).2 x)
  · intro z
    choose w hw hstep using fun i => hR i z
    obtain ⟨v,hv,hv'⟩ := hL w
    refine ⟨v,hv.trans ?_,fun x => ?_⟩
    · simp only [evalRow,hw,chain,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
      rw [Finset.sum_comm]
    · simp only [hstep]
      exact hv' _

private theorem commuteDet {u v : Raw m ℤ} (h : intPoint u * intPoint v = intPoint v * intPoint u)
    (p q : Coord m) (hpq : ¬ cross p q) : determinant (ratH u) (ratH v) p q = 0 := by
  have d (e : Edge m) : determinant (ratH u) (ratH v) e.val.1 e.val.2 = 0 := by
    have he := congrFun (congrArg cen h) e
    rw [mulC,mulC] at he
    simp only [Pi.add_apply,wedge,intPoint,hor,cen,point,raw] at he
    have hd : (u.1 e.val.1:ℝ) * v.1 e.val.2 - u.1 e.val.2 * (v.1 e.val.1:ℝ) = 0 := by
      linarith
    have hd' : u.1 e.val.1 * v.1 e.val.2 - u.1 e.val.2 * v.1 e.val.1 = 0 := by exact_mod_cast hd
    unfold determinant ratH
    exact_mod_cast hd'
  rcases trichotomous_of WellOrderingRel p q with h|rfl|h
  · exact d ⟨(p,q),h,hpq⟩
  · simp [determinant]
  · have hq : ¬ cross q p := by
      rintro ⟨i,h|h⟩
      · exact hpq ⟨i,.inr ⟨h.2,h.1⟩⟩
      · exact hpq ⟨i,.inl ⟨h.2,h.1⟩⟩
    have h0 := d ⟨(q,p),h,hq⟩
    change determinant _ _ q p = _ at h0
    unfold determinant at *
    linarith

private theorem stepCommute {i j : Fin (k+1)} (hij : i ≠ j) (p q : Coord m)
    (x : Inputs m k) : moveBy (moveBy x (unitStep i p)) (unitStep j q) =
      moveBy (moveBy x (unitStep j q)) (unitStep i p) := by
  have h0 : intPoint (0 : Raw m ℤ) = 1 := by
    apply pointExt <;> funext i <;> simp [hor,cen,raw,intPoint,point] <;> rfl
  funext t
  unfold moveBy unitStep
  by_cases ht : t = i
  · subst t
    simp [hij,h0]
  · simp [ht,h0]

private theorem recCompatible {f : DomainN m k → NilSpace m} {F : Row (Space m) k}
    (hf : Records f F) : Compatible F := by
  obtain ⟨L,hL,h⟩ := hf
  intro i j hij x y p q hpq
  have hb (r s : Coord m) :
      determinant (F i (Pi.single r 1)) (F j (Pi.single s 1)) p q = 0 := by
    obtain ⟨u,hu,hw⟩ := h (unitStep i r)
    obtain ⟨v,hv,hz⟩ := h (unitStep j s)
    have e := congrArg L (stepCommute hij r s 1)
    rw [hz,hw,hw,hz,mul_assoc,mul_assoc] at e
    rw [← onUnit,← onUnit,← hu,← hv]
    exact commuteDet (mul_left_cancel e) p q hpq
  have decomp (v : Space m) : v = ∑ p, v p • (Pi.single p 1 : Space m) := by
    funext q
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hs (r : Coord m) : determinant (F i (Pi.single r 1)) (F j y) p q = 0 := by
    rw [decomp y]
    simp only [determinant,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro t _
    have ht := hb r t
    unfold determinant at ht
    linear_combination y t * ht
  rw [decomp x]
  simp only [determinant,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro r _
  have ht := hs r
  unfold determinant at ht
  linear_combination x r * ht

open Classical in
private noncomputable def degree (g : Op (NilSpace m)) : Row (Space m) g.1 :=
  if h : g ∈ contOps (NilSpace m) then (recorded (f := g.2) h).choose else 0

private theorem degreeRec {g : Op (NilSpace m)} (hg : g ∈ contOps (NilSpace m)) :
    Records g.2 (degree g) := by
  rw [degree,dif_pos hg]
  exact (recorded hg).choose_spec

private theorem degreeEq {f : DomainN m k → NilSpace m} (cf : Continuous f)
    {F : Row (Space m) k} (hf : Records f F) : degree ⟨k,f⟩ = F :=
  recUnique (degreeRec (g := ⟨k,f⟩) cf) hf

private noncomputable def nilAct (m : ℕ) (hm : 0 < m) :
    Action (NilSpace m) (Space m) (layout m hm) where
  D := degree
  projected := by
    intro k i
    apply degreeEq (continuous_apply i)
    refine ⟨fun x => x i, ⟨continuous_apply _,fun _ => rfl⟩,
      fun z => ⟨z i,?_,fun _ => rfl⟩⟩
    unfold evalRow
    rw [Finset.sum_eq_single i]
    · simp [singleRow]
    · intro j _ h; simp [singleRow,h]
    · simp
  composed := by
    intro g hg k h hh
    exact degreeEq ((show Continuous g.2 from hg).comp (continuous_pi_iff.mpr hh))
      (recComp (degreeRec hg) (fun i => degreeRec (g := ⟨k,h i⟩) (hh i)))
  form := fun g hg => shapeOfCompat hm (recCompatible (degreeRec hg))
  const := by
    intro k x
    obtain ⟨a,rfl⟩ := surjPr x
    apply degreeEq continuous_const
    refine ⟨fun _ => a,⟨continuous_const,fun _ => rfl⟩,fun z => ⟨0,?_,?_⟩⟩
    · ext; simp [ratH,evalRow]
    · have h0 : intPoint (0 : Raw m ℤ) = 1 := by
        apply pointExt <;> funext i <;> simp [hor,cen,raw,intPoint,point] <;> rfl
      simp [h0]

private theorem inCube [CompactSpace X] [T2Space X] (h : IsTopManifold X) :
    ∃ (d : ℕ) (e : X → Fin d → I), Continuous e ∧ Function.Injective e := by
  classical
  obtain ⟨_,_,d,hchart⟩ := h
  have loc (z : X × X) : ∃ U ∈ 𝓝 z, ∃ s : Finset C(X,ℝ),
      ∀ w : X × X, w ∈ U → (∀ f ∈ s, f w.1 = f w.2) → w.1 = w.2 := by
    obtain ⟨x,y⟩ := z
    by_cases e : x = y
    · subst y
      obtain ⟨U,hU,hx,V,_,⟨a⟩⟩ := hchart x
      obtain ⟨K,hk,hc,hs⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
      let b : K → EuclideanSpace ℝ (Fin d) :=
        fun t => (a ⟨t.val,hs t.property⟩).val.val
      have cb : Continuous b := continuous_subtype_val.comp (continuous_subtype_val.comp
        (a.continuous.comp (continuous_inclusion hs)))
      have ib : Function.Injective b := by
        intro t u ht
        have he : a (inclusion hs t) = a (inclusion hs u) := Subtype.ext (Subtype.ext ht)
        exact Subtype.ext (congrArg (fun z : U => z.val) (a.injective he))
      have ex (i : Fin d) : ∃ f : C(X,ℝ), ∀ t : K, f t.val = b t i := by
        obtain ⟨f,hf⟩ := (⟨fun t => b t i,by fun_prop⟩ : C(K,ℝ)).exists_restrict_eq hc
        exact ⟨f, fun t => DFunLike.congr_fun hf t⟩
      choose f hf using ex
      refine ⟨K ×ˢ K, prod_mem_nhds hk hk, Finset.univ.image f, ?_⟩
      intro w hw he
      apply congrArg Subtype.val (ib (a₁ := ⟨w.1,hw.1⟩) (a₂ := ⟨w.2,hw.2⟩) ?_)
      ext i
      rw [← hf,← hf]
      exact he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨f,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (by simpa)
      have hn : f x ≠ f y := by
        rw [show f x = 0 from hx rfl,show f y = 1 from hy rfl]
        exact zero_ne_one
      refine ⟨{w | f w.1 ≠ f w.2}, (isOpen_ne_fun (f.continuous.comp continuous_fst)
        (f.continuous.comp continuous_snd)).mem_nhds hn, {f},?_⟩
      exact fun _ hw he => (hw (he f (Finset.mem_singleton_self _))).elim
  choose U hu s hs using loc
  obtain ⟨T,hT⟩ := CompactSpace.elim_nhds_subcover U hu
  let W := T.biUnion s
  let a := (Fintype.equivFin W).symm
  refine ⟨_,fun x i => unitInterval.sigmoid ((a i).val x),by fun_prop,?_⟩
  intro x y he
  have hw : (x,y) ∈ ⋃ z ∈ T, U z := by rw [hT]; trivial
  obtain ⟨z,hz,hw⟩ := mem_iUnion₂.mp hw
  apply hs z (x,y) hw
  intro f hf
  obtain ⟨i,hi⟩ := a.surjective ⟨f,Finset.mem_biUnion.mpr ⟨z,hz,hf⟩⟩
  have h' := unitInterval.sigmoid_injective (congrFun he i)
  rw [hi] at h'
  exact h'

private theorem liftDown {Y : Type} [TopologicalSpace Y] (L : Inputs m k → Y)
    (hc : Continuous L) (h : ∀ z x, L (moveBy x z) = L x) :
    ∃ f : DomainN m k → Y, Continuous f ∧ ∀ x, L x = f (down x) := by
  have hu : IsOpenQuotientMap (down (m := m) (k := k)) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientGroup.isOpenQuotientMap_mk)
  choose g hg using hu.surjective
  have he (x : Inputs m k) : L x = L (g (down x)) := by
    have ex (i) := (qeq (g (down x) i) (x i)).mp (congrFun (hg (down x)) i)
    choose z hz using ex
    exact (congrArg L (show x = moveBy (g (down x)) z from funext hz)).trans (h _ _)
  exact ⟨L ∘ g,hu.isQuotientMap.continuous_iff.mpr (hc.congr he), he⟩

private theorem induced (L : Inputs m k → Cover m) (hL : Continuous L) (F : Row (Space m) k)
    (h : ∀ z : Steps m k, ∃ w, ratH w = evalRow F z ∧ ∀ x, L (moveBy x z) = L x * intPoint w) :
    ∃ f : DomainN m k → NilSpace m, Continuous f ∧ degree ⟨k,f⟩ = F := by
  obtain ⟨f,cf,hf⟩ := liftDown (pr ∘ L) (contPr.comp hL) (by
    intro z x
    obtain ⟨w,_,hw⟩ := h z
    exact ((qeq _ _).mpr ⟨w,hw x⟩).symm)
  exact ⟨f,cf,degreeEq cf ⟨L,⟨hL,hf⟩,h⟩⟩

open Classical in
private noncomputable def pick {R : Type} [Zero R] (i : Fin m)
    (x y : Raw m R) : Raw m R :=
  (fun p => if side (i,true) p then x.1 p else if side (i,false) p then y.1 p else 0,
   fun e => if side (i,true) e.val.1 ∧ side (i,true) e.val.2 then x.2 e else
     if side (i,false) e.val.1 ∧ side (i,false) e.val.2 then y.2 e else 0)

private theorem exclusive (i : Fin m) (p : Coord m) : side (i,true) p → ¬ side (i,false) p :=
  fun ht hf => (by decide : true ≠ false) (congrArg Prod.snd (Option.some.inj (ht.symm.trans hf)))

private abbrev asCover (x : Raw m ℝ) : Cover m := x

private theorem pickMul (i : Fin m) (x y : Cover m) (z w : Raw m ℤ) :
    (pick i (raw (x*intPoint z)) (raw (y*intPoint w)) : Cover m) =
      asCover (pick i (raw x) (raw y)) * intPoint (pick i z w) := by
  classical
  apply pointExt
  · funext p
    simp only [mulH,Pi.add_apply]
    change (if side (i,true) p then hor (x*intPoint z) p else
      if side (i,false) p then hor (y*intPoint w) p else 0) = _
    rw [mulH,mulH]
    simp only [Pi.add_apply,hor,raw,intPoint,point,pick]
    split_ifs <;> simp
  · funext e
    have h1 : ¬(side (i,true) e.val.1 ∧ side (i,false) e.val.2) := fun h =>
      e.property.2 ⟨i,.inl h⟩
    have h2 : ¬(side (i,false) e.val.1 ∧ side (i,true) e.val.2) := fun h =>
      e.property.2 ⟨i,.inr h⟩
    change (if side (i,true) e.val.1 ∧ side (i,true) e.val.2 then cen (x*intPoint z) e else
     if side (i,false) e.val.1 ∧ side (i,false) e.val.2 then cen (y*intPoint w) e else 0) = _
    rw [mulC,mulC,mulC]
    simp only [Pi.add_apply,wedge,hor,cen,raw,intPoint,point,pick]
    have h3 := exclusive i e.val.1
    have h4 := exclusive i e.val.2
    split_ifs <;> first | contradiction | simp <;> tauto

private theorem pairMaker (i : Fin m) :
    ∃ b : NilSpace m → NilSpace m → NilSpace m, binOp b ∈ contOps (NilSpace m) ∧
    degree (binOp b) 0 = cut (i,true) ∧ degree (binOp b) 1 = cut (i,false) := by
  classical
  let L : Inputs m 1 → Cover m := fun x => pick i (raw (x 0)) (raw (x 1))
  have hc : Continuous L := by
    have hr : Continuous (raw (m := m)) := (coordHomeo m).continuous
    apply contPoint <;> apply continuous_pi_iff.mpr <;> intro p <;>
      simp only [L,hor,cen,pick] <;> split_ifs <;> fun_prop
  let F : Row (Space m) 1 := ![cut (i,true),cut (i,false)]
  obtain ⟨f,cf,he⟩ := induced L hc F (by
    intro z
    refine ⟨pick i (z 0) (z 1),?_,fun x => pickMul i _ _ _ _⟩
    funext p
    rw [evalRow,Fin.sum_univ_two,Pi.add_apply]
    change ratH _ p = cut (i,true) _ p + cut (i,false) _ p
    have hh := exclusive i p
    simp only [ratH,pick,cut,LinearMap.coe_mk,AddHom.coe_mk]
    split_ifs <;> simp_all)
  let b := fun x y => f ![x,y]
  have hb : binOp b = (⟨1,f⟩ : Op (NilSpace m)) := by
    have e (x : Fin 2 → NilSpace m) : ![x 0,x 1] = x := by funext j; fin_cases j <;> rfl
    exact congrArg (fun g => (⟨1,g⟩ : Op (NilSpace m))) (funext fun x => congrArg f (e x))
  refine ⟨b,by rw [hb]; exact cf,?_,?_⟩
  · have hh := congrArg (fun g : (Fin 2 → NilSpace m) → NilSpace m =>
        degree ⟨1,g⟩ 0) (show (binOp b).2 = f by
          funext x; exact congrArg f (by funext j; fin_cases j <;> rfl))
    exact hh.trans (congrFun he 0)
  · have hh := congrArg (fun g : (Fin 2 → NilSpace m) → NilSpace m =>
        degree ⟨1,g⟩ 1) (show (binOp b).2 = f by
          funext x; exact congrArg f (by funext j; fin_cases j <;> rfl))
    exact hh.trans (congrFun he 1)

private theorem primitive (W : Submodule ℚ (Space m)) (hW : Module.finrank ℚ W ≤ 1) :
    ∃ c u : Coord m → ℤ, ∀ x ∈ W, (∑ p, (c p : ℚ) * x p) • (fun p => (u p : ℚ)) = x := by
  classical
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hW
  let d : ℕ := ∏ p, (v.val p).den
  have hd : (d : ℚ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun p _ => (v.val p).den_ne_zero)
  have hx (p) : ∃ z : ℤ, (z : ℚ) = d * v.val p := by
    obtain ⟨k,hk⟩ := (Finset.dvd_prod_of_mem (fun p => (v.val p).den) (Finset.mem_univ p) :
      (v.val p).den ∣ d)
    refine ⟨k * (v.val p).num, ?_⟩
    unfold d
    rw [hk]
    push_cast
    have h := Rat.num_div_den (v.val p)
    have hden : ((v.val p).den : ℚ) ≠ 0 := by exact_mod_cast (v.val p).den_ne_zero
    rw [(div_eq_iff hden).mp h]
    ring
  choose z hz using hx
  let L : (Coord m → ℤ) →ₗ[ℤ] ℤ := {
    toFun := fun c => z ⬝ᵥ c
    map_add' := by intros; rw [dotProduct_add]
    map_smul' := by intros; exact dotProduct_smul _ _ _ }
  let J := LinearMap.range L
  obtain ⟨c,hc⟩ := Submodule.IsPrincipal.generator_mem J
  have hu (p) : ∃ a : ℤ, z p = a * L c := by
    rw [hc]
    exact (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).mp
      (show z p ∈ J from ⟨Pi.single p 1,dotProduct_single_one z p⟩)
  choose u hu using hu
  have hval (p) : (d : ℚ) * v.val p = (u p : ℚ) * ∑ j, (c j : ℚ) * z j := by
    rw [← hz]
    have he : L c = ∑ j, c j * z j := by
      change z ⬝ᵥ c = c ⬝ᵥ z
      exact dotProduct_comm _ _
    exact_mod_cast (hu p).trans (congrArg (u p * ·) he)
  refine ⟨c,u,fun x h => ?_⟩
  obtain ⟨r,hr⟩ := hv ⟨x,h⟩
  have he : x = r • v.val := (congrArg (fun y : W => y.val) hr).symm
  rw [he]
  funext p
  apply mul_left_cancel₀ hd
  have e := hval p
  simp_rw [hz] at e
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = r * ((u p : ℚ) * ∑ j, (c j : ℚ) * (d * v.val j)) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← e]; ring

private def outer (c u : Coord m → ℤ) : EndQ (Space m) where
  toFun x := (∑ p, (c p : ℚ) * x p) • (fun p => (u p : ℚ))
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib,add_smul]
  map_smul' := by
    intro t x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_smul,Finset.mul_sum]
    simp_rw [mul_left_comm (c _ : ℚ) t]

private theorem realizeOuter (c u : Coord m → ℤ) :
    ∃ f : NilSpace m → NilSpace m, Continuous f ∧ degree (funOp f) 0 = outer c u := by
  let g (x : Coord m → ℝ) := ∑ p, (c p : ℝ) * x p
  let L : Inputs m 0 → Cover m := fun x =>
    point (fun i => g (hor (x 0)) * u i) 0
  have cl : Continuous L := by
    apply contPoint
    · change Continuous (fun x : Inputs m 0 => fun i => g (hor (x 0)) * u i)
      have h := @ch m
      unfold g
      fun_prop
    · exact continuous_const
  obtain ⟨f,cf,hf⟩ := induced L cl (fun _ => outer c u) (by
    intro z
    let r := ∑ p, c p * (z 0).1 p
    refine ⟨(fun i => r * u i,0), ?_, ?_⟩
    · funext i
      simp [evalRow,ratH,outer,r]
    · intro x
      have he : g (hor (moveBy x z 0)) = g (hor (x 0)) + r := by
        change g (hor (x 0 * intPoint (z 0))) = _
        rw [mulH]
        simp [g,r,hor,raw,intPoint,point,mul_add,Finset.sum_add_distrib]
        ring
      apply pointExt
      · rw [mulH]
        funext p
        change g (hor (moveBy x z 0)) * u p = g (hor (x 0)) * u p + ((r * u p : ℤ) : ℝ)
        rw [he,Int.cast_mul,add_mul]
      · rw [mulC]
        funext e
        simp [cen,L,raw,point,intPoint,wedge,hor]
        ring)
  refine ⟨fun x => f (fun _ => x), cf.comp (continuous_pi_iff.mpr fun _ => continuous_id),?_⟩
  have he : (fun x : Fin 1 → NilSpace m => f (fun _ => x 0)) = f :=
    funext fun x => congrArg f (funext fun i => by fin_cases i; rfl)
  exact (congrArg (fun g => degree ⟨0,g⟩ 0) he).trans (congrFun hf 0)

private theorem binConj {b : NilSpace m → NilSpace m → NilSpace m}
    {r s t : NilSpace m → NilSpace m} (cb : binOp b ∈ contOps (NilSpace m))
    (cr : Continuous r) (cs : Continuous s) (ct : Continuous t) :
    let h := binOp (fun x y => t (b (r x) (s y)))
    degree h 0 = (degree (funOp t) 0).comp ((degree (binOp b) 0).comp (degree (funOp r) 0)) ∧
    degree h 1 = (degree (funOp t) 0).comp ((degree (binOp b) 1).comp (degree (funOp s) 0)) := by
  have u (v : NilSpace m → NilSpace m) (cv : Continuous v) (i : Fin 2) :
      Records (fun x : Fin 2 → NilSpace m => v (x i)) (singleRow i (degree (funOp v) 0)) := by
    have H := recComp (degreeRec (g := funOp v) (cv.comp (continuous_apply 0)))
      (g := fun _ x => x i) (G := fun _ => singleRow i LinearMap.id)
      (fun _ => ⟨fun x => x i,⟨continuous_apply i,fun _ => rfl⟩,
        fun z => ⟨z i,by
          unfold evalRow
          rw [Finset.sum_eq_single i]
          · simp [singleRow]
          · intro j _ hj; simp [singleRow,hj]
          · simp,fun _ => rfl⟩⟩)
    convert H using 1
    funext j
    by_cases h : j = i <;> simp [chain,singleRow,h,funOp]
  let g : Fin 2 → DomainN m 1 → NilSpace m := ![fun x => r (x 0),fun x => s (x 1)]
  let G : Fin 2 → Row (Space m) 1 :=
    ![singleRow 0 (degree (funOp r) 0),singleRow 1 (degree (funOp s) 0)]
  have H := recComp (degreeRec cb) (g := g) (G := G) (by
    intro j; fin_cases j
    · exact u r cr 0
    · exact u s cs 1)
  have H' := recComp (degreeRec (g := funOp t) (ct.comp (continuous_apply 0)))
    (fun _ => H)
  have hct : Continuous (fun x : Fin 2 → NilSpace m => t (b (r (x 0)) (s (x 1)))) :=
    ct.comp ((show Continuous (binOp b).2 from cb).comp ((continuous_pi_iff (f := fun x i => g i x)).mpr (by
        intro i; fin_cases i
        · exact cr.comp (continuous_apply 0)
        · exact cs.comp (continuous_apply 1))))
  have e := degreeEq hct H'
  exact ⟨(congrFun e 0).trans (by simp [chain,Fin.sum_univ_two,G,singleRow]),
    (congrFun e 1).trans (by simp [chain,Fin.sum_univ_two,G,singleRow])⟩

private theorem outerCut (c u d : Coord m → ℤ) (j : Fin m × Bool) (p : Coord m)
    (hp : side j p) (hd : d p = 1) (x : Space m) :
    outer d u (cut j (outer c (Pi.single p 1) x)) = outer c u x := by
  change (∑ r, (d r : ℚ) * cut j (outer c (Pi.single p 1) x) r) • (fun r => (u r : ℚ)) = _
  rw [Finset.sum_eq_single p]
  · rw [hd,Int.cast_one,one_mul,cutIn _ _ _ hp]
    change ((∑ r, (c r : ℚ) * x r) * (((Pi.single p (1:ℤ) : Coord m → ℤ) p : ℤ) : ℚ)) • (fun r => (u r : ℚ)) = _
    rw [Pi.single_eq_same,Int.cast_one,mul_one]
    rfl
  · intro r _ hr
    by_cases h : side j r
    · rw [cutIn _ _ _ h]
      simp [outer,hr]
    · rw [cutOut _ _ _ h,mul_zero]
  · simp

private theorem nilMix (m : ℕ) (hm : 0 < m) : Nonempty (Mixers (nilAct m hm)) := by
  choose b cb hb hb' using (pairMaker (m := m))
  refine ⟨⟨b,cb,hb,hb',fun i => cutIdem _,fun i => cutIdem _,?_⟩⟩
  intro W hW
  obtain ⟨c,u,h⟩ := primitive W hW
  let i : Fin m := ⟨0,hm⟩
  let p : Coord m := some ⟨(i,true),⟨0,by simp [capacity,leftSize]⟩⟩
  let q : Coord m := some ⟨(i,false),⟨0,by
    change 0 < rightSize i
    unfold rightSize leftSize width
    omega⟩⟩
  let d (x : Coord m) : ℤ := if x = p ∨ x = q then 1 else 0
  obtain ⟨r,cr,hr⟩ := realizeOuter c (Pi.single p 1)
  obtain ⟨s,cs,hs⟩ := realizeOuter c (Pi.single q 1)
  obtain ⟨t,ct,ht⟩ := realizeOuter d u
  refine ⟨i,r,s,t,cr,cs,ct,?_⟩
  dsimp only
  intro v hv
  obtain ⟨hl,hq⟩ := binConj (b := b i) (cb i) cr cs ct
  rw [ht,hb,hr] at hl
  rw [ht,hb',hs] at hq
  change degree (binOp (fun x y => t (b i (r x) (s y)))) 0 v = v ∧
    degree (binOp (fun x y => t (b i (r x) (s y)))) 1 v = v
  constructor
  · rw [hl,LinearMap.comp_apply,LinearMap.comp_apply,
      outerCut c u d (i,true) p rfl (by simp [d])]
    exact h v hv
  · rw [hq,LinearMap.comp_apply,LinearMap.comp_apply,
      outerCut c u d (i,false) q rfl (by simp [d])]
    exact h v hv

private def axis (p : Coord m) (t : ℝ) : Cover m :=
  point (fun q => if q = p then t else 0) 0
private def vert (v : Edge m → ℝ) : Cover m := point 0 v

private theorem axisAdd (p : Coord m) (s t : ℝ) :
    axis p s * axis p t = axis p (s+t) := by
  apply pointExt
  · rw [mulH]
    funext q
    simp [axis,hor,raw,point]; split <;> simp
  · rw [mulC]
    funext e
    simp [axis,hor,cen,raw,point,wedge]
    split_ifs <;> ring

private theorem caAxis (p : Coord m) : Continuous (axis p) := by
  apply contPoint
  · apply continuous_pi_iff.mpr
    intro q
    change Continuous fun t : ℝ => if q = p then t else (0:ℝ)
    split <;> fun_prop
  · exact continuous_const

private noncomputable def arcN (m : ℕ) (t : I) : NilSpace m := pr (axis none (t.val/4))
private theorem arcCont (m : ℕ) : Continuous (arcN m) :=
  contPr.comp ((caAxis _).comp (by fun_prop))

private theorem retractN (m : ℕ) : ∃ p : NilSpace m → I, Continuous p ∧ ∀ t, p (arcN m t) = t := by
  have hi : Function.Injective (arcN m) := by
    intro s t h
    obtain ⟨z,hz⟩ := (qeq _ _).mp h
    have he := congrArg (fun x => hor x none) hz
    simp only [mulH,Pi.add_apply] at he
    simp [axis,hor,raw,point,intPoint] at he
    have hz0 : z.1 none = 0 := by
      have h1 : (-1:ℤ) < z.1 none := by
        exact_mod_cast (show (-1:ℝ) < z.1 none by linarith [s.property.2,t.property.1])
      have h2 : z.1 none < 1 := by
        exact_mod_cast (show (z.1 none:ℝ) < 1 by linarith [t.property.2,s.property.1])
      omega
    rw [hz0,Int.cast_zero] at he
    exact Subtype.ext (by linarith)
  obtain ⟨p,hp⟩ := (⟨fun x : I => x.val,continuous_subtype_val⟩ : C(I,ℝ)).exists_extension'
    ((arcCont m).isClosedEmbedding hi)
  refine ⟨projIcc 0 1 zero_le_one ∘ p,continuous_projIcc.comp p.continuous,fun t => ?_⟩
  have h : p (arcN m t) = t.val := congrFun hp t
  rw [Function.comp_apply,h,projIcc_val]

private abbrev JN (m : ℕ) := (Coord m × Bool) ⊕ Edge m
private def unitZ (e : Edge m) (s : ℝ) : Cover m := vert (fun d => if d = e then s else 0)

private noncomputable def changeN (p : NilSpace m → I) (j : JN m) (y : Cover m) : Cover m :=
  match j with
  | .inl (i,b) => axis i (if b then (p (pr y)).val / 8 else -(p (pr y)).val / 8)
  | .inr e => unitZ e (hor y none)

private theorem vertComm (x y : Cover m) (h : hor y = 0) : y*x = x*y := by
  apply pointExt
  · rw [mulH,mulH,add_comm]
  · rw [mulC,mulC,h]
    funext e
    simp [wedge,add_comm]

private theorem centralInt (v : Edge m → ℤ) : vert (fun e => (v e : ℝ)) = intPoint (0,v) := by
  apply pointExt <;> funext i <;> simp [vert,intPoint,hor,cen,point,raw]

private theorem changeLift (p : NilSpace m → I) (cp : Continuous p) (j : JN m) :
    ∃ b : NilSpace m → NilSpace m → NilSpace m, binOp b ∈ contOps (NilSpace m) ∧
      ∀ x y, b (pr x) (pr y) = pr (changeN p j y * x) := by
  have hc : Continuous (changeN p j) := by
    rcases j with ⟨i,b⟩|e
    · have h := cp.comp contPr
      cases b <;> apply (caAxis i).comp <;> simp <;> have h' := continuous_subtype_val.comp h <;> fun_prop
    · apply contPoint
      · exact continuous_const
      · apply continuous_pi_iff.mpr
        intro d
        change Continuous (fun y : Cover m => if d = e then hor y none else (0:ℝ))
        split
        · exact (continuous_apply _).comp ch
        · exact continuous_const
  obtain ⟨f,cf,he⟩ := liftDown (k := 1)
    (fun x => pr (changeN p j (x 1) * x 0))
    (contPr.comp ((hc.comp (continuous_apply 1)).mul (continuous_apply 0))) (by
      intro z x
      have hz : pr (moveBy x z 1) = pr (x 1) := ((qeq _ _).mpr ⟨z 1,rfl⟩).symm
      have h : pr (changeN p j (moveBy x z 1) * x 0) = pr (changeN p j (x 1) * x 0) := by
        rcases j with ⟨i,b⟩|e
        · simp only [changeN,hz]
        · let v (d : Edge m) : ℤ := if d = e then (z 1).1 none else 0
          have e1 : changeN p (.inr e) (moveBy x z 1) = changeN p (.inr e) (x 1) * intPoint (0,v) := by
            apply pointExt
            · rw [mulH]; ext; simp [changeN,unitZ,vert,hor,point,intPoint,raw]
            · rw [mulC]
              funext d
              change (if d = e then hor (x 1 * intPoint (z 1)) none else 0) = _
              rw [mulH]
              simp [changeN,unitZ,vert,hor,cen,point,intPoint,raw,wedge,v]
              split <;> simp
          rw [e1,mul_assoc,vertComm (x 0) (intPoint (0,v)) (by ext; simp [hor,raw,intPoint,point]),
            ← mul_assoc]
          exact ((qeq _ _).mpr ⟨(0,v),rfl⟩).symm
      refine Eq.trans ?_ h
      exact ((qeq _ _).mpr ⟨z 0,mul_assoc _ _ _ |>.symm⟩).symm)
  refine ⟨fun x y => f ![x,y],?_,fun x y => ?_⟩
  · change Continuous (fun x : Fin 2 → NilSpace m => f ![x 0,x 1])
    apply cf.comp
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  · have h := he ![x,y]
    exact (congrArg f (show ![pr x,pr y] = down ![x,y] by funext i; fin_cases i <;> rfl)).trans h.symm

private theorem axisZero (i : Coord m) : axis i 0 = 1 := by
  apply pointExt
  · change (fun q => if q = i then (0:ℝ) else 0) = 0
    ext; simp
  · rfl

private theorem unitZero (e : Edge m) : unitZ e 0 = 1 := by
  apply pointExt
  · rfl
  · change (fun q => if q = e then (0:ℝ) else 0) = 0
    ext; simp

private theorem downSurj : Function.Surjective (down (m := m) (k := k)) :=
  (show IsOpenQuotientMap (down (m := m) (k := k)) from
    IsOpenQuotientMap.piMap (fun _ => QuotientGroup.isOpenQuotientMap_mk)).surjective

private abbrev MovesN (m : ℕ) := JN m → NilSpace m → NilSpace m → NilSpace m

private structure Motion (p : NilSpace m → I) (b : MovesN m) : Prop where
  cp : Continuous p
  ret : ∀ t, p (arcN m t) = t
  cont : ∀ j, binOp (b j) ∈ contOps (NilSpace m)
  eq : ∀ j x y, b j (pr x) (pr y) = pr (changeN p j y * x)

private abbrev plusN (m : ℕ) : JN m := .inl (none,true)

private theorem moveDegree {p : NilSpace m → I} {b : MovesN m} (M : Motion p b) :
    degree (binOp (b (plusN m))) 0 = LinearMap.id := by
  let L (x : Inputs m 1) := changeN p (plusN m) (x 1) * x 0
  have hc : Continuous L := by
    have hp : Continuous (fun x : Inputs m 1 => p (pr (x 1))) :=
      M.cp.comp ((contPr (m := m)).comp (continuous_apply 1))
    exact ((caAxis none).comp ((continuous_subtype_val.comp hp).div_const 8)).mul (continuous_apply 0)
  have he : Records (binOp (b (plusN m))).2 (singleRow 0 LinearMap.id) := by
    refine ⟨L,⟨hc,fun x => (M.eq _ _ _).symm⟩,fun z => ⟨z 0,?_,?_⟩⟩
    · change ratH (z 0) = ∑ i : Fin 2, singleRow 0 LinearMap.id i (ratH (z i))
      simp [Fin.sum_univ_two,singleRow]
    · intro x
      have hz : pr (moveBy x z 1) = pr (x 1) := ((qeq _ _).mpr ⟨z 1,rfl⟩).symm
      unfold L plusN
      simp only [changeN,hz,if_true]
      exact (mul_assoc _ _ _).symm
  have hd := recUnique (degreeRec (M.cont (plusN m))) he
  exact (congrFun hd 0).trans (if_pos rfl)

private theorem motionIdle {p : NilSpace m → I} {b : MovesN m} (M : Motion p b)
    (j) (x) : b j x (arcN m 0) = x := by
  obtain ⟨y,rfl⟩ := surjPr x
  have hh : changeN p j (axis none ((0:I).val/4)) = 1 := by
    rcases j with ⟨i,h⟩|e
    · change axis i (if h then (p (arcN m 0)).val/8 else -(p (arcN m 0)).val/8) = 1
      simp [M.ret,axisZero]
    · change unitZ e _ = 1
      simp [axis,hor,raw,point,unitZero]
  rw [arcN,M.eq,hh,one_mul]

private theorem motionShift {p : NilSpace m → I} {b : MovesN m} (M : Motion p b)
    (x y : I) : b (plusN m) (arcN m (avg x 0)) (arcN m y) = arcN m (avg x y) := by
  change b _ (pr _) (pr _) = _
  rw [M.eq]
  change pr (axis none ((p (arcN m y)).val/8) * axis none ((avg x 0).val/4)) = _
  rw [M.ret,axisAdd]
  unfold arcN
  congr 2
  simp [avg]
  ring

variable {pN : NilSpace m → I} {bN : MovesN m} {fN : DomainN m k → NilSpace m}
private def Reach (b : MovesN m) (f : DomainN m k → NilSpace m) (L : Inputs m k → Cover m) :=
  ∃ g, Adjust b (arcN m) f g ∧ Lifts g L

private theorem positiveShift (M : Motion pN bN) (j : JN m) (K : ℝ → Cover m)
    (cK : Continuous K) (hK : ∀ r t, K r * K t = K (r+t)) (h0 : K 0 = 1)
    (ht : ∀ t : I, changeN pN j (axis none (t.val/4)) = K (t.val/8))
    {L : Inputs m k → Cover m} (hL : Reach bN fN L)
    (v : DomainN m k → ℝ) (cv : Continuous v) (hv : ∀ x, 0 ≤ v x) :
    Reach bN fN (fun x => K (v (down x)) * L x) := by
  have bound := (show C(DomainN m k,ℝ) from ⟨v,cv⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (8*‖(⟨v,cv⟩ : C(DomainN m k,ℝ))‖)
  have H (x) : 8*v x ≤ n := by
    have h := (⟨v,cv⟩ : C(DomainN m k,ℝ)).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    exact le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by norm_num)) hn.le
  clear hn bound
  induction n generalizing L v with
  | zero =>
    have he (x) : v x = 0 := by have := H x; norm_num at this; linarith [hv x]
    simpa only [he,h0,one_mul] using hL
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      let u (x) : I := ⟨8*v x,by constructor; exact mul_nonneg (by norm_num) (hv x); simpa using H x⟩
      obtain ⟨g,hg,cg,he⟩ := hL
      have cu : Continuous u := by unfold u; fun_prop
      refine ⟨_,hg.scalar j u cu,?_,?_⟩
      · have cd : Continuous (down (m := m) (k := k)) :=
          continuous_pi_iff.mpr fun i => contPr.comp (continuous_apply i)
        exact (cK.comp (cv.comp cd)).mul cg
      · intro x
        dsimp only
        rw [← he]
        unfold arcN
        rw [M.eq,ht]
        simp [u]
    · let w (x) := v x / 2
      have cw : Continuous w := cv.div_const _
      have hw (x) : 0 ≤ w x := div_nonneg (hv x) (by norm_num)
      have hw' (x) : 8*w x ≤ n := by
        have ht : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have := H x
        push_cast at this
        unfold w
        linarith
      have hr := ih (ih hL w cw hw hw') w cw hw hw'
      simpa only [← mul_assoc,hK,w,add_halves] using hr

private theorem horizontalStep (M : Motion pN bN) (i : Coord m)
    {L : Inputs m k → Cover m} (hL : Reach bN fN L)
    (v : DomainN m k → ℝ) (cv : Continuous v) :
    Reach bN fN (fun x => axis i (v (down x)) * L x) := by
  have H := positiveShift M (.inl (i,true)) (axis i) (caAxis i) (axisAdd i) (axisZero i)
    (fun t => by change axis i ((pN (arcN m t)).val/8) = _; rw [M.ret])
    hL (fun y => max (v y) 0) (cv.max continuous_const) (fun _ => le_max_right _ _)
  have H' := positiveShift M (.inl (i,false)) (fun t => axis i (-t))
    ((caAxis i).comp continuous_neg) (by intro r t; rw [axisAdd,neg_add])
    (by rw [neg_zero,axisZero]) (fun t => by
      change axis i (-(pN (arcN m t)).val/8) = _
      rw [M.ret,neg_div]) H (fun y => max (-v y) 0) (cv.neg.max continuous_const)
      (fun _ => le_max_right _ _)
  have e (a : ℝ) : -max (-a) 0 + max a 0 = a := by cases le_total 0 a <;> simp [*] <;> grind
  simpa only [← mul_assoc,axisAdd,e] using H'


private theorem zadd (e : Edge m) (r t : ℝ) : unitZ e r * unitZ e t = unitZ e (r+t) := by
  apply pointExt
  · rw [mulH]; exact zero_add _
  · rw [mulC]
    funext i
    simp [unitZ,vert,hor,cen,raw,point,wedge]
    split <;> simp

private theorem zcont (e : Edge m) : Continuous (unitZ e) := by
  apply contPoint
  · exact continuous_const
  · apply continuous_pi_iff.mpr
    intro i
    change Continuous fun t : ℝ => if i = e then t else 0
    split <;> fun_prop

private theorem unaryZ (M : Motion pN bN) (e : Edge m)
    {L : Inputs m k → Cover m} (hL : Reach bN fN L)
    (v : Inputs m k → ℝ) (cv : Continuous v) (i : Fin (k+1))
    (u : NilSpace m → NilSpace m) (cu : Continuous u)
    (hu : ∀ x, pr (axis none (v x)) = u (down x i)) :
    Reach bN fN (fun x => unitZ e (v x) * L x) := by
  obtain ⟨g,hg,cg,h⟩ := hL
  refine ⟨_,hg.coord (.inr e) i u cu,((zcont _).comp cv).mul cg,?_⟩
  intro x
  dsimp only
  rw [← h,← hu,M.eq]
  simp [changeN,axis,hor,raw,point]

private theorem periodicZ (M : Motion pN bN) (e : Edge m)
    {L : Inputs m k → Cover m} (hL : Reach bN fN L)
    (v : DomainN m k → ℝ) (cv : Continuous v) :
    Reach bN fN (fun x => unitZ e (v (down x)) * L x) := by
  let a := ‖(⟨v,cv⟩ : C(DomainN m k,ℝ))‖
  have H := unaryZ M e hL (fun _ => -a) continuous_const 0
    (fun _ => pr (axis none (-a))) continuous_const (fun _ => rfl)
  have E := positiveShift M (.inr e) (fun r => unitZ e (2*r))
    ((zcont _).comp (continuous_const.mul continuous_id)) (by intro r t; rw [zadd,mul_add])
    (by rw [mul_zero,unitZero]) (fun t => by
      simp [changeN,axis,hor,raw,point]; congr 1; ring) H
    (fun y => (v y + a)/2) ((cv.add continuous_const).div_const _) (fun y => by
      apply div_nonneg _ (by norm_num)
      have h : ‖v y‖ ≤ a := (⟨v,cv⟩ : C(DomainN m k,ℝ)).norm_coe_le_norm y
      rw [Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).1])
  simpa only [← mul_assoc,zadd,mul_div_cancel₀ _ (two_ne_zero' ℝ),add_neg_cancel_right] using E


private theorem centralStep (M : Motion pN bN) (e : Edge m)
    {L : Inputs m k → Cover m} (hL : Reach bN fN L)
    (v : Inputs m k → ℝ) (cv : Continuous v)
    (hv : ∀ z : Steps m k, ∃ a : ℤ, ∀ x, v (moveBy x z) = v x + a) :
    Reach bN fN (fun x => unitZ e (v x) * L x) := by
  classical
  suffices H : ∀ s : Finset (Fin (k+1)), (∀ z : Steps m k, (∀ i ∈ s, z i = 0) →
      ∀ x, v (moveBy x z) = v x) → Reach bN fN (fun x => unitZ e (v x) * L x) by
    apply H Finset.univ
    intro z hz x
    have h : moveBy x z = x := by
      funext i
      change x i * intPoint (z i) = _
      rw [hz i (Finset.mem_univ _)]
      have h0 : intPoint (0 : Raw m ℤ) = 1 := by
        apply pointExt <;> ext <;> simp [intPoint,raw,hor,cen,point] <;> rfl
      rw [h0,mul_one]
    rw [h]
  intro s
  induction s using Finset.induction_on generalizing L v with
  | empty =>
    intro hz
    obtain ⟨u,cu,hu⟩ := liftDown v cv (fun z => hz z (by simp))
    simp_rw [hu]
    exact periodicZ M e hL u cu
  | @insert i s hi ih =>
    intro hz
    let J (y : Cover m) : Inputs m k := fun j => if j = i then y else 1
    have cj : Continuous J := by
      apply continuous_pi_iff.mpr
      intro j
      unfold J
      split <;> fun_prop
    let r (x : Inputs m k) := v (J (x i))
    have cr : Continuous r := cv.comp (cj.comp (continuous_apply _))
    have h0 : intPoint (0 : Raw m ℤ) = 1 := by
      apply pointExt <;> ext <;> simp [intPoint,raw,hor,cen,point] <;> rfl
    have hj (w : Raw m ℤ) (y : Cover m) :
        J (y * intPoint w) = moveBy (J y) (Pi.single i w) := by
      funext j
      by_cases h : j = i <;> simp [J,moveBy,h,h0]
    obtain ⟨u,cu,hu⟩ := liftDown (m := m) (k := 0) (fun x => pr (axis (m := m) none (v (J (x 0)))))
      (contPr.comp ((caAxis _).comp (cv.comp (cj.comp (continuous_apply _))))) (by
        intro z x
        obtain ⟨a,ha⟩ := hv (Pi.single i (z 0))
        change pr (axis (m := m) none (v (J (x 0 * intPoint (z 0))))) = _
        rw [hj,ha,← axisAdd]
        symm
        apply (qeq _ _).mpr
        refine ⟨(fun j => if j = none then a else 0,0),?_⟩
        congr 1
        apply pointExt <;> ext <;> simp [axis,intPoint,hor,cen,point,raw] <;> split <;> simp)
    have hR := unaryZ M e hL r cr i (fun y => u (fun _ => y))
      (cu.comp (continuous_pi_iff.mpr fun _ => continuous_id)) (fun x => hu (fun _ => x i))
    have H := ih hR (fun x => v x - r x) (cv.sub cr) (by
      intro z
      obtain ⟨a,ha⟩ := hv z
      obtain ⟨b,hb⟩ := hv (Pi.single i (z i))
      refine ⟨a-b,fun x => ?_⟩
      change v (moveBy x z) - v (J (x i * intPoint (z i))) = _
      rw [ha,hj,hb,Int.cast_sub]
      unfold r
      ring) (by
      intro z h x
      obtain ⟨a,ha⟩ := hv (Pi.single i (z i))
      let w : Steps m k := fun j => if j = i then 0 else z j
      have hw : moveBy x z = moveBy (moveBy x (Pi.single i (z i))) w := by
        funext j
        by_cases t : j = i <;> simp [moveBy,w,t,h0]
      change v (moveBy x z) - v (J (x i * intPoint (z i))) = _
      rw [hj,ha,hw,hz w (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simp [w]
        · simp [w,h j hj]),ha]
      unfold r
      ring)
    simpa only [← mul_assoc,zadd,sub_add_cancel] using H

private theorem centralFinish (M : Motion pN bN) {g : DomainN m k → NilSpace m}
    {L R : Inputs m k → Cover m} (hL : Reach bN fN L) (hR : Lifts g R)
    (he : ∀ x, hor (L x) = hor (R x)) : Adjust bN (arcN m) fN g := by
  classical
  have hs (s : Finset (Edge m)) : ∃ P, Reach bN fN P ∧ (∀ x, hor (P x) = hor (R x)) ∧
      ∀ x i, i ∈ s → cen (P x) i = cen (R x) i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨L,hL,he,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨P,hP,h,c⟩ := ih
      let v (x) := cen (R x) i - cen (P x) i
      have cv : Continuous v := ((continuous_apply _).comp (cc.comp hR.1)).sub
        ((continuous_apply _).comp (cc.comp hP.choose_spec.2.1))
      have hv (z : Steps m k) : ∃ a : ℤ, ∀ x, v (moveBy x z) = v x + a := by
        obtain ⟨u,hu⟩ := periods hR z
        obtain ⟨w,hw⟩ := periods hP.choose_spec.2 z
        refine ⟨u.2 i - w.2 i,fun x => ?_⟩
        have he' := h (moveBy x z)
        rw [hw,hu,mulH,mulH,h] at he'
        have he'' := add_left_cancel he'
        unfold v
        rw [hu,hw,mulC,mulC,h,he'']
        simp only [Pi.add_apply,Int.cast_sub]
        change cen (R x) i + (u.2 i : ℝ) + _ - (cen (P x) i + (w.2 i : ℝ) + _) = _
        ring
      refine ⟨_,centralStep M i hP v cv hv,fun x => ?_,fun x j hj => ?_⟩
      · rw [mulH,h]
        exact zero_add _
      · rw [mulC]
        by_cases e : j = i
        · subst j
          simp [unitZ,vert,hor,cen,raw,point,wedge,v]
        · have hj' : j ∈ s := by simpa [e] using hj
          simp only [Pi.add_apply,c x j hj']
          simp [unitZ,vert,hor,cen,raw,point,wedge,e]
  obtain ⟨P,⟨u,hu,hP⟩,h,c⟩ := hs Finset.univ
  have eq : u = g := by
    funext y
    obtain ⟨x,rfl⟩ := downSurj y
    rw [← hP.2,← hR.2,show P x = R x from pointExt (h x) (funext fun i => c x i (Finset.mem_univ _))]
  exact eq ▸ hu

private theorem corrected {p : NilSpace m → I} {b : MovesN m} (M : Motion p b)
    {k} (f g : DomainN m k → NilSpace m) (cf : Continuous f) (cg : Continuous g)
    (he : degree ⟨k,f⟩ = degree ⟨k,g⟩) : Adjust b (arcN m) f g := by
  classical
  obtain ⟨L,hL,hz⟩ := degreeRec (g := ⟨k,f⟩) cf
  obtain ⟨R,hR,hy⟩ := degreeRec (g := ⟨k,g⟩) cg
  have hp (z : Steps m k) (x : Inputs m k) :
      hor (R (moveBy x z)) - hor (L (moveBy x z)) = hor (R x) - hor (L x) := by
    obtain ⟨u,hu,hU⟩ := hz z
    obtain ⟨v,hv,hV⟩ := hy z
    have h : ratH u = ratH v := by rw [hu,hv,he]
    have hh : hor (intPoint u) = hor (intPoint v) := by
      funext i
      have e : u.1 i = v.1 i := by exact_mod_cast (show (u.1 i : ℚ) = v.1 i from congrFun h i)
      change (u.1 i : ℝ) = v.1 i
      rw [e]
    rw [hU,hV,mulH,mulH,hh,add_sub_add_right_eq_sub]
  obtain ⟨v,cv,hv⟩ := liftDown (fun x => hor (R x) - hor (L x))
    ((ch.comp hR.1).sub (ch.comp hL.1)) hp
  have hs (s : Finset (Coord m)) : ∃ P, Reach b f P ∧ ∀ x i,
      hor (P x) i = hor (L x) i + if i ∈ s then v (down x) i else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨L,⟨f,.start,hL⟩,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨P,hP,h⟩ := ih
      refine ⟨_,horizontalStep M i hP (fun x => v x i) ((continuous_apply _).comp cv),?_⟩
      intro x j
      rw [mulH,Pi.add_apply,h]
      by_cases e : j = i
      · subst j
        simp [axis,hor,raw,point,hi,add_comm]
      · simp [axis,hor,raw,point,e]
  obtain ⟨P,hP,h⟩ := hs Finset.univ
  apply centralFinish M hP hR
  intro x
  funext i
  rw [h,← hv]
  simp

private theorem nilMoves (m : ℕ) (hm : 0 < m) : Nonempty (Moves (nilAct m hm)) := by
  classical
  obtain ⟨p,cp,hr⟩ := retractN m
  choose b cb hb using changeLift p cp
  have M : Motion p b := ⟨cp,hr,cb,hb⟩
  exact ⟨⟨JN m,inferInstance,b,cb,arcN m,p,arcCont _,cp,hr,motionIdle M,plusN m,
    motionShift M,moveDegree M,corrected M⟩⟩

end Coordinates

private theorem higherCase (n : ℕ) : Realizes (n+2) := by
  obtain ⟨M⟩ := nilMix (n+1) (Nat.succ_pos _)
  obtain ⟨T⟩ := nilMoves (n+1) (Nat.succ_pos _)
  obtain ⟨_,e,ce,ie⟩ := inCube (manifoldNil (n+1))
  exact ⟨NilSpace (n+1),inferInstance,manifoldNil _,inferInstance,modelSize M T e ce ie⟩

end Superposition

theorem OMA.solution : type_of% @OMA.S_mo_412407.main := by
  intro n
  match n with
  | 0 => exact Superposition.zeroCase
  | 1 => exact Superposition.oneCase
  | n + 2 => exact Superposition.higherCase n


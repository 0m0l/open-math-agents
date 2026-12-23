import OMAReductions.R_arxiv_2106_08674_R1
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/- The shell construction of Falgas-Ravry and Pfenninger, arXiv:2106.08674,
section 3. Use integer component labels in place of alternating binary labels.
A special vertex inherits the label of its unique inward neighbour, if any. -/
namespace Shells
open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
abbrev line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
abbrev V (n : ℕ) := (ℤ × ℤ) × (Fin n → Bool)
abbrev G (n : ℕ) : SimpleGraph (V n) := (line □ line) □ ⊤
variable {n : ℕ}

def r (x : V n) : ℕ := max x.1.1.natAbs x.1.2.natAbs
theorem near {x y : V n} (h : (G n).Adj x y) : r x ≤ r y + 1 := by
  simp only [G,boxProd_adj,line,fromRel_adj] at h
  unfold r
  rcases h with ⟨(⟨⟨_,a|a⟩,b⟩|⟨⟨_,a|a⟩,b⟩),_⟩|⟨_,b⟩
  all_goals rw [b];omega

theorem unique {x y z : V n} (h : (G n).Adj x y) (k : (G n).Adj x z)
    (a : r y < r x) (b : r z < r x) : y = z := by
  have axis {u : V n} (hu : (G n).Adj x u) (l : r u < r x) :
      u.2 = x.2 ∧ ((u.1.1 = x.1.1 + 1 ∨ x.1.1 = u.1.1 + 1) ∧ u.1.2 = x.1.2 ∨
        (u.1.2 = x.1.2 + 1 ∨ x.1.2 = u.1.2 + 1) ∧ u.1.1 = x.1.1) := by
    rcases hu with ⟨h,g⟩|⟨_,eq⟩
    · refine ⟨g.symm,?_⟩
      rcases h with ⟨h,j⟩|⟨h,j⟩
      · exact Or.inl ⟨h.2,j.symm⟩
      · exact Or.inr ⟨h.2,j.symm⟩
    · unfold r at l
      rw [eq] at l
      omega
  obtain ⟨e,hy⟩ := axis h a
  obtain ⟨f,hz⟩ := axis k b
  have small {i j k : ℤ} (hj : i = j+1 ∨ j = i+1) (hk : i = k+1 ∨ k = i+1)
      (sj : j.natAbs < i.natAbs) (sk : k.natAbs < i.natAbs) : j = k := by omega
  unfold r at a b
  rw [max_lt_iff] at a b
  refine Prod.ext ?_ (e.trans f.symm)
  rcases hy with ⟨d,g⟩|⟨d,g⟩ <;> rcases hz with ⟨l,m⟩|⟨l,m⟩
  · rw [g] at a
    have e1 : max x.1.1.natAbs x.1.2.natAbs = x.1.1.natAbs := max_eq_left (le_of_not_ge (fun h => by rw [max_eq_right h] at a; exact lt_irrefl _ a.2))
    rw [e1] at a b
    exact Prod.ext (small d.symm l.symm a.1 b.1) (g.trans m.symm)
  · rw [g] at a
    rw [m] at b
    exact ((max_lt_iff.mpr ⟨b.1,a.2⟩).false).elim
  · rw [g] at a
    rw [m] at b
    exact ((max_lt_iff.mpr ⟨a.1,b.2⟩).false).elim
  · rw [g] at a
    have e1 : max x.1.1.natAbs x.1.2.natAbs = x.1.2.natAbs := max_eq_right (le_of_not_ge (fun h => by rw [max_eq_left h] at a; exact lt_irrefl _ a.1))
    rw [e1] at a b
    exact Prod.ext (g.trans m.symm) (small d.symm l.symm a.2 b.2)

def gate (i j : ℕ) (u v : Bool) : Prop :=
  if i = j then
    if i%3 = 0 then True else if i%3 = 1 then u = v else u = true ∧ v = true
  else if i%3 = 0 then v = true else if i%3 = 1 then u = false ∨ v = false else u = true

def plain (i : ℕ) (u : Bool) : ℕ :=
  if i%3 = 0 ∨ (i%3 = 1 ∧ u = true) then i/3 else i/3+1

noncomputable def tag (ω : V n → Bool) (x : V n) : ℕ :=
  if h : r x % 3 = 2 ∧ ω x = false ∧ ∃ y, (G n).Adj x y ∧ r y < r x then
    plain (r h.2.2.choose) (ω h.2.2.choose) else plain (r x) (ω x)

theorem basic (ω : V n → Bool) (x : V n) (h : r x % 3 ≠ 2 ∨ ω x = true) :
    tag ω x = plain (r x) (ω x) := by
  unfold tag
  split
  · grind
  · rfl

theorem edge_tag {x y : V n} (ω : V n → Bool) (h : (G n).Adj x y) (l : r x ≤ r y)
    (k : gate (r x) (r y) (ω x) (ω y)) : tag ω x = tag ω y := by
  have u := near h.symm
  have a : r x % 3 ≠ 2 ∨ ω x = true := by unfold gate at k;split_ifs at k <;> grind
  rw [basic ω x a]
  by_cases b : r y % 3 ≠ 2 ∨ ω y = true
  · rw [basic ω y b]
    unfold gate at k
    unfold plain
    split_ifs at * <;> grind
  push Not at b
  have lt : r x < r y := by unfold gate at k;split_ifs at k <;> grind
  have g : r y % 3 = 2 ∧ ω y = false ∧ ∃ z, (G n).Adj y z ∧ r z < r y :=
    ⟨b.1,by simpa using b.2,x,h.symm,lt⟩
  rw [tag,dif_pos g]
  have e := unique h.symm g.2.2.choose_spec.1 lt g.2.2.choose_spec.2
  rw [← e]

theorem sorted (e : (G n).edgeSet) : ∃ x y : V n, e.val = s(x,y) ∧ r x ≤ r y ∧ (G n).Adj x y := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases le_total (r x) (r y) with l|l
    · exact ⟨x,y,rfl,l,he⟩
    · exact ⟨y,x,Sym2.eq_swap,l,((G n).mem_edgeSet.mp he).symm⟩

theorem law_indep {T : Type} {A : SimpleGraph T} (P : T → Measure Bool)
    [∀ x, IsProbabilityMeasure (P x)]
    (a b : A.edgeSet → T) (ends : ∀ e, e.val = s(a e,b e))
    (rule : A.edgeSet → Bool × Bool → Bool) :
    let F := fun (ω : T → Bool) e => rule e (ω (a e),ω (b e))
    Measurable F ∧ oneIndependent A ((Measure.infinitePi P).map F) := by
  intro F
  have mf : Measurable F := measurable_pi_lambda _ fun e =>
    (measurable_of_countable (rule e)).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  refine ⟨mf,?_⟩
  let M := fun (x : T) => MeasurableSpace.comap (fun ω : T → Bool => ω x) inferInstance
  let U := fun S : Set A.edgeSet => {x | ∃ e ∈ S, x ∈ (e : Sym2 T)}
  let R := fun (S : Set A.edgeSet) (ω : Configuration A) (e : S) => ω e.val
  have mr (S) : Measurable (R S) := measurable_pi_lambda _ fun e => measurable_pi_apply e.val
  have restr (S : Set A.edgeSet) :
      Measurable[⨆ i ∈ U S, M i] (R S ∘ F) := by
    have ev (i) (hi : i ∈ U S) : Measurable[⨆ j ∈ U S, M j] (fun ω : T → Bool => ω i) :=
      Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)
    let : MeasurableSpace (T → Bool) := ⨆ j ∈ U S, M j
    apply measurable_pi_lambda
    intro e
    exact (measurable_of_countable (rule e)).comp
      ((ev (a e) ⟨e,e.property,by rw [ends];simp⟩).prodMk
       (ev (b e) ⟨e,e.property,by rw [ends];simp⟩))
  have hi : iIndep M (Measure.infinitePi P) :=
    iIndepFun_infinitePi (X := fun _ x => x) (P := P) (fun _ => measurable_id)
  intro S T' sep
  have dj : Disjoint (U S) (U T') := by
    apply Set.disjoint_left.mpr
    rintro x ⟨e,h,hx⟩ ⟨f,g,hy⟩
    exact sep e h f g x hx hy
  have hi' := indep_iSup_of_disjoint
    (fun i => (measurable_pi_apply i).comap_le) hi dj
  have h : IndepFun (R S ∘ F) (R T' ∘ F) (Measure.infinitePi P) :=
    indep_of_indep_of_le hi' (restr S).comap_le (restr T').comap_le
  change IndepFun (R S) (R T') ((Measure.infinitePi P).map F)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C E mc me
  rw [Measure.map_apply mf (((mr S) mc).inter ((mr T') me)),
    Measure.map_apply mf ((mr S) mc),Measure.map_apply mf ((mr T') me)]
  exact h.measure_inter_preimage_eq_mul C E mc me

noncomputable def prob (i : ℕ) : unitInterval :=
  ⟨if i%3=1 then (3 - Real.sqrt 3)/2 else Real.sqrt 3-1,by
    have a : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have b : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    split <;> constructor <;> linarith⟩

noncomputable def weight (i : ℕ) (u : Bool) : ℝ :=
  if u then prob i else 1 - (prob i : ℝ)

noncomputable def law (x : V n) := bernoulliMeasure true false (prob (r x))
instance lawProb (x : V n) : IsProbabilityMeasure (law x) := by unfold law;infer_instance

theorem point (x : V n) (u : Bool) :
    (Measure.infinitePi law).real {ω | ω x = u} = weight (r x) u := by
  have h : (Measure.infinitePi law).real {ω | ω x = u} = (law x).real {u} := by
    conv => rhs; rw [← Measure.infinitePi_map_eval law x]
    rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_pi_apply x)
      (measurableSet_singleton u)]
    rfl
  rw [h,law,bernoulliMeasure_real_apply _ (measurableSet_singleton u)]
  cases u <;> simp [weight,unitInterval.toNNReal] <;> rfl

theorem pair (x y : V n) (ne : x ≠ y) (u v : Bool) :
    (Measure.infinitePi law).real {ω | ω x = u ∧ ω y = v} =
      weight (r x) u * weight (r y) v := by
  have h := (iIndepFun_infinitePi (X := fun _ x => x) (P := @law n)
    (fun _ => measurable_id)).indepFun ne
  have e := h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton u) (measurableSet_singleton v)
  rw [← point x u,← point y v]
  exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul

theorem gatecalc (x y : V n) (h : (G n).Adj x y) (l : r x ≤ r y) :
    4 - 2*Real.sqrt 3 ≤ (Measure.infinitePi law).real
      {ω | gate (r x) (r y) (ω x) (ω y)} := by
  let F := fun d : Bool × Bool =>
    if gate (r x) (r y) d.1 d.2 then {ω : V n → Bool | ω x = d.1 ∧ ω y = d.2} else ∅
  have eq : {ω : V n → Bool | gate (r x) (r y) (ω x) (ω y)} = ⋃ d, F d := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hw
      exact ⟨(ω x,ω y),by simp [F,show gate (r x) (r y) (ω x) (ω y) from hw]⟩
    · rintro ⟨d,hd⟩
      unfold F at hd
      split at hd
      next a =>
        change ω x = d.1 ∧ ω y = d.2 at hd
        simp [hd.1,hd.2,a]
      · exact hd.elim
  have dj : Pairwise (Function.onFun Disjoint F) := by
    intro a b ne
    apply Set.disjoint_left.mpr
    intro ω ha hb
    unfold F at ha hb
    split at ha <;> split at hb <;> simp only [mem_ofPred_eq,notMem_empty] at ha hb
    exact ne (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))
  have ms (d) : MeasurableSet (F d) := by
    unfold F
    split
    · exact ((show Measurable (fun ω : V n → Bool => ω x) from measurable_pi_apply _)
        (measurableSet_singleton d.1)).inter
        ((show Measurable (fun ω : V n → Bool => ω y) from measurable_pi_apply _)
        (measurableSet_singleton d.2))
    · exact MeasurableSet.empty
  have val (d) : (Measure.infinitePi law).real (F d) =
      if gate (r x) (r y) d.1 d.2 then weight (r x) d.1 * weight (r y) d.2 else 0 := by
    unfold F
    split
    · exact pair _ _ h.ne _ _
    · simp
  rw [eq,measureReal_iUnion_fintype dj ms]
  simp_rw [val]
  have z := near h.symm
  have a : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : 1.7 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have mod : r x % 3 = 0 ∨ r x % 3 = 1 ∨ r x % 3 = 2 := by omega
  by_cases e : r x = r y
  · rcases mod with m|m|m <;>
      simp [Fintype.sum_prod_type,gate,weight,prob,← e,m] <;> nlinarith
  · rcases mod with m|m|m
    · have h' : r y % 3 = 1 := by omega
      simp [Fintype.sum_prod_type,gate,weight,prob,e,m,h']
      nlinarith
    · have h' : r y % 3 = 2 := by omega
      simp [Fintype.sum_prod_type,gate,weight,prob,e,m,h']
      nlinarith
    · have h' : r y % 3 = 0 := by omega
      simp [Fintype.sum_prod_type,gate,weight,prob,e,m,h']
      nlinarith

theorem confined (ω : V n → Bool) (η : Configuration (G n))
    (ok : ∀ i j, (openGraph (G n) η).Adj i j → tag ω i = tag ω j) (v : V n) :
    {w | (openGraph (G n) η).Reachable v w}.Finite := by
  let B : ℤ := 3 * tag ω v + 3
  have within (w : V n) (hw : (openGraph (G n) η).Reachable v w) : tag ω v = tag ω w := by
    refine hw.elim ?_
    intro walk
    clear hw B
    induction walk with
    | nil => rfl
    | cons h _ ih => exact (ok _ _ h).trans ih
  apply (((finite_Icc (-B) B).prod (finite_Icc (-B) B)).prod
    (finite_univ : (Set.univ : Set (Fin n → Bool)).Finite)).subset
  intro w hw
  have h := within w hw
  have le : r w ≤ 3 * tag ω w + 3 := by
    unfold tag
    split
    next ht =>
      have l := near ht.2.2.choose_spec.1
      unfold plain
      split <;> omega
    · unfold plain
      split <;> omega
  rw [← h] at le
  unfold r at le
  simp only [Set.mem_prod,mem_Icc,Set.mem_univ,and_true,B]
  omega

theorem full (n : ℕ) (μ : Measure (Configuration (G n))) [IsProbabilityMeasure μ]
    (m : ∀ e : (G n).edgeSet, 1 ≤ (μ {ω | ω e = true}).toReal) :
    ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph (G n) ω).Reachable v w}.Infinite := by
  have ae : ∀ᵐ ω ∂μ, ∀ e, ω e = true := by
    rw [ae_all_iff]
    intro e
    have ms : MeasurableSet {ω : Configuration (G n) | ω e = true} :=
      (show Measurable (fun ω : Configuration (G n) => ω e) from measurable_pi_apply _)
        (measurableSet_singleton true)
    rw [ae_iff_measure_eq ms.nullMeasurableSet,measure_univ]
    apply le_antisymm prob_le_one
    exact (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal (m e))).trans
      (ENNReal.ofReal_toReal_le)
  filter_upwards [ae] with ω ho
  let z : ℕ → V n := fun i : ℕ => (((i:ℤ),0),fun _ : Fin n => false)
  have path (i : ℕ) : (openGraph (G n) ω).Reachable (z 0) (z i) := by
    induction i with
    | zero => exact Reachable.rfl
    | succ i ih =>
      have h : (G n).Adj (z i) (z (i+1)) := by simp [z,G,line]
      have a : (openGraph (G n) ω).Adj (z i) (z (i+1)) :=
        (fromEdgeSet_adj _).mpr ⟨⟨⟨_,h⟩,ho _,rfl⟩,h.ne⟩
      exact ih.trans a.reachable
  have inj : Function.Injective z := by intro i j h;simpa [z] using h
  exact ⟨z 0,(Set.infinite_range_of_injective inj).mono (by rintro _ ⟨i,rfl⟩;exact path i)⟩

theorem lower (n : ℕ) : 4 - 2*Real.sqrt 3 ≤ criticalProbability (G n) := by
  unfold criticalProbability
  refine le_csInf ⟨1,⟨by norm_num,le_rfl⟩,fun μ h _ => full n μ⟩ ?_
  intro p hp
  by_contra! h
  choose a b ends le adj using fun e : (G n).edgeSet => sorted e
  let rule := fun e (d : Bool × Bool) => decide (gate (r (a e)) (r (b e)) d.1 d.2)
  let F : (V n → Bool) → Configuration (G n) := fun ω e => rule e (ω (a e),ω (b e))
  obtain ⟨mf,ind⟩ := law_indep (@law n) a b ends rule
  let μ := Measure.infinitePi (@law n)
  have mp : IsProbabilityMeasure (μ.map F) := by
    constructor
    rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ,measure_univ]
  have marg (e : (G n).edgeSet) : p ≤ ((μ.map F) {ω | ω e = true}).toReal := by
    have ms : MeasurableSet {ω : Configuration (G n) | ω e = true} :=
      (show Measurable (fun ω : Configuration (G n) => ω e) from measurable_pi_apply _)
        (measurableSet_singleton true)
    rw [Measure.map_apply mf ms]
    simp only [preimage_ofPred_eq,rule,decide_eq_true_eq]
    exact h.le.trans (gatecalc _ _ (adj e) (le e))
  have ae := hp.2 (μ.map F) mp ind marg
  obtain ⟨ω,v,inf⟩ := (ae_of_ae_map mf.aemeasurable ae).exists
  apply inf
  apply confined ω
  intro i j hij
  obtain ⟨⟨e,he,eq⟩,_⟩ := (fromEdgeSet_adj _).mp hij
  have good := edge_tag ω (adj e) (le e) (of_decide_eq_true he)
  have same : s(a e,b e) = s(i,j) := (ends e).symm.trans eq
  rcases (Sym2.mk_eq_mk_iff (p := (a e,b e)) (q := (i,j))).mp same with g|g
  · have g1 : a e = i := congrArg Prod.fst g
    have g2 : b e = j := congrArg Prod.snd g
    rw [← g1,← g2]
    exact good
  · have g1 : a e = j := congrArg Prod.fst g
    have g2 : b e = i := congrArg Prod.snd g
    rw [← g1,← g2]
    exact good.symm
end Shells

theorem OMA.solution : OMA.R_arxiv_2106_08674_R1.H1 := by
  intro a ha
  exact Filter.Eventually.of_forall (fun n => ha.trans_le (Shells.lower n))

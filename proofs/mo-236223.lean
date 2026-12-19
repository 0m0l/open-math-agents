import OMAStatements.S_mo_236223

open Set Function Filter
open scoped BigOperators Topology

namespace OMA_Helpers

open OMA.S_mo_236223

noncomputable section

variable {X I : Type*} [TopologicalSpace X]

abbrev Δ (m : ℕ) := stdSimplex ℝ (Fin m)

def front {h k m : ℕ} (e : h + k = m) (j : Fin h) : Fin m :=
  ⟨j.val, by omega⟩

def back {h k m : ℕ} (e : h + k = m) (j : Fin k) : Fin m :=
  ⟨h + j.val, by omega⟩

lemma split_sum {h k m : ℕ} (e : h + k = m) (f : Fin m → ℝ) :
    (∑ j, f j) = (∑ j, f (front e j)) + ∑ j, f (back e j) := by
  subst m
  exact Fin.sum_univ_add f

def mass {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ j, v j

def normTail {k : ℕ} (v : Fin k → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hn : mass v ≠ 0) : Δ k :=
  ⟨fun j => v j / mass v, fun j => div_nonneg (hv j) (Finset.sum_nonneg fun j _ => hv j),
    by simp only [← Finset.sum_div]; exact div_self hn⟩

def tail {k : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ k, X)) (v : Fin k → ℝ)
    (hv : ∀ j, 0 ≤ v j) (i : I) : ℝ :=
  if hn : mass v = 0 then 0 else mass v * ρ i (s (normTail v hv hn))

lemma tail_bounds {k : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ k, X))
    (v : Fin k → ℝ) (hv : ∀ j, 0 ≤ v j) (i : I) :
    0 ≤ tail ρ s v hv i ∧ tail ρ s v hv i ≤ mass v := by
  have hm : 0 ≤ mass v := Finset.sum_nonneg fun j _ => hv j
  unfold tail
  split
  · exact ⟨le_rfl, hm⟩
  · exact ⟨mul_nonneg hm (ρ.nonneg _ _),
      mul_le_of_le_one_right hm (ρ.le_one _ _)⟩

lemma continuous_tail {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    (ρ : PartitionOfUnity I X) (s : C(Δ k, X)) (v : Z → Fin k → ℝ)
    (hv : ∀ z j, 0 ≤ v z j) (hc : ∀ j, Continuous fun z => v z j) (i : I) :
    Continuous fun z => tail ρ s (v z) (hv z) i := by
  have hm : Continuous fun z => mass (v z) := continuous_finsetSum _ fun j _ => hc j
  apply continuous_iff_continuousAt.2
  intro z
  by_cases hz : mass (v z) = 0
  · change Tendsto _ (𝓝 z) (𝓝 (tail ρ s (v z) (hv z) i))
    rw [tail, dif_pos hz]
    exact squeeze_zero (fun y => (tail_bounds ρ s (v y) (hv y) i).1)
      (fun y => (tail_bounds ρ s (v y) (hv y) i).2) (hz ▸ hm.continuousAt)
  · let W : Set Z := {y | mass (v y) ≠ 0}
    have hW : W ∈ 𝓝 z := hm.continuousAt.eventually_ne hz
    have hcW : Continuous (fun y : W => normTail (v y) (hv y) y.property) :=
      (continuous_pi fun j => ((hc j).comp continuous_subtype_val).div
        (hm.comp continuous_subtype_val) fun y => y.property).subtype_mk _
    have hOn : ContinuousOn (fun y => tail ρ s (v y) (hv y) i) W := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert (hm.comp continuous_subtype_val).mul
          ((ρ i).continuous.comp (s.continuous.comp hcW)) using 1
      funext y
      exact dif_neg y.property
    exact (hOn z hz).continuousAt hW

def head {h : ℕ} (t : Fin h → I) (u : Fin h → ℝ) (i : I) : ℝ := by
  classical
  exact ∑ j, if t j = i then u j else 0

-- The front coordinates weight the ordered vertices. The back coordinates
-- weight the image of the normalized back face under the partition map.
def joinWeights {h k m : ℕ} (e : h + k = m)
    (ρ : PartitionOfUnity I X) (t : Fin h → I) (s : C(Δ k, X))
    (z : Δ m) (i : I) : ℝ :=
  head t (fun j => z.val (front e j)) i +
    tail ρ s (fun j => z.val (back e j)) (fun _ => z.property.1 _) i

lemma join_data {h k m : ℕ} (e : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin h → I) (s : C(Δ k, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j)) :
    ∃ F : Finset I, ∀ z : Δ m, barycentric U (joinWeights e ρ t s z) ∧
      support (joinWeights e ρ t s z) ⊆ (F : Set I) := by
  classical
  let K := {i | (support (ρ i) ∩ range s).Nonempty}
  have hK : K.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact (isCompact_range s.continuous)
  let F := Finset.univ.image t ∪ hK.toFinset
  have htF (j : Fin h) : t j ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsF (y : Δ k) : ρ.finsupport (s y) ⊆ F := by
    intro i hi
    have hi' : s y ∈ support (ρ i) := by
      change i ∈ support (fun l => ρ l (s y))
      rw [← ρ.coe_finsupport]
      exact hi
    exact Finset.mem_union_right _ (hK.mem_toFinset.2 ⟨s y, hi', mem_range_self y⟩)
  refine ⟨F, fun z => ?_⟩
  let u := fun j => z.val (front e j)
  let v := fun j => z.val (back e j)
  have hv : ∀ j, 0 ≤ v j := fun j => z.property.1 _
  change barycentric U (fun i => head t u i + tail ρ s v hv i) ∧
    support (fun i => head t u i + tail ρ s v hv i) ⊆ (F : Set I)
  have head_zero (i : I) (hi : ∀ j, t j ≠ i) : head t u i = 0 := by
    simp [head, hi]
  have supportF : support (fun i => head t u i + tail ρ s v hv i) ⊆ (F : Set I) := by
    intro i hi
    by_contra hn
    have h₁ : ∀ j, t j ≠ i := fun j hj => hn (hj ▸ htF j)
    apply hi
    change head t u i + tail ρ s v hv i = 0
    rw [head_zero i h₁, zero_add]
    unfold tail
    split
    · rfl
    · rename_i hn'
      have hz : ρ i (s (normTail v hv hn')) = 0 := by
        by_contra hnz
        apply hn
        apply hsF (normTail v hv hn')
        have hmem : i ∈ support (fun l => ρ l (s (normTail v hv hn'))) := hnz
        rw [← ρ.coe_finsupport] at hmem
        exact hmem
      rw [hz, mul_zero]
  have hsum : ∑ i ∈ F, head t u i = ∑ j, u j := by
    unfold head
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eq_comm, htF j]
  have vsum : ∑ i ∈ F, tail ρ s v hv i = mass v := by
    by_cases hn : mass v = 0
    · simp [tail, hn]
    · simp only [tail, dif_neg hn, ← Finset.mul_sum]
      rw [ρ.sum_finsupport' (mem_univ _) (hsF _), mul_one]
  refine ⟨⟨fun i => add_nonneg ?_ (tail_bounds ρ s v hv i).1,
      ⟨F, supportF, ?_⟩, ?_⟩, supportF⟩
  · exact Finset.sum_nonneg fun j _ => by
      split
      · exact z.property.1 _
      · exact le_rfl
  · rw [Finset.sum_add_distrib, hsum, vsum]
    exact (split_sum e z.val).symm.trans z.property.2
  · by_cases hn : mass v = 0
    · obtain ⟨x, hx⟩ := hx
      refine ⟨x, fun i hi => ?_⟩
      by_cases ht : ∃ j, t j = i
      · obtain ⟨j, rfl⟩ := ht
        exact hx j
      · exact (hi (by simp [head_zero i (not_exists.mp ht), tail, hn])).elim
    · refine ⟨s (normTail v hv hn), fun i hi => ?_⟩
      by_cases ht : ∃ j, t j = i
      · obtain ⟨j, rfl⟩ := ht
        exact hs _ j
      · apply hρ i
        apply subset_closure
        intro hz
        exact hi (by simp [head_zero i (not_exists.mp ht), tail, hn, hz])

def join {h k m : ℕ} (e : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin h → I) (s : C(Δ k, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j)) :
    C(Δ m, Nerve U) := by
  let F := Classical.choose (join_data e ρ hρ t s hx hs)
  have hF := Classical.choose_spec (join_data e ρ hρ t s hx hs)
  refine ⟨fun z => chartInclusion U F ⟨_, hF z⟩,
    (chartContinuous U F).comp ((continuous_pi fun i => ?_).subtype_mk _)⟩
  apply Continuous.add
  · classical
    unfold head
    exact continuous_finsetSum _ fun j _ => by
      split
      · exact (continuous_apply _).comp continuous_subtype_val
      · exact continuous_const
  · exact continuous_tail ρ s _ _ (fun j => (continuous_apply _).comp continuous_subtype_val) i

@[local simp] lemma join_apply {h k m : ℕ} (e : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin h → I) (s : C(Δ k, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j))
    (z : Δ m) (i : I) :
    (join e ρ hρ t s hx hs z).val i = joinWeights e ρ t s z i := rfl

lemma succAbove_val' {m : ℕ} (j : Fin (m + 1)) (l : Fin m) :
    (j.succAbove l).val = if l.val < j.val then l.val else l.val + 1 := by
  by_cases hl : l.val < j.val
  · rw [if_pos hl, Fin.succAbove_of_castSucc_lt _ _ hl]
    rfl
  · rw [if_neg hl, Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt hl)]
    rfl

lemma face_coord {m : ℕ} (j : Fin (m + 1)) (z : Δ m) (i : Fin (m + 1)) :
    (stdSimplex.map j.succAbove z).val i = ∑ l, if j.succAbove l = i then z.val l else 0 := by
  classical
  have hm := congrFun (stdSimplex.map_coe j.succAbove z) i
  rw [FunOnFinite.linearMap_apply_apply] at hm
  exact hm.trans (Finset.sum_filter _ _)

lemma face_zero {m : ℕ} (j : Fin (m + 1)) (z : Δ m) :
    (stdSimplex.map j.succAbove z).val j = 0 := by
  rw [face_coord]
  simp [Fin.succAbove_ne]

lemma face_other {m : ℕ} (j : Fin (m + 1)) (z : Δ m) (l : Fin m) :
    (stdSimplex.map j.succAbove z).val (j.succAbove l) = z.val l := by
  rw [face_coord]
  simp

lemma front_front {h k m : ℕ} (e : h + 1 + k = m + 1) (e' : h + k = m)
    (j : Fin (h + 1)) (l : Fin h) :
    (front e j).succAbove (front e' l) = front e (j.succAbove l) := by
  apply Fin.ext
  rw [succAbove_val']
  change (if l.val < j.val then l.val else l.val + 1) = (j.succAbove l).val
  rw [succAbove_val']

lemma front_back {h k m : ℕ} (e : h + 1 + k = m + 1) (e' : h + k = m)
    (j : Fin (h + 1)) (l : Fin k) :
    (front e j).succAbove (back e' l) = back e l := by
  apply Fin.ext
  rw [succAbove_val']
  change (if h + l.val < j.val then h + l.val else h + l.val + 1) = h + 1 + l.val
  rw [if_neg (by omega)]
  omega

lemma back_front {h k m : ℕ} (e : h + (k + 1) = m + 1) (e' : h + k = m)
    (j : Fin (k + 1)) (l : Fin h) :
    (back e j).succAbove (front e' l) = front e l := by
  apply Fin.ext
  rw [succAbove_val']
  change (if l.val < h + j.val then l.val else l.val + 1) = l.val
  rw [if_pos (by omega)]

lemma back_back {h k m : ℕ} (e : h + (k + 1) = m + 1) (e' : h + k = m)
    (j : Fin (k + 1)) (l : Fin k) :
    (back e j).succAbove (back e' l) = back e (j.succAbove l) := by
  apply Fin.ext
  rw [succAbove_val']
  change (if h + l.val < h + j.val then h + l.val else h + l.val + 1) =
    h + (j.succAbove l).val
  rw [succAbove_val']
  split <;> split <;> omega

abbrev insertFace {k : ℕ} (j : Fin (k + 1)) : C(Δ k, Δ (k + 1)) :=
  ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩

lemma tail_congr {k : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ k, X))
    {v v' : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j) (hv' : ∀ j, 0 ≤ v' j)
    (e : v = v') (i : I) : tail ρ s v hv i = tail ρ s v' hv' i := by
  subst v'
  rfl

lemma tail_face {k : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ (k + 1), X))
    (j : Fin (k + 1)) (v : Fin (k + 1) → ℝ) (v' : Fin k → ℝ)
    (hv : ∀ l, 0 ≤ v l) (hv' : ∀ l, 0 ≤ v' l)
    (hj : v j = 0) (he : ∀ l, v (j.succAbove l) = v' l) (i : I) :
    tail ρ s v hv i = tail ρ (s.comp (insertFace j)) v' hv' i := by
  have hm : mass v = mass v' := by
    unfold mass
    rw [Fin.sum_univ_succAbove v j, hj, zero_add]
    exact Finset.sum_congr rfl fun l _ => he l
  by_cases hn : mass v = 0
  · simp [tail, hn, ← hm]
  · have hn' : mass v' ≠ 0 := hm ▸ hn
    have hh : normTail v hv hn = stdSimplex.map j.succAbove (normTail v' hv' hn') := by
      apply Subtype.ext
      funext l
      refine Fin.succAboveCases j ?_ (fun u => ?_) l
      · rw [face_zero]
        change v j / mass v = 0
        rw [hj, zero_div]
      · rw [face_other]
        change v (j.succAbove u) / mass v = v' u / mass v'
        rw [he, hm]
    simp only [tail, dif_neg hn', hm, hh]
    rfl

lemma join_front_face {h k m : ℕ} (e : h + 1 + k = m + 1) (e' : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin (h + 1) → I) (s : C(Δ k, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j))
    (j : Fin (h + 1)) :
    (join e ρ hρ t s hx hs).comp (insertFace (front e j)) =
      join e' ρ hρ (t ∘ j.succAbove) s
        (hx.imp fun _ hy l => hy (j.succAbove l)) (fun z l => hs z (j.succAbove l)) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext i
  simp only [ContinuousMap.comp_apply, join_apply, joinWeights]
  change head t (fun l => (stdSimplex.map (front e j).succAbove z).val (front e l)) i +
      tail ρ s (fun l => (stdSimplex.map (front e j).succAbove z).val (back e l)) _ i =
    head (t ∘ j.succAbove) (fun l => z.val (front e' l)) i +
      tail ρ s (fun l => z.val (back e' l)) _ i
  have ht := tail_congr ρ s (fun _ => (stdSimplex.map (front e j).succAbove z).property.1 _)
    (fun _ => z.property.1 _) (v := fun l => (stdSimplex.map (front e j).succAbove z).val (back e l))
    (v' := fun l => z.val (back e' l)) (by
      funext l
      rw [← front_back e e' j l, face_other]) i
  rw [ht]
  congr 1
  unfold head
  rw [Fin.sum_univ_succAbove _ j]
  have hz := face_zero (front e j) z
  simp only [hz, ite_self, zero_add, Function.comp_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← front_front e e' j l, face_other]

lemma join_back_face {h k m : ℕ} (e : h + (k + 1) = m + 1) (e' : h + k = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin h → I) (s : C(Δ (k + 1), X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j))
    (j : Fin (k + 1)) :
    (join e ρ hρ t s hx hs).comp (insertFace (back e j)) =
      join e' ρ hρ t (s.comp (insertFace j)) hx (fun z l => hs (insertFace j z) l) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext i
  simp only [ContinuousMap.comp_apply, join_apply, joinWeights]
  change head t (fun l => (stdSimplex.map (back e j).succAbove z).val (front e l)) i +
      tail ρ s (fun l => (stdSimplex.map (back e j).succAbove z).val (back e l)) _ i =
    head t (fun l => z.val (front e' l)) i +
      tail ρ (s.comp (insertFace j)) (fun l => z.val (back e' l)) _ i
  have hh : (fun l => (stdSimplex.map (back e j).succAbove z).val (front e l)) =
      fun l => z.val (front e' l) := by
    funext l
    rw [← back_front e e' j l, face_other]
  rw [hh]
  congr 1
  exact tail_face ρ s j _ _ _ _ (face_zero (back e j) z) (fun l => by
    rw [← back_back e e' j l, face_other]) i

lemma tail_simplex {m : ℕ} (ρ : PartitionOfUnity I X) (s : C(Δ m, X))
    (z : Δ m) (i : I) :
    tail ρ s z.val z.property.1 i = ρ i (s z) := by
  have hm : mass z.val = 1 := z.property.2
  have hn : mass z.val ≠ 0 := by rw [hm]; exact one_ne_zero
  have he : normTail z.val z.property.1 hn = z := by
    apply Subtype.ext
    funext j
    change z.val j / mass z.val = z.val j
    rw [hm, div_one]
  rw [tail, dif_neg hn, he, hm, one_mul]

lemma join_no_front {m : ℕ} (e : 0 + m = m)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : Fin 0 → I) (s : C(Δ m, X))
    (hx : ∃ x, ∀ j, x ∈ U (t j)) (hs : ∀ z j, s z ∈ U (t j)) :
    join e ρ hρ t s hx hs = (nerveMap U ρ hρ).comp s := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext i
  simp only [join_apply, joinWeights, head, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  have hv : (fun l => z.val (back e l)) = z.val := by
    funext l
    exact congrArg z.val (Fin.ext (Nat.zero_add _))
  exact (tail_congr ρ s _ _ hv i).trans (tail_simplex ρ s z i)

variable [LinearOrder I]

lemma join_no_back {p : ℕ} (e : p + 1 + 0 = p + 1)
    {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)
    (t : NerveSimplex U p) (s : C(Δ 0, X))
    (hx : ∃ x, ∀ j, x ∈ U (t.val j)) (hs : ∀ z j, s z ∈ U (t.val j)) :
    join e ρ hρ t.val s hx hs = characteristic U t := by
  classical
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext i
  simp only [join_apply, joinWeights]
  have hz : mass (fun l => z.val (back e l)) = 0 := by simp [mass]
  rw [tail, dif_pos hz, add_zero]
  change head t.val z.val i = faceWeights t.val z i
  by_cases hi : i ∈ range t.val
  · obtain ⟨j, rfl⟩ := hi
    rw [faceWeightsAt]
    simp [head, t.val.injective.eq_iff]
  · rw [faceWeights, dif_neg hi]
    unfold head
    exact Finset.sum_eq_zero fun j _ => if_neg (fun hj => hi ⟨j, hj⟩)

variable {U : I → Set X} (ρ : PartitionOfUnity I X) (hρ : ρ.IsSubordinate U)

def mixed {p q n : ℕ} (h : p + q + 1 = n) (t : Tuple I p) (x : intersection U t)
    (s : SimplexIn (intersection U t) q) : SingularSimplex (Nerve U) n :=
  join (h := p + 1) (k := q + 1) (m := n + 1) (by omega) ρ hρ t s.val
    ⟨x.val, x.property⟩ s.property

abbrev splitDegree {p q n : ℕ} (h : p + q = n) : p + 1 + (q + 1) = n + 2 := by omega

def leftSimplex {p q n : ℕ} (h : p + q = n) (t : Tuple I p) (x : intersection U t)
    (s : SimplexIn (intersection U t) q) (j : Fin (p + 1)) :
    SingularSimplex (Nerve U) n :=
  (mixed ρ hρ (by omega : p + q + 1 = n + 1) t x s).comp
    (simplexFace (front (splitDegree h) j))

def rightSimplex {p q n : ℕ} (h : p + q = n) (t : Tuple I p) (x : intersection U t)
    (s : SimplexIn (intersection U t) q) (j : Fin (q + 1)) :
    SingularSimplex (Nerve U) n :=
  (mixed ρ hρ (by omega : p + q + 1 = n + 1) t x s).comp
    (simplexFace (back (splitDegree h) j))

lemma left_succ {p q n : ℕ} (h : p + 1 + q = n) (t : Tuple I (p + 1))
    (x : intersection U t) (s : SimplexIn (intersection U t) q) (j : Fin (p + 2)) :
    leftSimplex ρ hρ h t x s j =
      mixed ρ hρ (by omega : p + q + 1 = n) (deleteVertex t j)
        ⟨x.val, intersectionSubset U t j x.property⟩ (enlarge (intersectionSubset U t j) s) := by
  exact join_front_face _ _ ρ hρ t s.val ⟨x.val, x.property⟩ s.property j

lemma right_succ {p q n : ℕ} (h : p + (q + 1) = n) (t : Tuple I p)
    (x : intersection U t) (s : SimplexIn (intersection U t) (q + 1)) (j : Fin (q + 2)) :
    rightSimplex ρ hρ h t x s j =
      mixed ρ hρ (by omega : p + q + 1 = n) t x (faceIn s j) := by
  exact join_back_face _ _ ρ hρ t s.val ⟨x.val, x.property⟩ s.property j

lemma left_zero {q : ℕ} (h : 0 + q = q) (t : Tuple I 0)
    (x : intersection U t) (s : SimplexIn (intersection U t) q) (j : Fin 1) :
    leftSimplex ρ hρ h t x s j = (nerveMap U ρ hρ).comp s.val := by
  let e : 0 + (q + 1) = q + 1 := Nat.zero_add _
  exact (join_front_face (splitDegree h) e ρ hρ t s.val ⟨x.val, x.property⟩
    s.property j).trans (join_no_front e ρ hρ _ _ _ _)

lemma right_zero {p : ℕ} (h : p + 0 = p) (t : Tuple I p)
    (x : intersection U t) (s : SimplexIn (intersection U t) 0) (j : Fin 1) :
    rightSimplex ρ hρ h t x s j = characteristic U ⟨t, ⟨x.val, x.property⟩⟩ := by
  let e : p + 1 + 0 = p + 1 := rfl
  exact (join_back_face (splitDegree h) e ρ hρ t s.val ⟨x.val, x.property⟩
    s.property j).trans (join_no_back e ρ hρ ⟨t, ⟨x.val, x.property⟩⟩ _ _ _)

def leftSum {p q n : ℕ} (a : Cochain (Nerve U) n) (h : p + q = n)
    (t : Tuple I p) (x : intersection U t) (s : SimplexIn (intersection U t) q) : ℝ :=
  ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.val * a (leftSimplex ρ hρ h t x s j)

def rightSum {p q n : ℕ} (a : Cochain (Nerve U) n) (h : p + q = n)
    (t : Tuple I p) (x : intersection U t) (s : SimplexIn (intersection U t) q) : ℝ :=
  ∑ j : Fin (q + 1), (-1 : ℝ) ^ j.val * a (rightSimplex ρ hρ h t x s j)

lemma sum_zero {p q n : ℕ} (a : Cochain (Nerve U) n) (ha : coboundary a = 0) (h : p + q = n)
    (t : Tuple I p) (x : intersection U t) (s : SimplexIn (intersection U t) q) :
    leftSum ρ hρ a h t x s + (-1 : ℝ) ^ (p + 1) * rightSum ρ hρ a h t x s = 0 := by
  let σ := mixed ρ hρ (by omega : p + q + 1 = n + 1) t x s
  have H := congrFun ha σ
  change (∑ j : Fin (n + 2), (-1 : ℝ) ^ j.val * a (σ.comp (simplexFace j))) = 0 at H
  rw [split_sum (splitDegree h)] at H
  simpa only [leftSum, rightSum, leftSimplex, rightSimplex, front, back, pow_add,
    Finset.mul_sum, mul_assoc, σ] using H

lemma tupleOpen (hOpen : ∀ i, IsOpen (U i)) {p : ℕ} (t : Tuple I p) :
    IsOpen (intersection U t) := by
  have he : intersection U t = ⋂ j, U (t j) := by
    ext x
    simp [intersection]
  rw [he]
  exact isOpen_iInter_of_finite fun j => hOpen (t j)

lemma germ_of_eq {V : Set X} {q : ℕ} (hV : IsOpen V) (x : V)
    {a b : CochainIn V q} (he : a = b) : germEq x a b :=
  ⟨V, hV, x.property, Subset.rfl, fun s => congrFun he (enlarge Subset.rfl s)⟩

-- The same cochain represents the germ at every point of an intersection.
def primitive (hOpen : ∀ i, IsOpen (U i)) {n : ℕ} (a : Cochain (Nerve U) n) :
    TotalPrimitive U n :=
  fun p _q h t =>
    ⟨fun x s => (-1 : ℝ) ^ p * a (mixed ρ hρ h t x s),
      fun x => ⟨intersection U t, tupleOpen hOpen t, x.property, Subset.rfl,
        fun y _ => germ_of_eq (tupleOpen hOpen t) y rfl⟩⟩

lemma horizontal_succ_eq (hOpen : ∀ i, IsOpen (U i)) {p q n : ℕ}
    (a : Cochain (Nerve U) n) (h : p + 1 + q = n) (t : Tuple I (p + 1))
    (x : intersection U t) (s : SimplexIn (intersection U t) q) :
    horizontal (primitive ρ hρ hOpen a) (p + 1) q h t x s =
      (-1 : ℝ) ^ p * leftSum ρ hρ a h t x s := by
  simp only [horizontal, primitive, leftSum, left_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma vertical_succ_eq (hOpen : ∀ i, IsOpen (U i)) {p q n : ℕ}
    (a : Cochain (Nerve U) n) (h : p + (q + 1) = n) (t : Tuple I p)
    (x : intersection U t) (s : SimplexIn (intersection U t) (q + 1)) :
    vertical (primitive ρ hρ hOpen a) p (q + 1) h t x s =
      (-1 : ℝ) ^ p * rightSum ρ hρ a h t x s := by
  simp only [vertical, primitive, rightSum, right_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma leftSum_zero {q : ℕ} (a : Cochain (Nerve U) q) (h : 0 + q = q) (t : Tuple I 0)
    (x : intersection U t) (s : SimplexIn (intersection U t) q) :
    leftSum ρ hρ a h t x s = a ((nerveMap U ρ hρ).comp s.val) := by
  simp [leftSum, left_zero]

lemma rightSum_zero {p : ℕ} (a : Cochain (Nerve U) p) (h : p + 0 = p) (t : Tuple I p)
    (x : intersection U t) (s : SimplexIn (intersection U t) 0) :
    rightSum ρ hρ a h t x s = a (characteristic U ⟨t, ⟨x.val, x.property⟩⟩) := by
  simp [rightSum, right_zero]

lemma sign_sq (p : ℕ) : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
  rw [← mul_pow]
  norm_num

lemma balance (p : ℕ) (l r : ℝ) (h : l + (-1 : ℝ) ^ (p + 1) * r = 0) :
    (-1 : ℝ) ^ p * l = r := by
  have hl : l = (-1 : ℝ) ^ p * r := by
    rw [pow_succ] at h
    linear_combination h
  rw [hl, ← mul_assoc, sign_sq, one_mul]

end
end OMA_Helpers

open OMA.S_mo_236223 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_236223.main := by
  intro X I _ _ hX U hOpen hCover ρ hρ n a ha
  refine ⟨primitive ρ hρ hOpen a, fun p q h t x => ?_⟩
  apply germ_of_eq (tupleOpen hOpen t) x
  funext s
  have H := balance p _ _ (sum_zero ρ hρ a ha h t x s)
  cases p with
  | zero =>
    cases q with
    | zero =>
      have hn : n = 0 := by omega
      cases hn
      simp only [leftSum_zero, rightSum_zero, pow_zero, one_mul] at H
      simp only [restrictionColumn, constantRow, horizontal, vertical, pow_zero, one_mul, add_zero]
      exact sub_eq_zero.mpr H
    | succ q =>
      have hn : n = q + 1 := by omega
      cases hn
      simp only [leftSum_zero, pow_zero, one_mul] at H
      rw [vertical_succ_eq]
      simp only [restrictionColumn, constantRow, horizontal, sub_zero, pow_zero, one_mul, zero_add]
      exact H
  | succ p =>
    rw [pow_succ] at H
    cases q with
    | zero =>
      have hn : n = p + 1 := by omega
      cases hn
      rw [rightSum_zero] at H
      rw [horizontal_succ_eq]
      simp only [restrictionColumn, constantRow, vertical, mul_zero, add_zero]
      linear_combination H
    | succ q =>
      rw [horizontal_succ_eq, vertical_succ_eq, ← mul_assoc, sign_sq, one_mul]
      simp only [restrictionColumn, constantRow, sub_zero]
      linear_combination H

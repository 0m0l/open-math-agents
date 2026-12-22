import OMAReductions.R_mo_171428_R1
import Mathlib

-- Reduction mo-171428.R1.H1.R1 of step mo-171428.R1.H1
-- Credit: @minimumnz

namespace OMA.R_mo_171428_R1_H1_R1


/-!
# Matching extraction for additive dimension growth

In the remaining set-theoretic case, reduce the growth question to fixed
length lists of signed generators. Different lists have disjoint supports
even after identifying opposite signs. Repetitions within a list are fine.

First minimize word length on a positive-dimensional piece, allowing an
offset chosen from any set of size below the continuum. Among choices
of this length minimize the cardinality of the offset set. Length zero is
impossible. Words meeting any given small set E of letters account for
only a dimension-zero part, since one such letter could be removed and
added to the offset. The new offset set still has size below continuum.

Now enumerate Borel hulls of dimension strictly below the dimension of
this piece. At each stage choose a point outside the current hull whose
word avoids every earlier letter and its negative. The selected family
retains the full dimension of the piece. This uses the Borel coding
argument from the parent reduction with a variable threshold.

The two remaining problems are the constant-offset matching test and a
thinning principle for the case of many offsets. The latter need only
treat offsets for which every smaller subfamily accounts for dimension
zero. Countably many offsets cannot exhibit this obstruction.
-/
open Set MeasureTheory Cardinal
open scoped Cardinal ENNReal NNReal Pointwise

theorem small_hull (δ : ℝ≥0∞) {s : Set ℝ} (hs : dimH s < δ) :
    ∃ B : Set ℝ, MeasurableSet B ∧ dimH B < δ ∧ s ⊆ B := by
  obtain ⟨t, ht, ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  let μ : Measure ℝ := Measure.hausdorffMeasure (t : ℝ)
  have hz : μ s = 0 := hausdorffMeasure_of_dimH_lt ht
  refine ⟨toMeasurable μ s, measurableSet_toMeasurable _ _, ?_, subset_toMeasurable _ _⟩
  apply lt_of_le_of_lt _ ht'
  apply dimH_le_of_hausdorffMeasure_ne_top
  change μ (toMeasurable μ s) ≠ ⊤
  rw [measure_toMeasurable, hz]
  exact ENNReal.zero_ne_top

theorem small_codes (δ : ℝ≥0∞) (pos : 0 < δ) :
    ∃ B : (𝔠 : Cardinal.{0}).ord.ToType → Set ℝ, (∀ i, dimH (B i) < δ) ∧
      ∀ s : Set ℝ, dimH s < δ → ∃ i, s ⊆ B i := by
  classical
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  let D := {s : Set ℝ | MeasurableSet s ∧ dimH s < δ}
  let _ : Nonempty D := ⟨⟨∅, MeasurableSet.empty, by simpa using pos⟩⟩
  have hcard : #D ≤ 𝔠 := by
    have hD : D ⊆ {s : Set ℝ | MeasurableSet s} := fun _ hs => hs.1
    refine (mk_le_mk_of_subset hD).trans ?_
    obtain ⟨b, hb, he⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
    change #{s : Set ℝ | @MeasurableSet ℝ _ s} ≤ 𝔠
    rw [he]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum (hb.le_aleph0.trans aleph0_le_continuum)
  obtain ⟨e⟩ := (Cardinal.le_def D I).mp (hcard.trans_eq (mk_ord_toType _).symm)
  let B (i : I) : D := Function.invFun e i
  refine ⟨fun i => (B i).1, fun i => (B i).2.2, ?_⟩
  intro s hs
  obtain ⟨t, htm, htd, hst⟩ := small_hull δ hs
  let d : D := ⟨t, htm, htd⟩
  have hd : B (e d) = d := Function.leftInverse_invFun e.injective d
  exact ⟨e d, by simpa only [hd] using hst⟩

lemma words {S : Set ℝ} {x : ℝ} (h : x ∈ AddSubgroup.closure S) :
    ∃ L : List ℝ, (∀ u ∈ L, u ∈ S ∪ -S) ∧ x = L.sum := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simp [hx]⟩
  | zero => exact ⟨[], by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    refine ⟨a++b,?_,by rw [List.sum_append]⟩
    intro u hu
    exact (List.mem_append.mp hu).elim (ha _) (hb _)
  | neg x memx hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨a.map Neg.neg,?_,?_⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rcases ha v hv with h|h
      · exact Or.inr (by simpa using h)
      · exact Or.inl h
    · clear ha memx
      induction a with
      | nil => simp
      | cons a l ih => simp [←ih,add_comm]

lemma earlier {ι : Type} (hi : #ι < 𝔠) (w : ι → List ℝ) :
    ∃ E : Set ℝ, #E < 𝔠 ∧ ∀ i u, u ∈ w i → u ∈ E ∧ -u ∈ E := by
  let f := fun p : ι × ℕ => ((w p.1)[p.2]?).getD 0
  let F := Subfield.closure (range f)
  refine ⟨F,?_,?_⟩
  · apply (Subfield.cardinalMk_closure_le_max _).trans_lt
    refine max_lt (mk_range_le.trans_lt ?_) aleph0_lt_continuum
    rw [mk_prod,mk_nat,lift_id,lift_id]
    exact mul_lt_of_lt aleph0_le_continuum hi aleph0_lt_continuum
  intro i u hu
  have h : u ∈ F := by
    apply Subfield.subset_closure
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hu
    exact ⟨(i,j),by simp [f,hj]⟩
  exact ⟨h,F.neg_mem h⟩


lemma minimal (small : ∀ s : Set ℝ, #s < 𝔠 → dimH s = 0)
    {S A : Set ℝ} (ha : A ⊆ AddSubgroup.closure S) (pos : 0 < dimH A) :
    ∃ (k : ℕ) (D B : Set ℝ) (w : ℝ → List ℝ) (d : ℝ → ℝ),
      0 < k ∧ #D < 𝔠 ∧ B ⊆ A ∧ 0 < dimH B ∧
      (∀ x ∈ B, d x ∈ D ∧ (w x).length = k ∧ (∀ u ∈ w x, u ∈ S ∪ -S) ∧ x = d x + (w x).sum) ∧
      (∀ E : Set ℝ, #E < #D → dimH {x ∈ B | d x ∈ E} = 0) ∧
      ∀ E : Set ℝ, #E < 𝔠 → dimH {x ∈ B | ∃ u ∈ w x, u ∈ E} = 0 := by
  classical
  let slice := fun (k : ℕ) (D : Set ℝ) =>
    {x ∈ A | ∃ (l : List ℝ) (d : ℝ), d ∈ D ∧ l.length = k ∧
      (∀ u ∈ l, u ∈ S ∪ -S) ∧ x = d + l.sum}
  let P := fun k => ∃ D : Set ℝ, #D < 𝔠 ∧ 0 < dimH (slice k D)
  have any : ∃ k, P k := by
    by_contra h
    have cover : A ⊆ ⋃ k, slice k {0} := by
      intro x hx
      obtain ⟨l,hl,eq⟩ := words (ha hx)
      exact mem_iUnion.mpr ⟨l.length,hx,l,0,rfl,rfl,hl,by simpa⟩
    apply pos.not_ge
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun k => le_of_not_gt fun v => h ⟨k,{0},?_,v⟩
    rw [mk_singleton]
    exact one_lt_aleph0.trans aleph0_lt_continuum
  let k := Nat.find any
  let sizes := {m : Cardinal.{0} | ∃ D : Set ℝ, #D=m ∧ #D < 𝔠 ∧ 0 < dimH (slice k D)}
  have someSize : sizes.Nonempty := by
    obtain ⟨D,hd,hp⟩ := Nat.find_spec any
    exact ⟨#D,D,rfl,hd,hp⟩
  obtain ⟨m,hm,least⟩ := wellFounded_lt.has_min sizes someSize
  obtain ⟨D,deq,hd,hp⟩ := hm
  let B := slice k D
  change 0 < dimH B at hp
  have rep : ∀ x ∈ B, ∃ (l : List ℝ) (d : ℝ), d ∈ D ∧ l.length=k ∧
      (∀ u ∈ l, u ∈ S ∪ -S) ∧ x = d + l.sum := fun _ hx => hx.2
  choose! w d spec using rep
  have hk : 0 < k := by
    by_contra! hk
    have sub : B ⊆ D := by
      intro x hx
      obtain ⟨de,len,_,e⟩ := spec x hx
      rw [List.length_eq_zero_iff.mp (by omega : (w x).length = 0),List.sum_nil,add_zero] at e
      exact e.symm ▸ de
    exact hp.not_ge ((dimH_mono sub).trans_eq (small D hd))
  refine ⟨k,D,B,w,d,hk,hd,fun _ hx => hx.1,hp,spec,?_,?_⟩
  · intro E he
    apply nonpos_iff_eq_zero.mp
    have sub : {x ∈ B | d x ∈ E} ⊆ slice k E := by
      rintro x ⟨hx,h⟩
      exact ⟨hx.1,w x,d x,h,(spec x hx).2⟩
    refine (dimH_mono sub).trans (le_of_not_gt fun h => ?_)
    exact least #E ⟨E,rfl,he.trans hd,h⟩ (he.trans_eq deq)
  intro E he
  apply nonpos_iff_eq_zero.mp
  have sub : {x ∈ B | ∃ u ∈ w x, u ∈ E} ⊆ slice (k-1) (D+E) := by
    rintro x ⟨hx,u,hu,eu⟩
    obtain ⟨de,len,mem,e⟩ := spec x hx
    refine ⟨hx.1,(w x).erase u,d x + u,⟨_,de,_,eu,rfl⟩,?_,?_,?_⟩
    · rw [List.length_erase_of_mem hu,len]
    · exact fun a h => mem a (List.mem_of_mem_erase h)
    · rw [add_assoc,List.sum_erase hu,e.symm]
  refine (dimH_mono sub).trans (le_of_not_gt fun p => ?_)
  exact Nat.find_min any (by change k-1 < k;omega)
    ⟨D+E,mk_add_le.trans_lt (mul_lt_of_lt aleph0_le_continuum hd he),p⟩


lemma thin (B : Set ℝ) (w : ℝ → List ℝ) (pos : 0 < dimH B)
    (miss : ∀ E : Set ℝ, #E < 𝔠 → dimH {x ∈ B | ∃ u ∈ w x, u ∈ E} = 0) :
    ∃ C ⊆ B, dimH C = dimH B ∧
      C.Pairwise (fun x y => ∀ a ∈ w x, ∀ b ∈ w y, a ≠ b ∧ a ≠ -b) := by
  classical
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have init (i : I) : #(Iio i) < 𝔠 := by
    simpa [I] using mk_Iio_lt i (by simp [I])
  obtain ⟨U,dim,cover⟩ := small_codes (dimH B) pos
  have nextPoint (i : I) (v : ∀ k, k < i → ℝ) : ∃ x ∈ B, x ∉ U i ∧
      ∀ j (lt : j < i), ∀ a ∈ w x, ∀ b ∈ w (v j lt), a ≠ b ∧ a ≠ -b := by
    obtain ⟨E,hE,he⟩ := earlier (init i) (fun j : Iio i => w (v j j.2))
    let bad := {x ∈ B | ∃ u ∈ w x, u ∈ E}
    have l : dimH (U i ∪ bad) < dimH B := by
      rw [dimH_union,show dimH bad = 0 from miss E hE]
      exact max_lt (dim i) pos
    obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ B ⊆ U i ∪ bad from fun sub => l.not_ge (dimH_mono sub))
    refine ⟨x,hx,fun hi => out (Or.inl hi),?_⟩
    intro j lt a ha b hb
    have h : a ∉ E := fun e => out (Or.inr ⟨hx,a,ha,e⟩)
    have t := he ⟨j,lt⟩ b hb
    exact ⟨fun e => h (e.symm ▸ t.1),fun e => h (e.symm ▸ t.2)⟩
  let step := fun i v => (nextPoint i v).choose
  let p : I → ℝ := wellFounded_lt.fix step
  have spec (i : I) : p i ∈ B ∧ p i ∉ U i ∧
      ∀ j < i, ∀ a ∈ w (p i), ∀ b ∈ w (p j), a ≠ b ∧ a ≠ -b := by
    have hi : p i = step i (fun j _ => p j) := wellFounded_lt.fix_eq step i
    have hs := (nextPoint i (fun j _ => p j)).choose_spec
    rw [hi]
    exact hs
  have sub : range p ⊆ B := range_subset_iff.mpr fun i => (spec i).1
  refine ⟨range p,sub,le_antisymm (dimH_mono sub) (le_of_not_gt ?_),?_⟩
  · intro low
    obtain ⟨i,h⟩ := cover _ low
    exact (spec i).2.1 (h (mem_range_self i))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne a ha b hb
    rcases lt_trichotomy i j with lt|eq|gt
    · obtain ⟨e,f⟩ := (spec j).2.2 i lt b hb a ha
      exact ⟨Ne.symm e,fun h => f (by rw [h,neg_neg])⟩
    · exact (ne (congrArg p eq)).elim
    · exact (spec i).2.2 j gt a ha b hb

lemma grows {C A : Set ℝ} (sub : C ⊆ A) (t : ℝ≥0∞)
    (h : ∃ n : ℕ, t < dimH (n • (C ∪ -C))) : ∃ n : ℕ, t < dimH (n • (A ∪ -A)) := by
  obtain ⟨n,hn⟩ := h
  have sm : C ∪ -C ⊆ A ∪ -A := union_subset_union sub (neg_subset_neg.mpr sub)
  refine ⟨n,hn.trans_le (dimH_mono ?_)⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,ih hx,_,sm hy,rfl⟩


/-- Construct generators for the matching test with one common offset. -/
def H1 : Prop :=
  (∀ s : Set ℝ, #s < 𝔠 → dimH s = 0) →
  ∀ (ι : Type) (C : ι → Set ℝ), #ι < 𝔠 → (∀ i, dimH (C i) < 1) → (⋃ i, C i) = Set.univ →
  ∃ S : Set ℝ, 0 < dimH S ∧
    ∀ (A : Set ℝ) (k : ℕ) (w : ℝ → List ℝ), Bornology.IsBounded A →
    A ⊆ AddSubgroup.closure S → 0 < dimH A → 0 < k →
    (∀ x ∈ A, (w x).length = k ∧ ∀ a ∈ w x, a ∈ S ∪ -S) →
    A.Pairwise (fun x y => ∀ a ∈ w x, ∀ b ∈ w y, a ≠ b ∧ a ≠ -b) →
    ∀ d : ℝ, (∀ x ∈ A, x = d + (w x).sum) →
    ∀ t : ℝ≥0∞, t < 1 → ∃ n : ℕ, t < dimH (n • (A ∪ -A))

/-- Thin a set passing the first test so that it also handles
uncountably many offsets with all smaller slices of dimension zero. -/
def H2 : Prop :=
  (∀ s : Set ℝ, #s < 𝔠 → dimH s = 0) →
  ∀ (ι : Type) (C : ι → Set ℝ), #ι < 𝔠 → (∀ i, dimH (C i) < 1) → (⋃ i, C i) = Set.univ →
  ∀ S : Set ℝ, 0 < dimH S →
    (∀ (A : Set ℝ) (k : ℕ) (w : ℝ → List ℝ), Bornology.IsBounded A →
    A ⊆ AddSubgroup.closure S → 0 < dimH A → 0 < k →
    (∀ x ∈ A, (w x).length = k ∧ ∀ a ∈ w x, a ∈ S ∪ -S) →
    A.Pairwise (fun x y => ∀ a ∈ w x, ∀ b ∈ w y, a ≠ b ∧ a ≠ -b) →
    ∀ d : ℝ, (∀ x ∈ A, x = d + (w x).sum) →
    ∀ t : ℝ≥0∞, t < 1 → ∃ n : ℕ, t < dimH (n • (A ∪ -A))) →
  ∃ T ⊆ S, 0 < dimH T ∧
    ∀ (A : Set ℝ) (k : ℕ) (w : ℝ → List ℝ), Bornology.IsBounded A →
    A ⊆ AddSubgroup.closure T → 0 < dimH A → 0 < k →
    (∀ x ∈ A, (w x).length = k ∧ ∀ a ∈ w x, a ∈ T ∪ -T) →
    A.Pairwise (fun x y => ∀ a ∈ w x, ∀ b ∈ w y, a ≠ b ∧ a ≠ -b) →
    ∀ (D : Set ℝ) (d : ℝ → ℝ), ¬ D.Countable → #D < 𝔠 →
      (∀ x ∈ A, d x ∈ D ∧ x = d x + (w x).sum) →
      (∀ E : Set ℝ, #E < #D → dimH {x ∈ A | d x ∈ E} = 0) →
      ∀ t : ℝ≥0∞, t < 1 → ∃ n : ℕ, t < dimH (n • (A ∪ -A))

theorem main : H1 → H2 → OMA.R_mo_171428_R1.H1 := by
  classical
  intro single diffuse small ι V card low cov
  obtain ⟨S,pos,first⟩ := single small ι V card low cov
  obtain ⟨T,ts,tp,second⟩ := diffuse small ι V card low cov S pos first
  refine ⟨T,tp,?_⟩
  intro A bnd sub hp t ht
  obtain ⟨k,D,B,w,d,hk,hd,ba,bp,rep,little,avoid⟩ := minimal small sub hp
  obtain ⟨C,cb,eq,dis⟩ := thin B w bp avoid
  have cp : 0 < dimH C := eq.symm ▸ bp
  have ca := cb.trans ba
  have shape (x : ℝ) (hx : x ∈ C) :
      (w x).length = k ∧ ∀ a ∈ w x, a ∈ T ∪ -T :=
    ⟨(rep x (cb hx)).2.1,(rep x (cb hx)).2.2.1⟩
  by_cases h : D.Countable
  · have posSlice : ∃ u : D, 0 < dimH {x ∈ C | d x = u.val} := by
      let _ : Countable D := countable_coe_iff.mpr h
      by_contra! neg
      have cover : C ⊆ ⋃ u : D, {x ∈ C | d x = u.val} := by
        intro x hx
        exact mem_iUnion.mpr ⟨⟨d x,(rep x (cb hx)).1⟩,hx,rfl⟩
      apply cp.not_ge
      refine (dimH_mono cover).trans ?_
      rw [dimH_iUnion]
      exact iSup_le neg
    obtain ⟨u,up⟩ := posSlice
    let F := {x ∈ C | d x = u.val}
    have fc : F ⊆ C := fun _ hx => hx.1
    have fa := fc.trans ca
    apply grows fa t
    apply first F k w (bnd.subset fa) ((fa.trans sub).trans (AddSubgroup.closure_mono ts)) up hk
      _ (dis.mono fc) u.val _ t ht
    · intro x hx
      obtain ⟨len,mem⟩ := shape x (fc hx)
      exact ⟨len,fun a ha => union_subset_union ts (neg_subset_neg.mpr ts) (mem a ha)⟩
    · intro x hx
      rw [← hx.2]
      exact (rep x (cb (fc hx))).2.2.2
  apply grows ca t
  refine second C k w (bnd.subset ca) (ca.trans sub) cp hk shape dis D d h hd ?_ ?_ t ht
  · intro x hx
    exact ⟨(rep x (cb hx)).1,(rep x (cb hx)).2.2.2⟩
  · intro E he
    apply nonpos_iff_eq_zero.mp
    exact (dimH_mono (show {x ∈ C | d x ∈ E} ⊆ {x ∈ B | d x ∈ E} from
      fun _ hx => ⟨cb hx.1,hx.2⟩)).trans_eq (little E he)

end OMA.R_mo_171428_R1_H1_R1

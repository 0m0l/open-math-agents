import OMAStatements.S_arxiv_2601_00291

/-!
# Resampling the six contacts with two adjacent targets

Remove the two targets and explore the origin component. A contact is a bond
from this component to either target. Suppress just these contacts in the
original configuration. On the event D that the two targets are now
separate, each can be reached precisely when at least one of its contacts
is open. The contact sets and D do not depend on the states of the contacts.

The lemma difference gives the exact difference in connection probabilities
as the sum of three threshold biases on D with weights p, p(1-p), p(1-p)^2.
The three hypotheses ask for each of those biases to be nonnegative.
They are sufficient. No componentwise necessity is asserted.
-/

open OMA.S_arxiv_2601_00291 MeasureTheory ProbabilityTheory Relation
open scoped ENNReal

namespace OMA.R_arxiv_2601_00291_R2
open Classical
noncomputable section

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} {C : ι → Ω → Bool}

/-- If an event uses only coordinates off a finite set S, imposing a closure
of all bonds of S costs exactly the expected power of the vacancy probability. -/
lemma off_mass (hp : 0 ≤ p) (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun C μ) (hc : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (S : Finset ι) (D : Set Ω)
    (hD : MeasurableSet[⨆ i ∈ (↑S : Set ι)ᶜ, MeasurableSpace.comap (C i) inferInstance] D) :
    μ.real (D ∩ {ω | ∃ i ∈ S, C i ω = true}) = μ.real D * (1 - (1-p)^S.card) := by
  let m := fun i => MeasurableSpace.comap (C i) inferInstance
  let B := ⋂ i ∈ S, (C i) ⁻¹' {false}
  have hm : ∀ i, m i ≤ mΩ := fun i => (hC i).comap_le
  have hb : MeasurableSet[⨆ i ∈ (↑S : Set ι), m i] B := by
    refine S.measurableSet_biInter fun i hi => ?_
    have h : Measurable[⨆ j ∈ (↑S : Set ι), m j] (C i) :=
      Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)
    exact h (measurableSet_singleton false)
  have he : MeasurableSet (D ∩ B) := by
    have hl (T : Set ι) : (⨆ i ∈ T, m i) ≤ mΩ := iSup₂_le fun i _ => hm i
    exact (hl _ D hD).inter (hl _ B hb)
  have hi : iIndep m μ := (iIndepFun_iff_iIndep _ C μ).mp hind
  have ind := indep_iSup_of_disjoint hm hi (disjoint_compl_left (a := (↑S : Set ι)))
  have hdb := (Indep_iff _ _ μ).mp ind D B hD hb
  have hfalse (i : ι) : (μ ((C i) ⁻¹' {false})).toReal = 1-p := by
    have h : (C i) ⁻¹' {false} = {ω | C i ω = true}ᶜ := by
      ext ω
      cases h' : C i ω <;> simp [h']
    rw [h, ← measureReal_def, measureReal_compl (show MeasurableSet {ω | C i ω = true} from hC i (measurableSet_singleton true)),
      measureReal_def, measure_univ, ENNReal.toReal_one, measureReal_def, hc, ENNReal.toReal_ofReal hp]
  have hB : (μ B).toReal = (1-p)^S.card := by
    unfold B
    rw [hind.measure_inter_preimage_eq_mul S (sets := fun _ => {false})
      (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod]
    simp only [hfalse, Finset.prod_const]
  have hh : D ∩ {ω | ∃ i ∈ S, C i ω = true} = D \ (D ∩ B) := by
    ext ω
    simp [B]
  rw [hh, measureReal_sdiff Set.inter_subset_left he, measureReal_def, measureReal_def,
    hdb, ENNReal.toReal_mul, hB]
  ring

lemma split_mass [DecidableEq ι] (Z : Ω → Finset ι) (T : Finset ι)
    (hZ : ∀ ω, Z ω ⊆ T) (E : Set Ω)
    (hm : ∀ S ∈ T.powerset, MeasurableSet ({ω | Z ω = S} ∩ E)) :
    μ.real E = ∑ S ∈ T.powerset, μ.real ({ω | Z ω = S} ∩ E) := by
  let F := fun S => {ω | Z ω = S} ∩ E
  have hun : (⋃ S ∈ T.powerset, F S) = E := by
    ext ω
    simp only [F, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_,_,_,h⟩ => h, fun h => ⟨Z ω,Finset.mem_powerset.mpr (hZ ω),rfl,h⟩⟩
  have hd : (↑T.powerset : Set (Finset ι)).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj =>
      hij ((show Z ω = i from hi.1).symm.trans hj.1)
  have h := measureReal_biUnion_finset (μ := μ) hd hm
  rw [hun] at h
  exact h

lemma hit_expansion [DecidableEq ι] (hp : 0 ≤ p) (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun C μ) (hc : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (Z : Ω → Finset ι) (T : Finset ι) (hT : T.card ≤ 3) (hZ : ∀ ω, Z ω ⊆ T)
    (D : Set Ω)
    (hD : ∀ S ∈ T.powerset, MeasurableSet[⨆ i ∈ (↑S : Set ι)ᶜ,
      MeasurableSpace.comap (C i) inferInstance] ({ω | Z ω = S} ∩ D)) :
    μ.real (D ∩ {ω | ∃ i ∈ Z ω, C i ω = true}) =
      ∑ k ∈ Finset.range 3, (p * (1-p)^k) * μ.real (D ∩ {ω | k < (Z ω).card}) := by
  let F := fun S => {ω | Z ω = S} ∩ D
  have hm (S) (hs : S ∈ T.powerset) : MeasurableSet (F S) := by
    have hl : (⨆ i ∈ (↑S : Set ι)ᶜ, MeasurableSpace.comap (C i) inferInstance) ≤ mΩ :=
      iSup₂_le fun i _ => (hC i).comap_le
    exact hl _ (hD S hs)
  have he (S) :
      {ω | Z ω = S} ∩ (D ∩ {ω | ∃ i ∈ Z ω, C i ω = true}) =
        F S ∩ {ω | ∃ i ∈ S, C i ω = true} := by
    ext ω
    simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h,hh,ht⟩ => ⟨⟨h,hh⟩,h ▸ ht⟩, fun ⟨⟨h,hh⟩,ht⟩ => ⟨h,hh,h.symm ▸ ht⟩⟩
  have hk (k : ℕ) (S) :
      {ω | Z ω = S} ∩ (D ∩ {ω | k < (Z ω).card}) =
        if k < S.card then F S else ∅ := by
    ext ω
    by_cases h : k < S.card <;> by_cases he' : Z ω = S <;> simp [h, F, he']
  have hr (k : ℕ) : μ.real (D ∩ {ω | k < (Z ω).card}) =
      ∑ S ∈ T.powerset, (if k < S.card then μ.real (F S) else 0) := by
    rw [split_mass Z T hZ]
    · apply Finset.sum_congr rfl
      intro S _
      rw [hk]
      split <;> simp
    · intro S hs
      rw [hk]
      split
      · exact hm S hs
      · exact MeasurableSet.empty
  rw [split_mass Z T hZ]
  · simp_rw [hr, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range 3)]
    apply Finset.sum_congr rfl
    intro S hs
    rw [he, off_mass hp hC hind hc S (F S) (hD S hs)]
    have hb := (Finset.card_le_card (Finset.mem_powerset.mp hs)).trans hT
    interval_cases h : S.card <;> norm_num [Finset.sum_range_succ] <;> ring
  · intro S hs
    rw [he]
    refine (hm S hs).inter ?_
    have ha : {ω | ∃ i ∈ S, C i ω = true} = ⋃ i ∈ S, (C i) ⁻¹' {true} := by
      ext ω; simp
    rw [ha]
    exact S.measurableSet_biUnion (fun i _ => hC i (measurableSet_singleton true))

lemma measurable_reach {α V : Type} [MeasurableSpace α] [Countable V]
    (R : α → V → V → Prop) (hR : ∀ x y, MeasurableSet {ω | R ω x y}) (u v : V) :
    MeasurableSet {ω | ReflTransGen (R ω) u v} := by
  let L : ℕ → V → Set α := Nat.rec (fun y => {_ω : α | y = u})
    (fun _ A y => ⋃ x, A x ∩ {ω | R ω x y})
  have hm (n : ℕ) (y : V) : MeasurableSet (L n y) := by
    induction n generalizing y with
    | zero =>
      change MeasurableSet {_ω : α | y = u}
      by_cases h : y = u <;> simp [h]
    | succ n ih =>
      change MeasurableSet (⋃ x, L n x ∩ {ω | R ω x y})
      exact MeasurableSet.iUnion fun x => (ih x).inter (hR _ _)
  have he : {ω | ReflTransGen (R ω) u v} = ⋃ n, L n v := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0,rfl⟩
      | @tail x y _ hh ih =>
        obtain ⟨n,hn⟩ := ih
        refine ⟨n+1, ?_⟩
        change ω ∈ ⋃ z, L n z ∩ {τ | R τ z y}
        exact Set.mem_iUnion.mpr ⟨x, hn, hh⟩
    · rintro ⟨n,hn⟩
      induction n generalizing v with
      | zero => exact (show v = u from hn).symm ▸ ReflTransGen.refl
      | succ n ih =>
        change ω ∈ ⋃ z, L n z ∩ {τ | R τ z v} at hn
        obtain ⟨z,hz,hv⟩ := Set.mem_iUnion.mp hn
        exact (ih z hz).tail hv
  rw [he]
  exact MeasurableSet.iUnion (fun n => hm n v)

lemma measurable_link {α : Type} [MeasurableSpace α] (X : α → ((ℤ × ℤ) × Fin 2) → Bool)
    (hX : ∀ i, MeasurableSet {ω | X ω i = true}) (a b : (ℤ × ℤ)) :
    MeasurableSet {ω | ReflTransGen (openEdge (X ω)) a b} := by
  apply measurable_reach (fun ω => openEdge (X ω)) _ a b
  intro x y
  have he : {ω | openEdge (X ω) x y} = ⋃ k : Fin 2,
      (({_ω : α | y = x + e k} ∩ {ω | X ω (x,k) = true}) ∪
       ({_ω : α | x = y + e k} ∩ {ω | X ω (y,k) = true})) := by
    ext ω
    simp [openEdge]
  rw [he]
  have hc (P : Prop) : MeasurableSet {_ω : α | P } := by by_cases h : P <;> simp [h]
  exact MeasurableSet.iUnion fun k =>
    ((hc _).inter (hX (x,k))).union ((hc _).inter (hX (y,k)))

lemma meas_filter_eq {α : Type} [MeasurableSpace α] [DecidableEq ι]
    (T : Finset ι) (Z : α → Finset ι) (hz : ∀ ω, Z ω ⊆ T)
    (hm : ∀ i, MeasurableSet {ω | i ∈ Z ω}) (S : Finset ι) (hs : S ⊆ T) :
    MeasurableSet {ω | Z ω = S} := by
  have he : {ω | Z ω = S} = ⋂ i ∈ T, {ω | i ∈ Z ω ↔ i ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h i _ => by rw [h], fun h => Finset.ext fun i => ?_⟩
    exact ⟨fun hi => (h i (hz ω hi)).mp hi, fun hi => (h i (hs hi)).mpr hi⟩
  rw [he]
  refine T.measurableSet_biInter fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa only [hi, iff_true] using hm i
  · simp only [hi, iff_false]
    exact (hm i).compl

lemma off_event {Ω : Type} (C : ((ℤ × ℤ) × Fin 2) → Ω → Bool)
    (a b : (ℤ × ℤ)) (T : Finset ((ℤ × ℤ) × Fin 2)) (Z W : Ω → Finset ((ℤ × ℤ) × Fin 2))
    (hz : ∀ ω, Z ω ⊆ T)
    (F : Ω → ((ℤ × ℤ) × Fin 2) → Bool)
    (hf : ∀ ω i, F ω i = true ↔ C i ω = true ∧ i ∉ Z ω ∧ i ∉ W ω)
    (S : Finset ((ℤ × ℤ) × Fin 2)) (hs : S ∈ T.powerset)
    (M : MeasurableSpace Ω) (hM : ∀ i ∉ S, MeasurableSet[M] {ω | C i ω = true})
    (hZ : ∀ i, MeasurableSet[M] {ω | i ∈ Z ω})
    (hW : ∀ i, MeasurableSet[M] {ω | i ∈ W ω}) :
    MeasurableSet[M] ({ω | Z ω = S} ∩ {ω | ¬ ReflTransGen (openEdge (F ω)) a b}) := by
  let m : MeasurableSpace Ω := M
  let G := fun ω (i : ((ℤ × ℤ) × Fin 2)) => if i ∈ S then false else F ω i
  have hG (i) : MeasurableSet {ω | G ω i = true} := by
    by_cases h : i ∈ S
    · simp [G, h]
    · have he : {ω | G ω i = true} =
          {ω | C i ω = true} ∩ ({ω | i ∈ Z ω}ᶜ ∩ {ω | i ∈ W ω}ᶜ) := by
        ext ω
        simp only [G, if_neg h, hf, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [he]
      exact (hM i h).inter ((hZ i).compl.inter (hW i).compl)
  have he : {ω | Z ω = S} ∩ {ω | ¬ ReflTransGen (openEdge (F ω)) a b} =
      {ω | Z ω = S} ∩ {ω | ReflTransGen (openEdge (G ω)) a b}ᶜ := by
    ext ω
    by_cases h : Z ω = S
    · have hh : G ω = F ω := by
        funext i
        by_cases hi : i ∈ S
        · have ht : F ω i ≠ true := fun h' => ((hf _ _).mp h').2.1 (h.symm ▸ hi)
          simp [G,hi,Bool.eq_false_iff.mpr ht]
        · simp [G, hi]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, hh]
    · simp [h]
  rw [he]
  exact (meas_filter_eq T Z hz hZ S (Finset.mem_powerset.mp hs)).inter
    (measurable_link G hG a b).compl

lemma front_meas {Ω : Type} (Y : Ω → ((ℤ × ℤ) × Fin 2) → Bool)
    (a : (ℤ × ℤ)) (Z : Ω → Finset ((ℤ × ℤ) × Fin 2))
    (hz : ∀ ω (i : ((ℤ × ℤ) × Fin 2)), i ∈ Z ω ↔ (i.1 = a ∧ Connected (Y ω) (i.1 + e i.2)) ∨
      (i.1 + e i.2 = a ∧ Connected (Y ω) i.1))
    (M : MeasurableSpace Ω) (hY : ∀ i, MeasurableSet[M] {ω | Y ω i = true})
    (i : ((ℤ × ℤ) × Fin 2)) : MeasurableSet[M] {ω | i ∈ Z ω} := by
  let m : MeasurableSpace Ω := M
  have he : {ω | i ∈ Z ω} =
      ({_ω : Ω | i.1 = a} ∩ {ω | Connected (Y ω) (i.1 + e i.2)}) ∪
      ({_ω : Ω | i.1 + e i.2 = a} ∩ {ω | Connected (Y ω) i.1}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, hz]
  rw [he]
  have hc (P : Prop) : MeasurableSet {_ω : Ω | P} := by by_cases h : P <;> simp [h]
  exact ((hc _).inter (measurable_link Y hY (0,0) _)).union
    ((hc _).inter (measurable_link Y hY (0,0) _))

lemma link_symm {X : ((ℤ × ℤ) × Fin 2) → Bool} {z w : (ℤ × ℤ)}
    (h : ReflTransGen (openEdge X) z w) :
    ReflTransGen (openEdge X) w z := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨k,hk⟩ := he
    exact ReflTransGen.head ⟨k,hk.symm⟩ ih

lemma cut_properties (a b : (ℤ × ℤ)) (ha : a ≠ (0,0)) (hb : b ≠ (0,0))
    (X Y : ((ℤ × ℤ) × Fin 2) → Bool)
    (hy : ∀ i, Y i = true ↔ X i = true ∧
      (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b)) :
    ¬ Connected Y a ∧ ¬ Connected Y b ∧ (∀ z, Connected Y z → Connected X z) ∧
    (∀ i : ((ℤ × ℤ) × Fin 2), X i = true → (i.1 ≠ a ∧ i.1 ≠ b) → (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b) →
      (Connected Y i.1 ↔ Connected Y (i.1 + e i.2))) := by
  have hh (z) (h : Connected Y z) : z ≠ a ∧ z ≠ b := by
    rcases h.cases_tail with h | ⟨w,_,k,⟨he,hk⟩|⟨he,hk⟩⟩
    · exact h.symm ▸ And.intro (Ne.symm ha) (Ne.symm hb)
    · rw [he]
      exact ((hy _).mp hk).2.2
    · exact ((hy _).mp hk).2.1
  refine ⟨fun h => (hh _ h).1 rfl, fun h => (hh _ h).2 rfl, ?_, ?_⟩
  · intro z h
    refine ReflTransGen.mono (r := openEdge Y) (p := openEdge X) ?_ _ _ h
    rintro u v ⟨k,⟨e',h'⟩|⟨e',h'⟩⟩
    · exact ⟨k,.inl ⟨e',((hy _).mp h').1⟩⟩
    · exact ⟨k,.inr ⟨e',((hy _).mp h').1⟩⟩
  · intro i hx hu hv
    have h := (hy i).mpr ⟨hx,hu,hv⟩
    exact ⟨fun h' => h'.tail ⟨i.2,.inl ⟨rfl,h⟩⟩,fun h' => h'.tail ⟨i.2,.inr ⟨rfl,h⟩⟩⟩

lemma edge_witness {X : ((ℤ × ℤ) × Fin 2) → Bool} {z w : (ℤ × ℤ)} (h : openEdge X z w) :
    ∃ i : ((ℤ × ℤ) × Fin 2), X i = true ∧
      ((z = i.1 ∧ w = i.1 + e i.2) ∨ (w = i.1 ∧ z = i.1 + e i.2)) := by
  rcases h with ⟨k,⟨he,hk⟩|⟨he,hk⟩⟩
  · exact ⟨(z,k),hk,.inl ⟨rfl,he⟩⟩
  · exact ⟨(w,k),hk,.inr ⟨rfl,he⟩⟩

/-- On separation after suppressing the edges from the origin component,
reaching the first target means exactly that one of its contacts is live. -/
lemma separated_hit (a b : (ℤ × ℤ)) (ha : a ≠ (0,0)) (hb : b ≠ (0,0))
    (X Y F : ((ℤ × ℤ) × Fin 2) → Bool)
    (hy : ∀ i, Y i = true ↔ X i = true ∧
      (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b))
    (A B : Finset ((ℤ × ℤ) × Fin 2))
    (hA : ∀ i : ((ℤ × ℤ) × Fin 2), i ∈ A ↔ (i.1 = a ∧ Connected Y (i.1 + e i.2)) ∨
      (i.1 + e i.2 = a ∧ Connected Y i.1))
    (hB : ∀ i : ((ℤ × ℤ) × Fin 2), i ∈ B ↔ (i.1 = b ∧ Connected Y (i.1 + e i.2)) ∨
      (i.1 + e i.2 = b ∧ Connected Y i.1))
    (hf : ∀ i, F i = true ↔ X i = true ∧ i ∉ A ∧ i ∉ B)
    (hd : ¬ ReflTransGen (openEdge F) a b) :
    Connected X a ↔ ∃ i ∈ A, X i = true := by
  obtain ⟨hna,hnb,hm,hs⟩ := cut_properties a b ha hb X Y hy
  constructor
  · intro hx
    by_contra hn
    have hh (z) (hz : Connected Y z) : z ≠ a ∧ z ≠ b :=
      ⟨fun h => hna (h ▸ hz), fun h => hnb (h ▸ hz)⟩
    have step (i : ((ℤ × ℤ) × Fin 2)) (hi : F i = true) :
        Connected Y i.1 ↔ Connected Y (i.1 + e i.2) := by
      obtain ⟨hi,h₁,h₂⟩ := (hf _).mp hi
      constructor
      · intro hz
        exact (hs i hi (hh _ hz)
          ⟨fun h => h₁ ((hA i).mpr (.inr ⟨h,hz⟩)),fun h => h₂ ((hB i).mpr (.inr ⟨h,hz⟩))⟩).mp hz
      · intro hz
        exact (hs i hi
          ⟨fun h => h₁ ((hA i).mpr (.inl ⟨h,hz⟩)),fun h => h₂ ((hB i).mpr (.inl ⟨h,hz⟩))⟩
          (hh _ hz)).mpr hz
    have hreach (w) (h : Connected X w) :
        Connected Y w ∨ ReflTransGen (openEdge F) b w := by
      induction h with
      | refl => exact .inl .refl
      | @tail z w _ he ih =>
        obtain ⟨i,hi,hor⟩ := edge_witness he
        by_cases hib : i ∈ B
        · rcases (hB i).mp hib with ⟨hb',hr⟩ | ⟨hb',hr⟩ <;>
            rcases hor with ⟨_,rfl⟩ | ⟨rfl,_⟩
          · exact .inl hr
          · exact .inr (hb'.symm ▸ ReflTransGen.refl)
          · exact .inr (hb'.symm ▸ ReflTransGen.refl)
          · exact .inl hr
        have hfi := (hf i).mpr ⟨hi,fun hh' => hn ⟨i,hh',hi⟩,hib⟩
        rcases ih with hz | hz
        · left
          rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact (step i hfi).mp hz
          · exact (step i hfi).mpr hz
        · right
          apply hz.tail
          rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨i.2,.inl ⟨rfl,hfi⟩⟩
          · exact ⟨i.2,.inr ⟨rfl,hfi⟩⟩
    exact (hreach _ hx).elim hna (fun h => hd (link_symm h))
  · rintro ⟨i,hi,hx⟩
    rcases (hA i).mp hi with ⟨he,h⟩ | ⟨he,h⟩
    · rw [← he]
      exact (hm _ h).tail ⟨i.2,.inr ⟨rfl,hx⟩⟩
    · rw [← he]
      exact (hm _ h).tail ⟨i.2,.inl ⟨rfl,hx⟩⟩

lemma via_contacts (C : ((ℤ × ℤ) × Fin 2) → Ω → Bool) (hp : 0 ≤ p) (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun C μ) (hc : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (a b : (ℤ × ℤ)) (ha : a ≠ (0,0)) (hb : b ≠ (0,0))
    (Y F : Ω → ((ℤ × ℤ) × Fin 2) → Bool)
    (hy : ∀ ω i, Y ω i = true ↔ C i ω = true ∧
      (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b))
    (A B : Ω → Finset ((ℤ × ℤ) × Fin 2))
    (hA : ∀ ω (i : ((ℤ × ℤ) × Fin 2)), i ∈ A ω ↔ (i.1 = a ∧ Connected (Y ω) (i.1 + e i.2)) ∨
      (i.1 + e i.2 = a ∧ Connected (Y ω) i.1))
    (hB : ∀ ω (i : ((ℤ × ℤ) × Fin 2)), i ∈ B ω ↔ (i.1 = b ∧ Connected (Y ω) (i.1 + e i.2)) ∨
      (i.1 + e i.2 = b ∧ Connected (Y ω) i.1))
    (hf : ∀ ω i, F ω i = true ↔ C i ω = true ∧ i ∉ A ω ∧ i ∉ B ω)
    (T : Finset ((ℤ × ℤ) × Fin 2)) (hT : T.card ≤ 3) (hz : ∀ ω, A ω ⊆ T)
    (ht : ∀ i ∈ T, i.1 = a ∨ i.1 + e i.2 = a) :
    let D := {ω | ¬ ReflTransGen (openEdge (F ω)) a b}
    μ.real (D ∩ {ω | Connected (fun i => C i ω) a}) =
      ∑ k ∈ Finset.range 3, (p * (1-p)^k) * μ.real (D ∩ {ω | k < (A ω).card}) := by
  intro D
  have he : D ∩ {ω | Connected (fun i => C i ω) a} =
      D ∩ {ω | ∃ i ∈ A ω, C i ω = true} := by
    ext ω
    rw [Set.mem_inter_iff, Set.mem_inter_iff]
    exact and_congr_right fun hd =>
      separated_hit a b ha hb _ _ _ (hy ω) _ _ (hA ω) (hB ω) (hf ω) hd
  rw [he]
  refine hit_expansion hp hC hind hc A T hT hz D ?_
  intro S hs
  let M := ⨆ i ∈ (↑S : Set ((ℤ × ℤ) × Fin 2))ᶜ, MeasurableSpace.comap (C i) inferInstance
  have hm (i) (hi : i ∉ S) : MeasurableSet[M] {ω | C i ω = true} := by
    have hu : Measurable[M] (C i) := Measurable.of_comap_le
      (le_iSup₂_of_le i (show i ∈ (↑S : Set ((ℤ × ℤ) × Fin 2))ᶜ from hi) le_rfl)
    exact hu (measurableSet_singleton true)
  have hy' (i) : MeasurableSet[M] {ω | Y ω i = true} := by
    by_cases h : (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b)
    · have hnot : i ∉ S := fun hi =>
        (ht i (Finset.mem_powerset.mp hs hi)).elim h.1.1 h.2.1
      have heq : {ω | Y ω i = true} = {ω | C i ω = true} :=
        Set.ext fun ω => (hy ω i).trans (and_iff_left h)
      rw [heq]
      exact hm i hnot
    · simp only [hy, h, and_false, Set.ofPred_false]
      exact MeasurableSet.empty
  exact off_event C a b T A B hz F hf S hs M hm (front_meas Y a A hA M hy')
    (front_meas Y b B hB M hy')

lemma near_three (a : (ℤ × ℤ)) (i : ((ℤ × ℤ) × Fin 2)) :
    i ∈ ({(a,0), (a - (1,0),0), (a - (0,1),1)} : Finset ((ℤ × ℤ) × Fin 2)) ↔
      (i.1 = a ∨ i.1 + e i.2 = a) ∧ i ≠ (a,1) := by
  rcases a with ⟨x,y⟩
  rcases i with ⟨⟨u,v⟩,k⟩
  fin_cases k <;> norm_num [e, Prod.ext_iff] <;> omega

lemma far_three (a : (ℤ × ℤ)) (i : ((ℤ × ℤ) × Fin 2)) :
    let b := a + (0,1)
    i ∈ ({(b,0), (b - (1,0),0), (b,1)} : Finset ((ℤ × ℤ) × Fin 2)) ↔
      (i.1 = b ∨ i.1 + e i.2 = b) ∧ i ≠ (a,1) := by
  rcases a with ⟨x,y⟩
  rcases i with ⟨⟨u,v⟩,k⟩
  fin_cases k <;> norm_num [e, Prod.ext_iff] <;> omega

lemma contact_spec (a b : (ℤ × ℤ)) (T : Finset ((ℤ × ℤ) × Fin 2)) (Y : ((ℤ × ℤ) × Fin 2) → Bool)
    (ht : ∀ i ∈ T, i.1 = a ∨ i.1 + e i.2 = a)
    (hc : ∀ i : ((ℤ × ℤ) × Fin 2), (i.1 = a ∨ i.1 + e i.2 = a) → i ∉ T →
      (i.1 = a ∨ i.1 = b) ∧ (i.1 + e i.2 = a ∨ i.1 + e i.2 = b))
    (ha : ¬ Connected Y a) (hb : ¬ Connected Y b) (i : ((ℤ × ℤ) × Fin 2)) :
    i ∈ T.filter (fun t => Connected Y t.1 ∨ Connected Y (t.1 + e t.2)) ↔
      (i.1 = a ∧ Connected Y (i.1 + e i.2)) ∨ (i.1 + e i.2 = a ∧ Connected Y i.1) := by
  have hn (z) (h : z = a ∨ z = b) : ¬ Connected Y z := h.elim (fun h => h.symm ▸ ha)
    (fun h => h.symm ▸ hb)
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hi,h⟩
    rcases ht i hi with hx | hx
    · exact .inl ⟨hx,h.resolve_left (hn _ (.inl hx))⟩
    · exact .inr ⟨hx,h.resolve_right (hn _ (.inl hx))⟩
  · rintro (⟨hx,h⟩|⟨hx,h⟩)
    · exact ⟨Classical.byContradiction fun hu => hn _ (hc i (.inl hx) hu).2 h,.inr h⟩
    · exact ⟨Classical.byContradiction fun hu => hn _ (hc i (.inr hx) hu).1 h,.inl h⟩

set_option maxHeartbeats 850000 in
/-- An exact decomposition on the infinite lattice. The three terms all
refer to the same masked configuration and have nonnegative coefficients. -/
lemma difference (C : ((ℤ × ℤ) × Fin 2) → Ω → Bool) (hp : 0 ≤ p) (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun C μ) (hc : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (n : ℕ) (hn : 0 < n) :
  let a : (ℤ × ℤ) := (0, (n : ℤ))
  let b := a + (0,1)
  let T : Finset ((ℤ × ℤ) × Fin 2) := {(a,0), (a - (1,0),0), (a - (0,1),1)}
  let U : Finset ((ℤ × ℤ) × Fin 2) := {(b,0), (b - (1,0),0), (b,1)}
  let Y := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) =>
    if (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b)
    then C i ω else false
  let touches := fun ω (i : ((ℤ × ℤ) × Fin 2)) =>
    Connected (Y ω) i.1 ∨ Connected (Y ω) (i.1 + e i.2)
  let A := fun ω => T.filter (touches ω)
  let B := fun ω => U.filter (touches ω)
  let F := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) => if i ∈ A ω ∨ i ∈ B ω then false else C i ω
  let D := {ω | ¬ ReflTransGen (openEdge (F ω)) a b}
  μ.real {ω | Connected (fun i => C i ω) a} - μ.real {ω | Connected (fun i => C i ω) b} =
    ∑ k ∈ Finset.range 3, (p * (1-p)^k) *
      (μ.real (D ∩ {ω | k < (A ω).card}) - μ.real (D ∩ {ω | k < (B ω).card})) := by
  intro a b T U Y touches A B F D
  have ha : a ≠ (0,0) := by simp [a,hn.ne']
  have hb : b ≠ (0,0) := by simp [b,a]; omega
  have hy (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) : Y ω i = true ↔ C i ω = true ∧
      (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b) := by
    unfold Y
    split <;> tauto
  have ht (i) (hi : i ∈ T) := ((near_three a i).mp hi).1
  have hu (i) (hi : i ∈ U) := ((far_three a i).mp hi).1
  have hna (ω) := (cut_properties a b ha hb _ _ (hy ω)).1
  have hnb (ω) := (cut_properties a b ha hb _ _ (hy ω)).2.1
  have hA (ω) (i : ((ℤ × ℤ) × Fin 2)) : i ∈ A ω ↔ (i.1 = a ∧ Connected (Y ω) (i.1 + e i.2)) ∨
      (i.1 + e i.2 = a ∧ Connected (Y ω) i.1) := by
    refine contact_spec a b T (Y ω) ht ?_ (hna ω) (hnb ω) i
    intro j hj hnot
    have hh : j = (a,1) := Classical.byContradiction fun h => hnot ((near_three a j).mpr ⟨hj,h⟩)
    subst j
    exact ⟨.inl rfl,.inr rfl⟩
  have hB (ω) (i : ((ℤ × ℤ) × Fin 2)) : i ∈ B ω ↔ (i.1 = b ∧ Connected (Y ω) (i.1 + e i.2)) ∨
      (i.1 + e i.2 = b ∧ Connected (Y ω) i.1) := by
    refine contact_spec b a U (Y ω) hu ?_ (hnb ω) (hna ω) i
    intro j hj hnot
    have hh : j = (a,1) := Classical.byContradiction fun h => hnot ((far_three a j).mpr ⟨hj,h⟩)
    subst j
    exact ⟨.inr rfl,.inl rfl⟩
  have hf (ω) (i) : F ω i = true ↔ C i ω = true ∧ i ∉ A ω ∧ i ∉ B ω := by
    change (if i ∈ A ω ∨ i ∈ B ω then false else C i ω) = true ↔ _
    by_cases h : i ∈ A ω ∨ i ∈ B ω
    · rw [if_pos h]
      exact ⟨fun hh => (Bool.false_ne_true hh).elim,fun h' => (h.elim h'.2.1 h'.2.2).elim⟩
    · rw [if_neg h]
      exact (and_iff_left (not_or.mp h)).symm
  have hnear := via_contacts C hp hC hind hc a b ha hb Y F hy A B hA hB hf T
    Finset.card_le_three (fun ω => Finset.filter_subset _ _) ht
  have hy' (ω) (i : ((ℤ × ℤ) × Fin 2)) : Y ω i = true ↔ C i ω = true ∧
      (i.1 ≠ b ∧ i.1 ≠ a) ∧ (i.1 + e i.2 ≠ b ∧ i.1 + e i.2 ≠ a) := by
    rw [hy]
    tauto
  have hf' (ω) (i) : F ω i = true ↔ C i ω = true ∧ i ∉ B ω ∧ i ∉ A ω := by
    rw [hf]
    tauto
  have hfar := via_contacts C hp hC hind hc b a hb ha Y F hy' B A hB hA hf' U
    Finset.card_le_three (fun ω => Finset.filter_subset _ _) hu
  have hsame : {ω | ¬ ReflTransGen (openEdge (F ω)) b a} = D := by
    ext ω
    exact not_congr ⟨link_symm,link_symm⟩
  dsimp only at hnear hfar
  rw [hsame] at hfar
  have hYm (i) : MeasurableSet {ω | Y ω i = true} := by
    unfold Y
    split
    · exact hC i (measurableSet_singleton true)
    · simp
  have hFm (i) : MeasurableSet {ω | F ω i = true} := by
    have heq : {ω | F ω i = true} =
        {ω | C i ω = true} ∩ ({ω | i ∈ A ω}ᶜ ∩ {ω | i ∈ B ω}ᶜ) := by
      ext ω
      exact hf ω i
    rw [heq]
    exact (show MeasurableSet {ω | C i ω = true} from hC i (measurableSet_singleton true)).inter
      ((front_meas Y a A hA mΩ hYm i).compl.inter (front_meas Y b B hB mΩ hYm i).compl)
  have hD : MeasurableSet D := (measurable_link F hFm a b).compl
  let L := fun z => {ω | Connected (fun i => C i ω) z}
  have hL (z) : MeasurableSet (L z) := measurable_link (fun ω i => C i ω)
    (fun i => hC i (measurableSet_singleton true)) (0,0) z
  have apart : L a \ D = L b \ D := by
    ext ω
    have includeF : openEdge (F ω) ≤ openEdge (fun i => C i ω) := by
      rintro u v ⟨k,⟨he,h⟩|⟨he,h⟩⟩
      · exact ⟨k,.inl ⟨he,((hf _ _).mp h).1⟩⟩
      · exact ⟨k,.inr ⟨he,((hf _ _).mp h).1⟩⟩
    rw [Set.mem_sdiff,Set.mem_sdiff]
    apply and_congr_left
    intro hd
    have he : ReflTransGen (openEdge (F ω)) a b := Classical.byContradiction hd
    have hh := ReflTransGen.mono includeF a b he
    exact ⟨fun h => ReflTransGen.trans h hh,fun h => ReflTransGen.trans h (link_symm hh)⟩
  have partition (z) : μ.real (L z) = μ.real (L z \ D) + μ.real (D ∩ L z) := by
    have he : L z \ D ∪ (D ∩ L z) = L z := by ext ω; simp; tauto
    have hd : Disjoint (L z \ D) (D ∩ L z) :=
      Set.disjoint_left.mpr fun _ h h' => h.2 h'.1
    have hu' := measureReal_union (μ := μ) hd (hD.inter (hL z))
    rw [he] at hu'
    exact hu'
  change μ.real (L a) - μ.real (L b) = _
  rw [partition a, partition b, apart, add_sub_add_left_eq_sub]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) hnear hfar

/-- At least one exposed edge to the origin component, on separation. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    0 ≤ p → p ≤ 1 → (∀ i, Measurable (C i)) → iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ, 0 < n →
  let a : (ℤ × ℤ) := (0, (n : ℤ))
  let b := a + (0,1)
  let T : Finset ((ℤ × ℤ) × Fin 2) := {(a,0), (a - (1,0),0), (a - (0,1),1)}
  let U : Finset ((ℤ × ℤ) × Fin 2) := {(b,0), (b - (1,0),0), (b,1)}
  let Y := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) =>
    if (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b)
    then C i ω else false
  let touches := fun ω (i : ((ℤ × ℤ) × Fin 2)) =>
    Connected (Y ω) i.1 ∨ Connected (Y ω) (i.1 + e i.2)
  let A := fun ω => T.filter (touches ω)
  let B := fun ω => U.filter (touches ω)
  let F := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) => if i ∈ A ω ∨ i ∈ B ω then false else C i ω
  let D := {ω | ¬ ReflTransGen (openEdge (F ω)) a b}
  μ (D ∩ {ω | 0 < (B ω).card}) ≤ μ (D ∩ {ω | 0 < (A ω).card})

/-- At least two exposed edges to the origin component, on separation. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    0 ≤ p → p ≤ 1 → (∀ i, Measurable (C i)) → iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ, 0 < n →
  let a : (ℤ × ℤ) := (0, (n : ℤ))
  let b := a + (0,1)
  let T : Finset ((ℤ × ℤ) × Fin 2) := {(a,0), (a - (1,0),0), (a - (0,1),1)}
  let U : Finset ((ℤ × ℤ) × Fin 2) := {(b,0), (b - (1,0),0), (b,1)}
  let Y := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) =>
    if (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b)
    then C i ω else false
  let touches := fun ω (i : ((ℤ × ℤ) × Fin 2)) =>
    Connected (Y ω) i.1 ∨ Connected (Y ω) (i.1 + e i.2)
  let A := fun ω => T.filter (touches ω)
  let B := fun ω => U.filter (touches ω)
  let F := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) => if i ∈ A ω ∨ i ∈ B ω then false else C i ω
  let D := {ω | ¬ ReflTransGen (openEdge (F ω)) a b}
  μ (D ∩ {ω | 1 < (B ω).card}) ≤ μ (D ∩ {ω | 1 < (A ω).card})

/-- All three exposed edges to the origin component, on separation. -/
def H3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    0 ≤ p → p ≤ 1 → (∀ i, Measurable (C i)) → iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ, 0 < n →
  let a : (ℤ × ℤ) := (0, (n : ℤ))
  let b := a + (0,1)
  let T : Finset ((ℤ × ℤ) × Fin 2) := {(a,0), (a - (1,0),0), (a - (0,1),1)}
  let U : Finset ((ℤ × ℤ) × Fin 2) := {(b,0), (b - (1,0),0), (b,1)}
  let Y := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) =>
    if (i.1 ≠ a ∧ i.1 ≠ b) ∧ (i.1 + e i.2 ≠ a ∧ i.1 + e i.2 ≠ b)
    then C i ω else false
  let touches := fun ω (i : ((ℤ × ℤ) × Fin 2)) =>
    Connected (Y ω) i.1 ∨ Connected (Y ω) (i.1 + e i.2)
  let A := fun ω => T.filter (touches ω)
  let B := fun ω => U.filter (touches ω)
  let F := fun (ω : Ω) (i : ((ℤ × ℤ) × Fin 2)) => if i ∈ A ω ∨ i ∈ B ω then false else C i ω
  let D := {ω | ¬ ReflTransGen (openEdge (F ω)) a b}
  μ (D ∩ {ω | 2 < (B ω).card}) ≤ μ (D ∩ {ω | 2 < (A ω).card})

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2601_00291.main := by
  intro h₁ h₂ h₃ Ω m μ hμ p C hp hp' hC hind hc n
  by_cases hn : n = 0
  · subst n
    exact measure_mono fun _ _ => ReflTransGen.refl
  have hn' := Nat.pos_of_ne_zero hn
  let a : (ℤ × ℤ) := (0, (n : ℤ))
  let b := a + (0,1)
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
  change μ.real {ω | Connected (fun i => C i ω) b} ≤ μ.real {ω | Connected (fun i => C i ω) a}
  apply sub_nonneg.mp
  have hd := difference C hp hC hind hc n hn'
  dsimp only at hd
  rw [hd]
  apply Finset.sum_nonneg
  intro k hk
  apply mul_nonneg (mul_nonneg hp (pow_nonneg (sub_nonneg.mpr hp') _))
  apply sub_nonneg.mpr
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr
  have hl := Finset.mem_range.mp hk
  interval_cases k
  · exact h₁ Ω μ p C hp hp' hC hind hc n hn'
  · exact h₂ Ω μ p C hp hp' hC hind hc n hn'
  · exact h₃ Ω μ p C hp hp' hC hind hc n hn'

end
end OMA.R_arxiv_2601_00291_R2

import OMAStatements.S_mo_256509
import Mathlib

namespace SparseBiclique

open OMA.S_mo_256509 Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

lemma right_iff {L R : Type*} [Fintype R] [DecidableEq L]
    {g : OMA.S_mo_256509.Graph L R} {S : Finset L} {y : R} :
    y ∈ commonRight g S ↔ ∀ x ∈ S, g x y=true := by
  simp only [commonRight,mem_filter,mem_univ,true_and]

lemma left_iff {L R : Type*} [Fintype L] [DecidableEq R]
    {g : OMA.S_mo_256509.Graph L R} {S : Finset R} {x : L} :
    x ∈ commonLeft g S ↔ ∀ y ∈ S, g x y=true := by
  simp only [commonLeft,mem_filter,mem_univ,true_and]

lemma scan_sound {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (g : OMA.S_mo_256509.Graph L R) (k r t : ℕ) :
    (scan g k r t).card ≤ Nat.choose (Fintype.card L) t ∧
    ∀ B ∈ scan g k r t, B.card=r ∧ ∃ A : Finset L, A.card=k ∧ completeOn g A B := by
  constructor
  · calc
      _ ≤ ((univ.powersetCard t).image (commonRight g)).card := card_filter_le _ _
      _ ≤ (univ.powersetCard t : Finset (Finset L)).card := card_image_le
      _ = _ := by simp [card_powersetCard]
  · intro B h
    obtain ⟨_,hr,hk⟩ := mem_filter.mp h
    obtain ⟨A,hA,hn⟩ := exists_subset_card_eq hk
    exact ⟨hr,A,hn,fun x hx y hy => left_iff.mp (hA hx) y hy⟩

lemma planted_bit {k m r n b t : ℕ} (rows : (Fin b × Fin t) ↪ Fin k) (z : Noise b n t)
    (fill : OMA.S_mo_256509.Graph (Fin k ⊕ Fin m) (Fin r ⊕ Fin n)) (i : Fin b) (a : Fin t) (j : Fin n) :
    plant rows z fill (Sum.inl (rows (i,a))) (Sum.inr j) = z i j a := by
  classical
  simp [plant]

lemma clean_seed {k m r n b t : ℕ} (rows : (Fin b × Fin t) ↪ Fin k) (z : Noise b n t)
    (fill : OMA.S_mo_256509.Graph (Fin k ⊕ Fin m) (Fin r ⊕ Fin n)) (i : Fin b)
    (clean : ∀ j : Fin n, ¬∀ a : Fin t, z i j a = true) :
    plantedSide r n ∈ scan (plant rows z fill) k r t := by
  classical
  let g := plant rows z fill
  let mapSeed : Fin t ↪ (Fin k ⊕ Fin m) :=
    ⟨fun a => Sum.inl (rows (i,a)), fun _ _ h => congrArg Prod.snd (rows.injective (Sum.inl.inj h))⟩
  let seed := univ.map mapSeed
  have eq : commonRight g seed=plantedSide r n := by
    ext y
    cases y with
    | inl y =>
      rw [right_iff]
      have belongs : Sum.inl y ∈ plantedSide r n := mem_map.mpr ⟨y,mem_univ _,rfl⟩
      rw [iff_true_intro belongs,iff_true]
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      rfl
    | inr j =>
      have outside : Sum.inr j ∉ plantedSide r n := by simp [plantedSide]
      rw [right_iff,iff_false_intro outside,iff_false]
      intro h
      apply clean j
      intro a
      have ha := h (mapSeed a) (mem_map.mpr ⟨a,mem_univ a,rfl⟩)
      change plant rows z fill (Sum.inl (rows (i,a))) (Sum.inr j)=true at ha
      rwa [planted_bit] at ha
  have enough : plantedSide k m ⊆ commonLeft g (plantedSide r n) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    apply left_iff.mpr
    intro y hy
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    rfl
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨seed,mem_powersetCard.mpr ⟨subset_univ _,by simp [seed]⟩,eq⟩,
    by simp [plantedSide],?_⟩
  simpa [plantedSide] using card_le_card enough

lemma real_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : ι → Set X) :
    (Measure.pi fun _ : ι => μ).real (Set.univ.pi S) = ∏ i, μ.real (S i) := by
  simp only [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]

lemma true_mass (p : I) : (bernoulliMeasure true false p).real {true} = (p:ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp)

def fullColumn (t : ℕ) : Set (Fin t → Bool) := Set.univ.pi (fun _ => {true})
def cleanBlock (n t : ℕ) : Set (Fin n → Fin t → Bool) := Set.univ.pi fun _ => (fullColumn t)ᶜ
def anyClean (b n t : ℕ) : Set (Noise b n t) := (Set.univ.pi (fun _ => (cleanBlock n t)ᶜ))ᶜ

lemma clean_probability (b n t : ℕ) (p : I) :
    (blockLaw b n t p).real (anyClean b n t) = 1-(1-(1-(p:ℝ)^t)^n)^b := by
  let μ := bernoulliMeasure true false p
  let col := Measure.pi fun _ : Fin t => μ
  let block := Measure.pi fun _ : Fin n => col
  have one : col.real (fullColumn t)=(p:ℝ)^t := by
    simp only [col,fullColumn,real_pi,μ,true_mass,prod_const,card_univ,Fintype.card_fin]
  have two : block.real (cleanBlock n t)=(1-(p:ℝ)^t)^n := by
    simp only [block,cleanBlock,real_pi,probReal_compl_eq_one_sub (fullColumn t).toFinite.measurableSet,
      one,prod_const,card_univ,Fintype.card_fin]
  change (Measure.pi fun _ : Fin b => block).real _=_
  rw [anyClean,probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,real_pi]
  simp only [probReal_compl_eq_one_sub (cleanBlock n t).toFinite.measurableSet,two,
    prod_const,card_univ,Fintype.card_fin]

lemma plant_success (k m r n b t : ℕ) (p : I) (rows : (Fin b × Fin t) ↪ Fin k)
    (fill : Noise b n t → OMA.S_mo_256509.Graph (Fin k ⊕ Fin m) (Fin r ⊕ Fin n)) :
    1-(1-(1-(p:ℝ)^t)^n)^b ≤ (blockLaw b n t p).real
      {z | plantedSide r n ∈ scan (plant rows z (fill z)) k r t} := by
  rw [←clean_probability]
  let : IsProbabilityMeasure (blockLaw b n t p) := by unfold blockLaw; infer_instance
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  have win : ¬∀ i, z i ∉ cleanBlock n t := by
    simpa only [anyClean,Set.mem_compl_iff,Set.mem_univ_pi] using hz
  obtain ⟨i,hi⟩ := Classical.not_forall.mp win
  have h := Classical.not_not.mp hi
  apply clean_seed rows z (fill z) i
  simpa only [cleanBlock,fullColumn,Set.mem_univ_pi,Set.mem_compl_iff,Set.mem_singleton_iff] using h

lemma required_columns {N : ℕ} (B : Finset (Fin N)) (p : I) :
    (Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)).real
      {v | ∀ j ∈ B, v j=true} = (p:ℝ)^B.card := by
  classical
  let S : Fin N → Set Bool := fun j => if j ∈ B then {true} else Set.univ
  have eq : {v | ∀ j ∈ B, v j=true} = Set.univ.pi S := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases z : j ∈ B <;> simp [S,z,h]
    · intro h j hj
      simpa [S,hj] using h j
  rw [eq,real_pi]
  have mass (j : Fin N) : (bernoulliMeasure true false p).real (S j)=if j∈B then (p:ℝ) else 1 := by
    by_cases hj : j∈B <;> simp [S,hj]
  simp only [mass,prod_ite_mem_eq,prod_const]

lemma rectangle_mass {M N : ℕ} (A : Finset (Fin M)) (B : Finset (Fin N)) (p : I) :
    (background M N p).real {g | completeOn g A B}=(p:ℝ)^(A.card*B.card) := by
  classical
  let S : Fin M → Set (Fin N → Bool) := fun i => if i∈A then {v | ∀ j∈B, v j=true} else Set.univ
  have eq : {g | completeOn g A B}=Set.univ.pi S := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_univ_pi,completeOn]
    constructor
    · intro h i
      by_cases hi : i∈A
      · simpa [S,hi] using h i hi
      · simp [S,hi]
    · intro h i hi
      simpa [S,hi] using h i
  rw [eq,background,real_pi]
  have mass (i : Fin M) : (Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)).real (S i)
      = if i∈A then (p:ℝ)^B.card else 1 := by
    by_cases hi : i∈A <;> simp [S,hi,required_columns]
  simp only [mass,prod_ite_mem_eq,prod_const,←pow_mul,Nat.mul_comm]

theorem false_positive (M N k r : ℕ) (p : I) :
    (background M N p).real {g | ∃ A : Finset (Fin M), ∃ B : Finset (Fin N),
      A.card=k ∧ B.card=r ∧ completeOn g A B} ≤ (Nat.choose M k:ℝ)*(Nat.choose N r:ℝ)*(p:ℝ)^(k*r) := by
  classical
  let rows := (univ : Finset (Fin M)).powersetCard k
  let cols := (univ : Finset (Fin N)).powersetCard r
  let μ := background M N p
  let : IsProbabilityMeasure μ := by unfold μ background; infer_instance
  let event := fun ab : Finset (Fin M) × Finset (Fin N) => {g | completeOn g ab.1 ab.2}
  have sub : {g | ∃ A : Finset (Fin M), ∃ B : Finset (Fin N), A.card=k ∧ B.card=r ∧ completeOn g A B}
      ⊆ ⋃ ab ∈ rows ×ˢ cols, event ab := by
    rintro g ⟨A,B,hA,hB,h⟩
    refine Set.mem_iUnion.mpr ⟨(A,B),Set.mem_iUnion.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,hA⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,hB⟩
  calc
    _ ≤ μ.real (⋃ ab ∈ rows ×ˢ cols, event ab) := measureReal_mono sub (measure_ne_top _ _)
    _ ≤ ∑ ab ∈ rows ×ˢ cols, μ.real (event ab) := measureReal_biUnion_finset_le _ _
    _ = ∑ _ab ∈ rows ×ˢ cols, (p:ℝ)^(k*r) := by
      apply sum_congr rfl
      rintro ⟨A,B⟩ h
      obtain ⟨hA,hB⟩ := mem_product.mp h
      exact (rectangle_mass A B p).trans (by rw [(mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2])
    _ = _ := by simp [rows,cols,card_powersetCard,mul_assoc]


theorem exhaustive_iff (M N k r t : ℕ) (ht : t≤k) (g : OMA.S_mo_256509.Graph (Fin M) (Fin N))
    (B : Finset (Fin N)) : B ∈ exhaustive g k r t ↔
      B.card=r ∧ ∃ A : Finset (Fin M), A.card=k ∧ completeOn g A B := by
  classical
  constructor
  · intro h
    obtain ⟨member,hk⟩ := mem_filter.mp h
    obtain ⟨_,_,hB⟩ := mem_biUnion.mp member
    obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq hk
    exact ⟨(mem_powersetCard.mp hB).2,A,hcard,fun x hx => left_iff.mp (hA hx)⟩
  · rintro ⟨hr,A,hA,h⟩
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (s:=A) (ht.trans_eq hA.symm)
    have left : A ⊆ commonLeft g B := fun x hx => left_iff.mpr (h x hx)
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,
      mem_powersetCard.mpr ⟨?_,hr⟩⟩,hA ▸ card_le_card left⟩
    exact fun y hy => right_iff.mpr (fun x hx => h x (hS hx) y hy)

lemma checks_as_sum (M N t r : ℕ) (g : OMA.S_mo_256509.Graph (Fin M) (Fin N)) :
    (checks g t r:ℝ)=∑ S ∈ (univ : Finset (Fin M)).powersetCard t,
      ∑ B ∈ (univ : Finset (Fin N)).powersetCard r,
        Set.indicator {h | completeOn h S B} (fun _ => (1:ℝ)) g := by
  classical
  simp only [checks,Nat.cast_sum]
  apply sum_congr rfl
  intro S _
  have eq : (commonRight g S).powersetCard r =
      ((univ : Finset (Fin N)).powersetCard r).filter (fun B => completeOn g S B) := by
    ext B
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    simp only [subset_univ,true_and]
    constructor
    · rintro ⟨hh,hr⟩
      exact ⟨hr,fun x hx y hy => right_iff.mp (hh hy) x hx⟩
    · rintro ⟨hr,hh⟩
      exact ⟨fun y hy => right_iff.mpr (fun x hx => hh x hx y hy),hr⟩
  rw [←card_powersetCard,eq,card_filter]
  simp only [Nat.cast_sum,Set.indicator_apply,Set.mem_ofPred_eq]
  apply sum_congr rfl
  intro B _
  split_ifs <;> simp

theorem expected_checks (M N t r : ℕ) (p : I) : (∫ g, (checks g t r:ℝ) ∂background M N p) =
    (Nat.choose M t:ℝ)*(Nat.choose N r:ℝ)*(p:ℝ)^(t*r) := by
  classical
  let μ := background M N p
  let : IsProbabilityMeasure μ := by unfold μ background; infer_instance
  let rows := (univ : Finset (Fin M)).powersetCard t
  let cols := (univ : Finset (Fin N)).powersetCard r
  let f := fun (S : Finset (Fin M)) (B : Finset (Fin N)) =>
    Set.indicator {g : OMA.S_mo_256509.Graph (Fin M) (Fin N) | completeOn g S B} (fun _ => (1:ℝ))
  have integr (S B) : Integrable (f S B) μ :=
    (integrable_const (1:ℝ)).indicator (Set.toFinite _).measurableSet
  have val (S B) : (∫ g, f S B g ∂μ) = (p:ℝ)^(S.card*B.card) :=
    (integral_indicator_one (Set.toFinite _).measurableSet).trans (rectangle_mass S B p)
  calc
    _ = ∫ g, ∑ S ∈ rows, ∑ B ∈ cols, f S B g ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (checks_as_sum M N t r))
    _ = ∑ S ∈ rows, ∫ g, ∑ B ∈ cols, f S B g ∂μ :=
      integral_finsetSum _ (fun S _ => integrable_finsetSum _ fun B _ => integr S B)
    _ = ∑ S ∈ rows, ∑ _B ∈ cols, (p:ℝ)^(t*r) := by
      apply sum_congr rfl
      intro S hS
      rw [integral_finsetSum _ (fun B _ => integr S B)]
      apply sum_congr rfl
      intro B hB
      rw [val,(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hB).2]
    _ = _ := by simp [rows,cols,card_powersetCard,mul_assoc]


lemma planted_rectangle_mass {M N : ℕ} (P A : Finset (Fin M)) (Q B : Finset (Fin N)) (p : I) :
    (background M N p).real {g | completeOn (withPlant g P Q) A B} =
      (p:ℝ)^((A ∩ P).card*(B \ Q).card+(A \ P).card*B.card) := by
  classical
  let wanted := fun i : Fin M => if i∈P then B \ Q else B
  let S : Fin M → Set (Fin N → Bool) := fun i =>
    if i∈A then {v | ∀ j ∈ wanted i, v j=true} else Set.univ
  have point (g : OMA.S_mo_256509.Graph (Fin M) (Fin N)) (i : Fin M) :
      (∀ j ∈ B, withPlant g P Q i j=true) ↔ ∀ j ∈ wanted i, g i j=true := by
    by_cases hi : i∈P
    · simp only [wanted,if_pos hi,withPlant,hi,true_and,mem_sdiff]
      constructor
      · intro h j hj; simpa [hj.2] using h j hj.1
      · intro h j hj; by_cases hQ : j∈Q <;> simp [hQ,h,hj]
    · simp [wanted,hi,withPlant]
  have eq : {g | completeOn (withPlant g P Q) A B}=Set.univ.pi S := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_univ_pi,completeOn]
    constructor
    · intro h i
      by_cases hi : i∈A
      · simpa [S,hi] using (point g i).mp (h i hi)
      · simp [S,hi]
    · intro h i hi
      apply (point g i).mpr
      simpa [S,hi] using h i
  rw [eq,background,real_pi]
  have mass (i : Fin M) : (Measure.pi (fun _ : Fin N => bernoulliMeasure true false p)).real (S i) =
      if i∈A then (p:ℝ)^(wanted i).card else 1 := by
    by_cases hi : i∈A <;> simp [S,hi,required_columns]
  simp only [mass,prod_ite_mem_eq]
  have split (i : Fin M) : (p:ℝ)^(wanted i).card =
      if i∈P then (p:ℝ)^(B \ Q).card else (p:ℝ)^B.card := by
    by_cases h : i∈P <;> simp [wanted,h]
  simp only [split,Finset.prod_ite,prod_const]
  rw [show A.filter (fun i => i∈P)=A ∩ P by ext; simp,
      show A.filter (fun i => i∉P)=A \ P by ext; simp]
  rw [pow_add,←pow_mul,←pow_mul]
  ring_nf

theorem planted_expected_checks (M N t r : ℕ) (p : I) (P : Finset (Fin M)) (Q : Finset (Fin N)) :
    (∫ g, (checks (withPlant g P Q) t r:ℝ) ∂background M N p) =
      ∑ A ∈ (univ : Finset (Fin M)).powersetCard t, ∑ B ∈ (univ : Finset (Fin N)).powersetCard r,
        (p:ℝ)^((A ∩ P).card*(B \ Q).card+(A \ P).card*B.card) := by
  classical
  let μ := background M N p
  let : IsProbabilityMeasure μ := by unfold μ background; infer_instance
  let rows := (univ : Finset (Fin M)).powersetCard t
  let cols := (univ : Finset (Fin N)).powersetCard r
  let f := fun (S : Finset (Fin M)) (B : Finset (Fin N)) =>
    Set.indicator {g : OMA.S_mo_256509.Graph (Fin M) (Fin N) | completeOn (withPlant g P Q) S B} (fun _ => (1:ℝ))
  have integr (S B) : Integrable (f S B) μ :=
    (integrable_const (1:ℝ)).indicator (Set.toFinite _).measurableSet
  calc
    _ = ∫ g, ∑ S ∈ rows, ∑ B ∈ cols, f S B g ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      simpa only [rows,cols,f,Set.indicator_apply,Set.mem_ofPred_eq] using
        checks_as_sum M N t r (withPlant g P Q)
    _ = ∑ S ∈ rows, ∫ g, ∑ B ∈ cols, f S B g ∂μ :=
      integral_finsetSum _ (fun S _ => integrable_finsetSum _ fun B _ => integr S B)
    _ = _ := by
      apply sum_congr rfl
      intro S _
      rw [integral_finsetSum _ (fun B _ => integr S B)]
      apply sum_congr rfl
      intro B _
      exact (integral_indicator_one (Set.toFinite _).measurableSet).trans (planted_rectangle_mass P S Q B p)

end SparseBiclique

theorem OMA.solution : type_of% @OMA.S_mo_256509.main := by
  refine ⟨?_,SparseBiclique.plant_success,SparseBiclique.false_positive,SparseBiclique.exhaustive_iff,SparseBiclique.expected_checks,SparseBiclique.planted_expected_checks⟩
  intro M N k r t g
  simpa using SparseBiclique.scan_sound g k r t

import OMAStatements.S_mo_198692

open Set Filter Topology TopologicalSpace OMA.S_mo_198692
namespace OMA.JumpProof

abbrev Mat := ℕ → CantorSpace

def good (r : CantorSpace) : Prop := ∃ N, ∀ k ≥ N, r k = false
def P (z : Mat) : Prop := ∀ i, good (z i)
def Q (z : Mat) : Prop := ∃ N, ∀ i ≥ N, good (z i)
def E3 (x y : Mat) : Prop := ∀ i, E0 (x i) (y i)
def R (x y : Mat × Mat) : Prop := E1 x.1 y.1 ∧ E3 x.2 y.2

lemma tail {X : Type} (E : X → X → Prop) (x y : ℕ → X) :
    louveauJump E x y ↔ ∃ n, ∀ i ≥ n, E (x i) (y i) := by
  change (∀ᶠ i in cofinite, E (x i) (y i)) ↔ _
  rw [Nat.cofinite_eq_atTop, eventually_atTop]

lemma jump_refl {X : Type} {E : X → X → Prop} (h : ∀ x, E x x) (x : ℕ → X) : louveauJump E x x :=
  (tail E x x).mpr ⟨0, fun i _ => h (x i)⟩

def pref {A : Type} (n : ℕ) (s : ℕ → A) : Set (ℕ → A) := {x | ∀ i < n, x i = s i}

lemma open_prefix {U : Set (ℕ → ℕ)} (ho : IsOpen U) {x : ℕ → ℕ} (hx : x ∈ U) :
    ∃ n, pref n x ⊆ U := by
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp ho x hx
  refine ⟨I.sup id + 1, ?_⟩
  intro y hy
  apply hsub
  intro i hi
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [show y i = x i from hy i (by omega)]
  exact (hV i hi).2

def row (m : ℕ) : CantorSpace := fun k => decide (k ∈ (Encodable.decode (α := Finset ℕ) m).getD ∅)

lemma row_good (m : ℕ) : good (row m) := by
  let S := (Encodable.decode (α := Finset ℕ) m).getD ∅
  refine ⟨S.sup id + 1, fun k hk => ?_⟩
  apply decide_eq_false
  intro hin
  have : k ≤ S.sup id := Finset.le_sup (f := id) hin
  omega

lemma dense_row : DenseRange row := by
  intro r
  rw [mem_closure_iff]
  intro U ho hr
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp ho r hr
  let S := I.filter (fun k => r k = true)
  refine ⟨row (Encodable.encode S), hsub ?_, mem_range_self _⟩
  intro k hk
  have hk' : k ∈ I := hk
  have he : row (Encodable.encode S) k = r k := by
    simp only [row, Encodable.encodek, Option.getD_some, S, Finset.mem_filter, hk', true_and]
    cases r k <;> rfl
  simpa only [he] using (hV k hk).2

def fill (n : ℕ) (s : Mat) (a : ℕ → ℕ) : Mat := fun i => if i < n then s i else row (a i)

lemma fill_cont (n : ℕ) (s : Mat) : Continuous (fill n s) := by
  apply continuous_pi
  intro i
  change Continuous (fun a : ℕ → ℕ => if i < n then s i else row (a i))
  by_cases hi : i < n
  · simp only [if_pos hi]; exact continuous_const
  · simp only [if_neg hi]
    exact (show Continuous row from continuous_of_discreteTopology).comp (continuous_apply i)

lemma closed_extension (n : ℕ) (s : Mat) (F : ℕ → Set Mat) (hc : ∀ j, IsClosed (F j))
    (hcover : ∀ a, ∃ j, fill n s a ∈ F j) :
    ∃ m ≥ n, ∃ t : Mat, t ∈ pref n s ∧ ∃ j, pref m t ⊆ F j := by
  let V : ℕ → Set (ℕ → ℕ) := fun j => fill n s ⁻¹' F j
  have hV : ∀ j, IsClosed (V j) := fun j => (hc j).preimage (fill_cont n s)
  have hu : ⋃ j, V j = univ := eq_univ_iff_forall.mpr (fun a => mem_iUnion.mpr (hcover a))
  obtain ⟨j, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hV hu
  obtain ⟨k, hk⟩ := open_prefix isOpen_interior ha
  let m := max n k
  refine ⟨m, le_max_left .., fill n s a, ?_, j, ?_⟩
  · intro i hi
    simp [fill, hi]
  intro x hx
  have hcl : x ∈ closure (fill n s '' pref m a) := by
    rw [mem_closure_iff]
    intro U ho hU
    obtain ⟨I, W, hW, hsub⟩ := isOpen_pi_iff.mp ho x hU
    have hchoose : ∀ i, ∃ l : ℕ, (i < m → l = a i) ∧ (i ∈ I → fill n s (fun _ => l) i ∈ W i) := by
      intro i
      by_cases hi : i < m
      · refine ⟨a i, fun _ => rfl, fun hI => ?_⟩
        rw [show fill n s (fun _ => a i) i = x i from (hx i hi).symm]
        exact (hW i hI).2
      · have hn : ¬ i < n := by dsimp [m] at hi; omega
        by_cases hI : i ∈ I
        · obtain ⟨_, hw, l, rfl⟩ := Dense.inter_open_nonempty dense_row (W i) (hW i hI).1 ⟨x i, (hW i hI).2⟩
          exact ⟨l, by tauto, fun _ => by simpa [fill, hn] using hw⟩
        · exact ⟨0, by tauto, by tauto⟩
    choose b hb using hchoose
    exact ⟨fill n s b, hsub (fun i hi => (hb i).2 hi), mem_image_of_mem _ (fun i hi => (hb i).1 hi)⟩
  apply (hc j).closure_subset_iff.mpr _ hcl
  rintro _ ⟨b, hb, rfl⟩
  exact (show b ∈ V j from interior_subset (hk (fun i hi => hb i (lt_of_lt_of_le hi (le_max_right ..)))))

lemma bad_row : ¬ good (fun _ => true) := by
  rintro ⟨n, h⟩
  cases h n le_rfl

lemma not_P_closed (F : ℕ → Set Mat) (hc : ∀ j, IsClosed (F j)) :
    ¬ ∀ z, P z ↔ ∃ j, z ∈ F j := by
  intro h
  obtain ⟨m, _, t, _, j, hj⟩ := closed_extension 0 (fun _ _ => false) F hc
    (fun a => (h _).mp (fun i => by simpa [fill] using row_good (a i)))
  let z : Mat := fun i => if i < m then t i else fun _ => true
  have hz : z ∈ pref m t := fun i hi => if_pos hi
  have hp := (h z).mpr ⟨j, hj hz⟩ m
  exact bad_row (by simpa [z] using hp)

lemma not_Q_closed (F : ℕ → ℕ → Set Mat) (hc : ∀ i j, IsClosed (F i j)) :
    ¬ ∀ z, Q z ↔ ∀ i, ∃ j, z ∈ F i j := by
  intro h
  have step : ∀ (i n : ℕ) (s : Mat), ∃ (m : ℕ) (t : Mat),
      n < m ∧ t ∈ pref n s ∧ t n = (fun _ => true) ∧ ∃ j, pref m t ⊆ F i j := by
    intro i n s
    let v : Mat := fun k => if k = n then fun _ => true else s k
    obtain ⟨m, hm, t, ht, j, hj⟩ := closed_extension (n + 1) v (F i) (hc i) (fun a =>
      (h _).mp ⟨n+1, fun k hk => by simpa [fill, Nat.not_lt.mpr hk] using row_good (a k)⟩ i)
    refine ⟨m, t, by omega, fun k hk => ?_, ?_, j, hj⟩
    · simpa [v, ne_of_lt hk] using ht k (by omega)
    · simpa [v] using ht n (by omega)
  choose m t H using step
  let a : ℕ → ℕ × Mat := Nat.rec (0, fun _ _ => false) (fun i p => (m i p.1 p.2, t i p.1 p.2))
  have ha : ∀ i, (a i).1 < (a (i+1)).1 ∧ (a (i+1)).2 ∈ pref (a i).1 (a i).2 ∧
      (a (i+1)).2 (a i).1 = (fun _ => true) ∧ ∃ j, pref (a (i+1)).1 (a (i+1)).2 ⊆ F i j :=
    fun i => H i (a i).1 (a i).2
  have hm : Monotone (fun i => (a i).1) := monotone_nat_of_le_succ (fun i => (ha i).1.le)
  have hg : ∀ i, i ≤ (a i).1 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := (ha i).1; omega
  have hp : ∀ u v, u ≤ v → (a v).2 ∈ pref (a u).1 (a u).2 := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ v huv ih =>
      intro k hk
      exact ((ha v).2.1 k (lt_of_lt_of_le hk (hm huv))).trans (ih k hk)
  let z : Mat := fun k => (a (k+1)).2 k
  have hz : ∀ u, z ∈ pref (a u).1 (a u).2 := by
    intro u k hk
    have hmax := hp (k+1) (max (k+1) u) (le_max_left ..) k (by have := hg (k+1); omega)
    exact hmax.symm.trans (hp u _ (le_max_right ..) k hk)
  obtain ⟨N, hN⟩ := (h z).mpr (fun i => by
    obtain ⟨j, hj⟩ := (ha i).2.2.2
    exact ⟨j, hj (hz (i+1))⟩)
  have he : z (a N).1 = (fun _ => true) :=
    (hz (N+1) (a N).1 (ha N).1).trans (ha N).2.2.1
  exact bad_row (he ▸ hN (a N).1 (hg N))

def flip (z x : Mat) : Mat := fun i k => (z i k != x i k)

lemma flip_cont : Continuous (fun p : Mat × Mat => flip p.1 p.2) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro k
  have hc : Continuous (fun x : Mat => x i k) := (continuous_apply k).comp (continuous_apply i)
  have hb : Continuous (fun p : Bool × Bool => p.1 != p.2) := continuous_of_discreteTopology
  exact hb.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

lemma flip_flip (z x : Mat) : flip z (flip z x) = x := by
  funext i k
  unfold flip
  cases z i k <;> cases x i k <;> rfl

def shift (z : Mat) : Mat ≃ₜ Mat where
  toFun := flip z
  invFun := flip z
  left_inv := flip_flip z
  right_inv := flip_flip z
  continuous_toFun := flip_cont.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := flip_cont.comp (continuous_const.prodMk continuous_id)

lemma continuous_on_gdelta {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : Mat → Y} (hf : Measurable f) :
    ∃ C : Set Mat, IsGδ C ∧ Dense C ∧ ContinuousOn f C := by
  obtain ⟨b, hb⟩ := exists_seq_basis Y
  have h : ∀ n, ∃ U : Set Mat, IsOpen U ∧ (f ⁻¹' b n) =ᶠ[residual Mat] U := by
    intro n
    exact BaireMeasurableSet.iff_residualEq_isOpen.mp
      ((hf ((hb.isOpen (mem_range_self n)).measurableSet)).baireMeasurableSet)
  choose U hU using h
  have hD : ∀ n, {x : Mat | (x ∈ f ⁻¹' b n) = (x ∈ U n)} ∈ residual Mat := fun n => (hU n).2
  choose D hDsub hDG hDd using fun n => mem_residual.mp (hD n)
  let C := ⋂ n, D n
  refine ⟨C, IsGδ.iInter hDG, dense_iInter_of_Gδ hDG hDd, hb.continuousOn_iff.mpr ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨U n, (hU n).1, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hC⟩
    exact ⟨(hDsub n (mem_iInter.mp hC n)).mp hx, hC⟩
  · rintro ⟨hx, hC⟩
    exact ⟨(hDsub n (mem_iInter.mp hC n)).mpr hx, hC⟩

lemma lift_closed {Y : Type} [TopologicalSpace Y] {f : Mat → Y} {C : Set Mat}
    (hCf : ContinuousOn f C) {F : Set (Y × Y)} (hF : IsClosed F) :
    ∃ L : Set (Mat × Mat), IsClosed L ∧
      ∀ x y, x ∈ C → y ∈ C → ((x, y) ∈ L ↔ (f x, f y) ∈ F) := by
  let D : Set (Mat × Mat) := {p | p.1 ∈ C ∧ p.2 ∈ C}
  have hfc : Continuous (fun p : C => f p) := continuousOn_iff_continuous_domRestrict.mp hCf
  have hl : Continuous (fun p : D => (⟨p.val.1, p.property.1⟩ : C)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hr : Continuous (fun p : D => (⟨p.val.2, p.property.2⟩ : C)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hpre := hF.preimage ((hfc.comp hl).prodMk (hfc.comp hr))
  obtain ⟨L, hc, he⟩ := isClosed_induced_iff.mp hpre
  exact ⟨L, hc, fun x y hx hy => Set.ext_iff.mp he (⟨(x,y), ⟨hx,hy⟩⟩ : D)⟩

def goodPairs (z : Mat) (C : Set Mat) : Set Mat := C ∩ (shift z) ⁻¹' C

lemma goodPairs_G (z : Mat) {C : Set Mat} (hCG : IsGδ C) : IsGδ (goodPairs z C) :=
  hCG.inter (hCG.preimage (shift z).continuous)

lemma goodPairs_d (z : Mat) {C : Set Mat} (hCG : IsGδ C) (hCd : Dense C) : Dense (goodPairs z C) := by
  have hpre : Dense ((shift z) ⁻¹' C) := by
    intro x
    rw [mem_closure_iff]
    intro U ho hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hyC⟩ := hCd.inter_open_nonempty _ ((shift z).isOpenMap U ho)
      ⟨shift z x, mem_image_of_mem _ hx⟩
    exact ⟨y, hy, hyC⟩
  exact Dense.inter_of_Gδ hCG (hCG.preimage (shift z).continuous) hCd hpre

def fiber (z : Mat) (L : Set (Mat × Mat)) : Set Mat := (fun x => (x, flip z x)) ⁻¹' L

lemma fiber_closed (z : Mat) {L : Set (Mat × Mat)} (h : IsClosed L) : IsClosed (fiber z L) :=
  h.preimage (continuous_id.prodMk (shift z).continuous)

def code (b : ℕ → Set Mat) (U : Set Mat) (L : ℕ → Set (Mat × Mat)) (j : ℕ) : Set Mat :=
  {z | (b (Nat.unpair j).2).Nonempty ∧ b (Nat.unpair j).2 ⊆ U ∧ b (Nat.unpair j).2 ⊆ fiber z (L (Nat.unpair j).1)}

lemma code_closed (b : ℕ → Set Mat) (U : Set Mat) (L : ℕ → Set (Mat × Mat)) (hc : ∀ j, IsClosed (L j))
    (j : ℕ) : IsClosed (code b U L j) := by
  by_cases h : (b (Nat.unpair j).2).Nonempty ∧ b (Nat.unpair j).2 ⊆ U
  · have he : code b U L j = ⋂ x : b (Nat.unpair j).2,
        (fun z => (x.val, flip z x.val)) ⁻¹' L (Nat.unpair j).1 := by
      ext z
      simp [code, h.1, h.2, subset_def, fiber]
    rw [he]
    exact isClosed_iInter (fun x => (hc _).preimage
      (continuous_const.prodMk (flip_cont.comp (continuous_id.prodMk continuous_const))))
  · have he : code b U L j = ∅ := by
      ext z
      simp only [code, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hz => h ⟨hz.1, hz.2.1⟩
    rw [he]
    exact isClosed_empty

def region (z : Mat) (L : ℕ → Set (Mat × Mat)) : Set Mat := ⋃ j, interior (fiber z (L j))

lemma region_open (z : Mat) (L : ℕ → Set (Mat × Mat)) : IsOpen (region z L) :=
  isOpen_iUnion (fun _ => isOpen_interior)

lemma code_spec {b : ℕ → Set Mat} (hb : IsTopologicalBasis (range b)) {U : Set Mat} (hU : IsOpen U)
    (L : ℕ → Set (Mat × Mat)) (z : Mat) : (∃ j, z ∈ code b U L j) ↔ (U ∩ region z L).Nonempty := by
  constructor
  · rintro ⟨j, h, hsub, hf⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hsub hx, mem_iUnion.mpr ⟨_, interior_maximal hf (hb.isOpen (mem_range_self _)) hx⟩⟩
  · rintro ⟨x, hxU, hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨_, ⟨k, rfl⟩, hkb, hsub⟩ := hb.exists_subset_of_mem_open
      (show x ∈ U ∩ interior (fiber z (L j)) from ⟨hxU, hj⟩) (hU.inter isOpen_interior)
    refine ⟨Nat.pair j k, ?_⟩
    simp only [code, mem_ofPred_eq, Nat.unpair_pair]
    exact ⟨⟨x, hkb⟩, fun _ hx => (hsub hx).1, fun _ hx => interior_subset (hsub hx).2⟩

lemma flip_E0 (z x : Mat) (i : ℕ) : E0 (x i) (flip z x i) ↔ good (z i) := by
  change louveauJump Eq (x i) (flip z x i) ↔ _
  rw [tail]
  exact exists_congr (fun n => forall_congr' (fun k => imp_congr_right (fun _ => by
    unfold flip
    cases z i k <;> cases x i k <;> decide)))

lemma flip_E3 (z x : Mat) : E3 x (flip z x) ↔ P z := forall_congr' (flip_E0 z x)

lemma flip_jump (z x : Mat) : louveauJump E0 x (flip z x) ↔ Q z := by
  simp only [tail, flip_E0, Q]

def C1 (j : ℕ) : Set (Mat × Mat) := {p | ∀ n ≥ j, p.1 n = p.2 n}
def CR (i j : ℕ) : Set ((Mat × Mat) × (Mat × Mat)) := {p |
  (p.1.1, p.2.1) ∈ C1 j ∧ ∀ k ≥ j, p.1.2 i k = p.2.2 i k}

lemma C1_closed (j : ℕ) : IsClosed (C1 j) := by
  have he : C1 j = ⋂ n : {n : ℕ // j ≤ n}, {p : Mat × Mat | p.1 n = p.2 n} := by
    ext p
    simp [C1, Subtype.forall]
  rw [he]
  exact isClosed_iInter (fun n => isClosed_eq ((continuous_apply n.val).comp continuous_fst)
    ((continuous_apply n.val).comp continuous_snd))

lemma CR_closed (i j : ℕ) : IsClosed (CR i j) := by
  have he : CR i j = (fun p : (Mat × Mat) × (Mat × Mat) => (p.1.1, p.2.1)) ⁻¹' C1 j ∩
      ⋂ k : {k : ℕ // j ≤ k}, {p : (Mat × Mat) × (Mat × Mat) | p.1.2 i k = p.2.2 i k} := by
    ext p
    simp [CR, Subtype.forall]
  rw [he]
  have hk (k : ℕ) : Continuous (fun x : Mat × Mat => x.2 i k) :=
    (show Continuous (fun x : Mat => x i k) from (continuous_apply k).comp (continuous_apply i)).comp continuous_snd
  exact ((C1_closed j).preimage ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).inter (isClosed_iInter (fun k =>
    isClosed_eq ((hk k).comp continuous_fst) ((hk k).comp continuous_snd)))

lemma C1_spec (x y : Mat) : E1 x y ↔ ∃ j, (x, y) ∈ C1 j := tail Eq x y

lemma CR_spec (x y : Mat × Mat) : R x y ↔ ∀ i, ∃ j, (x,y) ∈ CR i j := by
  constructor
  · rintro ⟨h, g⟩ i
    obtain ⟨a, ha⟩ := (tail Eq _ _).mp h
    obtain ⟨b, hb⟩ := (tail Eq _ _).mp (g i)
    exact ⟨max a b, ⟨fun n hn => ha n ((le_max_left ..).trans hn),
      fun k hk => hb k ((le_max_right ..).trans hk)⟩⟩
  · intro h
    obtain ⟨j, hj⟩ := h 0
    refine ⟨(C1_spec _ _).mpr ⟨j, hj.1⟩, fun i => ?_⟩
    obtain ⟨k, hk⟩ := h i
    exact (tail Eq _ _).mpr ⟨k, hk.2⟩

set_option synthInstance.maxSize 256 in
lemma R_meas : MeasurableSet {p : (Mat × Mat) × (Mat × Mat) | R p.1 p.2} := by
  have he : {p : (Mat × Mat) × (Mat × Mat) | R p.1 p.2} = ⋂ i, ⋃ j, CR i j := by
    ext p
    simp [CR_spec]
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iUnion (fun j => (CR_closed i j).measurableSet))

lemma jump_equiv {X : Type} {E : X → X → Prop} (h : Equivalence E) : Equivalence (louveauJump E) := by
  constructor
  · exact jump_refl h.refl
  · intro x y hxy
    obtain ⟨n, hn⟩ := (tail E _ _).mp hxy
    exact (tail E _ _).mpr ⟨n, fun i hi => h.symm (hn i hi)⟩
  · intro x y z hxy hyz
    obtain ⟨n, hn⟩ := (tail E _ _).mp hxy
    obtain ⟨m, hm⟩ := (tail E _ _).mp hyz
    exact (tail E _ _).mpr ⟨max n m, fun i hi => h.trans
      (hn i ((le_max_left ..).trans hi)) (hm i ((le_max_right ..).trans hi))⟩

lemma R_eqv : Equivalence R := by
  have h1 : Equivalence E1 := jump_equiv ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have h0 : Equivalence E0 := jump_equiv ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  exact ⟨fun x => ⟨h1.refl _, fun _ => h0.refl _⟩,
    fun h => ⟨h1.symm h.1, fun i => h0.symm (h.2 i)⟩,
    fun h g => ⟨h1.trans h.1 g.1, fun i => h0.trans (h.2 i) (g.2 i)⟩⟩

lemma E3_not_E1 : ¬ BorelReducible E3 E1 := by
  rintro ⟨f, hf, h⟩
  obtain ⟨C, hCG, hCd, hCf⟩ := continuous_on_gdelta hf
  choose L hc hL using fun j => lift_closed hCf (C1_closed j)
  obtain ⟨b, hb⟩ := exists_seq_basis Mat
  apply not_P_closed (code b univ L) (code_closed b univ L hc)
  intro z
  have hs : ∀ x ∈ goodPairs z C, P z ↔ ∃ j, x ∈ fiber z (L j) := by
    intro x hx
    exact (flip_E3 z x).symm.trans ((h x (flip z x)).trans
      ((C1_spec _ _).trans (exists_congr (fun j => (hL j _ _ hx.1 hx.2).symm))))
  rw [code_spec hb isOpen_univ]
  constructor
  · intro hz
    have hd : Dense (region z L) := (goodPairs_G z hCG).dense_iUnion_interior_of_closed
      (goodPairs_d z hCG hCd) (fun j => fiber_closed z (hc j))
      (fun x hx => mem_iUnion.mpr ((hs x hx).mp hz))
    simpa only [univ_inter] using hd.nonempty
  · rintro ⟨x, _, hx⟩
    obtain ⟨y, hy, hT⟩ := (goodPairs_d z hCG hCd).inter_open_nonempty _ (region_open z L) ⟨x, hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact (hs y hT).mpr ⟨j, interior_subset hj⟩

set_option synthInstance.maxSize 256 in
lemma jump_not_R : ¬ BorelReducible (louveauJump E0) R := by
  classical
  rintro ⟨f, hf, h⟩
  obtain ⟨C, hCG, hCd, hCf⟩ := continuous_on_gdelta hf
  choose L hc hL using fun i j => lift_closed hCf (CR_closed i j)
  obtain ⟨b, hb⟩ := exists_seq_basis Mat
  let F : ℕ → ℕ → Set Mat := fun n j =>
    if (b (Nat.unpair n).2).Nonempty then code b (b (Nat.unpair n).2) (L (Nat.unpair n).1) j else univ
  apply not_Q_closed F (fun n j => by
    unfold F
    split
    · exact code_closed _ _ _ (hc _) _
    · exact isClosed_univ)
  intro z
  have hs : ∀ x ∈ goodPairs z C, Q z ↔ ∀ i, ∃ j, x ∈ fiber z (L i j) := by
    intro x hx
    exact (flip_jump z x).symm.trans ((h x (flip z x)).trans
      ((CR_spec _ _).trans (forall_congr' (fun i => exists_congr (fun j => (hL i j _ _ hx.1 hx.2).symm)))))
  constructor
  · intro hz n
    by_cases hn : (b (Nat.unpair n).2).Nonempty
    · simp only [F, if_pos hn]
      apply (code_spec hb (hb.isOpen (mem_range_self _)) _ _).mpr
      have hd : Dense (region z (L (Nat.unpair n).1)) :=
        (goodPairs_G z hCG).dense_iUnion_interior_of_closed (goodPairs_d z hCG hCd)
          (fun j => fiber_closed z (hc _ j)) (fun x hx => mem_iUnion.mpr ((hs x hx).mp hz _))
      exact hd.inter_open_nonempty _ (hb.isOpen (mem_range_self _)) hn
    · exact ⟨0, by simp [F, hn]⟩
  · intro hF
    have hd : ∀ i, Dense (region z (L i)) := by
      intro i
      apply hb.dense_iff.mpr
      rintro _ ⟨k, rfl⟩ hk
      exact (code_spec hb (hb.isOpen (mem_range_self k)) _ _).mp
        (by simpa only [F, Nat.unpair_pair, if_pos hk] using hF (Nat.pair i k))
    have hg : IsGδ (⋂ i, region z (L i)) := IsGδ.iInter (fun i => (region_open z (L i)).isGδ)
    have hi : Dense (⋂ i, region z (L i)) := dense_iInter_of_isOpen (fun i => region_open z (L i)) hd
    obtain ⟨x, hx, hx'⟩ := (Dense.inter_of_Gδ (goodPairs_G z hCG) hg (goodPairs_d z hCG hCd) hi).nonempty
    apply (hs x hx).mpr
    intro i
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hx' i)
    exact ⟨j, interior_subset hj⟩

def weave {X : Type} (x y : ℕ → X) (i : ℕ) : X := if i % 2 = 0 then x (i / 2) else y (i / 2)

lemma weave_tail {X : Type} (E : X → X → Prop) (x y u v : ℕ → X) :
    louveauJump E (weave x u) (weave y v) ↔ louveauJump E x y ∧ louveauJump E u v := by
  simp only [tail]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨⟨n, fun i hi => by simpa [weave] using h (2*i) (by omega)⟩,
      ⟨n, fun i hi => by simpa [weave, show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega] using h (2*i+1) (by omega)⟩⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨2 * max n m, fun i hi => by
      by_cases he : i % 2 = 0
      · simpa [weave, he] using hn (i/2) (by omega)
      · simpa [weave, he] using hm (i/2) (by omega)⟩

def rep (x : CantorSpace) : CantorSpace := fun k => x (Nat.unpair k).1

lemma rep_E0 (x y : CantorSpace) : E0 (rep x) (rep y) ↔ x = y := by
  change louveauJump Eq (rep x) (rep y) ↔ _
  rw [tail]
  constructor
  · rintro ⟨n, hn⟩
    funext i
    simpa [rep] using hn (Nat.pair i n) (Nat.right_le_pair i n)
  · rintro rfl
    exact ⟨0, fun _ _ => rfl⟩

def bundle (y : Mat) : ℕ → CantorSpace
  | 0 => fun _ => false
  | n+1 => weave (y n) (bundle y n)

lemma bundle_E0 (x y : Mat) (n : ℕ) : E0 (bundle x n) (bundle y n) ↔ ∀ i < n, E0 (x i) (y i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; exact jump_refl (fun _ => rfl) (bundle x 0)
  | succ n ih =>
    change louveauJump Eq (weave (x n) (bundle x n)) (weave (y n) (bundle y n)) ↔ _
    rw [weave_tail, show louveauJump Eq (bundle x n) (bundle y n) = E0 (bundle x n) (bundle y n) from rfl, ih]
    exact ⟨fun ⟨h, hh⟩ i hi => by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl; exacts [hh i hi, h],
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

lemma bundle_meas (n : ℕ) : Measurable (fun y : Mat => bundle y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply measurable_pi_lambda
    intro k
    by_cases hk : k % 2 = 0
    · simp only [bundle, weave, if_pos hk]
      exact (measurable_pi_apply (k/2)).comp (measurable_pi_apply n : Measurable (fun y : Mat => y n))
    · simp only [bundle, weave, if_neg hk]
      exact (measurable_pi_apply (k/2)).comp ih

lemma R_to_jump : BorelReducible R (louveauJump E0) := by
  refine ⟨fun x => weave (fun i => rep (x.1 i)) (bundle x.2), ?_, ?_⟩
  · apply measurable_pi_lambda
    intro i
    by_cases hi : i % 2 = 0
    · simp only [weave, if_pos hi]
      exact (measurable_pi_lambda _ (fun k => measurable_pi_apply (Nat.unpair k).1)).comp
        ((measurable_pi_apply (i/2)).comp measurable_fst)
    · simp only [weave, if_neg hi]
      exact (bundle_meas (i/2)).comp (measurable_snd : Measurable (fun x : Mat × Mat => x.2))
  intro x y
  rw [weave_tail, tail, tail]
  simp only [rep_E0, bundle_E0, R, E1, tail, E3]
  exact and_congr_right (fun _ => ⟨fun h => ⟨0, fun _ _ i _ => h i⟩,
    fun ⟨n, hn⟩ i => hn (max n (i+1)) (le_max_left ..) i (by have := le_max_right n (i+1); omega)⟩)

lemma E1_to_R : BorelReducible E1 R := by
  refine ⟨fun x => (x, fun _ _ => false), measurable_id.prodMk measurable_const, fun x y => ?_⟩
  exact ⟨fun h => ⟨h, fun _ => jump_refl (fun _ => rfl) _⟩, And.left⟩

lemma E3_to_R : BorelReducible E3 R := by
  refine ⟨fun x => (fun _ _ => false, x), measurable_const.prodMk measurable_id, fun x y => ?_⟩
  exact ⟨fun h => ⟨jump_refl (fun _ => rfl) _, h⟩, And.right⟩

def hot (x : ℕ → ℕ) : CantorSpace := fun k => decide (x (Nat.unpair k).1 = (Nat.unpair k).2)

lemma nat_to_E0 : BorelReducible (louveauJump (Eq : ℕ → ℕ → Prop)) E0 := by
  refine ⟨hot, ?_, ?_⟩
  · apply measurable_pi_lambda
    intro k
    exact (measurable_of_countable (f := fun n : ℕ => decide (n = (Nat.unpair k).2))).comp
      (measurable_pi_apply (Nat.unpair k).1)
  intro x y
  change louveauJump Eq x y ↔ louveauJump Eq (hot x) (hot y)
  simp only [tail]
  constructor
  · rintro ⟨n, hn⟩
    let g := fun i => max (Nat.pair i (x i)) (Nat.pair i (y i))
    refine ⟨(Finset.range n).sup g + 1, fun k hk => ?_⟩
    let i := (Nat.unpair k).1
    let j := (Nat.unpair k).2
    change decide (x i = j) = decide (y i = j)
    by_cases hh : n ≤ i
    · rw [hn i hh]
    · have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hb : g i ≤ (Finset.range n).sup g := Finset.le_sup (f := g) hi
      have hp : Nat.pair i j = k := Nat.pair_unpair k
      have hx : x i ≠ j := by
        intro he
        have hh' : Nat.pair i (x i) ≤ g i := le_max_left ..
        have hk' := hh'.trans hb
        rw [he, hp] at hk'
        omega
      have hy : y i ≠ j := by
        intro he
        have hh' : Nat.pair i (y i) ≤ g i := le_max_right ..
        have hk' := hh'.trans hb
        rw [he, hp] at hk'
        omega
      simp [hx, hy]
  · rintro ⟨n, hn⟩
    refine ⟨n, fun i hi => ?_⟩
    have h := hn (Nat.pair i (x i)) (hi.trans (Nat.left_le_pair i (x i)))
    simpa [hot, eq_comm] using h

lemma E0_to_nat : BorelReducible E0 (louveauJump (Eq : ℕ → ℕ → Prop)) := by
  refine ⟨fun x i => (x i).toNat, measurable_pi_lambda _ (fun i =>
    (measurable_of_countable (f := Bool.toNat)).comp (measurable_pi_apply i)), ?_⟩
  intro x y
  change louveauJump Eq x y ↔ louveauJump Eq (fun i => (x i).toNat) (fun i => (y i).toNat)
  simp only [tail]
  exact exists_congr (fun n => forall_congr' (fun i => imp_congr_right (fun _ => by cases x i <;> cases y i <;> decide)))

lemma red_trans {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop}
    (h : BorelReducible E F) (k : BorelReducible F G) : BorelReducible E G := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hk⟩ := k
  exact ⟨g ∘ f, hg.comp hf, fun x y => (he x y).trans (hk (f x) (f y))⟩

lemma red_jump {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {F : Y → Y → Prop} (h : BorelReducible E F) :
    BorelReducible (louveauJump E) (louveauJump F) := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨fun x i => f (x i), measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i)),
    fun x y => by simp only [tail, he]⟩

end OMA.JumpProof

open OMA.JumpProof

theorem OMA.solution : type_of% @OMA.S_mo_198692.main := by
  have hlow : StrictlyBorelReducible E1 R := ⟨E1_to_R, fun h => E3_not_E1 (red_trans E3_to_R h)⟩
  constructor
  · exact ⟨Mat × Mat, inferInstance, inferInstance, R, R_eqv, R_meas, hlow, R_to_jump, jump_not_R⟩
  · intro h
    have h1 := h 1
    change IsImmediateSuccessor (louveauJump (Eq : ℕ → ℕ → Prop)) E1 ∧
      IsImmediateSuccessor E1 (louveauJump (louveauJump (Eq : ℕ → ℕ → Prop))) at h1
    exact h1.2.2 ⟨Mat × Mat, inferInstance, inferInstance, R, R_eqv, R_meas, hlow,
      red_trans R_to_jump (red_jump E0_to_nat), fun hr => jump_not_R (red_trans (red_jump E0_to_nat) hr)⟩

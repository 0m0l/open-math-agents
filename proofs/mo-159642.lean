import OMAStatements.S_mo_159642

namespace OMA.S_mo_159642
open Geometry Convexity Topology
open scoped BigOperators unitInterval

lemma stable_gap {α : Ordinal} {W : Type*} (g : Ordinal → W)
    (h : ∀ b ≤ α, Order.IsSuccLimit b → ∃ c < b, ∀ d, c ≤ d → d ≤ b → g d = g b)
    {a b : Ordinal} (hab : a ≤ b) (hb : b ≤ α)
    (hn : ∀ e, a ≤ e → e < b → g e = g (Order.succ e)) : g a = g b := by
  induction b using SuccOrder.limitRecOn with
  | isMin b hm => rw [hm.eq_of_le hab]
  | succ b _ ih =>
    have h' : b ≤ α := (Order.le_succ b).trans hb
    rcases lt_or_eq_of_le hab with hh | hh
    · have hba := (Order.lt_succ_iff_of_not_isMax (not_isMax b)).1 hh
      exact (ih hba h' (fun e hae heb => hn e hae (heb.trans_le (Order.le_succ b)))).trans
        (hn b hba (Order.lt_succ b))
    · rw [hh]
  | isSuccLimit b hl ih =>
    rcases hab.eq_or_lt with rfl | hab
    · rfl
    obtain ⟨c, hc, he⟩ := h b hb hl
    have hm : max a c < b := max_lt hab hc
    exact (ih _ hm (le_max_left _ _) (hm.le.trans hb)
      (fun e hae he' => hn e hae (he'.trans hm))).trans
        (he _ (le_max_right _ _) hm.le)

lemma finite_changes {α : Ordinal} {W : Type*} (g : Ordinal → W)
    (h : ∀ b ≤ α, Order.IsSuccLimit b → ∃ c < b, ∀ d, c ≤ d → d ≤ b → g d = g b) :
    {e | e < α ∧ g e ≠ g (Order.succ e)}.Finite := by
  suffices hh : ∀ b ≤ α, {e | e < b ∧ g e ≠ g (Order.succ e)}.Finite from hh α le_rfl
  intro b
  induction b using SuccOrder.limitRecOn with
  | isMin b hm =>
    intro hb
    apply Set.finite_empty.subset
    intro e he
    exact (he.1.not_ge (hm he.1.le)).elim
  | succ b _ ih =>
    intro hb
    apply ((ih ((Order.le_succ b).trans hb)).insert b).subset
    intro e he
    rcases lt_or_eq_of_le ((Order.lt_succ_iff_of_not_isMax (not_isMax b)).1 he.1) with hh | rfl
    · exact Or.inr ⟨hh, he.2⟩
    · exact Or.inl rfl
  | isSuccLimit b hl ih =>
    intro hb
    obtain ⟨c, hc, he⟩ := h b hb hl
    apply (ih c hc (hc.le.trans hb)).subset
    intro e he'
    refine ⟨lt_of_not_ge (fun hh => he'.2 ?_), he'.2⟩
    exact (he e hh he'.1.le).trans (he _ (hh.trans (Order.le_succ e)) (Order.succ_le_of_lt he'.1)).symm

noncomputable def cut (E : Finset Ordinal) (m : Ordinal → ℝ) (a : Ordinal) : ℝ := by
  classical
  exact ∑ e ∈ E.filter (· < a), m e

lemma cut_nonneg (E : Finset Ordinal) {m : Ordinal → ℝ} (hm : ∀ e, 0 ≤ m e) (a : Ordinal) :
    0 ≤ cut E m a := Finset.sum_nonneg fun e _ => hm e

lemma cut_mono (E : Finset Ordinal) {m : Ordinal → ℝ} (hm : ∀ e, 0 ≤ m e) :
    Monotone (cut E m) := by
  classical
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.trans_le hab⟩
  · exact fun e _ _ => hm e

lemma cut_succ (E : Finset Ordinal) {m : Ordinal → ℝ} (hm : ∀ e ∉ E, m e = 0) (a : Ordinal) :
    cut E m (Order.succ a) = cut E m a + m a := by
  classical
  unfold cut
  by_cases ha : a ∈ E
  · have he : E.filter (· < Order.succ a) = insert a (E.filter (· < a)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Order.lt_succ_iff_of_not_isMax (not_isMax a)]
      constructor
      · rintro ⟨he, hea⟩
        exact hea.lt_or_eq.elim (fun h => Or.inr ⟨he, h⟩) Or.inl
      · rintro (rfl | ⟨he, h⟩)
        · exact ⟨ha, le_rfl⟩
        · exact ⟨he, h.le⟩
    rw [he, Finset.sum_insert (fun hh => (Finset.mem_filter.mp hh).2.false), add_comm]
  · have he : E.filter (· < Order.succ a) = E.filter (· < a) := by
      ext e
      simp only [Finset.mem_filter, Order.lt_succ_iff_of_not_isMax (not_isMax a)]
      exact ⟨fun ⟨he, h⟩ => ⟨he, h.lt_of_ne (fun h' => ha (h' ▸ he))⟩,
        fun ⟨he, h⟩ => ⟨he, h.le⟩⟩
    rw [he, hm a ha, add_zero]

lemma cut_extend {E D : Finset Ordinal} (hED : E ⊆ D) {m : Ordinal → ℝ}
    (hm : ∀ e ∉ E, m e = 0) (a : Ordinal) : cut E m a = cut D m a := by
  classical
  apply Finset.sum_subset
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨hED he.1, he.2⟩
  · intro e he he'
    exact hm e (fun h => he' (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp he).2⟩))

lemma cut_cover (E : Finset Ordinal) {m : Ordinal → ℝ}
    {z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ ∑ e ∈ E, m e) (he : E.Nonempty) :
    ∃ e ∈ E, cut E m e ≤ z ∧ z ≤ cut E m e + m e := by
  classical
  induction E using Finset.induction_on_min generalizing z with
  | empty => simp at he
  | @insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt _ h).false
    have hcut : cut (insert a s) m a = 0 := by
      unfold cut
      have : (insert a s).filter (· < a) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | hb, ht⟩
        · exact lt_irrefl _ ht
        · exact (hlt b hb).not_gt ht
      rw [this, Finset.sum_empty]
    by_cases hza : z ≤ m a
    · exact ⟨a, Finset.mem_insert_self _ _, hcut ▸ hz, hcut ▸ by simpa using hza⟩
    · rw [Finset.sum_insert ha] at hzt
      have hne : s.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, add_zero] at hzt
        exact hza hzt
      obtain ⟨b, hb, hb₁, hb₂⟩ := ih (z := z - m a) (by linarith) (by linarith) hne
      have hc : cut (insert a s) m b = m a + cut s m b := by
        unfold cut
        rw [Finset.filter_insert, if_pos (hlt b hb), Finset.sum_insert (fun h => ha (Finset.mem_filter.mp h).1)]
      exact ⟨b, Finset.mem_insert_of_mem hb, by linarith, by linarith⟩

lemma solve_affine {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ a + b) (h : 0 ≤ b) :
    ∃ u : I, a + (u : ℝ) * b = z := by
  rcases h.eq_or_lt with he | hp
  · refine ⟨0, ?_⟩
    change a + 0 * b = z
    linarith
  · refine ⟨⟨(z-a)/b, div_nonneg (sub_nonneg.mpr ha) h, (div_le_iff₀ hp).2 (by linarith)⟩, ?_⟩
    change a + (z-a)/b*b = z
    rw [div_mul_cancel₀ _ hp.ne']
    ring

noncomputable instance simplexTopology {V : Type*} : TopologicalSpace (StdSimplex ℝ V) :=
  TopologicalSpace.induced (fun (p : StdSimplex ℝ V) (v : V) => p.weights v) inferInstance

lemma simplex_embedding {V : Type*} : IsEmbedding (fun (p : StdSimplex ℝ V) (v : V) => p.weights v) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro x y h
  exact StdSimplex.ext (Finsupp.ext (congrFun h))

instance simplexT2 {V : Type*} : T2Space (StdSimplex ℝ V) := simplex_embedding.t2Space

instance simplexCompact {V : Type*} [Fintype V] : CompactSpace (StdSimplex ℝ V) := by
  constructor
  apply simplex_embedding.isCompact_iff.mpr
  rw [Set.image_univ]
  convert isCompact_stdSimplex ℝ V using 1
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.nonneg, by simpa [Finsupp.sum_fintype] using p.total⟩
  · intro h
    let w : V →₀ ℝ := Finsupp.equivFunOnFinite.symm x
    have hw : (w : V → ℝ) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
    refine ⟨⟨w, ?_, ?_⟩, hw⟩
    · intro v
      exact congrFun hw v ▸ h.1 v
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ i, (w : V → ℝ) i = 1
      rw [hw]
      exact h.2

noncomputable abbrev weakT {V : Type*} (K : AbstractSimplicialComplex V) : TopologicalSpace (RealizationPoints K) :=
  ⨆ s : {s : Finset V // s ∈ K}, TopologicalSpace.coinduced (simplexInclusion K s) simplexTopology

noncomputable abbrev face {V : Type*} {K : AbstractSimplicialComplex V} (s : {s : Finset V // s ∈ K}) :
    StdSimplex ℝ ↥s.val → Realization K := WithTopology.toTopology _ ∘ simplexInclusion K s

lemma face_cont {V : Type*} {K : AbstractSimplicialComplex V} (s : {s : Finset V // s ∈ K}) :
    Continuous (face s) := by
  letI : TopologicalSpace (RealizationPoints K) := weakT K
  apply (WithTopology.continuous_toTopology (weakT K)).comp
  rw [continuous_iff_coinduced_le]
  exact le_iSup (fun a : {s : Finset V // s ∈ K} => TopologicalSpace.coinduced (simplexInclusion K a) simplexTopology) s

lemma weak_cont {V Y : Type*} {K : AbstractSimplicialComplex V} [TopologicalSpace Y]
    (g : Realization K → Y) (h : ∀ s, Continuous (g ∘ face s)) : Continuous g := by
  letI : TopologicalSpace (RealizationPoints K) := weakT K
  have hh : Continuous (g ∘ WithTopology.toTopology (weakT K)) := by
    apply continuous_iSup_dom.mpr
    intro s
    exact continuous_coinduced_dom.mpr (h s)
  exact hh.comp (WithTopology.continuous_ofTopology (weakT K))

lemma weak_prod {V Y : Type*} {K : AbstractSimplicialComplex V} [TopologicalSpace Y]
    (g : I × Realization K → Y)
    (h : ∀ s : {s : Finset V // s ∈ K}, Continuous fun (p : I × StdSimplex ℝ ↥s.val) => g (p.1, face s p.2)) :
    Continuous g := by
  have hx (x : Realization K) : Continuous (fun t : I => g (t, x)) := by
    obtain ⟨s, hs, p, hp⟩ := x.ofTopology.property
    have he : face ⟨s, hs⟩ p = x := by
      have hsub : (face ⟨s, hs⟩ p).ofTopology = x.ofTopology := Subtype.ext hp
      exact (WithTopology.ofTopology_inj _).mp hsub
    rw [← he]
    exact (h ⟨s, hs⟩).comp (continuous_id.prodMk continuous_const)
  let G : Realization K → ContinuousMap I Y := fun x => ⟨fun t => g (t,x), hx x⟩
  have hG : Continuous G := weak_cont G fun s =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((h s).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

lemma continuous_of_param {X Y Z ι : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Z] (E : Finset ι)
    (A : ι → Z → X) (g : X → Y) (ha : ∀ i ∈ E, Continuous (A i))
    (hg : ∀ i ∈ E, Continuous (g ∘ A i)) (hs : ∀ x, ∃ i ∈ E, ∃ z, A i z = x) :
    Continuous g := by
  rw [continuous_iff_isClosed]
  intro U hU
  have he : g ⁻¹' U = ⋃ i ∈ (E : Set ι), A i '' ((g ∘ A i) ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Function.comp_apply, Finset.mem_coe]
    constructor
    · intro hx
      obtain ⟨i, hi, z, rfl⟩ := hs x
      exact ⟨i, hi, z, hx, rfl⟩
    · rintro ⟨i, _, z, hz, rfl⟩
      exact hz
  rw [he]
  exact E.finite_toSet.isClosed_biUnion fun i hi =>
    (((hU.preimage (hg i hi)).isCompact).image (ha i hi)).isClosed

lemma cont_weights {Y X : Type*} [TopologicalSpace X] {a : X → StdSimplex ℝ Y}
    (ha : Continuous a) (v : Y) : Continuous fun x => (a x).weights v :=
  (continuous_pi_iff.mp (continuous_induced_rng.mp ha)) v

lemma cont_simplex_map {X Y : Type*} [Fintype X] (f : X → Y) : Continuous (StdSimplex.map (R := ℝ) f) := by
  classical
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro v
  have hh (p : StdSimplex ℝ X) : (StdSimplex.map f p).weights v =
      ∑ x, (Finsupp.single (f x) (p.weights x)) v := by
    rw [StdSimplex.weights_map]
    unfold Finsupp.mapDomain
    rw [Finsupp.sum_fintype]
    · simp
    · simp
  change Continuous (fun p => (StdSimplex.map f p).weights v)
  simp only [hh]
  exact continuous_finsetSum _ fun x _ => by
    by_cases h : f x = v
    · simpa [Finsupp.single_apply, h] using cont_weights (a := id) continuous_id x
    · simpa [Finsupp.single_apply, h, Ne.symm h] using (continuous_const : Continuous fun _ : StdSimplex ℝ X => (0 : ℝ))

noncomputable def mix {Y : Type*} (u : I) (p q : StdSimplex ℝ Y) : StdSimplex ℝ Y :=
  convexCombPair (1 - (u : ℝ)) (u : ℝ) (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel 1 _) p q

lemma mix_weights {Y : Type*} (u : I) (p q : StdSimplex ℝ Y) :
    (mix u p q).weights = (1 - (u : ℝ)) • p.weights + (u : ℝ) • q.weights := by
  simp [mix, StdSimplex.weights_convexCombPair]

@[simp] lemma mix_zero {Y : Type*} (p q : StdSimplex ℝ Y) : mix 0 p q = p := by
  apply StdSimplex.ext
  simp [mix_weights]

@[simp] lemma mix_one {Y : Type*} (p q : StdSimplex ℝ Y) : mix 1 p q = q := by
  apply StdSimplex.ext
  simp [mix_weights]

@[simp] lemma mix_same {Y : Type*} (u : I) (p : StdSimplex ℝ Y) : mix u p p = p := by
  apply StdSimplex.ext
  rw [mix_weights, ← add_smul, sub_add_cancel, one_smul]

lemma map_mix {X Y : Type*} (f : X → Y) (u : I) (p q : StdSimplex ℝ X) :
    StdSimplex.map f (mix u p q) = mix u (StdSimplex.map f p) (StdSimplex.map f q) := by
  apply StdSimplex.ext
  simp [mix_weights, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

lemma continuous_mixing {X Y : Type*} [TopologicalSpace X]
    (u : X → I) (a b : X → StdSimplex ℝ Y) (hu : Continuous u)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => mix (u x) (a x) (b x) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro y
  simp only [Function.comp_apply, mix_weights, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact ((continuous_const.sub (continuous_subtype_val.comp hu)).mul (cont_weights ha y)).add
    ((continuous_subtype_val.comp hu).mul (cont_weights hb y))

noncomputable def pool {V : Type*} (C : V → Finset Ordinal) (s : Finset V) : Finset Ordinal := by
  classical
  exact s.biUnion C

lemma pool_mem {V : Type*} (C : V → Finset Ordinal) (s : Finset V) (e : Ordinal) :
    e ∈ pool C s ↔ ∃ v ∈ s, e ∈ C v := by
  classical
  exact Finset.mem_biUnion

noncomputable def mass {V : Type*} (C : V → Finset Ordinal) (x : StdSimplex ℝ V) (e : Ordinal) : ℝ := by
  classical
  exact x.weights.sum fun v r => if e ∈ C v then r else 0

lemma mass_nonneg {V : Type*} (C : V → Finset Ordinal) (x : StdSimplex ℝ V) (e : Ordinal) :
    0 ≤ mass C x e := by
  classical
  apply Finset.sum_nonneg
  intro v _
  change 0 ≤ if e ∈ C v then x.weights v else 0
  split_ifs
  · exact x.nonneg v
  · exact le_rfl

lemma mass_off {V : Type*} (C : V → Finset Ordinal) (x : StdSimplex ℝ V) (e : Ordinal)
    (he : e ∉ pool C x.weights.support) : mass C x e = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro v hv
  exact if_neg (fun h => he ((pool_mem C _ e).mpr ⟨v, hv, h⟩))

lemma mass_pos {V : Type*} (C : V → Finset Ordinal) (x : StdSimplex ℝ V) (e : Ordinal)
    {v : V} (hv : v ∈ x.weights.support) (he : e ∈ C v) : 0 < mass C x e := by
  classical
  have hp := lt_of_le_of_ne (x.nonneg v) (Ne.symm (Finsupp.mem_support_iff.mp hv))
  unfold mass Finsupp.sum
  have hh : (if e ∈ C v then x.weights v else 0) ≤
      ∑ a ∈ x.weights.support, (if e ∈ C a then x.weights a else 0) := by
    apply Finset.single_le_sum _ hv
    intro a _
    split_ifs
    · exact x.nonneg a
    · rfl
  rw [if_pos he] at hh
  exact hp.trans_le hh

lemma mass_all {V : Type*} (C : V → Finset Ordinal) (x : StdSimplex ℝ V) (e : Ordinal)
    (he : ∀ v, e ∈ C v) : mass C x e = 1 := by
  classical
  simpa [mass, he] using x.total

lemma mass_local {V : Type*} (C : V → Finset Ordinal) (s : Finset V) (p : StdSimplex ℝ ↥s) (e : Ordinal) :
    mass C (StdSimplex.map Subtype.val p) e = ∑ v : ↥s, (if e ∈ C v.val then p.weights v else 0) := by
  classical
  unfold mass
  rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index_inj Subtype.val_injective, Finsupp.sum_fintype]
  simp

structure Movie {V W : Type*} (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) (α : Ordinal) where
  maps : Ordinal → SimplicialMap K L
  step : ∀ e ≤ α, Contiguous (maps e) (maps (Order.succ e))
  last : maps (Order.succ α) = maps α
  lim : ∀ (v : V) b, b ≤ α → Order.IsSuccLimit b →
    ∃ c < b, ∀ d, c ≤ d → d ≤ b → (maps d).val v = (maps b).val v

namespace Movie
variable {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
variable {α : Ordinal} (M : Movie K L α)

noncomputable def changes (v : V) : Finset Ordinal := by
  classical
  exact insert α (finite_changes (fun e => (M.maps e).val v) (M.lim v)).toFinset

lemma mem_changes (v : V) (e : Ordinal) :
    e ∈ M.changes v ↔ e = α ∨ e < α ∧ (M.maps e).val v ≠ (M.maps (Order.succ e)).val v := by
  classical
  simp [changes]

noncomputable def tick (x : StdSimplex ℝ V) : Ordinal → ℝ :=
  cut (pool M.changes x.weights.support) (mass M.changes x)

lemma tick_mono (x : StdSimplex ℝ V) : Monotone (M.tick x) :=
  cut_mono _ (mass_nonneg _ _)

lemma tick_nonneg (x : StdSimplex ℝ V) (e : Ordinal) : 0 ≤ M.tick x e :=
  cut_nonneg _ (mass_nonneg _ _) _

lemma tick_succ (x : StdSimplex ℝ V) (e : Ordinal) :
    M.tick x (Order.succ e) = M.tick x e + mass M.changes x e := cut_succ _ (mass_off _ _) _

lemma tick_bot (x : StdSimplex ℝ V) : M.tick x ⊥ = 0 := by
  classical
  simp [tick, cut]

lemma finish_pos (x : StdSimplex ℝ V) : 0 < M.tick x (Order.succ α) := by
  rw [M.tick_succ, mass_all _ _ _ (fun v => (M.mem_changes v α).mpr (Or.inl rfl))]
  linarith [M.tick_nonneg x α]

lemma local_tick (x : StdSimplex ℝ V) {s : Finset V} (hs : x.weights.support ⊆ s) (e : Ordinal) :
    M.tick x e = cut (insert α (pool M.changes s)) (mass M.changes x) e := by
  classical
  apply cut_extend _ (mass_off _ _) _
  intro d hd
  obtain ⟨v, hv, h⟩ := (pool_mem _ _ _).mp hd
  exact Finset.mem_insert_of_mem ((pool_mem _ _ _).mpr ⟨v, hs hv, h⟩)

lemma local_bound (s : Finset V) {e : Ordinal} (he : e ∈ insert α (pool M.changes s)) : e ≤ α := by
  classical
  rcases Finset.mem_insert.mp he with rfl | he
  · exact le_rfl
  · obtain ⟨v, _, hv⟩ := (pool_mem _ _ _).mp he
    rcases (M.mem_changes v e).mp hv with rfl | h
    · exact le_rfl
    · exact h.1.le

noncomputable def time (x : StdSimplex ℝ V) (e : Set.Iic α) (u : I) : I := by
  refine ⟨(M.tick x e.val + (u : ℝ) * mass M.changes x e.val) / M.tick x (Order.succ α), ?_, ?_⟩
  · exact div_nonneg (add_nonneg (M.tick_nonneg x _) (mul_nonneg u.2.1 (mass_nonneg _ _ _))) (M.finish_pos x).le
  · apply (div_le_iff₀ (M.finish_pos x)).2
    rw [one_mul]
    calc
      _ ≤ M.tick x e.val + mass M.changes x e.val := add_le_add_right (mul_le_of_le_one_left (mass_nonneg _ _ _) u.2.2) _
      _ = M.tick x (Order.succ e.val) := (M.tick_succ x e.val).symm
      _ ≤ _ := M.tick_mono x (Order.succ_mono e.property)

lemma support_face (s : Finset V) (p : StdSimplex ℝ ↥s) :
    (StdSimplex.map Subtype.val p).weights.support ⊆ s := by
  intro v hv
  exact (Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hv)).elim fun w hw => hw ▸ w.property

lemma time_cover (x : StdSimplex ℝ V) {s : Finset V} (hs : x.weights.support ⊆ s) (t : I) :
    ∃ e : Set.Iic α, e.val ∈ insert α (pool M.changes s) ∧ ∃ u, M.time x e u = t := by
  classical
  let E := insert α (pool M.changes s)
  let z := (t : ℝ) * M.tick x (Order.succ α)
  have ht : M.tick x (Order.succ α) = ∑ e ∈ E, mass M.changes x e := by
    rw [M.local_tick x hs]
    unfold cut
    have hh : E.filter (· < Order.succ α) = E := Finset.filter_true_of_mem fun e he =>
      (M.local_bound s he).trans_lt (Order.lt_succ α)
    exact congrArg (fun S : Finset Ordinal => ∑ e ∈ S, mass M.changes x e) hh
  have hz : z ≤ ∑ e ∈ E, mass M.changes x e :=
    (mul_le_of_le_one_left (M.finish_pos x).le t.2.2).trans_eq ht
  obtain ⟨e, he, h₁, h₂⟩ := cut_cover E (z := z) (mul_nonneg t.2.1 (M.finish_pos x).le)
    hz ⟨α, Finset.mem_insert_self _ _⟩
  rw [← M.local_tick x hs] at h₁ h₂
  obtain ⟨u, hu⟩ := solve_affine h₁ h₂ (mass_nonneg M.changes x e)
  refine ⟨⟨e, M.local_bound s he⟩, he, u, Subtype.ext ?_⟩
  exact (div_eq_iff (M.finish_pos x).ne').2 hu

lemma flat_map (x : StdSimplex ℝ V) {a b : Ordinal} (hab : a ≤ b) (hb : b ≤ α)
    (ht : M.tick x a = M.tick x b) : StdSimplex.map (M.maps a).val x = StdSimplex.map (M.maps b).val x := by
  apply StdSimplex.ext
  apply Finsupp.mapDomain_congr
  intro v hv
  apply stable_gap (fun e => (M.maps e).val v) (M.lim v) hab hb
  intro e hae heb
  by_contra hn
  have hm := mass_pos M.changes x e hv ((M.mem_changes v e).mpr (Or.inr ⟨heb.trans_le hb, hn⟩))
  have h₁ := M.tick_mono x hae
  have h₂ := M.tick_mono x (Order.succ_le_of_lt heb)
  rw [M.tick_succ] at h₂
  linarith

lemma zero_map (x : StdSimplex ℝ V) (e : Set.Iic α) (h : mass M.changes x e.val = 0) :
    StdSimplex.map (M.maps e.val).val x = StdSimplex.map (M.maps (Order.succ e.val)).val x := by
  have hle : e.val ≤ α := e.property
  rcases lt_or_eq_of_le hle with he | he
  · apply M.flat_map x (Order.le_succ _) (Order.succ_le_of_lt he)
    rw [M.tick_succ, h, add_zero]
  · rw [he, M.last]

noncomputable def value (x : StdSimplex ℝ V) (e : Set.Iic α) (u : I) : StdSimplex ℝ W :=
  mix u (StdSimplex.map (M.maps e.val).val x) (StdSimplex.map (M.maps (Order.succ e.val)).val x)

lemma value_unique (x : StdSimplex ℝ V) (e d : Set.Iic α) (u v : I)
    (h : M.time x e u = M.time x d v) : M.value x e u = M.value x d v := by
  wlog hle : e.val ≤ d.val generalizing e d u v
  · exact (this d e v u h.symm (le_of_not_ge hle)).symm
  have h' : M.tick x e.val + (u : ℝ) * mass M.changes x e.val =
      M.tick x d.val + (v : ℝ) * mass M.changes x d.val := by
    have hh := congrArg Subtype.val h
    change (_ : ℝ) / M.tick x (Order.succ α) = _ / M.tick x (Order.succ α) at hh
    exact (div_left_inj' (M.finish_pos x).ne').mp hh
  rcases hle.eq_or_lt with he | he
  · obtain rfl : e = d := Subtype.ext he
    by_cases hm : mass M.changes x e.val = 0
    · simp [value, M.zero_map x e hm]
    · obtain rfl : u = v := Subtype.ext (mul_right_cancel₀ hm (add_left_cancel h'))
      rfl
  have hsucc := Order.succ_le_of_lt he
  have hs := M.tick_mono x hsucc
  rw [M.tick_succ] at hs
  have h₁ := mul_le_of_le_one_left (mass_nonneg M.changes x e.val) u.2.2
  have h₂ := mul_nonneg v.2.1 (mass_nonneg M.changes x d.val)
  have hgap : M.tick x (Order.succ e.val) = M.tick x d.val := by rw [M.tick_succ]; linarith
  have ha : M.value x e u = StdSimplex.map (M.maps (Order.succ e.val)).val x := by
    by_cases hm : mass M.changes x e.val = 0
    · simp [value, M.zero_map x e hm]
    · have hu : u = 1 := Subtype.ext (mul_right_cancel₀ hm (by change (u : ℝ) * _ = 1 * _; linarith))
      simp [value, hu]
  have hb : M.value x d v = StdSimplex.map (M.maps d.val).val x := by
    by_cases hm : mass M.changes x d.val = 0
    · simp [value, M.zero_map x d hm]
    · have hv : v = 0 := Subtype.ext (mul_right_cancel₀ hm (by change (v : ℝ) * _ = 0 * _; linarith))
      simp [value, hv]
  rw [ha, hb]
  exact M.flat_map x hsucc d.property hgap

noncomputable def targetFace (s : {s : Finset V // s ∈ K}) (e : Set.Iic α) : {r : Finset W // r ∈ L} := by
  classical
  exact ⟨s.val.image (M.maps e.val).val ∪ s.val.image (M.maps (Order.succ e.val)).val, M.step e.val e.property s.val s.property⟩

noncomputable def leftV (s : {s : Finset V // s ∈ K}) (e : Set.Iic α) : ↥s.val → ↥(M.targetFace s e).val := by
  classical
  intro v
  exact ⟨(M.maps e.val).val v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ v.2)⟩

noncomputable def rightV (s : {s : Finset V // s ∈ K}) (e : Set.Iic α) : ↥s.val → ↥(M.targetFace s e).val := by
  classical
  intro v
  exact ⟨(M.maps (Order.succ e.val)).val v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ v.2)⟩

noncomputable def localValue (s : {s : Finset V // s ∈ K}) (e : Set.Iic α) (p : StdSimplex ℝ ↥s.val) (u : I) :
    StdSimplex ℝ ↥(M.targetFace s e).val := mix u (StdSimplex.map (M.leftV s e) p) (StdSimplex.map (M.rightV s e) p)

lemma localValue_map (s : {s : Finset V // s ∈ K}) (e : Set.Iic α) (p : StdSimplex ℝ ↥s.val) (u : I) :
    StdSimplex.map Subtype.val (M.localValue s e p u) = M.value (StdSimplex.map Subtype.val p) e u := by
  simp only [localValue, value, map_mix, StdSimplex.map_map]
  rfl

noncomputable def blend (x : Realization K) (e : Set.Iic α) (u : I) : Realization L := by
  refine WithTopology.toTopology _ ⟨M.value x.ofTopology.val e u, ?_⟩
  obtain ⟨s, hs, p, hp⟩ := x.ofTopology.property
  exact ⟨_, (M.targetFace ⟨s, hs⟩ e).property, M.localValue ⟨s, hs⟩ e p u,
    (M.localValue_map ⟨s, hs⟩ e p u).trans (congrArg (fun y => M.value y e u) hp)⟩

lemma has_time (q : I × Realization K) : ∃ e : Set.Iic α, ∃ u, M.time q.2.ofTopology.val e u = q.1 := by
  obtain ⟨e, _, u, hu⟩ := M.time_cover q.2.ofTopology.val (s := q.2.ofTopology.val.weights.support) (fun _ h => h) q.1
  exact ⟨e, u, hu⟩

noncomputable def out (q : I × Realization K) : Realization L :=
  M.blend q.2 (M.has_time q).choose (M.has_time q).choose_spec.choose

lemma out_eq (x : Realization K) (e : Set.Iic α) (u : I) :
    M.out (M.time x.ofTopology.val e u, x) = M.blend x e u := by
  apply (WithTopology.ofTopology_inj _).mp
  apply Subtype.ext
  exact M.value_unique x.ofTopology.val _ _ _ _ (M.has_time (_,x)).choose_spec.choose_spec

lemma cont_tick (s : Finset V) (e : Ordinal) :
    Continuous (fun p : StdSimplex ℝ ↥s => M.tick (StdSimplex.map Subtype.val p) e) := by
  classical
  simp only [M.local_tick _ (support_face s _), cut, mass_local]
  apply continuous_finsetSum
  intro d _
  apply continuous_finsetSum
  intro v _
  by_cases hv : d ∈ M.changes v.val
  · simpa only [if_pos hv, id_eq] using cont_weights (a := id) continuous_id v
  · simpa only [if_neg hv] using (continuous_const : Continuous fun _ : StdSimplex ℝ ↥s => (0 : ℝ))

lemma cont_time (s : Finset V) (e : Set.Iic α) :
    Continuous (fun q : I × StdSimplex ℝ ↥s => M.time (StdSimplex.map Subtype.val q.2) e q.1) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : I × StdSimplex ℝ ↥s =>
    (M.tick (StdSimplex.map Subtype.val q.2) e.val + (q.1 : ℝ) * mass M.changes (StdSimplex.map Subtype.val q.2) e.val) /
    M.tick (StdSimplex.map Subtype.val q.2) (Order.succ α))
  have hm : Continuous (fun p : StdSimplex ℝ ↥s => mass M.changes (StdSimplex.map Subtype.val p) e.val) := by
    classical
    simp only [mass_local]
    apply continuous_finsetSum
    intro v _
    by_cases hv : e.val ∈ M.changes v.val
    · simpa only [if_pos hv, id_eq] using cont_weights (a := id) continuous_id v
    · simpa only [if_neg hv] using (continuous_const : Continuous fun _ : StdSimplex ℝ ↥s => (0 : ℝ))
  exact (((M.cont_tick s e.val).comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul (hm.comp continuous_snd))).div
    ((M.cont_tick s _).comp continuous_snd) (fun q => (M.finish_pos (StdSimplex.map Subtype.val q.2)).ne')

lemma cont_out : Continuous M.out := by
  classical
  apply weak_prod
  intro s
  let E := insert α (pool M.changes s.val)
  let D := E.attach
  let idx : ↥E → Set.Iic α := fun e => ⟨e.val, M.local_bound _ e.property⟩
  let G : I × StdSimplex ℝ ↥s.val → Realization L := fun p => M.out (p.1, face s p.2)
  let A : ↥E → (I × StdSimplex ℝ ↥s.val) → (I × StdSimplex ℝ ↥s.val) :=
    fun e q => (M.time (StdSimplex.map Subtype.val q.2) (idx e) q.1, q.2)
  change Continuous G
  apply continuous_of_param D A
  · intro e _
    exact (M.cont_time s.val (idx e)).prodMk continuous_snd
  · intro e _
    have he : G ∘ A e = fun q => face (M.targetFace s (idx e)) (M.localValue s (idx e) q.2 q.1) := by
      funext q
      change M.out (M.time (face s q.2).ofTopology.val (idx e) q.1, face s q.2) = _
      rw [M.out_eq]
      apply (WithTopology.ofTopology_inj _).mp
      apply Subtype.ext
      exact (M.localValue_map s (idx e) q.2 q.1).symm
    rw [he]
    exact (face_cont (M.targetFace s (idx e))).comp
      (continuous_mixing (fun q : I × StdSimplex ℝ ↥s.val => q.1)
        (fun q => StdSimplex.map (M.leftV s (idx e)) q.2)
        (fun q => StdSimplex.map (M.rightV s (idx e)) q.2)
        continuous_fst ((cont_simplex_map (M.leftV s (idx e))).comp continuous_snd)
        ((cont_simplex_map (M.rightV s (idx e))).comp continuous_snd))
  · intro q
    obtain ⟨e, he, u, hu⟩ := M.time_cover (StdSimplex.map Subtype.val q.2) (support_face s.val q.2) q.1
    exact ⟨⟨e.val, he⟩, Finset.mem_attach _ _, (u,q.2), Prod.ext hu rfl⟩

lemma out_zero (x : Realization K) : (M.out (0,x)).ofTopology.val = StdSimplex.map (M.maps ⊥).val x.ofTopology.val := by
  let e : Set.Iic α := ⟨⊥, show (⊥ : Ordinal) ≤ α from bot_le⟩
  have h : M.time x.ofTopology.val e 0 = 0 := by
    apply Subtype.ext
    change (M.tick x.ofTopology.val ⊥ + 0 * _) / _ = 0
    rw [M.tick_bot, zero_mul, add_zero, zero_div]
  rw [← h, M.out_eq]
  exact mix_zero _ _

lemma out_one (x : Realization K) : (M.out (1,x)).ofTopology.val = StdSimplex.map (M.maps α).val x.ofTopology.val := by
  let e : Set.Iic α := ⟨α, show α ≤ α from le_rfl⟩
  have h : M.time x.ofTopology.val e 1 = 1 := by
    apply Subtype.ext
    change (M.tick x.ofTopology.val α + 1 * _) / _ = 1
    rw [one_mul, ← M.tick_succ, div_self (M.finish_pos _).ne']
  rw [← h, M.out_eq]
  change mix 1 (StdSimplex.map (M.maps α).val x.ofTopology.val)
    (StdSimplex.map (M.maps (Order.succ α)).val x.ofTopology.val) = _
  rw [mix_one, M.last]

end Movie
end OMA.S_mo_159642

open OMA.S_mo_159642
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_159642.main := by
  classical
  intro V W K L α f hs hl
  let F : Ordinal → SimplicialMap K L := fun e => if h : e ≤ α then f ⟨e,h⟩ else f ⟨α,show α ≤ α from le_rfl⟩
  have hF (e : Ordinal) (he : e ≤ α) : F e = f ⟨e, he⟩ := dif_pos he
  have hlast : F (Order.succ α) = F α := by
    rw [hF α le_rfl]
    exact dif_neg (Order.lt_succ α).not_ge
  have hstep (e : Ordinal) (he : e ≤ α) : Contiguous (F e) (F (Order.succ e)) := by
    rcases he.lt_or_eq with h | rfl
    · rw [hF _ he, hF _ (Order.succ_le_of_lt h)]
      exact hs e h
    · rw [hlast]
      intro s hh
      rw [Finset.union_self]
      exact (F _).property s hh
  have hlim (v : V) (b : Ordinal) (hb : b ≤ α) (h : Order.IsSuccLimit b) :
      ∃ c < b, ∀ d, c ≤ d → d ≤ b → (F d).val v = (F b).val v := by
    obtain ⟨c, hc, h⟩ := hl ⟨b,hb⟩ h v
    refine ⟨c.val, hc, ?_⟩
    intro d hcd hdb
    rcases hdb.lt_or_eq with hd | rfl
    · rw [hF d (hdb.trans hb), hF b hb]
      exact (h ⟨d,hdb.trans hb⟩ hcd hd).1.trans (h ⟨d,hdb.trans hb⟩ hcd hd).2
    · rfl
  let M : Movie K L α := ⟨F, hstep, hlast, hlim⟩
  let H : ContinuousMap (I × Realization K) (Realization L) := ⟨M.out, M.cont_out⟩
  refine ⟨H.comp ⟨fun x => (0,x), continuous_const.prodMk continuous_id⟩,
    H.comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩, ?_, ?_, ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · intro x
    exact (M.out_zero x).trans (congrArg (fun g : SimplicialMap K L => Convexity.StdSimplex.map g.val x.ofTopology.val) (hF ⊥ bot_le))
  · intro x
    exact (M.out_one x).trans (congrArg (fun g : SimplicialMap K L => Convexity.StdSimplex.map g.val x.ofTopology.val) (hF α le_rfl))
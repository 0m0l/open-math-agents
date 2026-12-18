import OMAStatements.S_mo_313253
import Mathlib

-- Problem: mo-313253
-- Upstream: https://mathoverflow.net/questions/313253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_313253
open OMA.S_mo_313253 Set Topology
abbrev I := ↥unitInterval
noncomputable def clip := projIcc (0 : ℝ) 1 zero_le_one
lemma cc : Continuous clip := continuous_projIcc
lemma fixc (x : I) : clip x = x := projIcc_of_mem _ x.property
lemma cz {x : ℝ} (h : x ≤ 0) : clip x = 0 := projIcc_of_le_left _ h
lemma co {x : ℝ} (h : 1 ≤ x) : clip x = 1 := projIcc_of_right_le _ h

variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
lemma cof {i : A → X} (hi : IsEmbedding i)
    (d : X → ℝ) (hd : Continuous d) (hn : ∀ x, 0 ≤ d x)
    (hz : ∀ a, d (i a) = 0)
    (r : X × I → X) (hr : Continuous r)
    (hb : ∀ x, r (x, 0) = x) (ha : ∀ a t, r (i a, t) = i a)
    (hs : ∀ z : X × I, d z.1 ≤ z.2 → r z ∈ range i) : IsCofibration i := by
  classical
  refine ⟨hi.continuous, ?_⟩
  intro Y _ f H hf hH h
  let S := {z : X × I | d z.1 ≤ z.2}
  let T := {z : X × I | (z.2 : ℝ) ≤ d z.1}
  choose g hg using fun z : S => hs z.val z.property
  have cg : Continuous g := hi.continuous_iff.mpr (by
    rw [show i ∘ g = r ∘ Subtype.val from funext hg]
    exact hr.comp continuous_subtype_val)
  let u := fun z : X × I => clip (z.2 - d z.1)
  have cu : Continuous u := cc.comp (by fun_prop)
  let F := fun z : X × I => if e : z ∈ S then H (g ⟨z,e⟩, u z) else f (r z)
  have ft (z : X × I) (e : z ∈ T) : F z = f (r z) := by
    unfold F
    split
    · rw [show u z = 0 from cz (sub_nonpos.mpr e), h, hg]
    · rfl
  refine ⟨F, ?_, fun x => (ft (x,0) (hn x)).trans (congrArg f (hb x)), ?_⟩
  · have cs : ContinuousOn F S := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert hH.comp (cg.prodMk (cu.comp (continuous_subtype_val (p := S)))) using 1
      funext z
      simp [F, z.property, Set.domRestrict]
    have ct : ContinuousOn F T := (hf.comp hr).continuousOn.congr ft
    have eq : S ∪ T = univ := eq_univ_of_forall fun z => le_total (d z.1) (z.2 : ℝ)
    rw [← continuousOn_univ, ← eq]
    exact cs.union_of_isClosed ct (isClosed_le (hd.comp continuous_fst) (by fun_prop))
      (isClosed_le (by fun_prop) (hd.comp continuous_fst))
  · intro a t
    have e : (i a,t) ∈ S := by change d (i a) ≤ (t : ℝ); rw [hz]; exact t.property.1
    have eg : g ⟨(i a,t),e⟩ = a := hi.injective ((hg _).trans (ha a t))
    simp [F, e, eg, u, hz, fixc]

noncomputable def edge (x : I) : I := ⟨min (x : ℝ) (1-x), by
  exact ⟨le_min x.property.1 (sub_nonneg.mpr x.property.2),
    (min_le_left _ _).trans x.property.2⟩⟩
lemma ce : Continuous edge := by unfold edge; fun_prop
lemma ez {x : I} (h : x = 0 ∨ x = 1) : (edge x : ℝ) = 0 := by
  rcases h with rfl | rfl <;> norm_num [edge]
noncomputable def expand (x : I) (a : ℝ) := clip ((x - a) / (1 - 2*a))
lemma ex0 (x : I) : expand x 0 = x := by simp [expand, fixc]
lemma exb (x : I) {a : ℝ} (ha : a ≤ 1/4) (hx : (edge x : ℝ) ≤ a) :
    expand x a = 0 ∨ expand x a = 1 := by
  have hp : 0 < 1 - 2*a := by linarith
  rcases min_le_iff.mp (show min (x : ℝ) (1-x) ≤ a from hx) with h|h
  · exact Or.inl (cz (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le))
  · exact Or.inr (co ((le_div_iff₀ hp).mpr (by linarith)))
lemma cex {x : X → I} {a : X → ℝ} (hx : Continuous x) (ha : Continuous a)
    (hb : ∀ z, a z ≤ 1/4) : Continuous fun z => expand (x z) (a z) :=
  cc.comp (Continuous.div (by fun_prop) (by fun_prop) (fun z => by linarith [hb z]))

lemma cubes (n : ℕ) : IsCofibration (Subtype.val : cubeBoundary n → _) := by
  let C := Fin n → I
  let m : C → I := fun x => Finset.univ.inf fun j => edge (x j)
  have cm : Continuous m := by
    have h := Continuous.finset_inf (s := Finset.univ)
      (f := fun j : Fin n => fun x : C => edge (x j)) (fun j _ => ce.comp (continuous_apply j))
    simpa only [show (Finset.univ.inf fun j : Fin n => fun x : C => edge (x j)) = m from
      funext fun x => Finset.inf_apply _ _ _] using h
  have zm (x : cubeBoundary n) : (m x.val : ℝ) = 0 := by
    obtain ⟨j,hj⟩ := x.property
    have h : m x.val ≤ edge (x.val j) := Finset.inf_le (Finset.mem_univ j)
    exact le_antisymm (le_trans (show (m x.val : ℝ) ≤ edge (x.val j) from h) (ez hj).le)
      (m x.val).property.1
  let a := fun z : C × I => min (m z.1 : ℝ) (z.2 / 4 : ℝ)
  have ca : Continuous a := by unfold a; fun_prop
  have ba (z : C × I) : a z ≤ 1/4 :=
    (min_le_right _ _).trans (by linarith [z.2.property.2])
  refine cof IsEmbedding.subtypeVal (fun x => 4 * (m x : ℝ)) (by fun_prop)
    (fun x => mul_nonneg (by norm_num) (m x).property.1) (fun x => by simp [zm])
    (fun z j => expand (z.1 j) (a z)) (continuous_pi fun j => cex (by fun_prop) ca ba) ?_ ?_ ?_
  · intro x
    funext j
    have h : a (x,0) = 0 := by simp [a, min_eq_right (m x).property.1]
    rw [h, ex0]
  · intro x t
    funext j
    have h : a (x.val,t) = 0 := by
      simp only [a, zm]
      exact min_eq_left (div_nonneg t.property.1 (by norm_num))
    rw [h, ex0]
  · intro z hz
    refine ⟨⟨_, ?_⟩, rfl⟩
    by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf _ h (fun j => edge (z.1 j))
      refine ⟨j, exb _ (ba z) ?_⟩
      change m z.1 = _ at hj
      unfold a
      rw [← hj]
      exact le_min le_rfl (by linarith)
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      have hm : (m z.1 : ℝ) = 1 := by unfold m; rw [he, Finset.inf_empty]; rfl
      linarith [z.2.property.2]

variable {E B K : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
  [CompactSpace K] [T2Space K]
lemma bottomC (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    IsCofibration (fun k : K => (k,(0 : I))) := by
  refine cof ((Continuous.isClosedEmbedding (by fun_prop) (by intro a b h; exact congrArg Prod.fst h)).isEmbedding)
    (fun z => z.2.val) (by fun_prop) (fun z => z.2.property.1) (fun _ => rfl)
    (fun z => (z.1.1, clip (z.1.2 - z.2))) (continuous_fst.fst.prodMk (cc.comp (by fun_prop)))
    ?_ ?_ ?_
  · intro x; simp [fixc]
  · intro k t
    exact Prod.ext rfl (cz (sub_nonpos.mpr t.property.1))
  · intro z hz
    exact ⟨z.1.1, Prod.ext rfl (cz (sub_nonpos.mpr hz)).symm⟩

def ends : K ⊕ K → K × I := Sum.elim (fun k => (k,0)) (fun k => (k,1))
lemma endsC : IsCofibration (ends (K := K)) := by
  have hc : Continuous (ends (K := K)) :=
    continuous_sum_dom.mpr ⟨continuous_id.prodMk continuous_const, continuous_id.prodMk continuous_const⟩
  have hi : Function.Injective (ends (K := K)) := by
    intro x y h
    cases x <;> cases y <;> simp [ends] at h ⊢ <;> assumption
  let a := fun z : (K × I) × I => min (edge z.1.2 : ℝ) (z.2 / 4 : ℝ)
  have ca : Continuous a :=
    ((ce.comp continuous_fst.snd).subtype_val).min (by fun_prop)
  have ba (z : (K × I) × I) : a z ≤ 1/4 :=
    (min_le_right _ _).trans (by linarith [z.2.property.2])
  have he (x : K ⊕ K) : (edge (ends x).2 : ℝ) = 0 := by
    apply ez; cases x <;> simp [ends]
  refine cof (hc.isClosedEmbedding hi).isEmbedding
    (fun x => 4 * (edge x.2 : ℝ)) (continuous_const.mul (ce.comp continuous_snd).subtype_val)
    (fun x => mul_nonneg (by norm_num) (edge x.2).property.1) (fun x => by simp [he])
    (fun z => (z.1.1, expand z.1.2 (a z)))
    (continuous_fst.fst.prodMk (cex continuous_fst.snd ca ba)) ?_ ?_ ?_
  · intro x; simp [a, min_eq_right (edge x.2).property.1, ex0]
  · intro x t
    simp [a, he, min_eq_left (div_nonneg t.property.1 (show (0:ℝ) ≤ 4 by norm_num)), ex0]
  · intro z hz
    rcases exb z.1.2 (ba z) (le_min le_rfl (by linarith)) with h|h
    · exact ⟨Sum.inl z.1.1, Prod.ext rfl h.symm⟩
    · exact ⟨Sum.inr z.1.1, Prod.ext rfl h.symm⟩

lemma liftTwo {p : E → B} (hp : HasRLPCompactCofib p) {f g : K → E}
    (hf : Continuous f) (hg : Continuous g) (hc : Continuous (p ∘ f))
    (he : ∀ k, p (f k) = p (g k)) :
    ∃ H : K × I → E, Continuous H ∧ (∀ k, H (k,0) = f k) ∧ (∀ k, H (k,1) = g k) ∧
      ∀ k t, p (H (k,t)) = p (f k) := by
  obtain ⟨H,c,l,r⟩ := hp _ _ ends endsC (Sum.elim f g) ((p ∘ f) ∘ Prod.fst)
    (continuous_sum_dom.mpr ⟨hf,hg⟩) (hc.comp continuous_fst)
    (by intro x; cases x with
        | inl k => rfl
        | inr k => exact (he k).symm)
  exact ⟨H,c,fun k => l (.inl k),fun k => l (.inr k),fun k t => r (k,t)⟩

lemma liftEmpty {p : E → B} (hp : HasRLPCompactCofib p) {g : K → B} (hg : Continuous g) :
    ∃ h : K → E, Continuous h ∧ ∀ x, p (h x) = g x := by
  have hi : IsCofibration (Empty.elim : Empty → K) := by
    refine ⟨continuous_of_discreteTopology, ?_⟩
    intro Y _ f H hf _ _
    exact ⟨f ∘ Prod.fst, hf.comp continuous_fst, fun _ => rfl, fun a => nomatch a⟩
  obtain ⟨h,c,_,r⟩ := hp _ _ _ hi Empty.elim g continuous_of_discreteTopology hg (by intro a; cases a)
  exact ⟨h,c,r⟩

def separation : Prop :=
  ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : E → B),
      Continuous p ∧ Function.Bijective p ∧ HasRLPCompactCofib p ∧ ¬ IsHurewiczFibration p

lemma refineSpace (U : Set B)
    (hu : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] (g : Z → B),
      Continuous g → IsOpen (g ⁻¹' U))
    (G : X × I → B) (cg : Continuous G)
    (h0 : ∀ x, G (x,0) ∉ U) (h1 : ¬ IsOpen {x | G (x,1) ∈ U}) : separation := by
  let t := fun _ : Unit => (inferInstance : TopologicalSpace B) ⊓ TopologicalSpace.generateFrom {U}
  have lift {Z : Type} [TopologicalSpace Z] {f : Z → B} (cf : Continuous f)
      (hf : IsOpen (f ⁻¹' U)) : @Continuous Z B _ (t ()) f := by
    refine continuous_inf_rng.mpr ⟨cf, continuous_generateFrom_iff.mpr ?_⟩
    rintro s (rfl : s = U)
    exact hf
  refine ⟨B,B,t (),inferInstance,id,?_,Function.bijective_id,?_,?_⟩
  · exact continuous_id_of_le inf_le_left
  · intro A D _ _ _ _ _ _ i _ f g _ hg eq
    exact ⟨g,lift hg (hu D g hg),fun a => (eq a).symm,fun _ => rfl⟩
  · intro hp
    have cf := lift (cg.comp (continuous_id.prodMk (continuous_const (y := (0 : I)))))
      (by convert isOpen_empty; ext x; simp [h0])
    obtain ⟨h,ch,_,eh⟩ := hp X _ G cf cg (fun _ => rfl)
    have op := continuous_generateFrom_iff.mp (continuous_inf_rng.mp ch).2 U (mem_singleton U)
    have eq : h = G := funext eh
    rw [eq] at op
    exact h1 (op.preimage (continuous_id.prodMk (continuous_const (y := (1 : I)))))

abbrev coc (D : Type) : TopologicalSpace D where
  IsOpen s := s = ∅ ∨ sᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl|hs
    · simp
    rcases ht with rfl|ht
    · simp
    exact Or.inr (by rw [compl_inter]; exact hs.union ht)
  isOpen_sUnion s hs := by
    by_cases h : ⋃₀ s = ∅
    · exact Or.inl h
    obtain ⟨x,t,ht,hx⟩ := nonempty_iff_ne_empty.mpr h
    exact Or.inr (((hs t ht).resolve_left (nonempty_iff_ne_empty.mp ⟨x,hx⟩)).mono
      (compl_subset_compl.mpr (subset_sUnion_of_mem ht)))

lemma separate (D : Type) [Uncountable D] (b : D) : separation := by
  let _ : TopologicalSpace D := coc D
  have closed (s : Set D) (hs : s.Countable) : IsClosed s := by
    constructor
    exact Or.inr (by rwa [compl_compl])
  have fin (s : Set D) (hs : IsCompact s) : s.Finite := by
    by_contra hn
    let e := (not_finite.mp hn).natEmbedding s
    let f : ℕ → D := fun n => (e n).val
    have ht := countable_range f
    have hc : IsCompact (range f) := by
      have sub : range f ⊆ s := range_subset_iff.mpr fun n => (e n).property
      simpa only [inter_eq_self_of_subset_right sub] using hs.inter_right (closed _ ht)
    apply infinite_range_of_injective (show Function.Injective f from
      Subtype.val_injective.comp e.injective)
    apply hc.finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    refine ⟨_,(closed (range f \ {y}) (ht.mono sdiff_subset)).isOpen_compl,?_⟩
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff]
    grind
  refine refineSpace {z : D × I | z.1 = b ∧ z.2 ≠ 0} ?_ (id : D × I → D × I)
    continuous_id (fun _ h => h.2 rfl) ?_
  · intro Z _ _ g cg
    have ht := fin _ (isCompact_range cg.fst)
    have op := (closed (range (Prod.fst ∘ g) \ {b}) (ht.subset sdiff_subset).countable).isOpen_compl
    have eq : (fun x => (g x).1) ⁻¹' (range (Prod.fst ∘ g) \ {b})ᶜ = {z | (g z).1 = b} := by
      ext z
      have hz : (g z).1 ∈ range (Prod.fst ∘ g) := ⟨z,rfl⟩
      simp [hz]
    have o := op.preimage cg.fst
    rw [eq] at o
    exact o.inter (isOpen_ne_fun cg.snd continuous_const)
  · simp [id_eq]
    intro h
    change {x : D | x = b} = ∅ ∨ {x : D | x = b}ᶜ.Countable at h
    have hc := h.resolve_left (nonempty_iff_ne_empty.mp ⟨b,rfl⟩)
    exact not_countable_univ (α := D) ((hc.union (countable_singleton b)).mono
      (by intro x _; by_cases h : x = b <;> simp [h]))

lemma surj {p : E → B} (hp : HasRLPCompactCofib p) : Function.Surjective p := by
  intro b
  obtain ⟨h,_,e⟩ := liftEmpty hp (continuous_const (X := Unit) (y := b))
  exact ⟨h (), e ()⟩

lemma paths (R : Type) [TopologicalSpace R]
    (hp : HasRLPCompactCofib (fun _ : R => ())) : PathConnectedSpace R := by
  obtain ⟨x,_⟩ := surj hp ()
  refine ⟨⟨x⟩, ?_⟩
  intro a b
  obtain ⟨H,c,l,r,_⟩ := liftTwo hp (continuous_const (X := Unit) (y := a))
    (continuous_const (y := b)) continuous_const (fun _ => rfl)
  exact ⟨⟨⟨fun t => H ((),t), c.comp (continuous_const.prodMk continuous_id)⟩,l (),r ()⟩⟩

end OMA.Aux_mo_313253

open OMA.S_mo_313253 OMA.Aux_mo_313253

theorem OMA.solution : type_of% @OMA.S_mo_313253.main := by
  refine ⟨?_,?_,fun _ hp => surj hp,?_,fun _ hp => liftEmpty hp continuous_id,
    separate ℝ 0,paths,?_,?_,?_,?_⟩
  · intro E B _ _ p hp n
    have hc : IsClosed (cubeBoundary n) := by
      rw [show cubeBoundary n = ⋃ j : Fin n, {x : Fin n → I | x j = 0 ∨ x j = 1} by
        ext x; simp [cubeBoundary]]
      exact isClosed_iUnion_of_finite fun j =>
        (isClosed_eq (continuous_apply j) continuous_const).union
          (isClosed_eq (continuous_apply j) continuous_const)
    let _ := isCompact_iff_compactSpace.mp hc.isCompact
    exact hp _ _ _ (cubes n)
  · intro E B _ _ p hp K _ _ _
    exact hp _ _ _ (bottomC K)
  · intro E B K _ _ _ _ _ p f g cp hp hf hg he
    exact liftTwo hp hf hg (cp.comp hf) he
  · intro hp
    let _ := paths Bool hp
    exact Bool.false_ne_true (isPreconnected_univ.subsingleton
      (Set.mem_univ false) (Set.mem_univ true))
  · intro E F B _ _ _ p q cp hp hq A X _ _ _ _ _ _ i hi f g cf cg e
    obtain ⟨k,ck,l,r⟩ := hq A X i hi (p ∘ f) g (cp.comp cf) cg e
    obtain ⟨h,ch,u,v⟩ := hp A X i hi f k cf ck (fun a => (l a).symm)
    exact ⟨h,ch,u,fun x => (congrArg q (v x)).trans (r x)⟩
  · intro E B D _ _ _ p u cu hp A X _ _ _ _ _ _ i hi f g cf cg e
    obtain ⟨h,ch,l,r⟩ := hp A X i hi (fun a => (f a).val.2) (u ∘ g)
      cf.subtype_val.snd (cu.comp cg) (fun a => (f a).property.symm.trans (congrArg u (e a)))
    exact ⟨fun x => ⟨(g x,h x),(r x).symm⟩,(cg.prodMk ch).subtype_mk _,
      fun a => Subtype.ext (Prod.ext (e a).symm (l a)),fun _ => rfl⟩
  · intro E B F D _ _ _ _ p q s r t v cs cr ct re rb es er hq A X _ _ _ _ _ _ i hi f g cf cg e
    obtain ⟨h,ch,l,w⟩ := hq A X i hi (s ∘ f) (t ∘ g) (cs.comp cf) (ct.comp cg)
      (fun a => (es _).trans (congrArg t (e a)))
    exact ⟨r ∘ h,cr.comp ch,fun a => (congrArg r (l a)).trans (re _),
      fun x => (er _).trans ((congrArg v (w x)).trans (rb _))⟩

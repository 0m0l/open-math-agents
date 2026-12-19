import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2

-- Step H1 of wp-1-factorization-conjecture.R2.H2.R1.H2.R1.H2.R2: bounded internal degree (even n).
-- Credit: @PandaWill
-- Proof: both halves have the same number of internal edges (regularity), so the internal edges of A and of Aᶜ can
-- be paired by a bijection. Each pair has four endpoints and every vertex lies in at most d pairs, so a greedy
-- colouring with 4d + 2d colours gives classes of at most (n + 3)/4 pairs whose edges are disjoint. In each colour,
-- n - 2s vertices stay free on both sides; this exceeds twice the number of cross non-neighbours accumulated over
-- all rounds (at most d + 1 at the start, one more per round), so Hall extends each class to a perfect matching by
-- cross edges. The remaining regular bipartite graph is coloured by König (d = 0 is König directly).
-- The lemmas below are from h16-spread (NearBipartiteCases.lean, BoundedInternalDegree.lean).
-- ===== Hall.lean =====

open Finset

namespace NearBipartiteCases

/-- Hall's theorem from a fractional perfect matching with integer weights: if every row of a
non-negative integer weight matrix sums to `R > 0`, every column sums to at most `R`, and weights are
supported on the allowed pairs, then there is an injective choice of allowed values. -/
theorem hall_of_weights {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → Finset κ) (w : ι → κ → ℕ) (R : ℕ) (hR : 0 < R)
    (hrow : ∀ i, ∑ γ, w i γ = R) (hcol : ∀ γ, ∑ i, w i γ ≤ R)
    (hsupp : ∀ i γ, 0 < w i γ → γ ∈ t i) :
    ∃ f : ι → κ, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp ?_
  intro s
  set N := s.biUnion t
  have h1 : s.card * R = ∑ i ∈ s, ∑ γ ∈ N, w i γ := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [one_mul, ← hrow i]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ => ?_
    by_contra hne
    exact hγ (Finset.mem_biUnion.2 ⟨i, hi, hsupp i γ (Nat.pos_of_ne_zero hne)⟩)
  have h2 : ∑ i ∈ s, ∑ γ ∈ N, w i γ ≤ N.card * R := by
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [one_mul]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (hcol γ)
  exact Nat.le_of_mul_le_mul_right (h1 ▸ h2) hR

end NearBipartiteCases
-- ===== NB0.lean =====

namespace NearBipartiteCases

open SimpleGraph in
lemma coloring_of_pair' {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

end NearBipartiteCases
-- ===== NB1.lean =====

open Finset

namespace NearBipartiteCases

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Hall from minimum degree: a bipartite relation between `A'` and `B'` (same size `m`) in which every
vertex has at least `m / 2` neighbours on the other side has a perfect matching. -/
theorem pm_of_min_degree (R : SimpleGraph W) [DecidableRel R.Adj] (A' B' : Finset W)
    (hcard : A'.card = B'.card)
    (hA : ∀ a ∈ A', A'.card ≤ 2 * (B'.filter (R.Adj a)).card)
    (hB : ∀ b ∈ B', B'.card ≤ 2 * (A'.filter (R.Adj b)).card) :
    ∃ f : {a // a ∈ A'} → W, Function.Injective f ∧ ∀ a, f a ∈ B' ∧ R.Adj a (f a) := by
  classical
  let t : {a // a ∈ A'} → Finset W := fun a => B'.filter (R.Adj a.1)
  obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro S
    by_cases hS : 2 * S.card ≤ A'.card
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · have h1 := hA a.1 a.2
        have h2 : t a ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t ha
        have h3 : (B'.filter (R.Adj a.1)).card ≤ (S.biUnion t).card := Finset.card_le_card h2
        omega
    · push Not at hS
      have hfull : B' ⊆ S.biUnion t := by
        intro b hb
        have hnb := hB b hb
        -- the neighbours of b in A' and the vertices of S intersect (pigeonhole inside A')
        have hSimg : (S.map (Function.Embedding.subtype _)).card = S.card := Finset.card_map _
        have hsub1 : S.map (Function.Embedding.subtype _) ⊆ A' := by
          intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx; exact y.2
        have hsub2 : A'.filter (R.Adj b) ⊆ A' := Finset.filter_subset _ _
        obtain ⟨x, hx⟩ : ((S.map (Function.Embedding.subtype _)) ∩ A'.filter (R.Adj b)).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_union_add_card_inter (S.map (Function.Embedding.subtype _))
            (A'.filter (R.Adj b))
          have := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
          omega
        rw [Finset.mem_inter] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx.1
        rw [Finset.mem_biUnion]
        exact ⟨y, hy, Finset.mem_filter.2 ⟨hb, (Finset.mem_filter.1 hx.2).2.symm⟩⟩
      have := Finset.card_le_card hfull
      have hSA : S.card ≤ A'.card := by
        have := Finset.card_le_univ S; simpa using this
      omega)
  exact ⟨f, hfi, fun a => ⟨(Finset.mem_filter.1 (hft a)).1, (Finset.mem_filter.1 (hft a)).2⟩⟩

/-- König, one step: a regular bipartite graph (sides `A`, `Aᶜ` of equal size) of positive degree has a
perfect matching, given as an injection of `A` into `Aᶜ` along edges. -/
theorem pm_of_regular_bipartite (R : SimpleGraph W) [DecidableRel R.Adj] (A : Finset W) {r : ℕ}
    (hr : 0 < r) (hreg : R.IsRegularOfDegree r) (hbip : ∀ x y, R.Adj x y → (x ∈ A ↔ y ∉ A)) :
    ∃ f : {a // a ∈ A} → W, Function.Injective f ∧ ∀ a, f a ∉ A ∧ R.Adj a (f a) := by
  classical
  let t : {a // a ∈ A} → Finset W := fun a => Aᶜ.filter (R.Adj a.1)
  let w : {a // a ∈ A} → W → ℕ := fun a y => if R.Adj a.1 y then 1 else 0
  have hrow : ∀ a, ∑ y, w a y = r := by
    intro a
    simp only [w]
    rw [Finset.sum_boole, ← hreg a.1, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine congrArg Finset.card ?_; ext y; simp
  have hcol : ∀ y, ∑ a, w a y ≤ r := by
    intro y
    simp only [w]
    rw [Finset.sum_boole]
    calc (univ.filter (fun a : {a // a ∈ A} => R.Adj a.1 y)).card
        ≤ (R.neighborFinset y).card := by
          rw [← Finset.card_map (Function.Embedding.subtype _)]
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
          rw [Finset.mem_filter] at hz
          simpa using hz.2.symm
      _ = r := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg y]
  have hsupp : ∀ a y, 0 < w a y → y ∈ t a := by
    intro a y h
    simp only [w] at h
    split_ifs at h with hy
    · exact Finset.mem_filter.2 ⟨Finset.mem_compl.2 ((hbip _ _ hy).1 a.2), hy⟩
    · omega
  obtain ⟨f, hfi, hft⟩ := hall_of_weights t w r hr hrow hcol hsupp
  exact ⟨f, hfi, fun a => ⟨Finset.mem_compl.1 (Finset.mem_filter.1 (hft a)).1,
    (Finset.mem_filter.1 (hft a)).2⟩⟩

end NearBipartiteCases
-- ===== NB2.lean =====

open Finset

namespace NearBipartiteCases

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `R` minus the perfect matching given by the involution `μ` -/
def delPM (R : SimpleGraph W) (μ : W → W) (hμ : ∀ x, μ (μ x) = x) : SimpleGraph W where
  Adj x y := R.Adj x y ∧ y ≠ μ x
  symm := ⟨fun x y h => ⟨h.1.symm, fun e => h.2 (by rw [e, hμ])⟩⟩
  loopless := ⟨fun x h => R.irrefl h.1⟩

/-- colourings with natural-number colours below `r` -/
def ColN (R : SimpleGraph W) (r : ℕ) : Prop :=
  ∃ c : W → W → ℕ, (∀ x y, c x y = c y x) ∧ (∀ x y, R.Adj x y → c x y < r) ∧
    (∀ v a b, R.Adj v a → R.Adj v b → c v a = c v b → a = b)

lemma delPM_regular (R : SimpleGraph W) [DecidableRel R.Adj] {r : ℕ} (hreg : R.IsRegularOfDegree (r + 1))
    (μ : W → W) (hμ : ∀ x, μ (μ x) = x) (hadj : ∀ x, R.Adj x (μ x))
    [DecidableRel (delPM R μ hμ).Adj] : (delPM R μ hμ).IsRegularOfDegree r := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (delPM R μ hμ).neighborFinset x = (R.neighborFinset x).erase (μ x) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    show R.Adj x y ∧ y ≠ μ x ↔ y ≠ μ x ∧ R.Adj x y
    tauto
  rw [this, Finset.card_erase_of_mem (by simpa using hadj x), SimpleGraph.card_neighborFinset_eq_degree,
    hreg x]; rfl

lemma colN_of_delPM (R : SimpleGraph W) {r : ℕ} (μ : W → W) (hμ : ∀ x, μ (μ x) = x)
    (h : ColN (delPM R μ hμ) r) : ColN R (r + 1) := by
  obtain ⟨c, hs, hlt, hp⟩ := h
  refine ⟨fun x y => if y = μ x then r else c x y, ?_, ?_, ?_⟩
  · intro x y
    by_cases h1 : y = μ x
    · have h2 : x = μ y := by rw [h1, hμ]
      show (if y = μ x then r else c x y) = (if x = μ y then r else c y x)
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ x = μ y := fun e => h1 (by rw [e, hμ])
      show (if y = μ x then r else c x y) = (if x = μ y then r else c y x)
      rw [if_neg h1, if_neg h2, hs x y]
  · intro x y hxy
    by_cases h1 : y = μ x
    · simp [h1]
    · simp only [h1, if_false]; have := hlt x y ⟨hxy, h1⟩; omega
  · intro v a b ha hb e
    by_cases h1 : a = μ v <;> by_cases h2 : b = μ v
    · rw [h1, h2]
    · simp only [h1, h2, if_true, if_false] at e
      have := hlt v b ⟨hb, h2⟩; omega
    · simp only [h1, h2, if_true, if_false] at e
      have := hlt v a ⟨ha, h1⟩; omega
    · simp only [h1, h2, if_false] at e
      exact hp v a b ⟨ha, h1⟩ ⟨hb, h2⟩ e

/-- partner function from a bijection `f : A' → B'` and an involution `τ` on the rest -/
noncomputable def mkPartner (A' : Finset W) (f : {a // a ∈ A'} → W) (τ : W → W) : W → W := by
  classical
  exact fun x => if hx : x ∈ A' then f ⟨x, hx⟩ else
    if h : ∃ a : {a // a ∈ A'}, f a = x then (Classical.choose h).1 else τ x

lemma mkPartner_spec (R : SimpleGraph W) (A' B' : Finset W) (f : {a // a ∈ A'} → W) (τ : W → W)
    (hfi : Function.Injective f) (hfB : ∀ a, f a ∈ B') (hdisj : Disjoint A' B')
    (hsurj : ∀ y ∈ B', ∃ a, f a = y) (hfR : ∀ a, R.Adj a.1 (f a))
    (hτ : ∀ x, x ∉ A' → x ∉ B' → τ x ∉ A' ∧ τ x ∉ B' ∧ τ (τ x) = x ∧ R.Adj x (τ x)) :
    (∀ x, mkPartner A' f τ (mkPartner A' f τ x) = x) ∧ (∀ x, R.Adj x (mkPartner A' f τ x)) := by
  classical
  have hnotA : ∀ a, f a ∉ A' := fun a h => Finset.disjoint_left.1 hdisj h (hfB a)
  have hB : ∀ y (hy : ∃ a, f a = y), f (Classical.choose hy) = y := fun y hy => Classical.choose_spec hy
  have hval : ∀ x, mkPartner A' f τ x =
      if hx : x ∈ A' then f ⟨x, hx⟩ else
        if h : ∃ a : {a // a ∈ A'}, f a = x then (Classical.choose h).1 else τ x := by
    intro x; unfold mkPartner; congr
  have case_A : ∀ x (hx : x ∈ A'), mkPartner A' f τ x = f ⟨x, hx⟩ := fun x hx => by
    rw [hval]; simp [hx]
  have case_B : ∀ x (hx : x ∉ A') (h : ∃ a : {a // a ∈ A'}, f a = x),
      mkPartner A' f τ x = (Classical.choose h).1 := fun x hx h => by
    rw [hval]; simp [hx, h]
  have case_R : ∀ x, x ∉ A' → (¬ ∃ a : {a // a ∈ A'}, f a = x) → mkPartner A' f τ x = τ x :=
    fun x hx h => by rw [hval]; simp [hx, h]
  constructor
  · intro x
    by_cases hx : x ∈ A'
    · rw [case_A x hx]
      have h : ∃ a : {a // a ∈ A'}, f a = f ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
      rw [case_B _ (hnotA _) h]
      have := hfi (hB _ h)
      rw [this]
    · by_cases h : ∃ a : {a // a ∈ A'}, f a = x
      · rw [case_B x hx h, case_A _ (Classical.choose h).2]
        exact hB x h
      · have hxB : x ∉ B' := fun hxB => h (hsurj x hxB)
        obtain ⟨h1, h2, h3, -⟩ := hτ x hx hxB
        rw [case_R x hx h]
        have h' : ¬ ∃ a : {a // a ∈ A'}, f a = τ x := fun ⟨a, ha⟩ => h2 (ha ▸ hfB a)
        rw [case_R _ h1 h', h3]
  · intro x
    by_cases hx : x ∈ A'
    · rw [case_A x hx]; exact hfR ⟨x, hx⟩
    · by_cases h : ∃ a : {a // a ∈ A'}, f a = x
      · rw [case_B x hx h]
        have := hfR (Classical.choose h)
        rw [hB x h] at this
        exact this.symm
      · have hxB : x ∉ B' := fun hxB => h (hsurj x hxB)
        rw [case_R x hx h]; exact (hτ x hx hxB).2.2.2

/-- an injection between equal-size finsets is onto -/
lemma surj_of_inj {A' B' : Finset W} (hcard : A'.card = B'.card) (f : {a // a ∈ A'} → W)
    (hfi : Function.Injective f) (hfB : ∀ a, f a ∈ B') : ∀ y ∈ B', ∃ a, f a = y := by
  classical
  have himg : (univ.image f) = B' := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy; exact hfB a
    · rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_coe, hcard]
  intro y hy
  rw [← himg] at hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨a, rfl⟩

/-- König's theorem for regular bipartite graphs with sides `A`, `Aᶜ` of equal size -/
theorem koenig (A : Finset W) (hA : A.card = Aᶜ.card) :
    ∀ r (R : SimpleGraph W) [DecidableRel R.Adj], R.IsRegularOfDegree r →
      (∀ x y, R.Adj x y → (x ∈ A ↔ y ∉ A)) → ColN R r := by
  intro r
  induction r with
  | zero =>
    intro R _ hreg _
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun x y h => ?_, fun v a b ha _ _ => ?_⟩
    · have := hreg x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at this
      exact absurd (by simpa using h : y ∈ R.neighborFinset x) (by rw [this]; exact Finset.notMem_empty _)
    · have := hreg v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at this
      exact absurd (by simpa using ha : a ∈ R.neighborFinset v) (by rw [this]; exact Finset.notMem_empty _)
  | succ r ih =>
    intro R _ hreg hbip
    classical
    obtain ⟨f, hfi, hf⟩ := pm_of_regular_bipartite R A (Nat.succ_pos r) hreg hbip
    have hfB : ∀ a, f a ∈ Aᶜ := fun a => Finset.mem_compl.2 (hf a).1
    obtain ⟨hinv, hadj⟩ := mkPartner_spec R A Aᶜ f id hfi hfB disjoint_compl_right
      (surj_of_inj hA f hfi hfB) (fun a => (hf a).2)
      (fun x hx hxB => absurd (Finset.mem_compl.2 hx) hxB)
    set μ := mkPartner A f id
    have hreg' := delPM_regular R hreg μ hinv hadj
    exact colN_of_delPM R μ hinv (ih (delPM R μ hinv) hreg' (fun x y h => hbip x y h.1))

end NearBipartiteCases
-- ===== NB3.lean =====

open Finset

namespace NearBipartiteCases

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- ordered pairs of adjacent vertices inside `S` -/
def inner (R : SimpleGraph W) [DecidableRel R.Adj] (S : Finset W) : ℕ :=
  ((S ×ˢ S).filter (fun p => R.Adj p.1 p.2)).card

/-- neighbours of `x` on the other side of `A | Aᶜ` -/
def cdeg (R : SimpleGraph W) [DecidableRel R.Adj] (A : Finset W) (x : W) : ℕ :=
  (univ.filter (fun y => R.Adj x y ∧ (x ∈ A ↔ y ∉ A))).card

lemma cdeg_mem (R : SimpleGraph W) [DecidableRel R.Adj] {A : Finset W} {x : W} (hx : x ∈ A) :
    cdeg R A x = (Aᶜ.filter (R.Adj x)).card := by
  unfold cdeg; congr 1; ext y; simp [hx, and_comm]

lemma cdeg_not_mem (R : SimpleGraph W) [DecidableRel R.Adj] {A : Finset W} {x : W} (hx : x ∉ A) :
    cdeg R A x = (A.filter (R.Adj x)).card := by
  unfold cdeg; congr 1; ext y; simp [hx, and_comm]

lemma sum_deg_split (R : SimpleGraph W) [DecidableRel R.Adj] (S : Finset W) :
    ∑ x ∈ S, R.degree x = inner R S + ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card := by
  unfold inner
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_product,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
  congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
    SimpleGraph.mem_neighborFinset]; tauto

lemma inner_eq (R : SimpleGraph W) [DecidableRel R.Adj] {r : ℕ} (hreg : R.IsRegularOfDegree r)
    {A : Finset W} (hA : A.card = Aᶜ.card) : inner R Aᶜ = inner R A := by
  have h1 := sum_deg_split R A
  have h2 := sum_deg_split R Aᶜ
  rw [Finset.sum_congr rfl fun x _ => hreg x] at h1 h2
  rw [Finset.sum_const, smul_eq_mul] at h1 h2
  have h3 : ((Aᶜ ×ˢ Aᶜᶜ).filter (fun p => R.Adj p.1 p.2)).card =
      ((A ×ˢ Aᶜ).filter (fun p => R.Adj p.1 p.2)).card := by
    rw [compl_compl]
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · simpa using h
    · refine ⟨q.swap, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
  rw [hA] at h1
  omega

/-- The near-bipartite peeling theorem. -/
theorem peel (A : Finset W) (hA : A.card = Aᶜ.card) :
    ∀ r (R : SimpleGraph W) [DecidableRel R.Adj], R.IsRegularOfDegree r →
      (∀ x, A.card + inner R A ≤ 2 * cdeg R A x) → ColN R r := by
  intro r
  induction r with
  | zero =>
    intro R _ hreg _
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun x y h => ?_, fun v a b ha _ _ => ?_⟩
    · have := hreg x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at this
      exact absurd (by simpa using h : y ∈ R.neighborFinset x) (by rw [this]; exact Finset.notMem_empty _)
    · have := hreg v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at this
      exact absurd (by simpa using ha : a ∈ R.neighborFinset v) (by rw [this]; exact Finset.notMem_empty _)
  | succ r ih =>
    intro R _ hreg hinv
    classical
    by_cases hI : inner R A = 0
    · -- bipartite: König
      have hIc : inner R Aᶜ = 0 := by rw [inner_eq R hreg hA]; exact hI
      refine koenig A hA (r + 1) R hreg fun x y hxy => ?_
      unfold inner at hI hIc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hI hIc
      constructor
      · intro hx hy; exact hI (x := (x, y)) (Finset.mem_product.2 ⟨hx, hy⟩) hxy
      · intro hy; by_contra hx
        exact hIc (x := (x, y)) (Finset.mem_product.2 ⟨Finset.mem_compl.2 hx, Finset.mem_compl.2 hy⟩) hxy
    · -- an inside edge in A and one in Aᶜ
      obtain ⟨⟨a1, a2⟩, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hI)
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨ha1, ha2⟩, h12⟩ := hp
      have hIc : 0 < inner R Aᶜ := by rw [inner_eq R hreg hA]; omega
      obtain ⟨⟨b1, b2⟩, hq⟩ := Finset.card_pos.1 hIc
      rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hb1, hb2⟩, hb12⟩ := hq
      simp only at h12 hb12
      have hb1A : b1 ∉ A := Finset.mem_compl.1 hb1
      have hb2A : b2 ∉ A := Finset.mem_compl.1 hb2
      have ha12 : a1 ≠ a2 := R.ne_of_adj h12
      have hbb : b1 ≠ b2 := R.ne_of_adj hb12
      -- inner R A ≥ 2
      have hI2 : 2 ≤ inner R A := by
        unfold inner
        exact Finset.one_lt_card.2 ⟨(a1, a2), by simp [ha1, ha2, h12], (a2, a1),
          by simp [ha1, ha2, h12.symm], fun h => ha12 (Prod.mk.inj h).1⟩
      set A' := (A.erase a1).erase a2 with hA'
      set B' := (Aᶜ.erase b1).erase b2 with hB'
      have hA'card : A'.card + 2 = A.card := by
        rw [hA', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ha12.symm, ha2⟩),
          Finset.card_erase_of_mem ha1]
        have := Finset.card_pos.2 ⟨a1, ha1⟩
        have : 2 ≤ A.card := by
          have := Finset.card_le_card (show ({a1, a2} : Finset W) ⊆ A by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          rwa [Finset.card_pair ha12] at this
        omega
      have hB'card : B'.card + 2 = Aᶜ.card := by
        rw [hB', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hbb.symm, hb2⟩),
          Finset.card_erase_of_mem hb1]
        have : 2 ≤ Aᶜ.card := by
          have := Finset.card_le_card (show ({b1, b2} : Finset W) ⊆ Aᶜ by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          rwa [Finset.card_pair hbb] at this
        omega
      have hcardAB : A'.card = B'.card := by omega
      -- minimum degrees
      have hdegA : ∀ a ∈ A', A'.card ≤ 2 * (B'.filter (R.Adj a)).card := by
        intro a ha
        have haA : a ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
        have h1 := hinv a
        rw [cdeg_mem R haA] at h1
        have h2 : (Aᶜ.filter (R.Adj a)).card ≤ (B'.filter (R.Adj a)).card + 2 := by
          have : Aᶜ.filter (R.Adj a) ⊆ insert b1 (insert b2 (B'.filter (R.Adj a))) := by
            intro z hz
            rw [Finset.mem_filter] at hz
            simp only [Finset.mem_insert, Finset.mem_filter, hB', Finset.mem_erase]
            by_cases e1 : z = b1
            · exact Or.inl e1
            · by_cases e2 : z = b2
              · exact Or.inr (Or.inl e2)
              · exact Or.inr (Or.inr ⟨⟨e2, e1, hz.1⟩, hz.2⟩)
          have := Finset.card_le_card this
          have := Finset.card_insert_le b1 (insert b2 (B'.filter (R.Adj a)))
          have := Finset.card_insert_le b2 (B'.filter (R.Adj a))
          omega
        omega
      have hdegB : ∀ b ∈ B', B'.card ≤ 2 * (A'.filter (R.Adj b)).card := by
        intro b hb
        have hbA : b ∉ A := Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
        have h1 := hinv b
        rw [cdeg_not_mem R hbA] at h1
        have h2 : (A.filter (R.Adj b)).card ≤ (A'.filter (R.Adj b)).card + 2 := by
          have : A.filter (R.Adj b) ⊆ insert a1 (insert a2 (A'.filter (R.Adj b))) := by
            intro z hz
            rw [Finset.mem_filter] at hz
            simp only [Finset.mem_insert, Finset.mem_filter, hA', Finset.mem_erase]
            by_cases e1 : z = a1
            · exact Or.inl e1
            · by_cases e2 : z = a2
              · exact Or.inr (Or.inl e2)
              · exact Or.inr (Or.inr ⟨⟨e2, e1, hz.1⟩, hz.2⟩)
          have := Finset.card_le_card this
          have := Finset.card_insert_le a1 (insert a2 (A'.filter (R.Adj b)))
          have := Finset.card_insert_le a2 (A'.filter (R.Adj b))
          omega
        omega
      obtain ⟨f, hfi, hf⟩ := pm_of_min_degree R A' B' hcardAB hdegA hdegB
      have hdisj : Disjoint A' B' := by
        rw [Finset.disjoint_left]; intro z hz hz'
        exact Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz'))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      let τ : W → W := fun x => if x = a1 then a2 else if x = a2 then a1 else
        if x = b1 then b2 else if x = b2 then b1 else x
      have hab : ∀ i j, (i = a1 ∨ i = a2) → (j = b1 ∨ j = b2) → i ≠ j := by
        rintro i j (rfl | rfl) (rfl | rfl) h <;> simp_all
      have hτ : ∀ x, x ∉ A' → x ∉ B' →
          τ x ∉ A' ∧ τ x ∉ B' ∧ τ (τ x) = x ∧ R.Adj x (τ x) := by
        intro x hx hx'
        have hcases : x = a1 ∨ x = a2 ∨ x = b1 ∨ x = b2 := by
          by_cases hxA : x ∈ A
          · by_contra h; push Not at h
            exact hx (by rw [hA']; simp [hxA, h.1, h.2.1])
          · by_contra h; push Not at h
            exact hx' (by rw [hB']; simp [hxA, h.2.2.1, h.2.2.2])
        have nA1 : a1 ∉ A' := by simp [hA']
        have nA2 : a2 ∉ A' := by simp [hA']
        have nB1 : b1 ∉ B' := by simp [hB']
        have nB2 : b2 ∉ B' := by simp [hB']
        have a1B : a1 ∉ B' := fun h => Finset.disjoint_left.1 hdisj.symm h (by
          exfalso; exact Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) ha1)
        have a2B : a2 ∉ B' := fun h =>
          Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) ha2
        have a1B' : a1 ∉ B' := fun h =>
          Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) ha1
        have b1A : b1 ∉ A' := fun h => hb1A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have b2A : b2 ∉ A' := fun h => hb2A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have n1 := hab a1 b1 (Or.inl rfl) (Or.inl rfl)
        have n2 := hab a1 b2 (Or.inl rfl) (Or.inr rfl)
        have n3 := hab a2 b1 (Or.inr rfl) (Or.inl rfl)
        have n4 := hab a2 b2 (Or.inr rfl) (Or.inr rfl)
        have t1 : τ a1 = a2 := by simp [τ]
        have t2 : τ a2 = a1 := by simp [τ, ha12.symm]
        have t3 : τ b1 = b2 := by simp [τ, n1.symm, n3.symm]
        have t4 : τ b2 = b1 := by simp [τ, n2.symm, n4.symm, hbb.symm]
        rcases hcases with h | h | h | h <;> rw [h]
        · rw [t1, t2]; exact ⟨nA2, a2B, rfl, h12⟩
        · rw [t2, t1]; exact ⟨nA1, a1B', rfl, h12.symm⟩
        · rw [t3, t4]; exact ⟨b2A, nB2, rfl, hb12⟩
        · rw [t4, t3]; exact ⟨b1A, nB1, rfl, hb12.symm⟩
      obtain ⟨hμ, hadj⟩ := mkPartner_spec R A' B' f τ hfi (fun a => (hf a).1) hdisj
        (surj_of_inj hcardAB f hfi (fun a => (hf a).1)) (fun a => (hf a).2) hτ
      set μ := mkPartner A' f τ with hμdef
      have hreg' := delPM_regular R hreg μ hμ hadj
      refine colN_of_delPM R μ hμ (ih (delPM R μ hμ) hreg' fun x => ?_)
      -- the matching uses the inside edge a1a2 and only cross edges at A'
      have hfB : ∀ a, f a ∈ B' := fun a => (hf a).1
      have hrest : ∀ x, x ∉ A' → x ∉ B' → μ x = τ x := by
        intro x hx hx'
        have hno : ¬ ∃ a : {a // a ∈ A'}, f a = x := fun ⟨a, ha⟩ => hx' (ha ▸ hfB a)
        rw [hμdef]; unfold mkPartner; simp [hx, hno]
      have a1B : a1 ∉ B' := fun h =>
        Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) ha1
      have a2B : a2 ∉ B' := fun h =>
        Finset.mem_compl.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) ha2
      have hμ1 : μ a1 = a2 := by rw [hrest a1 (by simp [hA']) a1B]; simp [τ]
      have hμ2 : μ a2 = a1 := by rw [hrest a2 (by simp [hA']) a2B]; simp [τ, ha12.symm]
      have hinner : inner (delPM R μ hμ) A + 2 ≤ inner R A := by
        unfold inner
        have hsub : (A ×ˢ A).filter (fun p => (delPM R μ hμ).Adj p.1 p.2) ⊆
            (((A ×ˢ A).filter (fun p => R.Adj p.1 p.2)).erase (a1, a2)).erase (a2, a1) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpA, hpR, hpμ⟩ := hp
          simp only [Finset.mem_erase, Finset.mem_filter]
          refine ⟨fun h => hpμ ?_, fun h => hpμ ?_, hpA, hpR⟩
          · rw [h]; exact hμ2.symm
          · rw [h]; exact hμ1.symm
        have hm1 : (a1, a2) ∈ (A ×ˢ A).filter (fun p => R.Adj p.1 p.2) := by simp [ha1, ha2, h12]
        have hm2 : (a2, a1) ∈ ((A ×ˢ A).filter (fun p => R.Adj p.1 p.2)).erase (a1, a2) := by
          simp [ha1, ha2, h12.symm, ha12.symm]
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1] at this
        have := Finset.card_pos.2 ⟨_, hm1⟩
        have : 2 ≤ ((A ×ˢ A).filter (fun p => R.Adj p.1 p.2)).card := hI2
        omega
      have hcd : cdeg R A x ≤ cdeg (delPM R μ hμ) A x + 1 := by
        unfold cdeg
        have hsub : (univ.filter (fun y => R.Adj x y ∧ (x ∈ A ↔ y ∉ A))).erase (μ x) ⊆
            univ.filter (fun y => (delPM R μ hμ).Adj x y ∧ (x ∈ A ↔ y ∉ A)) := by
          intro y hy
          rw [Finset.mem_erase, Finset.mem_filter] at hy
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hy.2.2.1, hy.1⟩, hy.2.2.2⟩
        have := Finset.card_le_card hsub
        have := Finset.pred_card_le_card_erase (s := univ.filter (fun y => R.Adj x y ∧ (x ∈ A ↔ y ∉ A)))
          (a := μ x)
        omega
      have := hinv x
      omega

end NearBipartiteCases
-- ===== NB4.lean =====

open Finset

namespace NearBipartiteCases

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma two_mul_side_deg_le (R : SimpleGraph W) [DecidableRel R.Adj] {S : Finset W} {x : W} (hx : x ∈ S) :
    2 * (S.filter (R.Adj x)).card ≤ inner R S := by
  unfold inner
  set N := S.filter (R.Adj x)
  have hd : Disjoint (N.map ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩)
      (N.map ⟨fun y => (y, x), fun a b h => (Prod.mk.inj h).1⟩) := by
    rw [Finset.disjoint_left]; intro p hp hp'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨z, hz, hz'⟩ := Finset.mem_map.1 hp'
    have e2 : x = y := congrArg Prod.snd hz'
    exact R.irrefl (e2 ▸ (Finset.mem_filter.1 hy).2)
  have hsub : N.map ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩ ∪
      N.map ⟨fun y => (y, x), fun a b h => (Prod.mk.inj h).1⟩ ⊆
      (S ×ˢ S).filter (fun p => R.Adj p.1 p.2) := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h <;> obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h <;>
      rw [Finset.mem_filter] at hy
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy.1⟩, hy.2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy.1, hx⟩, hy.2.symm⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map] at this
  omega

/-- near-bipartite theorem, general degree `q`: `|A| + 2·inner ≤ 2q` -/
theorem near_bip_colN (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (hreg : G.IsRegularOfDegree q)
    (A : Finset W) (hA : A.card = Aᶜ.card) (hcond : A.card + 2 * inner G A ≤ 2 * q) : ColN G q := by
  refine peel A hA q G hreg fun x => ?_
  have hsplit : ∀ S : Finset W, (S.filter (G.Adj x)).card + (Sᶜ.filter (G.Adj x)).card = q := by
    intro S
    rw [← hreg x, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      SimpleGraph.mem_neighborFinset]; tauto
  by_cases hx : x ∈ A
  · rw [cdeg_mem G hx]
    have h1 := hsplit A; have h2 := two_mul_side_deg_le G hx
    omega
  · rw [cdeg_not_mem G hx]
    have h1 := hsplit Aᶜ; rw [compl_compl] at h1
    have h2 := two_mul_side_deg_le G (Finset.mem_compl.2 hx)
    rw [inner_eq G hreg hA] at h2
    omega

lemma lineGraph_of_colN (G : SimpleGraph W) {q : ℕ} (hq : 0 < q) (h : ColN G q) :
    Nonempty (G.lineGraph.Coloring (Fin q)) := by
  obtain ⟨c, hs, hlt, hp⟩ := h
  let c' : W → W → Fin q := fun x y => if hc : c x y < q then ⟨c x y, hc⟩ else ⟨0, hq⟩
  refine coloring_of_pair' G c' (fun x y => by simp only [c', hs x y]) fun v y z hy hz e => ?_
  simp only [c', hlt v y hy, hlt v z hz, dite_true, Fin.mk.injEq] at e
  exact hp v y z hy hz e

/-- Near-bipartite case, odd n: a balanced split with at most n/4 edges inside each half. -/
theorem near_bip_odd : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card ≤ n →
          Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n _ hn G _ hreg A hA hcond
  have hAc : A.card = Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  exact lineGraph_of_colN G (by omega) (near_bip_colN G hreg A hAc (by unfold inner; omega))

/-- Near-bipartite case, even n: a balanced split with at most (n - 2)/4 edges inside each half. -/
theorem near_bip_even : ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card ≤ n - 2 →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1))) := by
  intro n _ hn G _ hreg A hA hcond
  have hAc : A.card = Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  exact lineGraph_of_colN G (by omega) (near_bip_colN G hreg A hAc (by unfold inner; omega))

end NearBipartiteCases

-- ===== BoundedInternalDegree.lean =====

namespace OneFactorization.BoundedInternalDegree

open Finset SimpleGraph

/-- A greedy coloring with bounded class sizes. The extra p colors
provide capacity for all vertices even after neighbor colors are excluded. -/
theorem bounded_classes {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (delta p b : ℕ) (positive : 0 < p)
    (S : Finset V) (room : S.card ≤ p*b)
    (degree : ∀ x ∈ S, (S.filter (H.Adj x)).card ≤ delta) :
    ∃ c : V → Fin (delta+p),
      (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y) ∧
      ∀ i, (S.filter (fun x => c x = i)).card ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp⟩
  | @insert x S fresh ih =>
    rw [card_insert_of_notMem fresh] at room
    have sub : S ⊆ insert x S := subset_insert _ _
    obtain ⟨c,proper,capacity⟩ := ih (by omega) (fun y hy =>
      (card_le_card (filter_subset_filter _ sub)).trans (degree _ (sub hy)))
    let full := univ.filter (fun i : Fin (delta+p) => b ≤ (S.filter (fun y => c y = i)).card)
    let blocked := (S.filter (H.Adj x)).image c
    have total := sum_card_fiberwise_eq_card_filter S full c
    have used := card_nsmul_le_sum full (fun i => (S.filter (fun y => c y = i)).card) b
      (fun i hi => (mem_filter.mp hi).2)
    simp only [nsmul_eq_mul] at used
    have less : full.card < p := by
      have count := card_le_card (filter_subset (fun y => c y ∈ full) S)
      by_contra hn
      have ge : p*b ≤ full.card*b := Nat.mul_le_mul_right _ (by omega)
      have cover : p*b ≤ S.card := ge.trans (used.trans (total.le.trans count))
      omega
    have nb : blocked.card ≤ delta := card_image_le.trans
      ((card_le_card (filter_subset_filter _ sub)).trans (degree x (mem_insert_self _ _)))
    have budget := card_union_le full blocked
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (s := full ∪ blocked) (t := univ) (by simpa using (show (full ∪ blocked).card < delta+p by omega))
    have notFull : (S.filter (fun y => c y = i)).card < b := by
      by_contra h
      exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
    have free (y : V) (hy : y ∈ S) (hxy : H.Adj x y) : c y ≠ i := by
      intro e
      exact hi (mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,e⟩))
    let c' (y : V) := if y = x then i else c y
    refine ⟨c',?_,?_⟩
    · intro u hu v hv adj
      by_cases ux : u = x
      · subst u
        have vx := adj.ne.symm
        exact (by simpa [c',vx] using (free v ((mem_insert.mp hv).resolve_left vx) adj).symm)
      · have us := (mem_insert.mp hu).resolve_left ux
        by_cases vx : v = x
        · subst v
          simpa [c',ux] using free u us adj.symm
        · simpa [c',ux,vx] using proper u us v ((mem_insert.mp hv).resolve_left vx) adj
    · intro k
      have eq : S.filter (fun y => c' y = k) = S.filter (fun y => c y = k) := by
        apply filter_congr
        intro y hy
        have ne : y ≠ x := fun e => fresh (e ▸ hy)
        simp [c',ne]
      rw [filter_insert,eq]
      by_cases h : i = k
      · subst k
        simp [c',card_insert_of_notMem (show x ∉ S.filter (fun y => c y = i) from
          fun hx => fresh (mem_filter.mp hx).1)]
        omega
      · simpa [c',h] using capacity k

/-- An index represents a pair consisting of one internal edge from
each side. Its four entries are their endpoints in the full vertex set. -/
theorem paired_internal_batches {I W : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq W] (ends : I → Fin 4 → W) (n d : ℕ) (pos : 0 < d)
    (count : 2 * Fintype.card I ≤ n*d)
    (incidence : ∀ w, (univ.filter (fun i => ∃ a, ends i a = w)).card ≤ d)
    :
    ∃ c : I → Fin (4*d+2*d),
      (∀ i j, i ≠ j → c i = c j → ∀ a b, ends i a ≠ ends j b) ∧
      ∀ col, (univ.filter (fun i => c i = col)).card ≤ (n+3)/4 := by
  classical
  let H : SimpleGraph I :=
    { Adj := fun i j => i ≠ j ∧ ∃ a b, ends i a = ends j b
      symm := ⟨by rintro i j ⟨ne,a,b,eq⟩; exact ⟨ne.symm,b,a,eq.symm⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have degree (i : I) : (univ.filter (H.Adj i)).card ≤ 4*d := by
    let row (a : Fin 4) := univ.filter (fun j => ∃ b, ends j b = ends i a)
    have sub : univ.filter (H.Adj i) ⊆ univ.biUnion row := by
      intro j hj
      obtain ⟨_,a,b,h⟩ := (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,b,h.symm⟩⟩
    calc
      _ ≤ _ := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _ : Fin 4, d := sum_le_sum (fun a _ => incidence (ends i a))
      _ = _ := by simp
  have upper : n ≤ 4*((n+3)/4) := by omega
  have room : (univ : Finset I).card ≤ (2*d)*((n+3)/4) := by
    rw [card_univ]
    have h := Nat.mul_le_mul_right d upper
    have eq : 4*((n+3)/4)*d = 2*(2*d*((n+3)/4)) := by ring
    omega
  obtain ⟨c,proper,capacity⟩ := bounded_classes H (4*d) (2*d) ((n+3)/4)
    (by omega) univ room (fun i _ => degree i)
  exact ⟨c,fun i j ne same a b eq =>
    proper i (mem_univ _) j (mem_univ _) ⟨ne,a,b,eq⟩ same,capacity⟩

/-- Complete a prescribed matching on the already covered vertices.
The two free sets can use only edges between them. -/
theorem extend_internal_batch {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W)
    (disj : Disjoint A B) (size : A.card = B.card) (q : ℕ) (room : 2*q ≤ A.card)
    (missA : ∀ a ∈ A, (B.filter (fun b => ¬G.Adj a b)).card ≤ q)
    (missB : ∀ b ∈ B, (A.filter (fun a => ¬G.Adj b a)).card ≤ q)
    (p : W → W) (paired : ∀ x, x ∉ A → x ∉ B →
      p x ∉ A ∧ p x ∉ B ∧ p (p x) = x ∧ G.Adj x (p x)) :
    ∃ m : W → W, (∀ x, m (m x) = x) ∧ (∀ x, G.Adj x (m x)) ∧
      (∀ x ∈ A, m x ∈ B) ∧ (∀ x ∈ B, m x ∈ A) ∧
      ∀ x, x ∉ A → x ∉ B → m x = p x := by
  classical
  obtain ⟨f,inj,hf⟩ := NearBipartiteCases.pm_of_min_degree G A B size
    (fun a ha => by
      have eq := card_filter_add_card_filter_not (s := B) (G.Adj a)
      have le := missA a ha
      omega)
    (fun b hb => by
      have eq := card_filter_add_card_filter_not (s := A) (G.Adj b)
      have le := missB b hb
      omega)
  let m := NearBipartiteCases.mkPartner A f p
  have onto := NearBipartiteCases.surj_of_inj size f inj (fun a => (hf a).1)
  obtain ⟨inv,adj⟩ := NearBipartiteCases.mkPartner_spec G A B f p inj (fun a => (hf a).1)
    disj onto (fun a => (hf a).2) paired
  have atA (x : W) (hx : x ∈ A) : m x = f ⟨x,hx⟩ := by
    simp [m,NearBipartiteCases.mkPartner,hx]
  refine ⟨m,inv,adj,fun x hx => atA x hx ▸ (hf ⟨x,hx⟩).1,?_,?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := onto x hx
    change ∀ x, m (m x) = x at inv
    rw [← atA a a.prop,inv]
    exact a.prop
  · intro x ha hb
    have no : ¬ ∃ a, f a = x := by
      rintro ⟨a,rfl⟩
      exact hb (hf a).1
    simp [m,NearBipartiteCases.mkPartner,ha,no]

open scoped Classical in
/-- Deleting one completed batch costs at most one available neighbor
per vertex, uniformly on every subset of the opposite side. -/
theorem missing_after_batch {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (m : W → W) (inv : ∀ x, m (m x) = x) (x : W) (B : Finset W) :
    (B.filter (fun y => ¬ (NearBipartiteCases.delPM G m inv).Adj x y)).card ≤
      (B.filter (fun y => ¬G.Adj x y)).card + 1 := by
  classical
  let old := B.filter (fun y => ¬G.Adj x y)
  have sub : B.filter (fun y => ¬(NearBipartiteCases.delPM G m inv).Adj x y) ⊆ insert (m x) old := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    by_cases e : y = m x
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hy,fun adj => h ⟨adj,e⟩⟩))
  exact (card_le_card sub).trans (Finset.card_insert_le _ _)

/-- At the last batch, the number of still free vertices suffices for
the half-degree matching criterion even after all earlier rounds. -/
theorem batch_room (n d j s : ℕ) (large : 28*d+3 ≤ n)
    (round : j < 4*d+2*d) (batch : s ≤ (n+3)/4) :
    2*(d+1+j) ≤ n-2*s := by omega

open NearBipartiteCases

/-- A batch is an involution on each side. Its fixed points are the
vertices still needing a cross edge in this round. -/
structure InternalBatch {W : Type*} (A : Finset W) where
  mate : W → W
  invol : ∀ x, mate (mate x) = x
  side : ∀ x, mate x ∈ A ↔ x ∈ A

private def InternalBatch.free {W : Type*} [DecidableEq W] {A : Finset W}
    (p : InternalBatch A) (B : Finset W) := B.filter fun x => p.mate x = x

/-- Complete all scheduled internal matchings and color the resulting
regular bipartite residual. The cross-degree allowance accounts for all
earlier rounds, including an empty internal batch. -/
theorem colour_of_internal_schedule {W : Type*} [Fintype W] [DecidableEq W]
    (A : Finset W) (balanced : A.card = Aᶜ.card) (L : List (InternalBatch A))
    (rem q : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree (rem+L.length))
    (missA : ∀ x ∈ A, (Aᶜ.filter (fun y => ¬G.Adj x y)).card ≤ q)
    (missB : ∀ x ∈ Aᶜ, (A.filter (fun y => ¬G.Adj x y)).card ≤ q)
    (sizes : ∀ p ∈ L, (p.free A).card = (p.free Aᶜ).card ∧
      2*(q+L.length-1) ≤ (p.free A).card)
    (separate : L.Pairwise (fun p t => ∀ x, t.mate x ≠ x → t.mate x ≠ p.mate x))
    (covers : ∀ x y, (x ∈ A ↔ y ∈ A) →
      (G.Adj x y ↔ x ≠ y ∧ ∃ p ∈ L, p.mate x = y)) :
    ColN G (rem+L.length) := by
  classical
  induction L generalizing q G with
  | nil =>
    apply koenig A balanced _ G regular
    intro x y h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all
  | cons p tail ih =>
    obtain ⟨same,space⟩ := sizes p (List.mem_cons_self ..)
    have notFree (x : W) (hx : p.mate x ≠ x) : x ∉ p.free A ∧ x ∉ p.free Aᶜ := by
      simp [InternalBatch.free,hx]
    have moved (x : W) (a : x ∉ p.free A) (b : x ∉ p.free Aᶜ) : p.mate x ≠ x := by
      intro eq
      by_cases inside : x ∈ A <;> simp_all [InternalBatch.free]
    obtain ⟨m,inv,adj,left,right,kept⟩ := extend_internal_batch G (p.free A) (p.free Aᶜ)
      (Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_compl.mp (mem_filter.mp h₂).1) (mem_filter.mp h₁).1))
      same q (by simp only [List.length_cons] at space; omega)
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (missA x (mem_filter.mp hx).1))
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (missB x (mem_filter.mp hx).1)) p.mate (by
        intro x h₁ h₂
        have ne := moved x h₁ h₂
        have h := notFree (p.mate x) (by rw [p.invol]; exact ne.symm)
        exact ⟨h.1,h.2,p.invol x,(covers _ _ (p.side x).symm).mpr
          ⟨ne.symm,p,List.mem_cons_self ..,rfl⟩⟩)
    have internal (x y : W) (side : x ∈ A ↔ y ∈ A) (ne : x ≠ y) :
        y = m x ↔ y = p.mate x := by
      by_cases fixed : p.mate x = x
      · have other : m x ≠ y := by
          intro eq
          by_cases ha : x ∈ A
          · have z := left x (mem_filter.mpr ⟨ha,fixed⟩)
            exact (mem_compl.mp (mem_filter.mp z).1) (eq.symm ▸ side.mp ha)
          · have z := right x (mem_filter.mpr ⟨mem_compl.mpr ha,fixed⟩)
            exact ha (side.mpr (eq ▸ (mem_filter.mp z).1))
        simp [fixed,ne.symm,other.symm]
      · have nf := notFree x fixed
        rw [kept x nf.1 nf.2]
    let H := delPM G m inv
    have deg : G.IsRegularOfDegree ((rem+tail.length)+1) := by
      simpa only [List.length_cons,Nat.add_assoc] using regular
    have next : ColN H (rem+tail.length) := by
      apply ih (q+1) H (delPM_regular G deg m inv adj)
      · intro x hx
        exact (missing_after_batch G m inv x Aᶜ).trans (Nat.add_le_add_right (missA x hx) 1)
      · intro x hx
        exact (missing_after_batch G m inv x A).trans (Nat.add_le_add_right (missB x hx) 1)
      · intro t ht
        obtain ⟨size,room⟩ := sizes t (List.mem_cons_of_mem _ ht)
        simp only [List.length_cons] at room
        exact ⟨size,by omega⟩
      · exact (List.pairwise_cons.mp separate).2
      · intro x y side
        change (G.Adj x y ∧ y ≠ m x) ↔ _
        constructor
        · rintro ⟨h,nm⟩
          obtain ⟨ne,t,ht,he⟩ := (covers x y side).mp h
          rcases List.mem_cons.mp ht with rfl | ht
          · exact (nm ((internal x y side ne).mpr he.symm)).elim
          · exact ⟨ne,t,ht,he⟩
        · rintro ⟨ne,t,ht,he⟩
          refine ⟨(covers x y side).mpr ⟨ne,t,List.mem_cons_of_mem _ ht,he⟩,?_⟩
          intro eq
          exact (List.pairwise_cons.mp separate).1 t ht x (he.symm ▸ ne.symm)
            (he.trans ((internal x y side ne).mp eq))
    exact colN_of_delPM G m inv next

/-- Complete an internal edge coloring when the number of touched
vertices is balanced in each color and all free sets meet the bound. -/
theorem colour_of_balanced_internal_colouring {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) (balanced : A.card = Aᶜ.card)
    (t rem q : ℕ) (regular : G.IsRegularOfDegree (rem+t))
    (missA : ∀ x ∈ A, (Aᶜ.filter (fun y => ¬G.Adj x y)).card ≤ q)
    (missB : ∀ x ∈ Aᶜ, (A.filter (fun y => ¬G.Adj x y)).card ≤ q)
    (edgeCol : W → W → Fin t) (sym : ∀ x y, edgeCol x y = edgeCol y x)
    (proper : ∀ x y z, G.Adj x y → G.Adj x z → (x ∈ A ↔ y ∈ A) →
      (x ∈ A ↔ z ∈ A) → edgeCol x y = edgeCol x z → y = z)
    (sizes : ∀ i : Fin t,
      let free := fun x => ¬∃ y, G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ edgeCol x y = i
      (A.filter free).card = (Aᶜ.filter free).card ∧ 2*(q+t-1) ≤ (A.filter free).card) :
    ColN G (rem+t) := by
  classical
  let E (i : Fin t) (x y : W) := G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ edgeCol x y = i
  let f (i : Fin t) (x : W) := if h : ∃ y, E i x y then h.choose else x
  have partner (i : Fin t) (x y : W) (h : E i x y) : f i x = y := by
    have ex : ∃ w, E i x w := ⟨y,h⟩
    have e := ex.choose_spec
    simp only [f,dif_pos ex]
    exact proper _ _ _ e.1 h.1 e.2.1 h.2.1 (e.2.2.trans h.2.2.symm)
  have fixed (i : Fin t) (x : W) : f i x = x ↔ ¬ ∃ y, E i x y := by
    constructor
    · rintro eq ⟨y,h⟩
      exact h.1.ne (eq.symm.trans (partner i x y h))
    · intro no
      simp [f,no]
  have moved (i : Fin t) (x : W) (ne : f i x ≠ x) : E i x (f i x) := by
    by_contra h
    apply ne
    apply (fixed i x).mpr
    rintro ⟨y,hy⟩
    exact h ((partner i x y hy).symm ▸ hy)
  let batch (i : Fin t) : InternalBatch A := {
    mate := f i
    invol := fun x => by
      by_cases eq : f i x = x
      · rw [eq,eq]
      have h := moved i x eq
      exact partner i _ _ ⟨h.1.symm,h.2.1.symm,(sym _ _).trans h.2.2⟩
    side := fun x => by
      by_cases eq : f i x = x
      · rw [eq]
      exact (moved i x eq).2.1.symm }
  let L := List.ofFn batch
  have len : L.length = t := List.length_ofFn
  rw [← len] at regular ⊢
  apply colour_of_internal_schedule A balanced L rem q G regular missA missB
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    simpa only [InternalBatch.free,batch,fixed,len,E] using sizes i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt x ne eq
    simp only [L,List.getElem_ofFn,batch] at ne eq
    let a : Fin t := ⟨i,len ▸ hi⟩
    let b : Fin t := ⟨j,len ▸ hj⟩
    have eb := moved b x ne
    have ea := moved a x (fun e => ne (eq.trans e))
    have same : b = a := eb.2.2.symm.trans ((congrArg (edgeCol x) eq).trans ea.2.2)
    have v := congrArg Fin.val same
    change j = i at v
    omega
  · intro x y side
    constructor
    · intro adj
      let i := edgeCol x y
      exact ⟨adj.ne,batch i,List.mem_ofFn.mpr ⟨i,rfl⟩,partner i x y ⟨adj,side,rfl⟩⟩
    · rintro ⟨ne,p,hp,he⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      have e : f i x = y := he
      exact e ▸ (moved i x (fun h => ne (h.symm.trans e))).1

/-- Count each internal edge once by ordering its endpoints. -/
def sideEdges {W : Type*} [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (A : Finset W) := (A ×ˢ A).filter (fun e => G.Adj e.1 e.2 ∧ e.1 < e.2)

theorem twice_sideEdges {W : Type*} [Fintype W] [LinearOrder W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (A : Finset W) : 2*(sideEdges G A).card = inner G A := by
  let E := (A ×ˢ A).filter (fun e => G.Adj e.1 e.2)
  let F := E.filter (fun e => e.1 < e.2)
  let B := E.filter (fun e => ¬e.1 < e.2)
  have eq : F = sideEdges G A := by ext; simp [F,E,sideEdges,and_assoc]
  have flip : F.card = B.card := by
    apply card_bij (fun e _ => e.swap)
    · rintro ⟨x,y⟩ h
      obtain ⟨he,lt⟩ := mem_filter.mp h
      obtain ⟨hp,adj⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,adj.symm⟩,
        lt.asymm⟩
    · intro a _ b _ h
      simpa using congrArg Prod.swap h
    · rintro ⟨x,y⟩ h
      obtain ⟨he,ge⟩ := mem_filter.mp h
      obtain ⟨hp,adj⟩ := mem_filter.mp he
      exact ⟨(y,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,adj.symm⟩,
        lt_of_le_of_ne (le_of_not_gt ge) adj.ne.symm⟩,rfl⟩
  have sum : F.card+B.card = E.card := card_filter_add_card_filter_not ..
  change _ = E.card
  rw [← eq]
  omega

theorem sideEdges_incidence {W : Type*} [LinearOrder W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (A : Finset W) (x : W) :
    ((sideEdges G A).filter (fun e => x = e.1 ∨ x = e.2)).card ≤ (A.filter (G.Adj x)).card := by
  let other (e : W × W) := if x = e.1 then e.2 else e.1
  apply card_le_card_of_injOn other
  · rintro ⟨a,b⟩ h
    obtain ⟨he,hx⟩ := mem_filter.mp h
    obtain ⟨hp,adj,lt⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    change x = a ∨ x = b at hx
    rcases hx with hx | hx <;> subst x
    · simpa [other] using (mem_filter.mpr ⟨hb,adj⟩ : b ∈ A.filter (G.Adj a))
    · simpa [other,lt.ne.symm] using (mem_filter.mpr ⟨ha,adj.symm⟩ : a ∈ A.filter (G.Adj b))
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ eq
    obtain ⟨he,hx⟩ := mem_filter.mp h₁
    obtain ⟨hf,hy⟩ := mem_filter.mp h₂
    have ab : a < b := (mem_filter.mp he).2.2
    have cd : c < d := (mem_filter.mp hf).2.2
    simp only [other,Prod.mk.injEq] at eq ⊢
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp_all <;> grind

end OneFactorization.BoundedInternalDegree

-- ===== Final assembly: pairing the internal edges of the two sides =====

namespace OneFactorization.BoundedInternalDegree

open Finset SimpleGraph NearBipartiteCases

theorem key_endpoint {W : Type*} [LinearOrder W] (x y : W) :
    x = min x y ∨ x = max x y := by
  rcases le_total x y with h | h
  · left; exact (min_eq_left h).symm
  · right; exact (max_eq_left h).symm

theorem key_inj {W : Type*} [LinearOrder W] (x y z : W)
    (h : (min x y, max x y) = (min x z, max x z)) : y = z := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total x y with a | a <;> rcases le_total x z with b | b
  · rwa [max_eq_right a, max_eq_right b] at h2
  · rw [min_eq_left a, min_eq_right b] at h1
    rw [max_eq_right a, max_eq_left b] at h2
    subst h1; exact h2
  · rw [min_eq_right a, min_eq_left b] at h1
    rw [max_eq_left a, max_eq_right b] at h2
    subst h1; exact h2
  · rwa [min_eq_right a, min_eq_right b] at h1

theorem inner_eq_sum {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (S : Finset W) :
    NearBipartiteCases.inner G S = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
  unfold NearBipartiteCases.inner
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]

theorem bounded_internal_colN {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) (n d r : ℕ)
    (hA : A.card = n) (hAc : Aᶜ.card = n) (hr : n ≤ r + 1) (hreg : G.IsRegularOfDegree r)
    (degA : ∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d)
    (degB : ∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d)
    (large : 28 * d + 3 ≤ n) : ColN G r := by
  have balanced : A.card = Aᶜ.card := hA.trans hAc.symm
  have hsplit : ∀ x, ∀ S : Finset W, (S.filter (G.Adj x)).card + (Sᶜ.filter (G.Adj x)).card = r := by
    intro x S
    rw [← hreg x, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      SimpleGraph.mem_neighborFinset]; tauto
  have missA : ∀ x ∈ A, (Aᶜ.filter (fun y => ¬G.Adj x y)).card ≤ d + 1 := by
    intro x hx
    have h1 := hsplit x A
    have h2 := degA x hx
    have h3 := card_filter_add_card_filter_not (s := Aᶜ) (G.Adj x)
    omega
  have missB : ∀ x ∈ Aᶜ, (A.filter (fun y => ¬G.Adj x y)).card ≤ d + 1 := by
    intro x hx
    have h1 := hsplit x Aᶜ
    rw [compl_compl] at h1
    have h2 := degB x hx
    have h3 := card_filter_add_card_filter_not (s := A) (G.Adj x)
    omega
  rcases Nat.eq_zero_or_pos d with d0 | pos
  · subst d0
    apply koenig A balanced r G hreg
    intro x y adj
    by_cases hx : x ∈ A
    · simp only [hx, true_iff]
      intro hy
      have : y ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨hy, adj⟩
      have := degA x hx
      rw [Nat.le_zero, card_eq_zero] at this
      simp_all
    · simp only [hx, false_iff, not_not]
      by_contra hy
      have : y ∈ Aᶜ.filter (G.Adj x) := mem_filter.mpr ⟨mem_compl.mpr hy, adj⟩
      have := degB x (mem_compl.mpr hx)
      rw [Nat.le_zero, card_eq_zero] at this
      simp_all
  -- the two sets of internal edges, of equal size
  have hcard : (sideEdges G Aᶜ).card = (sideEdges G A).card := by
    have h1 := twice_sideEdges G A
    have h2 := twice_sideEdges G Aᶜ
    have h3 := inner_eq G hreg balanced
    omega
  obtain ⟨e, he⟩ : ∃ e, (sideEdges G A).card = e := ⟨_, rfl⟩
  let eA : Fin e ≃ (sideEdges G A) := ((sideEdges G A).equivFin.trans (finCongr he)).symm
  let eB : Fin e ≃ (sideEdges G Aᶜ) :=
    ((sideEdges G Aᶜ).equivFin.trans (finCongr (hcard.trans he))).symm
  let ends : Fin e → Fin 4 → W := fun i => ![(eA i).1.1, (eA i).1.2, (eB i).1.1, (eB i).1.2]
  have memA (p : W × W) (hp : p ∈ (sideEdges G A)) : p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2 ∧ p.1 < p.2 := by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp h1).1, (mem_product.mp h1).2, h2, h3⟩
  have memB (p : W × W) (hp : p ∈ (sideEdges G Aᶜ)) : p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ ∧ G.Adj p.1 p.2 ∧ p.1 < p.2 := by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp h1).1, (mem_product.mp h1).2, h2, h3⟩
  have keyMem (S : Finset W) (x y : W) (adj : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
      (min x y, max x y) ∈ sideEdges G S := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_, min_lt_max.mpr adj.ne⟩
    · rcases le_total x y with h | h
      · rw [min_eq_left h]; exact hx
      · rw [min_eq_right h]; exact hy
    · rcases le_total x y with h | h
      · rw [max_eq_right h]; exact hy
      · rw [max_eq_left h]; exact hx
    · rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h]; exact adj
      · rw [min_eq_right h, max_eq_left h]; exact adj.symm
  have count : 2 * Fintype.card (Fin e) ≤ n * d := by
    rw [Fintype.card_fin]
    have h1 := twice_sideEdges G A
    rw [inner_eq_sum] at h1
    have h2 : ∑ x ∈ A, (A.filter (G.Adj x)).card ≤ A.card • d := sum_le_card_nsmul _ _ _ degA
    rw [smul_eq_mul, hA] at h2
    omega
  have incidence : ∀ w, (univ.filter (fun i => ∃ a, ends i a = w)).card ≤ d := by
    intro w
    by_cases hw : w ∈ A
    · have sub : univ.filter (fun i => ∃ a, ends i a = w) ⊆
          univ.filter (fun i => w = (eA i).1.1 ∨ w = (eA i).1.2) := by
        intro i hi
        obtain ⟨a, ha⟩ := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have b1 := (memB _ (eB i).2).1
        have b2 := (memB _ (eB i).2).2.1
        fin_cases a <;> simp [ends] at ha
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
        · exact absurd (ha ▸ b1) (by simpa using hw)
        · exact absurd (ha ▸ b2) (by simpa using hw)
      refine (card_le_card sub).trans ?_
      refine le_trans ?_ ((sideEdges_incidence G A w).trans (degA w hw))
      apply card_le_card_of_injOn (fun i => (eA i).1)
      · intro i hi
        have hi' := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨(eA i).2, hi'⟩
      · intro i _ j _ h
        exact eA.injective (Subtype.ext h)
    · have hw' : w ∈ Aᶜ := mem_compl.mpr hw
      have sub : univ.filter (fun i => ∃ a, ends i a = w) ⊆
          univ.filter (fun i => w = (eB i).1.1 ∨ w = (eB i).1.2) := by
        intro i hi
        obtain ⟨a, ha⟩ := (mem_filter.mp hi).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have b1 := (memA _ (eA i).2).1
        have b2 := (memA _ (eA i).2).2.1
        fin_cases a <;> simp [ends] at ha
        · exact absurd (ha ▸ b1) hw
        · exact absurd (ha ▸ b2) hw
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
      refine (card_le_card sub).trans ?_
      refine le_trans ?_ ((sideEdges_incidence G Aᶜ w).trans (degB w hw'))
      apply card_le_card_of_injOn (fun i => (eB i).1)
      · intro i hi
        have hi' := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨(eB i).2, hi'⟩
      · intro i _ j _ h
        exact eB.injective (Subtype.ext h)
  obtain ⟨c, disj, capacity⟩ := paired_internal_batches ends n d pos count incidence
  let edgeCol : W → W → Fin (4 * d + 2 * d) := fun x y =>
    if h : (min x y, max x y) ∈ (sideEdges G A) then c (eA.symm ⟨_, h⟩)
    else if h' : (min x y, max x y) ∈ (sideEdges G Aᶜ) then c (eB.symm ⟨_, h'⟩) else ⟨0, by omega⟩
  have sym : ∀ x y, edgeCol x y = edgeCol y x := by
    intro x y
    simp only [edgeCol, min_comm x y, max_comm x y]
  have colA (x y : W) (i : Fin e) (hk : (min x y, max x y) = (eA i).1) : edgeCol x y = c i := by
    have h : (min x y, max x y) ∈ (sideEdges G A) := by rw [hk]; exact (eA i).2
    simp only [edgeCol, dif_pos h]
    congr 1
    exact eA.symm_apply_eq.mpr (Subtype.ext hk)
  have colB (x y : W) (i : Fin e) (hk : (min x y, max x y) = (eB i).1) : edgeCol x y = c i := by
    have h : (min x y, max x y) ∈ (sideEdges G Aᶜ) := by rw [hk]; exact (eB i).2
    have h' : (min x y, max x y) ∉ (sideEdges G A) := by
      intro m
      exact mem_compl.mp (memB _ h).1 (memA _ m).1
    simp only [edgeCol, dif_neg h', dif_pos h]
    congr 1
    exact eB.symm_apply_eq.mpr (Subtype.ext hk)
  have getA (x y : W) (adj : G.Adj x y) (hx : x ∈ A) (hy : y ∈ A) :
      ∃ i, (min x y, max x y) = (eA i).1 ∧ edgeCol x y = c i := by
    refine ⟨eA.symm ⟨_, keyMem A x y adj hx hy⟩, ?_, ?_⟩
    · simp
    · exact colA x y _ (by simp)
  have getB (x y : W) (adj : G.Adj x y) (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ) :
      ∃ i, (min x y, max x y) = (eB i).1 ∧ edgeCol x y = c i := by
    refine ⟨eB.symm ⟨_, keyMem Aᶜ x y adj hx hy⟩, ?_, ?_⟩
    · simp
    · exact colB x y _ (by simp)
  have endsA (x y : W) (i : Fin e) (hk : (min x y, max x y) = (eA i).1) : ∃ a, ends i a = x := by
    rcases key_endpoint x y with h | h
    · exact ⟨0, by simp [ends, ← hk, ← h]⟩
    · exact ⟨1, by simp [ends, ← hk, ← h]⟩
  have endsB (x y : W) (i : Fin e) (hk : (min x y, max x y) = (eB i).1) : ∃ a, ends i a = x := by
    rcases key_endpoint x y with h | h
    · exact ⟨2, by simp [ends, ← hk, ← h]⟩
    · exact ⟨3, by simp [ends, ← hk, ← h]⟩
  have proper : ∀ x y z, G.Adj x y → G.Adj x z → (x ∈ A ↔ y ∈ A) →
      (x ∈ A ↔ z ∈ A) → edgeCol x y = edgeCol x z → y = z := by
    intro x y z axy axz sy sz same
    by_cases hx : x ∈ A
    · obtain ⟨i, ki, ci⟩ := getA x y axy hx (sy.mp hx)
      obtain ⟨j, kj, cj⟩ := getA x z axz hx (sz.mp hx)
      by_cases ij : i = j
      · subst ij
        exact key_inj x y z (ki.trans kj.symm)
      · obtain ⟨a, ha⟩ := endsA x y i ki
        obtain ⟨b, hb⟩ := endsA x z j kj
        exact absurd (ha.trans hb.symm) (disj i j ij (ci.symm.trans (same.trans cj)) a b)
    · have hx' : x ∈ Aᶜ := mem_compl.mpr hx
      have hy : y ∈ Aᶜ := mem_compl.mpr (fun h => hx (sy.mpr h))
      have hz : z ∈ Aᶜ := mem_compl.mpr (fun h => hx (sz.mpr h))
      obtain ⟨i, ki, ci⟩ := getB x y axy hx' hy
      obtain ⟨j, kj, cj⟩ := getB x z axz hx' hz
      by_cases ij : i = j
      · subst ij
        exact key_inj x y z (ki.trans kj.symm)
      · obtain ⟨a, ha⟩ := endsB x y i ki
        obtain ⟨b, hb⟩ := endsB x z j kj
        exact absurd (ha.trans hb.symm) (disj i j ij (ci.symm.trans (same.trans cj)) a b)
  -- the touched vertices of one colour on each side
  have touched (col : Fin (4 * d + 2 * d)) (S : Finset W) (eS : Fin e ≃ sideEdges G S)
      (colS : ∀ x y i, (min x y, max x y) = (eS i).1 → edgeCol x y = c i)
      (getS : ∀ x y, G.Adj x y → x ∈ S → y ∈ S →
        ∃ i, (min x y, max x y) = (eS i).1 ∧ edgeCol x y = c i)
      (endS : ∀ i, ∃ a b, ends i a = (eS i).1.1 ∧ ends i b = (eS i).1.2)
      (sideS : ∀ x y, x ∈ S → (x ∈ A ↔ y ∈ A) → y ∈ S)
      (sideS' : ∀ x y, x ∈ S → y ∈ S → (x ∈ A ↔ y ∈ A)) :
      (S.filter (fun x => ∃ y, G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ edgeCol x y = col)).card =
        2 * (univ.filter (fun i => c i = col)).card := by
    have eq : S.filter (fun x => ∃ y, G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ edgeCol x y = col) =
        (univ.filter (fun i => c i = col)).biUnion (fun i => {(eS i).1.1, (eS i).1.2}) := by
      ext x
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, y, adj, side, hc⟩
        obtain ⟨i, ki, ci⟩ := getS x y adj hx (sideS x y hx side)
        refine ⟨i, ci ▸ hc, ?_⟩
        rw [← ki]
        exact key_endpoint x y
      · rintro ⟨i, ci, hx | hx⟩
        · obtain ⟨h1, h2, h3⟩ := mem_filter.mp (eS i).2
          obtain ⟨m1, m2⟩ := mem_product.mp h1
          refine ⟨hx ▸ m1, (eS i).1.2, hx ▸ h2, hx ▸ sideS' _ _ m1 m2, ?_⟩
          rw [hx, colS _ _ i (by rw [min_eq_left h3.le, max_eq_right h3.le]), ci]
        · obtain ⟨h1, h2, h3⟩ := mem_filter.mp (eS i).2
          obtain ⟨m1, m2⟩ := mem_product.mp h1
          refine ⟨hx ▸ m2, (eS i).1.1, hx ▸ h2.symm, hx ▸ sideS' _ _ m2 m1, ?_⟩
          rw [hx, colS _ _ i (by rw [min_eq_right h3.le, max_eq_left h3.le]), ci]
    rw [eq, card_biUnion]
    · rw [sum_congr rfl (fun i _ => card_pair (ne_of_lt (mem_filter.mp (eS i).2).2.2)),
        sum_const, smul_eq_mul, mul_comm]
    · intro i hi j hj ij
      simp only [coe_filter, mem_univ, true_and] at hi hj
      obtain ⟨a1, b1, ha1, hb1⟩ := endS i
      obtain ⟨a2, b2, ha2, hb2⟩ := endS j
      have dj := disj i j ij (hi.trans hj.symm)
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_insert, mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact dj a1 a2 (by rw [ha1, ha2]; exact h)
      · exact dj a1 b2 (by rw [ha1, hb2]; exact h)
      · exact dj b1 a2 (by rw [hb1, ha2]; exact h)
      · exact dj b1 b2 (by rw [hb1, hb2]; exact h)
  have rem_eq : (r - (4 * d + 2 * d)) + (4 * d + 2 * d) = r := by omega
  rw [← rem_eq] at hreg ⊢
  apply colour_of_balanced_internal_colouring G A balanced (4 * d + 2 * d) (r - (4 * d + 2 * d)) (d + 1) hreg missA missB
    edgeCol sym proper
  intro col free
  have tA := touched col A eA colA getA (fun i => ⟨0, 1, rfl, rfl⟩)
    (fun x y hx s => s.mp hx) (fun x y hx hy => by simp [hx, hy])
  have tB := touched col Aᶜ eB colB getB (fun i => ⟨2, 3, rfl, rfl⟩)
    (fun x y hx s => mem_compl.mpr (fun h => mem_compl.mp hx (s.mpr h)))
    (fun x y hx hy => by simp [mem_compl.mp hx, mem_compl.mp hy])
  have cap := capacity col
  have nA := card_filter_add_card_filter_not (s := A)
    (fun x => ∃ y, G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ edgeCol x y = col)
  have nB := card_filter_add_card_filter_not (s := Aᶜ)
    (fun x => ∃ y, G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ edgeCol x y = col)
  have room := batch_room n d (4 * d + 2 * d - 1) (univ.filter (fun i => c i = col)).card large
    (by omega) cap
  simp only [free]
  constructor
  · omega
  · omega

/-- Bounded internal degree, general form on a linearly ordered vertex type. -/
theorem bounded_internal_lineGraph {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) (n d r : ℕ)
    (hA : A.card = n) (hAc : Aᶜ.card = n) (hr : n ≤ r + 1) (hreg : G.IsRegularOfDegree r)
    (degA : ∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d)
    (degB : ∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d)
    (large : 28 * d + 3 ≤ n) : Nonempty (G.lineGraph.Coloring (Fin r)) :=
  lineGraph_of_colN G (by omega) (bounded_internal_colN G A n d r hA hAc hr hreg degA degB large)

theorem bounded_internal_odd : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ (A : Finset (Fin (2 * n))) (d : ℕ), A.card = n →
        (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d) →
        (∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d) →
        28 * d + 3 ≤ n → Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n _ _ G _ hreg A d hA degA degB large
  have hAc : Aᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  exact bounded_internal_lineGraph G A n d n hA hAc (by omega) hreg degA degB large

theorem bounded_internal_even : ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ (A : Finset (Fin (2 * n))) (d : ℕ), A.card = n →
        (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ d) →
        (∀ x ∈ Aᶜ, (Aᶜ.filter (G.Adj x)).card ≤ d) →
        28 * d + 3 ≤ n → Nonempty (G.lineGraph.Coloring (Fin (n - 1))) := by
  intro n _ hn G _ hreg A d hA degA degB large
  have hAc : Aᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  exact bounded_internal_lineGraph G A n d (n - 1) hA hAc (by omega) hreg degA degB large

end OneFactorization.BoundedInternalDegree

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1_H2_R2.H1 :=
  OneFactorization.BoundedInternalDegree.bounded_internal_even

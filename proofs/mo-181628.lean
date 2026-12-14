import OMAStatements.S_mo_181628

open MeasureTheory ProbabilityTheory SimpleGraph Filter Real
open scoped ENat ENNReal BigOperators Topology
namespace Drift

abbrev Ω (V : Type) := Sym2 V → Prop
noncomputable def law (p : unitInterval) (V : Type) : Measure (Ω V) :=
  Measure.infinitePi fun (e : Sym2 V) => bernoulliMeasure (¬e.IsDiag) False p
instance (p : unitInterval) (V : Type) : IsProbabilityMeasure (law p V) := by
  unfold law
  infer_instance

def graph {V : Type} (x : Ω V) : SimpleGraph V := fromEdgeSet {e | x e}
instance {V : Type} [Finite V] : MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have h := measurable_edgeSet ((Set.toFinite (edgeSet '' ({G} : Set (SimpleGraph V)))).measurableSet)
    rwa [Set.preimage_image_eq _ edgeSet_injective] at h

lemma graph_law {V : Type} [Finite V] (p : unitInterval) (A : Set (SimpleGraph V)) :
    binomialRandom V p A = law p V (graph ⁻¹' A) := by
  rw [binomialRandom_eq_map, Measure.map_apply measurable_fromEdgeSet (Set.toFinite A).measurableSet]
  exact setBernoulli_apply' _

lemma adj_graph {V : Type} (x : Ω V) (u v : V) : (graph x).Adj u v ↔ x s(u,v) ∧ u ≠ v := by
  simp [graph, fromEdgeSet_adj]

lemma probTrue (p : unitInterval) : bernoulliMeasure True False p {True} = ENNReal.ofReal p := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp)]
  rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
  rfl

lemma probFalse (p : unitInterval) : bernoulliMeasure True False p {False} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp)]
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
  rfl

lemma pin {V : Type} (p : unitInterval) (F : Finset (Sym2 V)) (t : Prop)
    (hF : ∀ e ∈ F, ¬e.IsDiag) : law p V {x | ∀ e ∈ F, x e = t} = (bernoulliMeasure True False p {t}) ^ F.card := by
  change law p V ((↑F : Set (Sym2 V)).pi fun _ => {t}) = _
  rw [law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro e he
  rw [show (¬ e.IsDiag) = True from propext (iff_true_intro (hF e he))]

lemma union_bound {ι X : Type} [Fintype ι] [MeasurableSpace X] (μ : Measure X) (A : ι → Set X)
    (b : ℝ≥0∞) (h : ∀ i, μ (A i) ≤ b) : μ (⋃ i, A i) ≤ (Fintype.card ι : ℝ≥0∞) * b := by
  calc
    _ ≤ ∑ i, μ (A i) := by simpa using measure_iUnion_le (μ := μ) A
    _ ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

lemma union_finset {ι X : Type} [MeasurableSpace X] (μ : Measure X) (s : Finset ι) (A : ι → Set X)
    (b : ℝ≥0∞) (h : ∀ i ∈ s, μ (A i) ≤ b) : μ (⋃ i ∈ s, A i) ≤ (s.card : ℝ≥0∞) * b := by
  classical
  have he : (⋃ i ∈ s, A i) = ⋃ i : s, A i := by ext x; simp
  rw [he, ← Fintype.card_coe]
  exact union_bound _ _ _ fun i => h i i.2

noncomputable def mix {V : Type} (c : Sym2 V → Prop) (z : Ω V × Ω V) : Ω V := by
  classical exact fun e => if c e then z.1 e else z.2 e

lemma mix_law {V : Type} [Finite V] (p : unitInterval) (c : Sym2 V → Prop) :
    Measure.map (mix c) ((law p V).prod (law p V)) = law p V := by
  classical
  change _ = Measure.infinitePi _
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (fun _ _ => MeasurableSet.of_discrete) MeasurableSet.of_discrete]
  have he : mix c ⁻¹' ((↑s : Set (Sym2 V)).pi t) =
      ((↑(s.filter c) : Set (Sym2 V)).pi t) ×ˢ ((↑(s.filter fun e => ¬c e) : Set (Sym2 V)).pi t) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter, mix]
    constructor
    · intro h
      exact ⟨fun e he => by simpa [he.2] using h e he.1, fun e he => by simpa [he.2] using h e he.1⟩
    · rintro ⟨ha, hb⟩ e he
      by_cases hc : c e
      · simpa [hc] using ha e ⟨he, hc⟩
      · simpa [hc] using hb e ⟨he, hc⟩
  rw [he, Measure.prod_prod]
  simp only [law, Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact s.prod_filter_mul_prod_filter_not c _

lemma mix_bound {V : Type} [Finite V] (p : unitInterval) (c : Sym2 V → Prop)
    (A : Set (Ω V)) (b : ℝ≥0∞) (h : ∀ x, law p V {y | mix c (x,y) ∈ A} ≤ b) : law p V A ≤ b := by
  rw [← mix_law p c, Measure.map_apply (fun _ _ => MeasurableSet.of_discrete) MeasurableSet.of_discrete,
    Measure.prod_apply MeasurableSet.of_discrete]
  exact (lintegral_mono h).trans_eq (by simp)

noncomputable def cross {V : Type} (S T : Finset V) : Finset (Sym2 V) := by
  classical exact (S ×ˢ T).image fun a => s(a.1,a.2)

lemma no_edges {V : Type} (p : unitInterval) (S T : Finset V) (hd : Disjoint S T) :
    law p V {x | ∀ a ∈ S, ∀ b ∈ T, ¬(graph x).Adj a b} = ENNReal.ofReal ((1 - (p : ℝ)) ^ (S.card * T.card)) := by
  classical
  have hn (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ T) : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp hd ha hb
  have hnd : ∀ e ∈ cross S T, ¬e.IsDiag := by
    intro e he
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
    have hs := Finset.mem_product.mp hab
    simpa using hn a hs.1 b hs.2
  have hcard : (cross S T).card = S.card * T.card := by
    rw [cross, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 h
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · exact False.elim (hn _ h1.1 _ h2.2 h.1)
  have he : {x : Ω V | ∀ a ∈ S, ∀ b ∈ T, ¬(graph x).Adj a b} = {x | ∀ e ∈ cross S T, x e = False} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h e he
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
      have hs := Finset.mem_product.mp hab
      simpa [adj_graph, hn a hs.1 b hs.2] using h a hs.1 b hs.2
    · intro h a ha b hb
      have hp := h s(a,b) (Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)
      simp [adj_graph, hp]
  rw [he, pin _ _ _ hnd, probFalse, hcard, ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]

lemma star {V : Type} (p : unitInterval) (u : V) (S : Finset V) (hu : u ∉ S) :
    law p V {x | ∀ w ∈ S, x s(u,w)} = ENNReal.ofReal ((p : ℝ) ^ S.card) := by
  classical
  have hinj : Function.Injective (fun w : V => s(u,w)) := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  have he : {x : Ω V | ∀ w ∈ S, x s(u,w)} = {x | ∀ e ∈ S.image (fun w => s(u,w)), x e = True} := by
    ext x
    simp
  have hnd : ∀ e ∈ S.image (fun w => s(u,w)), ¬e.IsDiag := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    simpa using (show u ≠ w from fun h => hu (h ▸ hw))
  rw [he, pin _ _ _ hnd, probTrue, Finset.card_image_of_injective _ hinj, ENNReal.ofReal_pow p.2.1]

lemma star_bound {V : Type} (p : unitInterval) (u : V) (B : Finset V) (k : ℕ) :
    law p V {x | ∃ S ⊆ B, S.card = k ∧ u ∉ S ∧ ∀ w ∈ S, x s(u,w)} ≤
      ENNReal.ofReal (((B.card.choose k) : ℝ) * (p : ℝ)^k) := by
  classical
  have hs : {x : Ω V | ∃ S ⊆ B, S.card = k ∧ u ∉ S ∧ ∀ w ∈ S, x s(u,w)} ⊆
      ⋃ S ∈ B.powersetCard k, {x | u ∉ S ∧ ∀ w ∈ S, x s(u,w)} := by
    rintro x ⟨S,hS,hk,hu,hx⟩
    exact Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS,hk⟩,hu,hx⟩⟩
  refine (measure_mono hs).trans ?_
  have h := union_finset (law p V) (B.powersetCard k) (fun S => {x | u ∉ S ∧ ∀ w ∈ S, x s(u,w)})
    (ENNReal.ofReal ((p : ℝ)^k)) ?_
  · simpa [Finset.card_powersetCard, ENNReal.ofReal_mul (Nat.cast_nonneg _)] using h
  intro S hS
  by_cases hu : u ∈ S
  · simp [hu]
  · simp [hu,star p u S hu,(Finset.mem_powersetCard.mp hS).2]

noncomputable def iq (n k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((n:ℝ)⁻¹ ^ k)
lemma iq_mul (n j k : ℕ) (hn : 0 < n) : (n:ℝ≥0∞)^j * iq n (j+k) = iq n k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [iq, iq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul]
lemma iq_one (n k : ℕ) (hn : 0 < n) : (n:ℝ≥0∞) * iq n (1+k) = iq n k := by
  simpa only [pow_one] using iq_mul n 1 k hn
lemma iq_two (n k : ℕ) (hn : 0 < n) : ((n*n:ℕ):ℝ≥0∞) * iq n (2+k) = iq n k := by
  simpa only [Nat.cast_mul,pow_two] using iq_mul n 2 k hn
lemma exp_iq (n k : ℕ) (hn : 0 < n) : ENNReal.ofReal (Real.exp (-(k:ℝ)*Real.log n)) = iq n k := by
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by exact_mod_cast hn), iq]
lemma iq_anti (n j k : ℕ) (hn : 0 < n) (h : j ≤ k) : iq n k ≤ iq n j := by
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_le_iff_le_one_right (by positivity)]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hn))

lemma expBound (n : ℕ) (hn : 0 < n) (p : unitInterval) (e k : ℕ)
    (h : (k : ℝ) * Real.log n ≤ (p : ℝ) * e) : ENNReal.ofReal ((1 - (p : ℝ)) ^ e) ≤ iq n k := by
  rw [← exp_iq n k hn]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp (-(p : ℝ)))^e := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p:ℝ))]) _
    _ = Real.exp (-(p : ℝ)*e) := by rw [Real.exp_mul, Real.rpow_natCast]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma choose_prob (n D : ℕ) (p : ℝ) (hp : 0 ≤ p) : (n.choose D : ℝ) * p^D ≤ Real.exp (2 * n * p - D/2) := by
  have h1 : (n.choose D : ℝ) * D.factorial ≤ (n:ℝ)^D := by
    exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n D : n.choose D * D.factorial ≤ n^D)
  have h2 : ((2 * n * p)^D / D.factorial : ℝ) ≤ Real.exp (2 * n * p) := by
    exact (Finset.single_le_sum (f := fun k => (2 * n * p)^k / (k.factorial:ℝ))
      (fun k _ => by positivity) (Finset.self_mem_range_succ D)).trans (Real.sum_le_exp_of_nonneg (by positivity) _)
  have h3 : (1/2 : ℝ)^D ≤ Real.exp (-(D:ℝ)/2) := by
    rw [show -(D:ℝ)/2 = (-1/2) * D by ring, Real.exp_mul, Real.rpow_natCast]
    gcongr
    linarith [Real.add_one_le_exp (-1/2)]
  calc
    _ ≤ (n:ℝ)^D / D.factorial * p^D := by
      gcongr
      exact (le_div_iff₀ (by positivity)).mpr h1
    _ = (1/2 : ℝ)^D * ((2 * n * p)^D / D.factorial) := by
      have hh : (1/2 : ℝ)^D * (2*n*p)^D = (n*p)^D := by rw [← mul_pow]; congr 1; ring
      rw [← mul_div_assoc, hh, mul_pow]; ring
    _ ≤ Real.exp (-(D:ℝ)/2) * Real.exp (2 * n * p) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

section Graph
variable {V : Type} [Fintype V]
noncomputable def degFin (G : SimpleGraph V) (a : V) : Finset V := by
  classical exact Finset.univ.filter (G.Adj a)
@[simp] lemma mem_degFin {G : SimpleGraph V} {a b : V} : b ∈ degFin G a ↔ G.Adj a b := by
  classical simp [degFin]
noncomputable def close (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact S.biUnion fun a => insert a (degFin G a)
lemma mem_close {G : SimpleGraph V} {S : Finset V} {w : V} :
    w ∈ close G S ↔ w ∈ S ∨ ∃ a ∈ S, G.Adj a w := by
  classical
  simp only [close, Finset.mem_biUnion, Finset.mem_insert, mem_degFin]
  aesop
noncomputable def ballFin (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w => G.edist v w ≤ r
@[simp] lemma mem_ballFin {G : SimpleGraph V} {v w : V} {r : ℕ} : w ∈ ballFin G v r ↔ G.edist v w ≤ r := by
  classical simp [ballFin]

lemma edist_walk {G : SimpleGraph V} {a b : V} {k : ℕ} :
    G.edist a b ≤ k ↔ ∃ w : G.Walk a b, w.length ≤ k := by
  constructor
  · intro h
    have hr : G.Reachable a b := reachable_of_edist_ne_top (ne_of_lt (h.trans_lt (ENat.natCast_lt_top k)))
    obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
    rw [← hr.coe_dist_eq_edist, ENat.natCast_le_natCast] at h
    exact ⟨w,hw.trans_le h⟩
  · rintro ⟨w,hw⟩
    exact w.edist_le.trans (by exact_mod_cast hw)
lemma ball_step (G : SimpleGraph V) (v : V) (r : ℕ) : ballFin G v (r+1) = close G (ballFin G v r) := by
  ext w
  rw [mem_ballFin, edist_walk, mem_close]
  constructor
  · rintro ⟨q,hq⟩
    have hrev : q.reverse.length ≤ r+1 := by simpa using hq
    generalize q.reverse = p at hrev
    cases p with
    | nil => exact Or.inl (mem_ballFin.mpr (by simp))
    | cons h p =>
      refine Or.inr ⟨_, mem_ballFin.mpr (p.reverse.edist_le.trans ?_), h.symm⟩
      simp only [Walk.length_cons] at hrev
      rw [Walk.length_reverse, ENat.natCast_le_natCast]
      omega
  · rintro (h | ⟨a,ha,h⟩)
    · obtain ⟨p,hp⟩ := edist_walk.mp (mem_ballFin.mp h)
      exact ⟨p, by omega⟩
    · obtain ⟨p,hp⟩ := edist_walk.mp (mem_ballFin.mp ha)
      exact ⟨p.concat h,by simpa using Nat.succ_le_succ hp⟩
lemma ball_zero (G : SimpleGraph V) (v : V) : ballFin G v 0 = {v} := by
  classical
  ext w
  simp only [mem_ballFin, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton]
  exact eq_comm

lemma card_ball_le (G : SimpleGraph V) (v : V) (D : ℕ) (hD : ∀ a, (degFin G a).card < D) (r : ℕ) :
    (ballFin G v r).card ≤ D^r := by
  classical
  induction r with
  | zero => simp [ball_zero]
  | succ r ih =>
    rw [ball_step, close, pow_succ]
    calc
      _ ≤ ∑ a ∈ ballFin G v r, (insert a (degFin G a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ ballFin G v r, D := Finset.sum_le_sum fun a _ => (Finset.card_insert_le _ _).trans (hD a)
      _ = (ballFin G v r).card * D := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma ball_large (G : SimpleGraph V) (T : Finset V) (v : V) (hv : v ∈ T) (L t : ℕ)
    (hside : ∀ {a b}, a ∈ T → G.Adj a b → b ∈ T)
    (hexp : ∀ S ⊆ T, 0 < S.card → S.card < t → L * S.card ≤ (close G S).card)
    (r : ℕ) : ballFin G v r ⊆ T ∧ min t (L^r) ≤ (ballFin G v r).card := by
  classical
  induction r with
  | zero => simp [ball_zero, hv]
  | succ r ih =>
    rw [ball_step]
    have hm : ballFin G v r ⊆ close G (ballFin G v r) := fun _ hw => mem_close.mpr (Or.inl hw)
    refine ⟨fun w hw => ?_, ?_⟩
    · rcases mem_close.mp hw with hw | ⟨a,ha,hab⟩
      · exact ih.1 hw
      · exact hside (ih.1 ha) hab
    · by_cases ht : t ≤ (ballFin G v r).card
      · exact (min_le_left ..).trans (ht.trans (Finset.card_le_card hm))
      have hv' : v ∈ ballFin G v r := by simp
      have hpos : 0 < (ballFin G v r).card := Finset.card_pos.mpr ⟨v,hv'⟩
      have hr : L^r ≤ (ballFin G v r).card := by omega
      exact (min_le_right ..).trans (by
        rw [pow_succ']
        exact (Nat.mul_le_mul_left L hr).trans (hexp _ ih.1 hpos (by omega)))

lemma transfer_short {G H : SimpleGraph V} {u v w : V} {r : ℕ}
    (hu : (r : ℕ∞) < G.edist v u) (hw : G.edist v w ≤ r)
    (h : ∀ a b, a ≠ u → b ≠ u → G.Adj a b → H.Adj a b) : H.edist v w ≤ r := by
  classical
  obtain ⟨p,hp⟩ := edist_walk.mp hw
  have hn : u ∉ p.support := by
    intro hh
    have hle := (p.takeUntil u hh).edist_le
    have ht : (p.takeUntil u hh).length ≤ p.length := by
      have hz := congrArg SimpleGraph.Walk.length (p.take_spec hh)
      rw [SimpleGraph.Walk.length_append] at hz
      omega
    exact (not_le.mpr hu) (hle.trans (by exact_mod_cast ht.trans hp))
  have ht : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      apply (mem_edgeSet H).mpr
      apply h a b
      · intro hau
        apply hn
        subst a
        exact p.mem_support_of_mem_edges he (by simp)
      · intro hbu
        apply hn
        subst b
        exact p.mem_support_of_mem_edges he (by simp)
      · exact (mem_edgeSet G).mp (p.edges_subset_edgeSet he)
  exact edist_walk.mpr ⟨p.transfer H ht, by simpa using hp⟩

noncomputable def side (c : V → Bool) (b : Bool) : Finset V := by
  classical exact Finset.univ.filter fun v => c v = b
@[simp] lemma mem_side {c : V → Bool} {b : Bool} {v : V} : v ∈ side c b ↔ c v = b := by
  classical simp [side]
def same (c : V → Bool) (e : Sym2 V) := ∀ a ∈ e, ∀ b ∈ e, c a = c b
@[simp] lemma same_mk (c : V → Bool) (a b : V) : same c s(a,b) ↔ c a = c b := by
  simp only [same, Sym2.mem_iff]
  constructor
  · intro h
    exact h a (Or.inl rfl) b (Or.inr rfl)
  · rintro h i (rfl | rfl) j (rfl | rfl) <;> simp [h]
def inside (c : V → Bool) (x : Ω V) := graph fun e => x e ∧ same c e
lemma inside_adj (c : V → Bool) (x : Ω V) (a b : V) :
    (inside c x).Adj a b ↔ (graph x).Adj a b ∧ c a = c b := by
  simp only [inside, adj_graph, same_mk]
  tauto
lemma inside_le (c : V → Bool) (x y : Ω V) : inside c x ≤ graph (mix (same c) (x,y)) := by
  intro a b hab
  rw [inside_adj, adj_graph] at hab
  simp [adj_graph, mix, hab.1.1, hab.1.2, hab.2]
lemma cross_adj (c : V → Bool) (x y : Ω V) (a b : V) (h : c a ≠ c b) :
    (graph (mix (same c) (x,y))).Adj a b ↔ (graph y).Adj a b := by simp [adj_graph, mix, h]

lemma same_split (n : ℕ) (hn : 6 ≤ n) : ∃ c : Fin n → Bool, ∀ b, n ≤ 3*(side c b).card := by
  classical
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := n/2) (by simp; omega)
  let c : Fin n → Bool := fun v => decide (v ∈ S)
  refine ⟨c,?_⟩
  intro b
  cases b with
  | false =>
    have h : side c false = Finset.univ \ S := by ext v; simp [c]
    rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ S), hS, Finset.card_univ, Fintype.card_fin]
    omega
  | true =>
    have h : side c true = S := by ext v; simp [c]
    rw [h,hS]
    omega
lemma small_diam {G : SimpleGraph V} [Nonempty V] (c : V → Bool) (r : ℕ)
    (hc : ∀ u v, c u ≠ c v → G.edist u v ≤ ↑(2*r+1))
    (hx : ∀ u, ∃ w, c w ≠ c u ∧ G.Adj u w) : G.Connected ∧ G.diam ≤ 2*r+2 := by
  have hd : G.ediam ≤ ↑(2*r+2) := by
    apply ediam_le_of_edist_le
    intro u v
    by_cases huv : c u = c v
    · obtain ⟨w,hw,ha⟩ := hx u
      have h := G.edist_triangle (u:=u) (v:=w) (w:=v)
      rw [edist_eq_one_iff_adj.mpr ha] at h
      calc
        _ ≤ _ := h
        _ ≤ (1 : ℕ∞) + ↑(2*r+1) := add_le_add_right (hc w v (by rwa [← huv])) _
        _ = _ := by push_cast; ring
    · exact (hc u v huv).trans (by exact_mod_cast (show 2*r+1 ≤ 2*r+2 by omega))
  have ht := ne_of_lt (hd.trans_lt (ENat.natCast_lt_top _))
  refine ⟨connected_of_ediam_ne_top ht,?_⟩
  change G.ediam.toNat ≤ _
  simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hd (ENat.natCast_lt_top _).ne

lemma cross_short (c : V → Bool) (x y : Ω V) (r : ℕ) (u v : V)
    (hL : ballFin (inside c x) u r ⊆ side c (c u)) (hR : ballFin (inside c x) v r ⊆ side c (c v))
    (h : c u ≠ c v) : ↑(2*r+1) < (graph (mix (same c) (x,y))).edist u v →
    ∀ a ∈ ballFin (inside c x) u r, ∀ b ∈ ballFin (inside c x) v r, ¬(graph y).Adj a b := by
  intro hfar a ha b hb hab
  let G := graph (mix (same c) (x,y))
  have hcol : c a ≠ c b := by rw [mem_side.mp (hL ha), mem_side.mp (hR hb)]; exact h
  have h1 : G.edist u a ≤ r := (edist_anti (inside_le c x y)).trans (mem_ballFin.mp ha)
  have h2 : G.edist b v ≤ r := by
    rw [SimpleGraph.edist_comm]
    exact (edist_anti (inside_le c x y)).trans (mem_ballFin.mp hb)
  have h3 : G.edist a b = 1 := edist_eq_one_iff_adj.mpr ((cross_adj c x y a b hcol).mpr hab)
  apply (not_le.mpr hfar)
  calc
    G.edist u v ≤ G.edist u a + (G.edist a b + G.edist b v) :=
      (G.edist_triangle (v:=a)).trans (add_le_add_right (G.edist_triangle (v:=b)) _)
    _ ≤ (r:ℕ∞)+(1+(r:ℕ∞)) := by rw [h3]; gcongr
    _ = _ := by push_cast; ring
end Graph

lemma many_empty {V : Type} (T : Finset V) (m : ℕ) (hm : 0 < m) (hT : 4*m ≤ T.card) :
    ∃ B : Finset (Fin (2*m)) → Finset V,
      (∀ J, m ≤ J.card → B J ⊆ T ∧ T.card ≤ 4*(B J).card) ∧
      ∀ U : Finset V, U.card < m → ∃ J, m ≤ J.card ∧ Disjoint U (B J) := by
  classical
  let b := T.card / (2*m)
  have hb : 0 < b := Nat.div_pos (by omega) (by omega)
  have hdiv : (2*m)*b ≤ T.card := Nat.mul_div_le _ _
  have hd2 : T.card ≤ 4*m*b := by
    have h : T.card % (2*m) + (2*m)*b = T.card := Nat.mod_add_div _ _
    have h' := Nat.mod_lt T.card (show 0 < 2*m by omega)
    have h'' : 2*m ≤ (2*m)*b := by simpa using Nat.mul_le_mul_left (2*m) (show 1 ≤ b by omega)
    calc
      T.card ≤ (2*m)*b + (2*m)*b := by omega
      _ = _ := by ring
  have hc : Fintype.card (Fin (2*m) × Fin b) ≤ Fintype.card T := by simpa using hdiv
  let j : Fin (2*m) × Fin b ↪ T := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  let e : Fin (2*m) × Fin b ↪ V := j.trans (Function.Embedding.subtype _)
  let B : Finset (Fin (2*m)) → Finset V := fun J => (J ×ˢ (Finset.univ : Finset (Fin b))).map e
  have hcard (J : Finset (Fin (2*m))) : (B J).card = J.card * b := by simp [B]
  refine ⟨B,?_ ,?_⟩
  · intro J hJ
    refine ⟨?_,?_⟩
    · rintro w hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hw
      exact (j a).2
    · rw [hcard]
      exact hd2.trans (by rw [mul_assoc]; gcongr)
  · intro U hU
    let I : Finset (Fin (2*m)) := Finset.univ.filter fun i => ∃ z, e (i,z) ∈ U
    have hi' (i : Fin (2*m)) (hi : i ∈ I) : ∃ z, e (i,z) ∈ U := (Finset.mem_filter.mp hi).2
    have hI : I.card ≤ U.card := by
      let f : Fin (2*m) → V := fun i => if h : i ∈ I then e (i, Classical.choose (hi' i h)) else e (i,⟨0,hb⟩)
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        simpa only [f,Finset.mem_coe,dif_pos (show i ∈ I from hi)] using Classical.choose_spec (hi' i hi)
      · intro i hi j hj hij
        simp only [f,dif_pos (show i ∈ I from hi),dif_pos (show j ∈ I from hj)] at hij
        exact congrArg Prod.fst (e.injective hij)
    let J : Finset (Fin (2*m)) := Finset.univ \ I
    refine ⟨J, ?_, Finset.disjoint_left.mpr ?_⟩
    · have hh : J.card + I.card = 2*m := by simp [J, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)]
      omega
    · intro w hw hw'
      obtain ⟨⟨i,z⟩,hiz,rfl⟩ := Finset.mem_map.mp hw'
      have hi := (Finset.mem_product.mp hiz).1
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z,hw⟩⟩)

lemma two_pow_le (n L : ℕ) (hn : 0 < n) (hL : (L:ℝ) ≤ Real.log n) : (2:ℕ)^L ≤ n := by
  have h : (2:ℝ)^L ≤ n := calc
    _ ≤ (Real.exp 1)^L := by
      have hh := Real.add_one_le_exp 1
      norm_num at hh
      gcongr
    _ = Real.exp L := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hL
    _ = _ := Real.exp_log (by exact_mod_cast hn)
  exact_mod_cast h

set_option maxHeartbeats 800000 in
lemma expansion_one (n L : ℕ) (p : unitInterval) (hn : 0 < n) (hL : 0 < L)
    (hLp : (L:ℝ) ≤ Real.log n) (hp : 60 * Real.log n ≤ (p:ℝ) * n) (c : Fin n → Bool) (b : Bool)
    (S : Finset (Fin n)) (hs : 0 < S.card) (hT : n ≤ 3*(side c b).card)
    (hLT : 12*L*S.card ≤ n) (hST : S ⊆ side c b) :
    law p (Fin n) {x | (close (inside c x) S).card < L*S.card} ≤ iq n (3*S.card) := by
  classical
  have ht : 4*(L*S.card) ≤ (side c b).card := by rw [mul_assoc] at hLT; omega
  obtain ⟨B,hB,hm⟩ := many_empty (side c b) (L*S.card) (Nat.mul_pos hL hs) ht
  let A (J : Finset (Fin (2*(L*S.card)))) : Set (Ω (Fin n)) :=
    {x | L*S.card ≤ J.card ∧ Disjoint (close (inside c x) S) (B J)}
  have hsub : {x | (close (inside c x) S).card < L*S.card} ⊆ ⋃ J, A J := by
    intro x hx
    exact Set.mem_iUnion.mpr (hm _ hx)
  refine (measure_mono hsub).trans ((union_bound (law p _) A (iq n (5*S.card)) ?_).trans ?_)
  · intro J
    by_cases hj : L*S.card ≤ J.card
    · by_cases hd : Disjoint S (B J)
      · refine (measure_mono (show A J ⊆ {x | ∀ a ∈ S, ∀ w ∈ B J, ¬(graph x).Adj a w} from ?_)).trans ?_
        · intro x hx a ha w hw haw
          exact Finset.disjoint_left.mp hx.2 (mem_close.mpr (Or.inr ⟨a,ha,
            (inside_adj c x a w).mpr ⟨haw,(mem_side.mp (hST ha)).trans (mem_side.mp ((hB J hj).1 hw)).symm⟩⟩)) hw
        rw [no_edges _ _ _ hd]
        apply expBound _ hn
        have hbb : n ≤ 12*(B J).card := by have := (hB J hj).2; omega
        have hr : (n:ℝ) ≤ 12*(B J).card := by exact_mod_cast hbb
        have hs0 : 0 ≤ (S.card:ℝ) := by positivity
        have hpr := mul_le_mul_of_nonneg_left hr p.2.1
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left (hp.trans hpr) hs0]
      · have he : A J = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          hd (Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp hx.2 (mem_close.mpr (Or.inl ha)) hb)
        simp [he]
    · simp [A,hj]
  · have h2 : 2^(2*(L*S.card)) ≤ n^(2*S.card) := by
      rw [show 2*(L*S.card) = L*(2*S.card) by ring, pow_mul]
      exact pow_le_pow_left' (two_pow_le n L hn hLp) _
    calc
      _ ≤ (n:ℝ≥0∞)^(2*S.card) * iq n (5*S.card) := by
        gcongr
        simp only [Fintype.card_finset, Fintype.card_fin]
        exact_mod_cast h2
      _ = _ := by rw [show 5*S.card = 2*S.card+3*S.card by omega, iq_mul _ _ _ hn]

def expands {V : Type} [Fintype V] (c : V → Bool) (L t : ℕ) (x : Ω V) : Prop :=
  ∀ (b : Bool) (S : Finset V), S ⊆ side c b → 0 < S.card → S.card < t → L*S.card ≤ (close (inside c x) S).card
set_option maxHeartbeats 800000 in
lemma expansion_bound (n L t : ℕ) (p : unitInterval) (hn : 0 < n) (hL : 0 < L) (hLp : (L:ℝ) ≤ Real.log n)
    (hp : 60 * Real.log n ≤ (p:ℝ)*n) (hLt : 12*L*t ≤ n) (c : Fin n → Bool) (hc : ∀ b, n ≤ 3*(side c b).card) :
    law p (Fin n) {x | ¬expands c L t x} ≤ 2 * iq n 1 := by
  classical
  let A (b : Bool) (s : ℕ) (S : Finset (Fin n)) : Set (Ω (Fin n)) :=
    {x | S ⊆ side c b ∧ 0 < s ∧ s < t ∧ (close (inside c x) S).card < L*S.card}
  let B (b : Bool) (s : ℕ) := ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, A b s S
  have hsub : {x | ¬expands c L t x} ⊆ ⋃ b, ⋃ s ∈ Finset.range n, B b s := by
    intro x hx
    change ¬expands c L t x at hx
    unfold expands at hx
    push_neg at hx
    obtain ⟨b,S,hS,hs,hst,hbad⟩ := hx
    have ht : t ≤ n := (by nlinarith : t ≤ 12*L*t).trans hLt
    exact Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨S.card, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (hst.trans_le ht),
      Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨by simp, hS,hs,hst,hbad⟩⟩⟩⟩⟩
  refine (measure_mono hsub).trans ?_
  have hB (b : Bool) (s : ℕ) : law p (Fin n) (B b s) ≤ iq n 2 := by
    by_cases hh : 0 < s ∧ s < t
    · have h := union_finset (law p (Fin n)) ((Finset.univ : Finset (Fin n)).powersetCard s) (A b s) (iq n (3*s)) ?_
      · refine h.trans ?_
        simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        calc
          _ ≤ (n:ℝ≥0∞)^s * iq n (3*s) := by gcongr; exact_mod_cast Nat.choose_le_pow n s
          _ = iq n (2*s) := by rw [show 3*s = s+2*s by omega,iq_mul _ _ _ hn]
          _ ≤ _ := iq_anti n 2 _ hn (by omega)
      intro S hS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      by_cases hin : S ⊆ side c b
      · refine (measure_mono (show A b s S ⊆ {x | (close (inside c x) S).card < L*S.card} from fun _ hx => hx.2.2.2)).trans ?_
        rw [← hcard]
        exact expansion_one n L p hn hL hLp hp c b S (by omega) (hc b)
          ((Nat.mul_le_mul_left (12*L) (by omega : S.card ≤ t)).trans hLt) hin
      · simp [A,hin]
    · have he (S : Finset (Fin n)) : A b s S = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hh ⟨hx.2.1,hx.2.2.1⟩
      simp [B,he]
  have hu (b : Bool) : law p (Fin n) (⋃ s ∈ Finset.range n, B b s) ≤ iq n 1 := by
    refine (union_finset (law p (Fin n)) (Finset.range n) (B b) (iq n 2) (fun s _ => hB b s)).trans ?_
    rw [Finset.card_range, iq_one n 1 hn]
  simpa using union_bound (law p (Fin n)) _ _ hu

lemma cross_bound (n L t r : ℕ) (p : unitInterval) (hn : 0 < n) (ht : n ≤ t*t) (hr : t ≤ L^r)
    (hp : 60*Real.log n ≤ (p:ℝ)*n) (c : Fin n → Bool) :
    law p (Fin n) {x | expands c L t x ∧ ∃ u v, c u ≠ c v ∧ ↑(2*r+1) < (graph x).edist u v} ≤ iq n 2 := by
  classical
  let A (a : Fin n × Fin n) : Set (Ω (Fin n)) := {x | expands c L t x ∧ c a.1 ≠ c a.2 ∧ ↑(2*r+1) < (graph x).edist a.1 a.2}
  have hsub : {x | expands c L t x ∧ ∃ u v, c u ≠ c v ∧ ↑(2*r+1) < (graph x).edist u v} ⊆ ⋃ a, A a := by
    rintro x ⟨hx,u,v,hc,hd⟩
    exact Set.mem_iUnion.mpr ⟨(u,v),hx,hc,hd⟩
  refine (measure_mono hsub).trans ((union_bound (law p (Fin n)) A (iq n 4) ?_).trans ?_)
  · rintro ⟨u,v⟩
    apply mix_bound p (same c)
    intro x
    have hin (y : Ω (Fin n)) : inside c (mix (same c) (x,y)) = inside c x := by
      ext a b
      simp only [inside, adj_graph, mix]
      by_cases hs : same c s(a,b) <;> simp [hs]
    by_cases hh : expands c L t x ∧ c u ≠ c v
    · have hl (w : Fin n) : ballFin (inside c x) w r ⊆ side c (c w) ∧ t ≤ (ballFin (inside c x) w r).card := by
        simpa only [min_eq_left hr] using ball_large (inside c x) (side c (c w)) w (by simp) L t
          (fun {a b} ha hab => mem_side.mpr (((inside_adj c x a b).mp hab).2.symm.trans (mem_side.mp ha)))
          (hh.1 (c w)) r
      let S := ballFin (inside c x) u r
      let T := ballFin (inside c x) v r
      have hd : Disjoint S T := Finset.disjoint_left.mpr fun a ha hb =>
        hh.2 ((mem_side.mp ((hl u).1 ha)).symm.trans (mem_side.mp ((hl v).1 hb)))
      refine (measure_mono (show {y | mix (same c) (x,y) ∈ A (u,v)} ⊆ {y | ∀ a ∈ S, ∀ b ∈ T, ¬(graph y).Adj a b}
        from fun y hy => cross_short c x y r u v (hl u).1 (hl v).1 hh.2 hy.2.2)).trans ?_
      rw [no_edges _ _ _ hd]
      apply expBound _ hn
      have hst : n ≤ S.card*T.card := ht.trans (Nat.mul_le_mul (hl u).2 (hl v).2)
      have he := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ ((S.card*T.card:ℕ):ℝ) by exact_mod_cast hst) p.2.1
      have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      exact (by norm_num; linarith : (4:ℕ)*Real.log n ≤ (p:ℝ)*n).trans he
    · have he : {y | mix (same c) (x,y) ∈ A (u,v)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hh ⟨by simpa only [expands,hin] using (show expands c L t (mix (same c) (x,y)) from hy.1), hy.2.1⟩
      simp [he]
  simpa only [Fintype.card_prod, Fintype.card_fin] using (iq_two n 2 hn).le

lemma opposite_bound (n : ℕ) (p : unitInterval) (hn : 0 < n) (hp : 60*Real.log n ≤ (p:ℝ)*n)
    (c : Fin n → Bool) (hc : ∀ b, n ≤ 3*(side c b).card) :
    law p (Fin n) {x | ∃ u, ∀ w, c w ≠ c u → ¬(graph x).Adj u w} ≤ iq n 2 := by
  classical
  let A (u : Fin n) : Set (Ω (Fin n)) := {x | ∀ a ∈ ({u} : Finset (Fin n)), ∀ b ∈ side c (!(c u)), ¬(graph x).Adj a b}
  have hnot (b : Bool) : (!b) ≠ b := by cases b <;> decide
  have hsub : {x | ∃ u, ∀ w, c w ≠ c u → ¬(graph x).Adj u w} ⊆ ⋃ u, A u := by
    rintro x ⟨u,hu⟩
    apply Set.mem_iUnion.mpr
    refine ⟨u,?_⟩
    intro a ha b hb
    have he : a = u := Finset.mem_singleton.mp ha
    rw [he]
    exact hu b ((mem_side.mp hb).trans_ne (hnot _))
  refine (measure_mono hsub).trans ((union_bound (law p (Fin n)) A (iq n 3) ?_).trans ?_)
  · intro u
    have hd : Disjoint ({u} : Finset (Fin n)) (side c (!(c u))) := by
      simp only [Finset.disjoint_singleton_left, mem_side]
      exact (hnot _).symm
    change law p (Fin n) {x | ∀ a ∈ ({u} : Finset (Fin n)), ∀ b ∈ side c (!(c u)), ¬(graph x).Adj a b} ≤ _
    rw [no_edges _ _ _ hd, Finset.card_singleton, one_mul]
    apply expBound _ hn
    have hs : (n:ℝ) ≤ 3*(side c (!(c u))).card := by exact_mod_cast hc (!(c u))
    have he := mul_le_mul_of_nonneg_left hs p.2.1
    have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    norm_num
    linarith
  simpa only [Fintype.card_fin] using (iq_one n 2 hn).le

lemma degree_bound (n D : ℕ) (p : unitInterval) (hn : 0 < n) (hp : 2*n*(p:ℝ)-D/2 ≤ -(3:ℝ)*Real.log n) :
    law p (Fin n) {x | ∃ u, D ≤ (degFin (graph x) u).card} ≤ iq n 2 := by
  classical
  let A (u : Fin n) : Set (Ω (Fin n)) := {x | D ≤ (degFin (graph x) u).card}
  have he : {x : Ω (Fin n) | ∃ u, D ≤ (degFin (graph x) u).card} = ⋃ u, A u := by ext x; simp [A]
  rw [he]
  refine (union_bound (law p (Fin n)) A (iq n 3) ?_).trans ?_
  · intro u
    have hs : A u ⊆ {x | ∃ S ⊆ (Finset.univ : Finset (Fin n)), S.card = D ∧ u ∉ S ∧ ∀ w ∈ S, x s(u,w)} := by
      intro x hx
      obtain ⟨S,hS,hk⟩ := Finset.exists_subset_card_eq hx
      have h w (hw : w ∈ S) := mem_degFin.mp (hS hw)
      exact ⟨S,Finset.subset_univ _,hk,fun hu => by simpa using h u hu, fun w hw => (adj_graph x u w).mp (h w hw) |>.1⟩
    refine (measure_mono hs).trans ((star_bound p u _ D).trans ?_)
    rw [Finset.card_univ,Fintype.card_fin,← exp_iq n 3 hn]
    exact ENNReal.ofReal_le_ofReal ((choose_prob n D _ p.2.1).trans (Real.exp_le_exp.mpr hp))
  simpa only [Fintype.card_fin] using (iq_one n 2 hn).le

lemma drift_subset {V : Type} [Fintype V] (x y : Ω V) (u v : V) (r C D : ℕ) :
    let G := graph (mix (fun e => u ∉ e) (x,y))
    let H := graph (fun e => x e ∧ u ∉ e)
    G.Connected → G.dist u v ≤ r+1 → (∀ a, (degFin G a).card < D) →
    C < {w : V | G.Adj u w ∧ G.dist w v < G.dist u v}.ncard →
    (ballFin H v r).card ≤ D^r ∧
      ∃ S ⊆ ballFin H v r, S.card = C+1 ∧ u ∉ S ∧ ∀ w ∈ S, y s(u,w) := by
  classical
  dsimp only
  generalize hG : graph (mix (fun e => u ∉ e) (x,y)) = G
  generalize hH : graph (fun e => x e ∧ u ∉ e) = H
  intro hc hd hD hbad
  have hsub : H ≤ G := by
    intro a b hab
    rw [← hG, ← hH, adj_graph] at *
    exact ⟨by simpa [mix,hab.1.2] using hab.1.1, hab.2⟩
  refine ⟨card_ball_le H v D (fun a => (Finset.card_le_card (fun b hb => mem_degFin.mpr (hsub (mem_degFin.mp hb)))).trans_lt (hD a)) r,?_⟩
  let B : Finset V := (Set.toFinite {w : V | G.Adj u w ∧ G.dist w v < G.dist u v}).toFinset
  have hB : C+1 ≤ B.card := by
    rw [Set.ncard_eq_toFinset_card] at hbad
    exact hbad
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hB
  have hs (w : V) (hw : w ∈ S) : G.Adj u w ∧ G.dist w v < G.dist u v := by simpa [B] using hS hw
  refine ⟨S,?_,hcard,fun hu => by simpa using (hs u hu).1,?_⟩
  · intro w hw
    have hw' := (hs w hw).2
    let k := G.dist u v - 1
    have hk : k ≤ r := by omega
    have hu' : (k : ℕ∞) < G.edist v u := by
      rw [SimpleGraph.edist_comm, ← (hc u v).coe_dist_eq_edist, ENat.natCast_lt_natCast]
      omega
    have hw'' : G.edist v w ≤ k := by
      rw [SimpleGraph.edist_comm, ← (hc w v).coe_dist_eq_edist, ENat.natCast_le_natCast]
      omega
    apply mem_ballFin.mpr ((transfer_short hu' hw'' ?_).trans (by exact_mod_cast hk))
    intro a b ha hb hab
    rw [← hG, adj_graph] at hab
    rw [← hH, adj_graph]
    have hnot : u ∉ s(a,b) := by simp [ha.symm,hb.symm]
    exact ⟨⟨by simpa [mix,hnot] using hab.1,hnot⟩,hab.2⟩
  · intro w hw
    have hh := (hs w hw).1
    rw [← hG, adj_graph] at hh
    simpa [mix] using hh.1

set_option maxHeartbeats 800000 in
lemma drift_bound (n D r : ℕ) (p : unitInterval) (hn : 0 < n) (hp : (((D^r:ℕ):ℝ)*(p:ℝ))^32 ≤ (n:ℝ)⁻¹^4) :
    law p (Fin n) {x | (graph x).Connected ∧ (∀ a, (degFin (graph x) a).card < D) ∧
      ∃ u v, (graph x).dist u v ≤ r+1 ∧ 31 < {w | (graph x).Adj u w ∧ (graph x).dist w v < (graph x).dist u v}.ncard} ≤ iq n 2 := by
  classical
  let A (a : Fin n × Fin n) : Set (Ω (Fin n)) := {x | (graph x).Connected ∧ (∀ a, (degFin (graph x) a).card < D) ∧
    (graph x).dist a.1 a.2 ≤ r+1 ∧ 31 < {w | (graph x).Adj a.1 w ∧ (graph x).dist w a.2 < (graph x).dist a.1 a.2}.ncard}
  have hsub : {x | (graph x).Connected ∧ (∀ a, (degFin (graph x) a).card < D) ∧
      ∃ u v, (graph x).dist u v ≤ r+1 ∧ 31 < {w | (graph x).Adj u w ∧ (graph x).dist w v < (graph x).dist u v}.ncard} ⊆ ⋃ a, A a := by
    rintro x ⟨hc,hD,u,v,hd,hh⟩
    exact Set.mem_iUnion.mpr ⟨(u,v),hc,hD,hd,hh⟩
  refine (measure_mono hsub).trans ((union_bound (law p (Fin n)) A (iq n 4) ?_).trans ?_)
  · rintro ⟨u,v⟩
    apply mix_bound p (fun e => u ∉ e)
    intro x
    let B := ballFin (graph fun e => x e ∧ u ∉ e) v r
    have hw (y : Ω (Fin n)) (hy : mix (fun e => u ∉ e) (x,y) ∈ A (u,v)) :=
      drift_subset x y u v r 31 D hy.1 hy.2.2.1 hy.2.1 hy.2.2.2
    by_cases hB : B.card ≤ D^r
    · refine (measure_mono (show {y | mix (fun e => u ∉ e) (x,y) ∈ A (u,v)} ⊆
        {y | ∃ S ⊆ B, S.card = 32 ∧ u ∉ S ∧ ∀ w ∈ S, y s(u,w)} from fun y hy => (hw y hy).2)).trans ?_
      refine (star_bound p u B 32).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ ((B.card:ℝ)*(p:ℝ))^32 := by
          rw [mul_pow]
          gcongr
          exact_mod_cast Nat.choose_le_pow B.card 32
        _ ≤ (((D^r:ℕ):ℝ)*(p:ℝ))^32 := pow_le_pow_left₀ (mul_nonneg (by positivity) p.2.1)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) p.2.1) _
        _ ≤ _ := hp
    · have he : {y | mix (fun e => u ∉ e) (x,y) ∈ A (u,v)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hB (hw y hy).1
      simp [he]
  simpa only [Fintype.card_prod, Fintype.card_fin] using (iq_two n 2 hn).le

def good {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v, 2*G.dist u v ≤ G.diam → {w | G.Adj u w ∧ G.dist w v < G.dist u v}.ncard ≤ 31
set_option maxHeartbeats 800000 in
lemma total_bound (n L D t r : ℕ) (p : unitInterval) (hn : 6 ≤ n) (hL : 0 < L)
    (hLp : (L:ℝ) ≤ Real.log n) (hLt : 12*L*t ≤ n) (ht : n ≤ t*t) (hr : t ≤ L^r)
    (hp : 60 * Real.log n ≤ (p:ℝ)*n) (hD : 2*n*(p:ℝ)-D/2 ≤ -(3:ℝ)*Real.log n)
    (hDr : (((D^r:ℕ):ℝ)*(p:ℝ))^32 ≤ (n:ℝ)⁻¹^4) : binomialRandom (Fin n) p {G | ¬ good G} ≤ 6*iq n 1 := by
  classical
  have hn0 : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0,hn0⟩⟩
  obtain ⟨c,hc⟩ := same_split n hn
  let E : Set (Ω (Fin n)) := {x | ¬expands c L t x}
  let F : Set (Ω (Fin n)) := {x | expands c L t x ∧ ∃ u v, c u ≠ c v ∧ ↑(2*r+1) < (graph x).edist u v}
  let H : Set (Ω (Fin n)) := {x | ∃ u, ∀ w, c w ≠ c u → ¬(graph x).Adj u w}
  let I : Set (Ω (Fin n)) := {x | ∃ u, D ≤ (degFin (graph x) u).card}
  let J : Set (Ω (Fin n)) := {x | (graph x).Connected ∧ (∀ a, (degFin (graph x) a).card < D) ∧
    ∃ u v, (graph x).dist u v ≤ r+1 ∧ 31 < {w | (graph x).Adj u w ∧ (graph x).dist w v < (graph x).dist u v}.ncard}
  have hsub : graph ⁻¹' {G : SimpleGraph (Fin n) | ¬good G} ⊆ E ∪ (F ∪ (H ∪ (I ∪ J))) := by
    intro x hx
    by_contra hh
    have hE : x ∉ E := fun h => hh (Or.inl h)
    have hF : x ∉ F := fun h => hh (Or.inr (Or.inl h))
    have hH : x ∉ H := fun h => hh (Or.inr (Or.inr (Or.inl h)))
    have hI : x ∉ I := fun h => hh (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hJ : x ∉ J := fun h => hh (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hCF (u v : Fin n) (hh : c u ≠ c v) : (graph x).edist u v ≤ ↑(2*r+1) :=
      le_of_not_gt fun h => hF ⟨Classical.not_not.mp hE,u,v,hh,h⟩
    have hCH (u : Fin n) : ∃ w, c w ≠ c u ∧ (graph x).Adj u w := by
      by_contra h
      exact hH ⟨u,fun w hw ha => h ⟨w,hw,ha⟩⟩
    obtain ⟨hy,hd⟩ := small_diam c r hCF hCH
    apply hx
    refine ⟨hy, fun u v huv => le_of_not_gt fun h => ?_⟩
    exact hJ ⟨hy, fun a => lt_of_not_ge (fun ha => hI ⟨a,ha⟩),u,v,by omega,h⟩
  rw [graph_law]
  have hiq := iq_anti n 1 2 hn0 (by decide)
  have h1 := expansion_bound n L t p hn0 hL hLp hp hLt c hc
  have h2 := (cross_bound n L t r p hn0 ht hr hp c).trans hiq
  have h3 := (opposite_bound n p hn0 hp c hc).trans hiq
  have h4 := (degree_bound n D p hn0 hD).trans hiq
  have h5 := (drift_bound n D r p hn0 hDr).trans hiq
  calc
    _ ≤ law p (Fin n) (E ∪ (F ∪ (H ∪ (I ∪ J)))) := measure_mono hsub
    _ ≤ 2*iq n 1 + (iq n 1 + (iq n 1 + (iq n 1 + iq n 1))) :=
      (measure_union_le _ _).trans (add_le_add h1 ((measure_union_le _ _).trans (add_le_add h2
        ((measure_union_le _ _).trans (add_le_add h3 ((measure_union_le _ _).trans (add_le_add h4 h5)))))))
    _ = _ := by ring

lemma log_le_rpow_eventually (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ c * (n : ℝ)^s := by
  have he := (isLittleO_log_rpow_atTop hs).def hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually he] with n h
  exact (le_abs_self _).trans (by simpa [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s), Real.norm_eq_abs] using h)
noncomputable def pp (α : ℝ) (n : ℕ) : unitInterval := Set.projIcc 0 1 (by norm_num) (α * Real.log (n:ℝ) / n)
lemma rpow_mul_nat (x r : ℝ) (hx : 0 ≤ x) (k : ℕ) : (x^r)^k = x^(r*(k:ℝ)) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]
set_option maxHeartbeats 1000000 in
lemma parameters (α : ℝ) (hα : 60 ≤ α) :
    ∀ᶠ n : ℕ in atTop, 6 ≤ n ∧ ∃ (L D t r : ℕ),
      0 < L ∧ (L:ℝ) ≤ Real.log n ∧ 12*L*t ≤ n ∧ n ≤ t*t ∧ t ≤ L^r ∧
      60 * Real.log n ≤ (pp α n : ℝ) * n ∧
      2 * n * (pp α n : ℝ) - D/2 ≤ -(3:ℝ)*Real.log n ∧
      (((D^r:ℕ):ℝ) * (pp α n : ℝ))^32 ≤ (n:ℝ)⁻¹^4 := by
  let hN := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ha : 0 < α := by linarith
  have hm : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp hN)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/10:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp hN
  filter_upwards [eventually_ge_atTop 6, log_le_rpow_eventually (1/40) (1/12) (by norm_num) (by norm_num),
      log_le_rpow_eventually (3/40) α⁻¹ (by norm_num) (by positivity),
      hm.eventually_ge_atTop (32*(4*α+6)+2), ht.eventually_ge_atTop 2] with n hn hlog1 hlog2 hm ht
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog2' : α * Real.log n ≤ (n:ℝ)^(3/40:ℝ) := by
    simpa [← mul_assoc, mul_inv_cancel₀ ha.ne'] using mul_le_mul_of_nonneg_left hlog2 ha.le
  have hp : (pp α n : ℝ) = α * Real.log n / n := by
    have h0 : 0 ≤ α * Real.log (n:ℝ) / n := by positivity
    have h1 : α * Real.log (n:ℝ) / n ≤ 1 := by
      apply (div_le_iff₀ hn0).2
      rw [one_mul]
      exact hlog2'.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (3/40:ℝ) ≤ 1 by norm_num))
    simp [pp,Set.coe_projIcc,min_eq_right h1,max_eq_right h0]
  have hp' : (pp α n : ℝ)*n = α * Real.log n := by rw [hp, div_mul_cancel₀ _ hn0.ne']
  let m := ⌊(Real.log (n:ℝ))^(1/4:ℝ)⌋₊
  let L := m^4
  let D := m^5
  let t := ⌊(n:ℝ)^(3/5:ℝ)⌋₊
  have hml : (Real.log (n:ℝ))^(1/4:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm0 : 2 ≤ m := by
    have : (2:ℝ) ≤ m := by linarith [show 0 ≤ 32*(4*α+6) - 1 by linarith]
    exact_mod_cast this
  have hLm : 1 < L := by dsimp [L]; have := pow_le_pow_left' hm0 4; norm_num at this; omega
  have hmL : (L:ℝ) ≤ Real.log n := by
    rw [show (L:ℝ) = (m:ℝ)^4 by dsimp [L]; exact Nat.cast_pow _ _]
    calc
      _ ≤ ((Real.log (n:ℝ))^(1/4:ℝ))^4 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
      _ = _ := by rw [rpow_mul_nat _ _ hl0]; norm_num
  have ht0 : (t:ℝ) ≤ (n:ℝ)^(3/5:ℝ) := Nat.floor_le (by positivity)
  have ht1 : (n:ℝ)^(3/5:ℝ) < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have htsq : n ≤ t*t := by
    have h1 : 1 ≤ (n:ℝ)^(1/2:ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hh : (n:ℝ)^(3/5:ℝ) = (n:ℝ)^(1/10:ℝ) * (n:ℝ)^(1/2:ℝ) := by rw [← Real.rpow_add hn0]; norm_num
    have hs : (n:ℝ)^(1/2:ℝ) ≤ t := by rw [hh] at ht1; nlinarith
    have hz := mul_le_mul hs hs (by positivity) (by positivity)
    rw [← Real.rpow_add hn0] at hz
    norm_num at hz
    exact_mod_cast hz
  have hprod : 12*(L:ℝ)*t ≤ (n:ℝ)^(5/8:ℝ) := by
    calc
      _ ≤ (n:ℝ)^(1/40:ℝ) * (n:ℝ)^(3/5:ℝ) := by
        apply mul_le_mul _ ht0 (by positivity) (by positivity)
        linarith
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have hLt : 12*L*t ≤ n := by
    have h := hprod.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (5/8:ℝ) ≤ 1 by norm_num))
    exact_mod_cast h
  have hex : ∃ r : ℕ, t ≤ L^r := ⟨t, (Nat.lt_pow_self hLm).le⟩
  let r := Nat.find hex
  have hr : t ≤ L^r := Nat.find_spec hex
  have hr' : L^r ≤ max 1 (L*t) := by
    cases h : r with
    | zero => simp
    | succ k =>
      have hk : L^k < t := Nat.lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ hk.le).trans (le_max_right _ _)
  have hD : ((D^r:ℕ):ℝ) ≤ (n:ℝ)^(4/5:ℝ) := by
    have hLr : ((L^r:ℕ):ℝ) ≤ (n:ℝ)^(5/8:ℝ) := by
      apply (show ((L^r:ℕ):ℝ) ≤ (max 1 (L*t) : ℕ) by exact_mod_cast hr').trans
      push_cast
      exact max_le (Real.one_le_rpow hn1 (by norm_num)) (by nlinarith)
    have h4 : (((D^r:ℕ):ℝ)^4) = (((L^r:ℕ):ℝ)^5) := by
      push_cast
      simp only [D,L,Nat.cast_pow,← pow_mul]
      congr 1
      ring
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).1
    rw [h4]
    calc
      _ ≤ ((n:ℝ)^(5/8:ℝ))^5 := by gcongr
      _ ≤ _ := by
        rw [rpow_mul_nat _ _ hn0.le, rpow_mul_nat _ _ hn0.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  refine ⟨hn,L,D,t,r,by omega,hmL,hLt,htsq,hr,?_,?_,?_⟩
  · rw [hp']; gcongr
  · have hy : (Real.log (n:ℝ))^(1/4:ℝ) ≤ 2*m := by
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    have hlogm : Real.log n ≤ 16*(m:ℝ)^4 := calc
      _ = ((Real.log (n:ℝ))^(1/4:ℝ))^4 := by rw [rpow_mul_nat _ _ hl0]; norm_num
      _ ≤ (2*(m:ℝ))^4 := by gcongr
      _ = _ := by ring
    have hm' : (4*α+6)*16 ≤ (m:ℝ) := by linarith
    have hD' : (4*α+6)*Real.log n ≤ (D:ℝ) := calc
      _ ≤ (4*α+6)*(16*(m:ℝ)^4) := by gcongr
      _ ≤ (m:ℝ)*(m:ℝ)^4 := by rw [← mul_assoc]; gcongr
      _ = _ := by dsimp [D]; push_cast; ring
    rw [show 2*(n:ℝ)*(pp α n:ℝ) = 2*((pp α n:ℝ)*n) by ring, hp']
    nlinarith
  · have h := mul_le_mul hD (show (pp α n : ℝ) ≤ (n:ℝ)^(3/40:ℝ) / n by rw [hp]; gcongr) (pp α n).2.1 (by positivity)
    have h' : ((D^r:ℕ):ℝ)*(pp α n : ℝ) ≤ (n:ℝ)^(-1/8:ℝ) := by
      refine h.trans_eq ?_
      rw [← mul_div_assoc, ← Real.rpow_add hn0]
      conv_lhs => arg 2; rw [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_sub hn0]
      norm_num
    calc
      _ ≤ ((n:ℝ)^(-1/8:ℝ))^32 := pow_le_pow_left₀ (mul_nonneg (by positivity) (pp α n).2.1) h' _
      _ = _ := by
        rw [rpow_mul_nat _ _ hn0.le, ← Real.rpow_neg_one, rpow_mul_nat _ _ hn0.le]
        norm_num
end Drift

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_181628.main := by
  classical
  refine ⟨60,fun α hα => ⟨31,?_⟩⟩
  change Tendsto (fun n : ℕ => binomialRandom (Fin n) (Drift.pp α n) {G | Drift.good G}) atTop (𝓝 1)
  let bad (n : ℕ) := binomialRandom (Fin n) (Drift.pp α n) {G | ¬Drift.good G}
  have h0 : Tendsto (fun n : ℕ => Drift.iq n 1) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 1) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Drift.iq,Real.rpow_neg_one,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have h1 : Tendsto (fun n : ℕ => 6*Drift.iq n 1) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul h0 (a := 6) (by simp))
  have hb : Tendsto bad atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (.of_forall fun _ => zero_le) ?_
    filter_upwards [Drift.parameters α hα] with n hn
    obtain ⟨hn,L,D,t,r,hL,hLp,hLt,ht,hr,hp,hD,hDr⟩ := hn
    exact Drift.total_bound n L D t r (Drift.pp α n) hn hL hLp hLt ht hr hp hD hDr
  have he (n : ℕ) : binomialRandom (Fin n) (Drift.pp α n) {G | Drift.good G} = 1 - bad n := by
    have h : {G : SimpleGraph (Fin n) | Drift.good G} = {G | ¬Drift.good G}ᶜ := by ext G; simp
    rw [h, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
  simp_rw [he]
  have hc : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using ENNReal.Tendsto.sub hc hb (Or.inl (by simp))

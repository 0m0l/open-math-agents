import OMAReductions.R_mo_144081_R1

-- Credit: @longvvy

/-
A comparison for at most six terminals.

First compress a tree on the enlarged point set into binary branches. We allow
labels to coincide and count all segment lengths, even when a segment vanishes.
A span records actual edges, so identifying labels can only lower its cost.

At five and six terminals we minimize over all labelings and placements. A
terminal at a junction splits the problem into smaller ones. At a collapsed
internal edge, moving any two incident branches together gives a separation
condition incompatible with four unit directions. Every remaining junction is
therefore balanced, and propagation along the tree leaves just two basis
vectors at sixty degrees.

For a fixed orientation, a configuration varies linearly with its nonnegative
edge lengths. We cover that cone by repeatedly comparing two coefficients.
On each final cone we use a positive weighted sum of ordinary spanning trees.
Its length is subadditive and positively homogeneous. Consequently it suffices
to check the extreme rays, and at least one tree meets the bound.
-/

namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section
abbrev Pt := EuclideanSpace ℝ (Fin 2)
abbrev Pts := Finset Pt

def wt {α : Type} [MetricSpace α] : Sym2 α → ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩

theorem wt_nn {α : Type} [MetricSpace α] (e : Sym2 α) : 0 ≤ wt e :=
  Sym2.ind (fun _ _ => dist_nonneg) e

/-- The first edge goes from the root to a leaf or to the next fork. -/
inductive Branch : Pt → Pts → ℝ → Prop
| tip (r a : Pt) : Branch r {a} (dist r a)
| fork {s A B u v} (r : Pt) (ha : Branch s A u) (hb : Branch s B v)
    (hd : Disjoint A B) : Branch r (A ∪ B) (dist r s + u + v)

theorem Branch.pos {r A u} (h : Branch r A u) : 0 < A.card := by
  induction h with
  | tip => simp
  | fork _ _ _ hd _ _ => rw [Finset.card_union_of_disjoint hd]; omega

def Fits (r : Pt) (A : Pts) (u : ℝ) : Prop :=
  (A = ∅ ∧ 0 ≤ u) ∨ ∃ v ≤ u, Branch r A v

theorem Fits.shift {r A u} (h : Fits r A u) (x : Pt) : Fits x A (dist x r + u) := by
  rcases h with ⟨hA, hu⟩ | ⟨v, hv, ht⟩
  · exact Or.inl ⟨hA, add_nonneg dist_nonneg hu⟩
  right
  cases ht with
  | tip _ a => exact ⟨_, (dist_triangle x r a).trans (add_le_add_right hv _), .tip _ _⟩
  | @fork s A B a b _ ha hb hd =>
    exact ⟨_, by linarith [dist_triangle x r s], .fork x ha hb hd⟩

theorem Fits.join {r A B u v} (ha : Fits r A u) (hb : Fits r B v)
    (hd : Disjoint A B) : Fits r (A ∪ B) (u + v) := by
  rcases ha with ⟨rfl, hu⟩ | ⟨a, hu, ha⟩ <;> rcases hb with ⟨rfl, hv⟩ | ⟨b, hv, hb⟩
  · exact Or.inl ⟨by simp, add_nonneg hu hv⟩
  · rw [Finset.empty_union]
    exact Or.inr ⟨_, by linarith, hb⟩
  · rw [Finset.union_empty]
    exact Or.inr ⟨_, by linarith, ha⟩
  · exact Or.inr ⟨_, by rw [dist_self, zero_add]; exact add_le_add hu hv, .fork r ha hb hd⟩

abbrev Ed := Finset (Sym2 Pt)

def Stable (E : Ed) (f : Pt → Prop) := ∀ x y, s(x,y) ∈ E → (f x ↔ f y)
def Via (E : Ed) (r x : Pt) := ∀ f, Stable E f → f r → f x

theorem split_edge (E : Ed) (r s : Pt) (P : Pts)
    (h : ∀ x ∈ P, Via (insert s(r,s) E) r x) :
    ∃ (p : Pt → Prop) (q : Sym2 Pt → Prop),
    (∀ x ∈ P, p x → Via (E.filter q) r x) ∧
    (∀ x ∈ P, ¬p x → Via (E.filter fun e => ¬q e) s x) := by
  let p := Via E r
  let q := fun e : Sym2 Pt => ∃ a ∈ e, p a
  have hr : p r := fun _ _ h => h
  have hp : Stable E p := by
    intro x y he
    exact ⟨fun hx f hf hfr => (hf _ _ he).mp (hx f hf hfr),
      fun hy f hf hfr => (hf _ _ he).mpr (hy f hf hfr)⟩
  have hq (x y : Pt) (he : s(x,y) ∈ E) : q s(x,y) ↔ p x := by
    simp only [q, Sym2.mem_iff]
    grind [Stable]
  refine ⟨p, q, ?_, ?_⟩
  · intro x _ hx f hf hfr
    refine (hx (fun a => p a ∧ f a) ?_ ⟨hr, hfr⟩).2
    intro a b he
    by_cases ha : p a
    · exact and_congr (hp _ _ he) (hf _ _ (Finset.mem_filter.mpr ⟨he, (hq a b he).mpr ha⟩))
    · simp [ha, ← hp a b he]
  · intro x hx hn f hf hfs
    refine (h x hx (fun a => p a ∨ f a) ?_ (.inl hr)).resolve_left hn
    intro a b he
    rcases Finset.mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all only [true_or, or_true]
    by_cases ha : p a
    · simp [← hp a b he, ha]
    · exact or_congr (hp _ _ he) (hf _ _ (Finset.mem_filter.mpr ⟨he, mt (hq a b he).mp ha⟩))

theorem compress (E : Ed) (r : Pt) (P : Pts) (h : ∀ x ∈ P, Via E r x) :
    Fits r P (∑ e ∈ E, wt e) := by
  induction E using Finset.strongInductionOn generalizing r P with
  | _ E ih =>
    by_cases he : ∃ y, s(r,y) ∈ E
    · obtain ⟨y,hy⟩ := he
      let F := E.erase s(r,y)
      have heq : insert s(r,y) F = E := Finset.insert_erase hy
      obtain ⟨p,q,hp,hq⟩ := split_edge F r y P (by rwa [heq])
      have hlt (q : Sym2 Pt → Prop) [DecidablePred q] : F.filter q ⊂ E :=
        Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hy)
      have ha := ih _ (hlt q) r (P.filter p) (fun x hx =>
        hp x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
      have hb := ih _ (hlt fun e => ¬q e) y (P.filter fun x => ¬p x) (fun x hx =>
        hq x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
      have z := ha.join (hb.shift r) (Finset.disjoint_filter_filter_not ..)
      rw [Finset.filter_union_filter_not_eq, add_left_comm,
        Finset.sum_filter_add_sum_filter_not] at z
      rw [← heq, Finset.sum_insert (Finset.notMem_erase _ _)]
      exact z
    · have hsub : ∀ x ∈ P, x = r := by
        intro x hx
        refine h x hx (· = r) ?_ rfl
        intro a b hab
        constructor
        · rintro rfl
          exact False.elim (he ⟨_,hab⟩)
        · rintro rfl
          exact False.elim (he ⟨_,by rwa [Sym2.eq_swap]⟩)
      have hn : 0 ≤ ∑ e ∈ E, wt e := Finset.sum_nonneg fun e _ => wt_nn e
      rcases P.eq_empty_or_nonempty with hP | ⟨x,hx⟩
      · exact Or.inl ⟨hP,hn⟩
      have eq : P = {r} := by
        ext a
        rw [Finset.mem_singleton]
        exact ⟨hsub a, fun e => (e.trans (hsub x hx).symm).symm ▸ hx⟩
      rw [eq]
      exact Or.inr ⟨_,by simpa using hn, .tip r r⟩

theorem branch_of_subset (P Q : Pts) (hPQ : P ⊆ Q) (r : Pt) (hr : r ∈ P)
    (hP : 2 ≤ P.card) :
    ∃ l ≤ mstLength Q, Branch r (P.erase r) l := by
  obtain ⟨T,ht,eq⟩ := OMA.R_mo_144081_R1.mstLength_attained_by_tree Q ⟨r,hPQ hr⟩
  let E : Ed := T.edgeFinset.image (Sym2.map Subtype.val)
  have hw : (∑ e ∈ E, wt e) = mstLength Q := by
    rw [eq, Finset.sum_image (Sym2.map.injective Subtype.val_injective).injOn]
    exact Finset.sum_congr rfl fun e _ => Sym2.ind (fun _ _ => rfl) e
  have hc : ∀ x ∈ P.erase r, Via E r x := by
    intro x hx f hf hfr
    have go (u v : Q) (w : T.Walk u v) : f u → f v := by
      induction w with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        have hmem := Finset.mem_image_of_mem (Sym2.map (Subtype.val : Q → Pt))
          (show s(a,b) ∈ T.edgeFinset from SimpleGraph.mem_edgeFinset.mpr hab)
        exact fun ha => ih ((hf a b hmem).mp ha)
    obtain ⟨w⟩ := ht.connected ⟨r,hPQ hr⟩ ⟨x,hPQ (Finset.mem_erase.mp hx).2⟩
    exact go _ _ w hfr
  have z := compress E r _ hc
  rw [hw] at z
  refine z.resolve_left fun h => ?_
  have := Finset.card_erase_of_mem hr
  rw [h.1, Finset.card_empty] at this
  omega

end
end Astra

namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

/-- Connections between terminals, viewed in an arbitrary larger vertex set. -/
def Span (A : Pts) (u : ℝ) := ∀ (Q : Pts), A ⊆ Q →
  ∃ E : Finset (Sym2 Q), (∑ e ∈ E, wt e) ≤ u ∧
    ∀ x y : Q, x.val ∈ A → y.val ∈ A → (SimpleGraph.fromEdgeSet E).Reachable x y

theorem Span.mono {A u v} (ha : Span A u) (h : u ≤ v) : Span A v := by
  intro Q hQ
  obtain ⟨E,he,hc⟩ := ha Q hQ
  exact ⟨E,he.trans h,hc⟩

theorem Span.edge (a b : Pt) : Span {a,b} (dist a b) := by
  intro Q hQ
  let x : Q := ⟨a,hQ (by simp)⟩
  let y : Q := ⟨b,hQ (by simp)⟩
  let E : Finset (Sym2 Q) := {s(x,y)}
  have xy : (SimpleGraph.fromEdgeSet E).Reachable x y := by
    rcases eq_or_ne x y with he | he
    · rw [he]
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E],he⟩)
  refine ⟨E,?_,?_⟩
  · rw [show E = {s(x,y)} from rfl, Finset.sum_singleton]
    exact le_rfl
  · have cases' (z : Q) (hz : z.val ∈ ({a,b} : Pts)) : z = x ∨ z = y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.imp Subtype.ext Subtype.ext
    intro i j hi hj
    rcases cases' _ hi with rfl | rfl <;> rcases cases' _ hj with rfl | rfl
    · exact .rfl
    · exact xy
    · exact xy.symm
    · exact .rfl

theorem Span.glue {A B u v} (ha : Span A u) (hb : Span B v) (p : Pt)
    (hp : p ∈ A) (hq : p ∈ B) : Span (A ∪ B) (u+v) := by
  intro Q hQ
  obtain ⟨hA,hB⟩ := Finset.union_subset_iff.mp hQ
  obtain ⟨E,hE,e⟩ := ha Q hA
  obtain ⟨F,hF,f⟩ := hb Q hB
  let r : Q := ⟨p,hA hp⟩
  have go (x : Q) (hx : x.val ∈ A ∪ B) :
      (SimpleGraph.fromEdgeSet (↑(E ∪ F) : Set (Sym2 Q))).Reachable x r := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (e x r hx hp).mono (SimpleGraph.fromEdgeSet_mono (by simp))
    · exact (f x r hx hq).mono (SimpleGraph.fromEdgeSet_mono (by simp))
  refine ⟨E ∪ F, ?_, fun x y hx hy => (go x hx).trans (go y hy).symm⟩
  have hn : 0 ≤ ∑ e ∈ E ∩ F, wt e := Finset.sum_nonneg fun _ _ => wt_nn _
  linarith [Finset.sum_union_inter (s₁ := E) (s₂ := F) (f := wt)]

theorem Span.add {A u} (h : Span A u) (a b : Pt) (ha : a ∈ A) :
    Span (insert b A) (u + dist a b) := by
  have eq : A ∪ {a,b} = insert b A := by
    ext x
    by_cases hx : x = a
    · subst x; simp [ha]
    · simp [hx]
  rw [← eq]
  exact h.glue (.edge _ _) a ha (by simp)

theorem Span.bound {P u} (h : Span P u) (hp : P.Nonempty) : mstLength P ≤ u := by
  obtain ⟨E,he,hc⟩ := h P Finset.Subset.rfl
  let G : SimpleGraph P := .fromEdgeSet E
  have : Nonempty P := hp.to_subtype
  have hg : G.Connected := ⟨fun x y => hc x y x.property y.property⟩
  have hs : G.edgeFinset ⊆ E := by
    intro e he'
    rw [SimpleGraph.mem_edgeFinset, show G = SimpleGraph.fromEdgeSet E from rfl,
      SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  refine le_trans (b := ∑ e ∈ G.edgeFinset, wt e) ?_
    ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt_nn _)).trans he)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨H, _, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => wt_nn e
  · refine ⟨G, fun x y => Classical.propDecidable (G.Adj x y), hg, ?_⟩
    refine Finset.sum_congr ?_ fun e _ => Sym2.ind (fun _ _ => rfl) e
    ext e
    simp only [SimpleGraph.mem_edgeFinset]

def k := Real.sqrt 3 / 2

theorem k_prop : 0 < k ∧ k ≤ 1 ∧ k^2 = 3/4 := by
  unfold k
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  exact ⟨by positivity, by nlinarith, by nlinarith⟩

def Covers (A : Pts) (l : ℝ) := ∃ u, Span A u ∧ k*u ≤ l

theorem Covers.mono {A u v} (h : Covers A u) (hu : u ≤ v) : Covers A v := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x,hx,h.trans hu⟩

theorem Covers.bound {A u} (h : Covers A u) (ha : A.Nonempty) :
    k * mstLength A ≤ u := by
  obtain ⟨x,hx,h⟩ := h
  exact (mul_le_mul_of_nonneg_left (hx.bound ha) k_prop.1.le).trans h

theorem Covers.glue {A B u v} (ha : Covers A u) (hb : Covers B v) (p : Pt)
    (hp : p ∈ A) (hq : p ∈ B) : Covers (A ∪ B) (u+v) := by
  obtain ⟨x,hx,h⟩ := ha
  obtain ⟨y,hy,g⟩ := hb
  exact ⟨_,hx.glue hy p hp hq, by rw [mul_add]; exact add_le_add h g⟩

theorem Covers.edge (a b : Pt) : Covers {a,b} (dist a b) :=
  ⟨_,.edge _ _,mul_le_of_le_one_left dist_nonneg k_prop.2.1⟩

end
end Astra

namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

def ray (x a : Pt) := (dist x a)⁻¹ • (a - x)

theorem ray_back (x a : Pt) : dist x a • ray x a = a - x := by
  by_cases h : x = a
  · simp [h]
  rw [ray, smul_inv_smul₀ (dist_ne_zero.mpr h)]

theorem unit {x a : Pt} (h : x ≠ a) : ‖ray x a‖ = 1 := by
  rw [ray, norm_smul_of_nonneg (inv_nonneg.mpr dist_nonneg),
    ← dist_eq_norm, dist_comm a, inv_mul_cancel₀ (dist_ne_zero.mpr h)]

def Separated (x a b : Pt) :=
  ∀ y : Pt, dist x a + dist x b ≤ dist x y + dist y a + dist y b

theorem gain {x a v : Pt} (ha : x ≠ a)
    (hv : 2 * inner ℝ (ray x a) v = ‖v‖^2) {t : ℝ} (ht : 0 < t)
    (h : t * ‖v‖^2 < dist x a * (‖v‖^2 - ‖v‖)) :
    dist (x + t • v) a < dist x a - t * ‖v‖ / 2 := by
  have he : dist (x + t • v) a ^ 2 =
      dist x a ^ 2 - dist x a * t * ‖v‖^2 + t^2 * ‖v‖^2 := by
    rw [dist_comm, dist_eq_norm, ← sub_sub, norm_sub_sq_real,
      real_inner_smul_right, norm_smul_of_nonneg ht.le, ← dist_eq_norm, dist_comm a]
    have hi := congrArg (fun z : ℝ => dist x a * z) hv
    have hj := real_inner_smul_left (ray x a) v (dist x a)
    rw [ray_back] at hj
    rw [mul_left_comm, ← hj] at hi
    linarith only [congrArg (fun z : ℝ => t * z) hi]
  apply lt_of_mul_lt_mul_left _ (dist_pos.mpr ha).le
  linarith only [he, mul_lt_mul_of_pos_left h ht, sq_nonneg (dist (x + t • v) a - dist x a)]

theorem Separated.angle {x a b : Pt} (hs : Separated x a b)
    (ha : x ≠ a) (hb : x ≠ b) : inner ℝ (ray x a) (ray x b) ≤ -(1/2) := by
  let v := ray x a + ray x b
  have eq : ‖v‖^2 = 2 + 2 * inner ℝ (ray x a) (ray x b) := by
    unfold v
    rw [norm_add_sq_real, unit ha, unit hb]
    ring
  by_contra! hh
  have hl : 1 < ‖v‖ := by nlinarith [norm_nonneg v]
  have hpos : 0 < ‖v‖^2 - ‖v‖ := by nlinarith
  let m := min (dist x a) (dist x b)
  have hm : 0 < m := lt_min (dist_pos.mpr ha) (dist_pos.mpr hb)
  let t := (m * (‖v‖^2 - ‖v‖) / 2) / ‖v‖^2
  have hv : 0 < ‖v‖ := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hlt : t * ‖v‖^2 < m * (‖v‖^2 - ‖v‖) := by
    unfold t
    rw [div_mul_cancel₀ _ (by positivity : ‖v‖^2 ≠ 0)]
    linarith [mul_pos hm hpos]
  have ha' := gain (v := v) ha (by
    rw [eq, show v = ray x a + ray x b from rfl, inner_add_right,
      real_inner_self_eq_norm_sq, unit ha]; ring) ht
      (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le))
  have hb' := gain (v := v) hb (by
    rw [eq, show v = ray x a + ray x b from rfl, inner_add_right,
      real_inner_self_eq_norm_sq, unit hb, real_inner_comm]; ring) ht
      (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le))
  have hd : dist x (x + t • v) = t * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht.le]
  linarith only [hs (x + t • v), ha', hb', hd]

theorem no_four {x a b c d : Pt} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d)
    (ab : Separated x a b) (ac : Separated x a c) (ad : Separated x a d)
    (bc : Separated x b c) (bd : Separated x b d) (cd : Separated x c d) : False := by
  have h := sq_nonneg ‖ray x a + ray x b + ray x c + ray x d‖
  simp only [norm_add_sq_real, inner_add_left, unit ha, unit hb, unit hc, unit hd] at h
  linarith only [h, ab.angle ha hb, ac.angle ha hc, ad.angle ha hd, bc.angle hb hc,
    bd.angle hb hd, cd.angle hc hd]

theorem best {X : Type} [MetricSpace X] [ProperSpace X] (f : X → ℝ)
    (hf : Continuous f) (o : X) (h : ∀ x, dist x o ≤ f x) :
    ∃ x, ∀ y, f x ≤ f y := by
  have ho : o ∈ Metric.closedBall o (f o) := Metric.mem_closedBall.mpr (h o)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall o (f o)).exists_isMinOn ⟨o,ho⟩ hf.continuousOn
  refine ⟨x, fun y => ?_⟩
  rcases le_total (f y) (f o) with hy | hy
  · exact hx (Metric.mem_closedBall.mpr ((h y).trans hy))
  · exact (hx ho).trans hy

end
end Astra

namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

def Fermat (x a b c : Pt) := ∀ y : Pt,
  dist x a + dist x b + dist x c ≤ dist y a + dist y b + dist y c

theorem Fermat.pair {x a b c} (h : Fermat x a b c) : Separated x a b := by
  intro y
  linarith [h y, dist_triangle y x c, dist_comm y x]

theorem Fermat.angle {x a b c} (h : Fermat x a b c) (ha : x ≠ a)
    (hb : x ≠ b) (hc : x ≠ c) : inner ℝ (ray x a) (ray x b) = -(1/2) := by
  have hac : Fermat x a c b := fun y => by linarith [h y]
  have hbc : Fermat x b c a := fun y => by linarith [h y]
  have H := sq_nonneg ‖ray x a + ray x b + ray x c‖
  simp only [norm_add_sq_real, inner_add_left, unit ha, unit hb, unit hc] at H
  linarith only [H, h.pair.angle ha hb, hac.pair.angle ha hc, hbc.pair.angle hb hc]

theorem lens {x a b : Pt} (h : inner ℝ (ray x a) (ray x b) = -(1/2)) :
    dist a b ^ 2 = dist x a ^ 2 + dist x a * dist x b + dist x b ^ 2 := by
  have he : a - b = dist x a • ray x a - dist x b • ray x b := by
    rw [ray_back, ray_back]; abel
  rw [dist_eq_norm a b, he, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, h,
    ray_back, ray_back, ← dist_eq_norm, ← dist_eq_norm, dist_comm a x, dist_comm b x]
  ring

theorem short_leg {x a b : Pt} (h : inner ℝ (ray x a) (ray x b) = -(1/2))
    (hl : dist x a ≤ dist x b) :
    k * dist a b ≤ dist x a / 2 + dist x b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, k_prop.2.2, lens h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 2 * dist x a + dist x b by positivity)]

theorem tri_eq (a b c : Pt) : ({a,b,c} : Pts) = {c,a,b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem tripod_aux {x a b c} (h : Fermat x a b c)
    (hb : dist x a ≤ dist x b) (hc : dist x a ≤ dist x c) :
    Covers {a,b,c} (dist x a + dist x b + dist x c) := by
  rw [tri_eq]
  refine ⟨_, (Span.edge a b).add a c (by simp), ?_⟩
  by_cases he : x = a
  · subst x
    rw [dist_self, zero_add]
    exact mul_le_of_le_one_left (by positivity) k_prop.2.1
  have hb' := dist_pos.mp ((dist_pos.mpr he).trans_le hb)
  have hc' := dist_pos.mp ((dist_pos.mpr he).trans_le hc)
  have g : Fermat x a c b := fun y => by linarith [h y]
  linarith only [short_leg (h.angle he hb' hc') hb, short_leg (g.angle he hc' hb') hc]

theorem tripod (z a b c : Pt) : Covers {a,b,c} (dist z a + dist z b + dist z c) := by
  let f (x : Pt) := dist x a + dist x b + dist x c
  obtain ⟨x,h⟩ := best f (by unfold f; fun_prop) a
    (fun y => by unfold f; linarith [dist_nonneg (x := y) (y := b), dist_nonneg (x := y) (y := c)])
  refine Covers.mono (u := f x) ?_ (h z)
  change Fermat x a b c at h
  unfold f
  by_cases ha : dist x a ≤ dist x b ∧ dist x a ≤ dist x c
  · exact tripod_aux h ha.1 ha.2
  by_cases hb : dist x b ≤ dist x a ∧ dist x b ≤ dist x c
  · rw [Finset.insert_comm, add_comm (dist x a) (dist x b)]
    exact tripod_aux (fun y => by linarith [h y]) hb.1 hb.2
  rw [tri_eq]
  have h1 : dist x c ≤ dist x a := by grind
  have h2 : dist x c ≤ dist x b := by grind
  exact (tripod_aux (x := x) (a := c) (b := a) (c := b)
    (fun y => by linarith [h y]) h1 h2).mono (by linarith)

end
end Astra

namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

theorem Fermat.balance {x a b c} (h : Fermat x a b c) (ha : x ≠ a)
    (hb : x ≠ b) (hc : x ≠ c) : ray x a + ray x b + ray x c = 0 := by
  have hac : Fermat x a c b := fun y => by linarith [h y]
  have hbc : Fermat x b c a := fun y => by linarith [h y]
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  simp only [norm_add_sq_real, inner_add_left, unit ha, unit hb, unit hc,
    h.angle ha hb hc, hac.angle ha hc hb, hbc.angle hb hc ha]
  norm_num

theorem plane (u v w : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = -(1/2)) (hwv : inner ℝ w v = 1/2) :
    inner ℝ u w = 1/2 ∨ inner ℝ u w = -1 := by
  have h : inner ℝ u u * inner ℝ v v * inner ℝ w w +
      2 * inner ℝ u v * inner ℝ w v * inner ℝ u w -
      inner ℝ u u * (inner ℝ w v)^2 - inner ℝ v v * (inner ℝ u w)^2 -
      inner ℝ w w * (inner ℝ u v)^2 = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hu, hv, hw, huv, hwv] at h
  have he : (inner ℝ u w - 1/2)*(inner ℝ u w - (-1)) = 0 := by linarith
  simpa only [mul_eq_zero, sub_eq_zero] using he

theorem flip_ray (x y : Pt) : ray y x = -ray x y := by
  unfold ray
  rw [dist_comm, ← neg_sub, smul_neg]

structure Joint (x a b y : Pt) : Prop where
  left : x ≠ a
  right : x ≠ b
  mid : x ≠ y
  f : Fermat x a b y

theorem Joint.swap {x a b y} (j : Joint x a b y) : Joint x b a y :=
  ⟨j.right, j.left, j.mid, fun z => by linarith [j.f z]⟩

theorem Joint.cos {x a b y} (j : Joint x a b y) :
    inner ℝ (ray x a) (ray x y) = -(1/2) :=
  Fermat.angle (c := b) (fun z => by linarith [j.f z]) j.left j.mid j.right

theorem Joint.sum {x a b y} (j : Joint x a b y) :
    ray x a + ray x b = -ray x y := eq_neg_of_add_eq_zero_left
      (j.f.balance j.left j.right j.mid)

end
end Astra
noncomputable section
namespace Astra
/-- A ray stores integral coordinates with a common offset equal to its length.
The offset cancels when taking differences of terminal positions. -/
structure R where
  len : Nat
  p : Nat → Nat × Nat

def plusR (a b : R) : R where
  len := Nat.add a.len b.len
  p i := (Nat.add (a.p i).1 (b.p i).1, Nat.add (a.p i).2 (b.p i).2)

def newt (n x : Nat) : Nat → Nat
  | 0 => x
  | t+1 =>
    let y := Nat.div (Nat.add x (Nat.div n x)) 2
    match Nat.ble x y with
    | true => x
    | false => newt n y t

/-- An upper bound for 4096 times the scaled distance. Only the final
square comparison is used for soundness. Newton iteration supplies a guess. -/
def boundN (s : Nat) : Nat :=
  let n := Nat.mul 12582912 s
  match Nat.beq n 0 with
  | true => 0
  | false =>
    let q := Nat.add (newt (Nat.sub n 1) 131072 13) 1
    match Nat.ble n (Nat.mul q q) with
    | true => q
    | false => n

def upper (p q : Nat × Nat) : Nat :=
  let a := p.1
  let b := p.2
  let c := q.1
  let d := q.2
  boundN (Nat.sub (Nat.add (Nat.add (Nat.mul a a) (Nat.mul c c))
    (Nat.add (Nat.add (Nat.mul b b) (Nat.mul d d)) (Nat.add (Nat.mul a b) (Nat.mul c d))))
    (Nat.add (Nat.mul 2 (Nat.add (Nat.mul a c) (Nat.mul b d))) (Nat.add (Nat.mul a d) (Nat.mul b c))))

abbrev Tree := List (Nat × Nat)

def treeUB (r : R) : Tree → Nat :=
  List.rec (motive := fun _ => Nat) 0 fun e _ n =>
    Nat.add (upper (r.p e.1) (r.p e.2)) n

inductive Dict where
  | t (v : Tree)
  | b (l r : Dict)

def pick : Dict → Nat → Tree :=
  Dict.rec (motive := fun _ => Nat → Tree) (fun v _ => v) fun _ _ l r i =>
    match Nat.beq (Nat.mod i 2) 0 with
    | true => l (Nat.div i 2)
    | false => r (Nat.div i 2)

abbrev W := List (Tree × Nat)

def wtSum : W → Nat :=
  List.rec (motive := fun _ => Nat) 0 fun h _ n => Nat.add h.2 n

def price (r : R) : W → Nat :=
  List.rec (motive := fun _ => Nat) 0 fun h _ n => Nat.add (Nat.mul h.2 (treeUB r h.1)) n

def fitsW (w : W) : List R → Bool :=
  List.rec (motive := fun _ => Bool) true fun r _ n =>
    match Nat.ble (price r w) (Nat.mul (wtSum w) (Nat.mul 4096 r.len)) with
    | true => n
    | false => false

def readW (d : Dict) (base : Nat) : Nat → Nat → W × Nat :=
  Nat.rec (motive := fun _ => Nat → W × Nat) (fun x => ([],x)) fun _ f x =>
    let u := Nat.div x 256
    let rem := f (Nat.div u base)
    ((pick d (Nat.mod x 256), Nat.add 1 (Nat.mod u base)) :: rem.1, rem.2)

def codeBase : Nat → Nat
  | 0 => 1 | 1 => 4 | 2 => 8 | 3 => 16 | 4 => 64 | 5 => 1024
  | _ => 1073741824

/-- Read a subdivision in preorder from the low end of the input.
A tag below 81 encodes two ray indices. Larger tags encode a number of
trees and a weight radix. A zero return value signals failure. -/

def getR : List R → Nat → Option R :=
  List.rec (motive := fun _ => Nat → Option R) (fun _ => none) fun a _ t i =>
    Nat.casesOn i (some a) (fun j => t j)

def setR : List R → Nat → R → List R :=
  List.rec (motive := fun _ => Nat → R → List R) (fun _ _ => []) fun a as t i v =>
    Nat.casesOn i (v :: as) (fun j => a :: t j v)

def check (d : Dict) : Nat → List R → Nat → Nat
:= Nat.rec (motive := fun _ => List R → Nat → Nat) (fun _ _ => 0) fun _ recu rs x =>
    let tag := Nat.mod x 144
    let y := Nat.div x 144
    if Nat.beq tag 0 then 0 else
    match Nat.ble tag 80 with
    | true =>
      let i := Nat.div tag 9
      let j := Nat.mod tag 9
      if Nat.beq i j then 0 else
      match getR rs i, getR rs j with
      | some a, some b =>
        let r := plusR a b
        recu (setR rs j r) (recu (setR rs i r) y)
      | _,_ => 0
    | false =>
      let z := Nat.sub tag 81
      let w := readW d (codeBase (Nat.div z 9)) (Nat.add (Nat.mod z 9) 1) y
      match fitsW w.1 rs with
      | true => w.2
      | false => 0
end Astra

end

namespace Astra
theorem treeC (r : R) (e : Nat × Nat) (es : Tree) :
    treeUB r (e::es) = Nat.add (upper (r.p e.1) (r.p e.2)) (treeUB r es) := rfl
theorem wtC (h : Tree × Nat) (t : W) :
    wtSum (h::t) = Nat.add h.2 (wtSum t) := rfl
theorem priceC (r : R) (h : Tree × Nat) (t : W) :
    price r (h::t) = Nat.add (Nat.mul h.2 (treeUB r h.1)) (price r t) := rfl
theorem pickB (l r : Dict) (i : Nat) :
    pick (.b l r) i = (match Nat.beq (Nat.mod i 2) 0 with
    | true => pick l (Nat.div i 2)
    | false => pick r (Nat.div i 2)) := rfl
theorem fitC (w : W) (r : R) (rs : List R) :
    fitsW w (r::rs) = (match Nat.ble (price r w) (Nat.mul (wtSum w) (Nat.mul 4096 r.len)) with
    | true => fitsW w rs
    | false => false) := rfl
theorem readZero (d : Dict) (base u : Nat) : readW d base 0 u = ([],u) := rfl
theorem wtZero : wtSum [] = 0 := rfl
theorem readC (d : Dict) (base n x : Nat) : readW d base (n+1) x =
    (let u := Nat.div x 256
     let rem := readW d base n (Nat.div u base)
     ((pick d (Nat.mod x 256), Nat.add 1 (Nat.mod u base)) :: rem.1, rem.2)) := rfl
theorem chkC (d : Dict) (fuel : Nat) (rs : List R) (x : Nat) :
    check d (fuel+1) rs x = (

    let tag := Nat.mod x 144
    let y := Nat.div x 144
    if Nat.beq tag 0 then 0 else
    match Nat.ble tag 80 with
    | true =>
      let i := Nat.div tag 9
      let j := Nat.mod tag 9
      if Nat.beq i j then 0 else
      match getR rs i, getR rs j with
      | some a, some b =>
        let r := plusR a b
        check d fuel (setR rs j r) (check d fuel (setR rs i r) y)
      | _,_ => 0
    | false =>
      let z := Nat.sub tag 81
      let w := readW d (codeBase (Nat.div z 9)) (Nat.add (Nat.mod z 9) 1) y
      match fitsW w.1 rs with
      | true => w.2
      | false => 0
) := rfl
end Astra
namespace Astra
open Classical
noncomputable section

abbrev D := (Nat → Pt) × ℝ
structure Ax where
  u : Pt
  v : Pt
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : inner ℝ u v = 1/2

def posR (b : Ax) (r : R) : D :=
  (fun i => ((r.p i).1 - (r.len:ℝ)) • b.u + ((r.p i).2 - (r.len:ℝ)) • b.v, r.len)

theorem posPlus (b : Ax) (r s : R) :
    posR b (plusR r s) = posR b r + posR b s := by
  apply Prod.ext
  · funext i
    simp [posR,plusR,Nat.add_eq]
    module
  · simp [posR,plusR,Nat.add_eq]

theorem bn (s : Nat) : 12582912 * s ≤ (boundN s)^2 := by
  unfold boundN
  dsimp only
  split
  · rename_i h; have g := Nat.eq_of_beq_eq_true h; rw [show 12582912*s = 0 from g]; exact Nat.zero_le _
  · split
    · rename_i h; rw [sq]; exact Nat.le_of_ble_eq_true h
    · exact Nat.le_self_pow (by decide) _

theorem upper_ok (b : Ax) (r : R) (i j : Nat) :
    4096 * (k * dist ((posR b r).1 i) ((posR b r).1 j)) ≤ upper (r.p i) (r.p j) := by
  simp only [posR]
  obtain ⟨a,c⟩ := r.p i
  obtain ⟨d,e⟩ := r.p j
  simp only [upper, Nat.add_eq, Nat.mul_eq,Nat.sub_eq]
  let A := a*a+d*d+(c*c+e*e+(a*c+d*e))
  let B := 2*(a*d+c*e)+(a*e+c*d)
  have g : (12582912:ℝ) * ((A:ℝ) - B) ≤ (boundN (A-B):ℝ)^2 := by
    have h : (12582912:ℝ) * ((A-B:Nat):ℝ) ≤ (boundN (A-B):ℝ)^2 := by
      exact_mod_cast bn (A-B)
    have l : (A:ℝ) ≤ (A-B:Nat) + (B:ℝ) := by exact_mod_cast (show A ≤ A - B + B by omega)
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,k_prop.2.2,dist_eq_norm,add_sub_add_comm,← sub_smul,← sub_smul,
    norm_add_sq_real, norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,b.hu,b.hv,b.huv]
  refine le_trans (le_of_eq ?_) g
  unfold A B
  push_cast
  ring

def nodes : Tree → List Nat
  | [] => [0]
  | e::es => e.2 :: nodes es

def linked : Tree → Bool
  | [] => true
  | e::es => (nodes es).contains e.1 && linked es

def valid (l : List Nat) : Dict → Bool
  | .t t => linked t && l.all (nodes t).contains && (nodes t).all l.contains
  | .b a b => valid l a && valid l b

def ends (o : Pt) (l : List Nat) (x : D) : Pts :=
  (l.map (fun i => o + x.1 i)).toFinset

def lengthT (x : D) : Tree → ℝ
  | [] => 0
  | e::es => dist (x.1 e.1) (x.1 e.2) + lengthT x es

theorem spanT (o : Pt) (x : D) (t : Tree) (h : linked t = true) :
    Span (ends o (nodes t) x) (lengthT x t) := by
  induction t with
  | nil => simpa [ends,nodes,lengthT] using Span.edge (o+x.1 0) (o+x.1 0)
  | cons e es ih =>
    simp [linked] at h
    have g := (ih h.2).add (o+x.1 e.1) (o+x.1 e.2)
      (by simp [ends]; exact ⟨_,h.1,rfl⟩)
    simpa only [ends,nodes,List.map_cons,List.toFinset_cons,dist_add_left,lengthT,
      add_comm (dist _ _)] using g

theorem useT {l d} (hd : valid l d = true) (i : Nat) (o : Pt) (x : D) :
    Span (ends o l x) (lengthT x (pick d i)) := by
  induction d generalizing i with
  | t t =>
    simp [valid,List.all_eq_true] at hd
    have e : ends o l x = ends o (nodes t) x := by
      ext z
      simp only [ends,List.mem_toFinset,List.mem_map]
      exact exists_congr fun i => and_congr (Iff.intro (hd.1.2 i) (hd.2 i)) Iff.rfl
    rw [e,pick]
    exact spanT _ _ _ hd.1.1
  | b a b ia ib =>
    simp only [valid,Bool.and_eq_true] at hd
    rw [pickB]
    split
    · exact ia hd.1 _
    · exact ib hd.2 _

def expense (x : D) : W → ℝ
  | [] => 0
  | h::t => h.2 * (k * lengthT x h.1) + expense x t

theorem lengthAdd (x y : D) (t : Tree) :
    lengthT (x+y) t ≤ lengthT x t + lengthT y t := by
  induction t with
  | nil => simp [lengthT]
  | cons e es ih =>
    simp only [lengthT,Prod.fst_add,Pi.add_apply]
    linarith only [ih,dist_add_add_le (x.1 e.1) (y.1 e.1) (x.1 e.2) (y.1 e.2)]

theorem expAdd (x y : D) (w : W) : expense (x+y) w ≤ expense x w + expense y w := by
  induction w with
  | nil => simp [expense]
  | cons h t ih =>
    simp only [expense]
    linarith only [ih,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (lengthAdd x y h.1) k_prop.1.le) (Nat.cast_nonneg (α := ℝ) h.2)]

theorem expMul (x : D) (a : ℝ) (ha : 0 ≤ a) (w : W) : expense (a • x) w = a * expense x w := by
  have g (t : Tree) : lengthT (a • x) t = a * lengthT x t := by
    induction t with
    | nil => simp [lengthT]
    | cons e es ih =>
      simp only [lengthT,Prod.smul_fst,Pi.smul_apply,ih,dist_smul₀,Real.norm_eq_abs,
        abs_of_nonneg ha,mul_add]
  induction w with
  | nil => simp [expense]
  | cons h t ih => simp only [expense,g,ih]; ring

theorem expBound (b : Ax) (r : R) (w : W) :
    4096 * expense (posR b r) w ≤ price r w := by
  have g (t : Tree) : 4096 * (k * lengthT (posR b r) t) ≤ treeUB r t := by
    induction t with
    | nil => simp [lengthT,treeUB]
    | cons e es ih =>
      simp only [lengthT,treeC,Nat.add_eq,Nat.cast_add]
      linarith only [upper_ok b r e.1 e.2,ih]
  induction w with
  | nil => simp [expense,price]
  | cons h t ih =>
    simp only [expense,priceC,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul]
    linarith only [ih,mul_le_mul_of_nonneg_left (g h.1) (Nat.cast_nonneg (α := ℝ) h.2)]

end
end Astra
namespace Astra
open Classical
noncomputable section

inductive Hull (b : Ax) (p : R → Prop) : D → Prop
  | gen (r) (h : p r) : Hull b p (posR b r)
  | add {x y} : Hull b p x → Hull b p y → Hull b p (x+y)
  | mul {x} (a : ℝ) : 0 ≤ a → Hull b p x → Hull b p (a • x)
  | zero : Hull b p 0

abbrev Cone (b : Ax) (rs : List R) := Hull b (· ∈ rs)

theorem Hull.mono {p q b x} (h : Hull b p x) (g : ∀ r, p r → q r) : Hull b q x := by
  induction h with
  | gen r hr => exact .gen r (g r hr)
  | add _ _ i j => exact .add i j
  | mul a ha _ ih => exact .mul a ha ih
  | zero => exact .zero

theorem Hull.peel {p b x} (h : Hull b p x) (r : R) :
    ∃ a ≥ (0:ℝ), ∃ y, Hull b (fun s => p s ∧ s ≠ r) y ∧ x = a • posR b r + y := by
  induction h with
  | gen s hs =>
    by_cases e : s = r
    · exact ⟨1,zero_le_one,0,.zero,by simp [e]⟩
    · exact ⟨0,le_rfl,_,.gen s ⟨hs,e⟩,by simp⟩
  | add _ _ i j =>
    obtain ⟨a,ha,y,hy,rfl⟩ := i
    obtain ⟨c,hc,z,hz,rfl⟩ := j
    exact ⟨a+c,add_nonneg ha hc,_,.add hy hz,by rw [add_smul]; abel⟩
  | mul a ha _ ih =>
    obtain ⟨c,hc,y,hy,rfl⟩ := ih
    exact ⟨a*c,mul_nonneg ha hc,_,.mul a ha hy,by rw [smul_add,mul_smul]⟩
  | zero => exact ⟨0,le_rfl,0,.zero,by simp⟩

theorem kept {rs : List R} {i r} (h : rs[i]? = some r) {s} (hs : s ∈ rs) (he : s ≠ r)
    (v : R) : s ∈ rs.set i v := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hs
  have hn : i ≠ j := by
    intro g; subst j; rw [List.getElem?_eq_getElem hj] at h; exact he (Option.some.inj h)
  exact List.mem_of_getElem? (i := j) (by rw [List.getElem?_set_ne hn,List.getElem?_eq_getElem hj])

theorem cut {rs : List R} {b x i j r s} (h : Cone b rs x)
    (hi : rs[i]? = some r) (hj : rs[j]? = some s) (hne : i ≠ j) :
    Cone b (rs.set i (plusR r s)) x ∨ Cone b (rs.set j (plusR r s)) x := by
  obtain ⟨a,ha,y,hy,rfl⟩ := h.peel r
  obtain ⟨c,hc,z,hz,rfl⟩ := hy.peel s
  have hi' := List.getElem?_eq_some_iff.mp hi
  have hj' := List.getElem?_eq_some_iff.mp hj
  rcases le_total a c with hac | hac
  · left
    rw [show a • posR b r + (c • posR b s + z) =
        a • posR b (plusR r s) + ((c-a) • posR b s + z) by rw [posPlus]; module]
    exact .add (.mul _ ha (.gen _ (List.mem_of_getElem? (List.getElem?_set_self hi'.choose))))
      (.add (.mul _ (sub_nonneg.mpr hac) (.gen _ (List.mem_of_getElem? (i := j)
        (by rw [List.getElem?_set_ne hne,hj])))) (hz.mono fun _ h => kept hi h.1.1 h.1.2 _))
  right
  rw [show a • posR b r + (c • posR b s + z) =
      c • posR b (plusR r s) + ((a-c) • posR b r + z) by rw [posPlus]; module]
  exact .add (.mul _ hc (.gen _ (List.mem_of_getElem? (List.getElem?_set_self hj'.choose))))
    (.add (.mul _ (sub_nonneg.mpr hac) (.gen _ (List.mem_of_getElem? (i := i)
      (by rw [List.getElem?_set_ne hne.symm,hi])))) (hz.mono fun _ h => kept hj h.1.1 h.2 _))

end
end Astra

namespace Astra
open Classical
noncomputable section

theorem paid {w : W} {b rs x} (h : Cone b rs x) (hf : fitsW w rs = true) :
    expense x w ≤ wtSum w * x.2 := by
  have go (r : R) (hr : r ∈ rs) :
      price r w ≤ wtSum w * (4096 * r.len) := by
    clear h
    induction rs with
    | nil => contradiction
    | cons a l ih =>
      rw [fitC] at hf
      split at hf
      · rename_i he
        rcases List.mem_cons.mp hr with rfl|hr
        · exact Nat.le_of_ble_eq_true he
        · exact ih hf hr
      · contradiction
  clear hf
  induction h with
  | gen r hr =>
    have g : (price r w : ℝ) ≤ wtSum w * (4096 * (r.len:ℝ)) := by exact_mod_cast go r hr
    change _ ≤ _ * (r.len:ℝ)
    linarith only [g,expBound b r w]
  | add _ _ i j =>
    rw [Prod.snd_add,mul_add]
    exact (expAdd ..).trans (add_le_add i j)
  | mul a ha _ ih =>
    rw [expMul _ _ ha,Prod.smul_snd,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih ha
  | zero =>
    simpa using (expMul (0:D) 0 le_rfl w).le

theorem leafPay {l d} (hd : valid l d = true) (o : Pt) (x : D)
    (bad : ¬ Covers (ends o l x) x.2) (base n u : Nat) :
    let w := (readW d base (n+1) u).1
    wtSum w * x.2 < expense x w := by
  have h (i : Nat) : x.2 < k * lengthT x (pick d i) :=
    lt_of_not_ge fun g => bad ⟨_,useT hd i o x,g⟩
  induction n generalizing u with
  | zero =>
    simp only [readC,readZero,expense,wtC,wtZero,Nat.add_eq,Nat.cast_add,
      Nat.cast_one,add_zero]
    exact mul_lt_mul_of_pos_left (h _) (by positivity)
  | succ n ih =>
    rw [readC]
    dsimp only
    rw [expense,wtC,Nat.add_eq,Nat.cast_add,add_mul]
    exact add_lt_add (mul_lt_mul_of_pos_left (h _)
      (by simp only [Nat.add_eq,Nat.cast_add,Nat.cast_one]; positivity)) (ih _)

def Done (l : List Nat) (rs : List R) :=
  ∀ (b : Ax) (x : D), Cone b rs x → ∀ o, Covers (ends o l x) x.2

theorem Done.split {l} {rs : List R} {i j : Nat} {a b : R} (hi : rs[i]? = some a) (hj : rs[j]? = some b)
    (hne : i ≠ j) (hl : Done l (rs.set i (plusR a b))) (hr : Done l (rs.set j (plusR a b))) :
    Done l rs := by
  intro B x h
  exact (cut h hi hj hne).elim (hl B x) (hr B x)

theorem getReq (rs : List R) (i : Nat) : getR rs i = rs[i]? := by
  induction rs generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem setReq (rs : List R) (i : Nat) (v : R) : setR rs i v = rs.set i v := by
  induction rs generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ j => exact congrArg (List.cons a) (ih j)

theorem checked {l d} (hd : valid l d = true) {n rs u} (h : check d n rs u ≠ 0) :
    u ≠ 0 ∧ Done l rs := by
  induction n generalizing rs u with
  | zero => simp [check] at h
  | succ n ih =>
    constructor
    · rintro rfl; exact h rfl
    rw [chkC] at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · split at h
      · contradiction
      · rename_i ne
        rw [getReq,getReq] at h
        split at h
        · rename_i a b ha hb
          simp only [setReq] at h
          obtain ⟨h',hr⟩ := ih h
          exact Done.split ha hb (fun he => ne (by rw [he]; exact Nat.beq_refl _))
            (ih h').2 hr
        · contradiction
    · split at h
      · rename_i hf
        intro B x hx o
        by_contra hh
        exact (leafPay hd o x hh _ _ _).not_ge (paid hx hf)
      · contradiction
end
end Astra
namespace Astra
def grab (rs : List R) (i : Nat) : R := rs[i]?.getD ⟨0,fun _ => (0,0)⟩
def replaceR (rs : List R) (i j k : Nat) : List R :=
  rs.set k (plusR (grab rs i) (grab rs j))
theorem division {l} {rs : List R} (i j : Nat) (hi : i < rs.length) (hj : j < rs.length) (hn : i ≠ j)
    (a : Done l (replaceR rs i j i)) (b : Done l (replaceR rs i j j)) : Done l rs := by
  apply Done.split (i := i) (j := j) (a := grab rs i) (b := grab rs j) _ _ hn a b
  · simp [grab,hi]
  · simp [grab,hj]
end Astra
/-
Certificate data. The three six-point cases are the three-arm tree (S) and
the chain with turns in the same (C) or opposite (Z) senses. Each dictionary
entry describes a tree grown from vertex zero, read from right to left.
Only the preceding checker and its proof of soundness interpret the numbers.
-/
namespace Astra.FCase
def r0 : List R := [⟨1,fun i => match i with | 0 => (0,2) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,0) | 2 => (1,1) | 3 => (1,1) | _ => (1,1)⟩,⟨2,fun i => match i with | 0 => (2,2) | 1 => (2,2) | 2 => (3,2) | 3 => (3,3) | _ => (3,3)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (2,0) | 3 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,2) | _ => (1,2)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (0,2) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | _ => (2,1)⟩]
def ts : Dict := (.b (.b (.b (.b (.b (.b (.t [(0,4),(0,3),(0,2),(0,1)]) (.t [(2,1),(4,2),(0,4),(0,3)])) (.t [(3,2),(4,3),(0,4),(0,1)])) (.b (.t [(1,2),(0,4),(0,3),(0,1)]) (.t [(4,3),(4,2),(1,4),(0,1)]))) (.b (.b (.b (.t [(4,3),(1,4),(0,2),(0,1)]) (.t [(3,4),(2,1),(3,2),(0,3)])) (.t [(4,3),(1,4),(1,2),(0,1)])) (.b (.t [(3,4),(1,2),(0,3),(0,1)]) (.t [(4,3),(2,1),(0,4),(0,2)])))) (.b (.b (.b (.b (.t [(3,4),(0,3),(0,2),(0,1)]) (.t [(1,2),(4,1),(3,4),(0,3)])) (.t [(2,4),(1,3),(1,2),(0,1)])) (.b (.t [(1,4),(1,2),(0,3),(0,1)]) (.t [(2,4),(2,1),(0,3),(0,2)]))) (.b (.b (.b (.t [(3,4),(2,3),(0,2),(0,1)]) (.t [(4,1),(3,4),(3,2),(0,3)])) (.t [(3,4),(2,3),(1,2),(0,1)])) (.b (.t [(4,2),(3,4),(0,3),(0,1)]) (.t [(4,3),(2,4),(2,1),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(2,4),(0,3),(0,2),(0,1)]) (.t [(3,4),(1,2),(3,1),(0,3)])) (.t [(4,3),(4,2),(0,4),(0,1)])) (.b (.t [(4,2),(0,4),(0,3),(0,1)]) (.t [(2,1),(0,4),(0,3),(0,2)]))) (.b (.b (.b (.t [(2,4),(2,3),(0,2),(0,1)]) (.t [(2,1),(4,2),(3,4),(0,3)])) (.t [(2,4),(2,3),(1,2),(0,1)])) (.b (.t [(3,4),(3,2),(0,3),(0,1)]) (.t [(3,4),(2,3),(2,1),(0,2)])))) (.b (.b (.b (.b (.t [(4,3),(0,4),(0,2),(0,1)]) (.t [(2,4),(2,1),(3,2),(0,3)])) (.t [(3,4),(1,3),(1,2),(0,1)])) (.b (.t [(2,4),(1,2),(0,3),(0,1)]) (.t [(3,4),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(4,3),(2,4),(0,2),(0,1)]) (.t [(4,3),(2,4),(1,2),(0,1)])) (.b (.t [(4,3),(1,2),(0,4),(0,1)]) (.t [(1,2),(4,1),(0,4),(0,3)]))))))
end Astra.FCase
namespace Astra.SCase
def r0 : List R := [⟨3,fun i => match i with | 0 => (4,3) | 1 => (4,3) | 2 => (2,4) | 3 => (2,4) | 4 => (3,2) | _ => (3,2)⟩,⟨1,fun i => match i with | 0 => (1,2) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (2,0) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨2,fun i => match i with | 0 => (2,2) | 1 => (2,2) | 2 => (1,3) | 3 => (1,3) | 4 => (2,1) | _ => (2,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (0,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,2) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,0) | _ => (1,0)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (2,0) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (0,1)⟩]
def ts : Dict := (.b (.b (.b (.b (.b (.b (.b (.t [(2,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(2,5),(3,2),(1,4),(1,3),(0,1)])) (.b (.t [(5,4),(1,5),(1,2),(0,3),(0,1)]) (.t [(2,5),(1,4),(2,1),(3,2),(0,3)]))) (.b (.b (.t [(2,5),(2,3),(1,4),(0,2),(0,1)]) (.t [(5,4),(2,3),(5,2),(1,5),(0,1)])) (.b (.t [(5,4),(3,5),(3,2),(0,3),(0,1)]) (.t [(5,4),(5,2),(3,5),(3,1),(0,3)])))) (.b (.b (.b (.t [(4,5),(2,4),(0,3),(0,2),(0,1)]) (.t [(4,5),(3,4),(3,2),(1,3),(0,1)])) (.b (.t [(5,2),(4,5),(1,4),(0,3),(0,1)]) (.t [(5,4),(3,2),(1,5),(3,1),(0,3)]))) (.b (.b (.t [(4,5),(3,2),(0,4),(0,3),(0,1)]) (.t [(4,5),(2,3),(1,4),(2,1),(0,2)])) (.t [(5,4),(2,3),(5,2),(0,5),(0,1)])))) (.b (.b (.b (.b (.t [(2,5),(1,4),(0,3),(0,2),(0,1)]) (.t [(5,2),(4,5),(1,4),(1,3),(0,1)])) (.b (.t [(2,5),(3,2),(1,4),(0,3),(0,1)]) (.t [(2,5),(3,2),(1,4),(3,1),(0,3)]))) (.b (.b (.t [(4,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(4,5),(2,4),(2,1),(0,3),(0,2)])) (.b (.t [(4,5),(2,3),(4,2),(0,4),(0,1)]) (.t [(4,1),(5,4),(3,5),(3,2),(0,3)])))) (.b (.b (.b (.t [(4,5),(2,3),(0,4),(0,2),(0,1)]) (.t [(4,5),(2,3),(4,2),(1,4),(0,1)])) (.b (.t [(4,5),(2,4),(3,2),(0,3),(0,1)]) (.t [(5,4),(2,5),(3,2),(3,1),(0,3)]))) (.b (.b (.t [(5,4),(3,2),(0,5),(0,3),(0,1)]) (.t [(4,5),(3,2),(4,1),(0,4),(0,3)])) (.t [(4,5),(2,3),(1,4),(1,2),(0,1)]))))) (.b (.b (.b (.b (.b (.t [(5,4),(0,5),(0,3),(0,2),(0,1)]) (.t [(4,5),(3,2),(1,4),(1,3),(0,1)])) (.b (.t [(5,4),(2,5),(1,2),(0,3),(0,1)]) (.t [(4,5),(2,4),(2,1),(3,2),(0,3)]))) (.b (.b (.t [(5,4),(2,3),(1,5),(0,2),(0,1)]) (.t [(2,5),(1,4),(2,1),(0,3),(0,2)])) (.b (.t [(5,2),(4,5),(3,4),(0,3),(0,1)]) (.t [(4,1),(5,4),(2,5),(3,2),(0,3)])))) (.b (.b (.b (.t [(2,3),(0,5),(0,4),(0,2),(0,1)]) (.t [(5,4),(5,2),(3,5),(1,3),(0,1)])) (.b (.t [(5,4),(5,2),(1,5),(0,3),(0,1)]) (.t [(2,5),(2,4),(3,2),(3,1),(0,3)]))) (.b (.b (.t [(5,2),(4,5),(0,4),(0,3),(0,1)]) (.t [(4,5),(4,1),(2,4),(2,3),(0,2)])) (.t [(5,4),(1,5),(1,3),(1,2),(0,1)])))) (.b (.b (.b (.b (.t [(5,4),(1,5),(0,3),(0,2),(0,1)]) (.t [(4,5),(2,4),(3,2),(1,3),(0,1)])) (.b (.t [(4,5),(3,2),(1,4),(0,3),(0,1)]) (.t [(4,5),(3,2),(1,4),(3,1),(0,3)]))) (.b (.b (.t [(3,2),(0,5),(0,4),(0,3),(0,1)]) (.t [(4,1),(5,4),(2,5),(0,3),(0,2)])) (.b (.t [(4,5),(3,2),(4,3),(0,4),(0,1)]) (.t [(5,4),(5,1),(3,5),(3,2),(0,3)])))) (.b (.b (.b (.t [(5,4),(2,3),(0,5),(0,2),(0,1)]) (.t [(4,5),(3,2),(4,3),(1,4),(0,1)])) (.b (.t [(5,4),(2,5),(3,2),(0,3),(0,1)]) (.t [(5,4),(3,5),(3,2),(3,1),(0,3)]))) (.b (.b (.t [(2,5),(1,4),(1,2),(0,3),(0,1)]) (.t [(4,1),(5,4),(3,2),(0,5),(0,3)])) (.t [(4,5),(2,4),(2,3),(1,2),(0,1)])))))) (.b (.b (.b (.b (.b (.b (.t [(4,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(3,5),(3,2),(1,4),(1,3),(0,1)])) (.b (.t [(4,5),(2,4),(1,2),(0,3),(0,1)]) (.t [(4,5),(1,4),(2,1),(3,2),(0,3)]))) (.b (.b (.t [(4,5),(2,3),(1,4),(0,2),(0,1)]) (.t [(5,4),(3,2),(5,3),(1,5),(0,1)])) (.b (.t [(4,5),(4,2),(3,4),(0,3),(0,1)]) (.t [(4,5),(4,1),(2,4),(3,2),(0,3)])))) (.b (.b (.b (.t [(5,4),(2,5),(0,3),(0,2),(0,1)]) (.t [(5,4),(3,5),(3,2),(1,3),(0,1)])) (.b (.t [(5,4),(3,2),(1,5),(0,3),(0,1)]) (.t [(5,4),(5,2),(1,5),(3,1),(0,3)]))) (.b (.b (.t [(4,5),(4,2),(0,4),(0,3),(0,1)]) (.t [(2,5),(2,4),(2,3),(2,1),(0,2)])) (.t [(4,5),(1,4),(1,3),(1,2),(0,1)])))) (.b (.b (.b (.b (.t [(4,5),(1,4),(0,3),(0,2),(0,1)]) (.t [(5,4),(3,2),(1,5),(1,3),(0,1)])) (.b (.t [(3,5),(3,2),(1,4),(0,3),(0,1)]) (.t [(3,5),(3,2),(1,4),(3,1),(0,3)]))) (.b (.b (.t [(5,4),(2,5),(2,3),(0,2),(0,1)]) (.t [(5,4),(2,5),(2,1),(0,3),(0,2)])) (.b (.t [(2,3),(5,2),(4,5),(0,4),(0,1)]) (.t [(5,4),(5,1),(2,5),(3,2),(0,3)])))) (.b (.b (.b (.t [(2,3),(1,4),(0,5),(0,2),(0,1)]) (.t [(2,3),(5,2),(4,5),(1,4),(0,1)])) (.b (.t [(3,4),(2,5),(3,2),(0,3),(0,1)]) (.t [(4,5),(3,4),(3,2),(3,1),(0,3)]))) (.b (.b (.t [(5,4),(5,2),(0,5),(0,3),(0,1)]) (.t [(5,2),(4,5),(4,1),(0,4),(0,3)])) (.t [(5,4),(2,3),(1,5),(1,2),(0,1)]))))) (.b (.b (.b (.b (.b (.t [(1,5),(1,4),(0,3),(0,2),(0,1)]) (.t [(5,2),(3,5),(1,4),(1,3),(0,1)])) (.b (.t [(3,2),(1,5),(1,4),(0,3),(0,1)]) (.t [(5,4),(2,5),(2,1),(3,2),(0,3)]))) (.b (.b (.t [(2,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(2,5),(2,4),(2,1),(0,3),(0,2)])) (.b (.t [(5,4),(5,2),(3,5),(0,3),(0,1)]) (.t [(4,5),(4,1),(3,4),(3,2),(0,3)])))) (.b (.b (.b (.t [(2,5),(2,3),(0,4),(0,2),(0,1)]) (.t [(2,3),(5,2),(1,5),(1,4),(0,1)])) (.b (.t [(2,5),(2,4),(3,2),(0,3),(0,1)]) (.t [(4,5),(2,4),(3,2),(3,1),(0,3)]))) (.b (.b (.t [(3,2),(1,4),(0,5),(0,3),(0,1)]) (.t [(4,1),(5,4),(2,5),(2,3),(0,2)])) (.t [(2,5),(2,3),(1,4),(1,2),(0,1)])))) (.b (.b (.b (.b (.t [(2,5),(2,4),(0,3),(0,2),(0,1)]) (.t [(5,4),(2,5),(3,2),(1,3),(0,1)])) (.b (.t [(4,5),(4,2),(1,4),(0,3),(0,1)]) (.t [(5,2),(4,5),(1,4),(3,1),(0,3)]))) (.b (.b (.t [(2,5),(3,2),(0,4),(0,3),(0,1)]) (.t [(2,5),(2,3),(1,4),(2,1),(0,2)])) (.b (.t [(3,2),(5,3),(4,5),(0,4),(0,1)]) (.t [(2,3),(5,2),(4,5),(4,1),(0,4)])))) (.b (.b (.b (.t [(2,3),(1,5),(1,4),(0,2),(0,1)]) (.t [(3,2),(5,3),(4,5),(1,4),(0,1)])) (.b (.t [(4,5),(3,4),(3,2),(0,3),(0,1)]) (.t [(5,2),(4,5),(3,4),(3,1),(0,3)]))) (.b (.b (.t [(4,5),(1,4),(1,2),(0,3),(0,1)]) (.t [(5,4),(2,5),(1,2),(3,1),(0,3)])) (.t [(5,4),(2,5),(2,3),(1,2),(0,1)])))))))
def r1 := replaceR r0 4 8 4
def r2 := replaceR r1 1 3 1
def r3 := replaceR r1 1 3 3
def r4 := replaceR r3 1 5 1
def r5 := replaceR r3 1 5 5
def r6 := replaceR r0 4 8 8
end Astra.SCase
namespace Astra.CCase
def r0 : List R := [⟨1,fun i => match i with | 0 => (0,2) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,0) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨2,fun i => match i with | 0 => (2,2) | 1 => (2,2) | 2 => (3,2) | 3 => (3,2) | 4 => (2,3) | _ => (2,3)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (2,0) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,2) | 4 => (1,2) | _ => (1,2)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (2,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (0,2) | _ => (0,2)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (0,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,2)⟩]
def ts : Dict := (.b (.b (.b (.b (.b (.b (.b (.b (.t [(0,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(3,5),(2,3),(2,1),(0,4),(0,2)])) (.b (.t [(5,3),(4,5),(1,2),(0,4),(0,1)]) (.t [(4,5),(2,3),(2,1),(4,2),(0,4)]))) (.b (.b (.t [(1,2),(0,5),(0,4),(0,3),(0,1)]) (.t [(5,4),(3,2),(3,1),(0,5),(0,3)])) (.b (.t [(5,4),(5,3),(1,5),(1,2),(0,1)]) (.t [(3,2),(4,3),(4,1),(5,4),(0,5)])))) (.b (.b (.b (.t [(2,3),(1,4),(0,5),(0,2),(0,1)]) (.t [(3,5),(3,4),(2,3),(2,1),(0,2)])) (.b (.t [(5,4),(3,2),(1,3),(0,5),(0,1)]) (.t [(3,2),(5,3),(4,5),(4,1),(0,4)]))) (.b (.b (.t [(5,4),(3,5),(3,2),(0,3),(0,1)]) (.t [(3,2),(3,1),(5,3),(0,5),(0,4)])) (.t [(4,5),(3,4),(3,2),(1,3),(0,1)])))) (.b (.b (.b (.b (.t [(5,3),(0,5),(0,4),(0,2),(0,1)]) (.t [(5,4),(2,3),(2,1),(0,5),(0,2)])) (.b (.t [(3,2),(5,3),(4,5),(0,4),(0,1)]) (.t [(5,3),(2,1),(5,2),(4,5),(0,4)]))) (.b (.b (.t [(5,4),(3,2),(0,5),(0,3),(0,1)]) (.t [(1,3),(1,2),(5,1),(0,5),(0,4)])) (.t [(3,5),(4,3),(2,4),(1,2),(0,1)]))) (.b (.b (.b (.t [(4,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(3,2),(3,1),(0,5),(0,4),(0,3)])) (.b (.t [(2,5),(2,3),(1,4),(1,2),(0,1)]) (.t [(5,4),(5,3),(1,2),(5,1),(0,5)]))) (.b (.b (.t [(3,5),(1,3),(1,2),(0,4),(0,1)]) (.t [(2,5),(2,3),(1,2),(4,1),(0,4)])) (.t [(3,5),(2,1),(0,4),(0,3),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(3,5),(3,4),(0,3),(0,2),(0,1)]) (.t [(4,5),(4,3),(2,1),(0,4),(0,2)])) (.b (.t [(4,5),(2,3),(4,2),(0,4),(0,1)]) (.t [(2,1),(3,2),(5,3),(4,5),(0,4)]))) (.b (.b (.t [(3,5),(3,2),(0,4),(0,3),(0,1)]) (.t [(4,5),(3,4),(2,1),(3,2),(0,3)])) (.t [(5,4),(2,5),(2,3),(1,2),(0,1)]))) (.b (.b (.b (.t [(3,5),(2,3),(1,4),(0,2),(0,1)]) (.t [(4,5),(4,3),(2,4),(2,1),(0,2)])) (.b (.t [(3,5),(3,4),(1,3),(1,2),(0,1)]) (.t [(5,4),(1,2),(3,1),(5,3),(0,5)]))) (.b (.b (.t [(3,2),(1,3),(0,5),(0,4),(0,1)]) (.t [(4,5),(1,2),(3,1),(4,3),(0,4)])) (.t [(4,5),(3,2),(4,3),(1,4),(0,1)])))) (.b (.b (.b (.b (.t [(5,3),(2,5),(0,4),(0,2),(0,1)]) (.t [(2,5),(2,4),(2,3),(2,1),(0,2)])) (.b (.t [(2,3),(1,4),(1,2),(0,5),(0,1)]) (.t [(3,2),(3,1),(5,3),(4,5),(0,4)]))) (.b (.b (.t [(5,4),(3,5),(1,2),(0,3),(0,1)]) (.t [(2,3),(2,1),(4,2),(0,5),(0,4)])) (.t [(3,5),(3,2),(1,4),(1,3),(0,1)]))) (.b (.b (.b (.t [(5,4),(3,5),(2,3),(0,2),(0,1)]) (.t [(3,5),(2,1),(3,2),(0,4),(0,3)])) (.b (.t [(3,5),(4,3),(1,4),(1,2),(0,1)]) (.t [(5,4),(2,1),(3,2),(5,3),(0,5)]))) (.b (.b (.t [(4,5),(2,3),(1,2),(0,4),(0,1)]) (.t [(4,5),(4,3),(1,2),(4,1),(0,4)])) (.t [(5,4),(3,5),(2,1),(0,3),(0,2)])))))) (.b (.b (.b (.b (.b (.b (.t [(4,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(5,3),(2,5),(2,1),(0,4),(0,2)])) (.b (.t [(4,5),(3,2),(1,3),(0,4),(0,1)]) (.t [(3,5),(2,1),(3,2),(4,3),(0,4)]))) (.b (.b (.t [(3,5),(1,2),(0,4),(0,3),(0,1)]) (.t [(3,5),(1,4),(2,1),(3,2),(0,3)])) (.t [(3,5),(2,4),(2,3),(1,2),(0,1)]))) (.b (.b (.b (.t [(5,4),(5,3),(0,5),(0,2),(0,1)]) (.t [(5,4),(3,5),(2,3),(2,1),(0,2)])) (.b (.t [(1,5),(1,4),(1,3),(1,2),(0,1)]) (.t [(1,3),(1,2),(4,1),(5,4),(0,5)]))) (.b (.b (.t [(2,3),(1,2),(0,5),(0,4),(0,1)]) (.t [(4,5),(1,3),(1,2),(4,1),(0,4)])) (.t [(4,5),(2,3),(4,2),(1,4),(0,1)])))) (.b (.b (.b (.b (.t [(3,5),(2,3),(0,4),(0,2),(0,1)]) (.t [(3,5),(2,3),(1,4),(2,1),(0,2)])) (.b (.t [(1,4),(1,3),(1,2),(0,5),(0,1)]) (.t [(4,5),(3,2),(1,3),(4,1),(0,4)]))) (.b (.b (.t [(3,5),(3,4),(1,2),(0,3),(0,1)]) (.t [(5,3),(1,2),(4,1),(0,5),(0,4)])) (.t [(5,3),(4,5),(2,4),(1,2),(0,1)]))) (.b (.b (.b (.t [(3,5),(3,4),(2,3),(0,2),(0,1)]) (.t [(4,5),(1,2),(3,1),(0,4),(0,3)])) (.b (.t [(4,5),(2,3),(1,4),(1,2),(0,1)]) (.t [(3,4),(2,1),(3,2),(5,3),(0,5)]))) (.b (.b (.t [(2,5),(2,3),(1,2),(0,4),(0,1)]) (.t [(4,5),(2,3),(1,2),(4,1),(0,4)])) (.t [(3,5),(3,4),(2,1),(0,3),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(5,4),(3,5),(0,3),(0,2),(0,1)]) (.t [(2,3),(1,4),(2,1),(0,5),(0,2)])) (.b (.t [(3,5),(3,2),(4,3),(0,4),(0,1)]) (.t [(4,5),(4,3),(2,1),(4,2),(0,4)]))) (.b (.b (.t [(1,4),(1,2),(0,5),(0,3),(0,1)]) (.t [(4,5),(3,4),(3,2),(3,1),(0,3)])) (.t [(4,5),(3,4),(2,3),(1,2),(0,1)]))) (.b (.b (.b (.t [(2,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(5,4),(5,3),(2,5),(2,1),(0,2)])) (.b (.t [(5,4),(3,5),(1,3),(1,2),(0,1)]) (.t [(2,3),(1,2),(4,1),(5,4),(0,5)]))) (.b (.b (.t [(3,2),(5,3),(0,5),(0,4),(0,1)]) (.t [(2,3),(1,5),(1,2),(4,1),(0,4)])) (.t [(5,4),(3,2),(5,3),(1,5),(0,1)])))) (.b (.b (.b (.b (.t [(4,5),(4,3),(0,4),(0,2),(0,1)]) (.t [(4,5),(2,4),(2,3),(2,1),(0,2)])) (.b (.t [(5,4),(2,3),(1,2),(0,5),(0,1)]) (.t [(3,5),(3,2),(4,3),(4,1),(0,4)]))) (.b (.b (.t [(3,5),(3,4),(3,2),(0,3),(0,1)]) (.t [(2,1),(3,2),(5,3),(0,5),(0,4)])) (.t [(5,4),(3,2),(1,5),(1,3),(0,1)]))) (.b (.b (.b (.t [(5,3),(4,5),(2,4),(0,2),(0,1)]) (.t [(4,5),(3,2),(3,1),(0,4),(0,3)])) (.b (.t [(5,3),(4,5),(1,4),(1,2),(0,1)]) (.t [(5,4),(5,3),(2,1),(5,2),(0,5)]))) (.b (.b (.t [(3,5),(4,3),(1,2),(0,4),(0,1)]) (.t [(2,3),(1,2),(5,1),(4,5),(0,4)])) (.t [(5,3),(2,1),(0,5),(0,4),(0,2)]))))))) (.b (.b (.b (.b (.b (.b (.b (.t [(3,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(4,5),(2,3),(2,1),(0,4),(0,2)])) (.b (.t [(3,5),(3,2),(1,3),(0,4),(0,1)]) (.t [(2,3),(2,1),(5,2),(4,5),(0,4)]))) (.b (.b (.t [(3,2),(0,5),(0,4),(0,3),(0,1)]) (.t [(3,5),(3,4),(1,2),(3,1),(0,3)])) (.b (.t [(2,5),(2,4),(2,3),(1,2),(0,1)]) (.t [(4,1),(5,4),(3,2),(5,3),(0,5)])))) (.b (.b (.b (.t [(5,4),(2,3),(0,5),(0,2),(0,1)]) (.t [(4,5),(3,4),(2,3),(2,1),(0,2)])) (.b (.t [(5,4),(3,2),(5,3),(0,5),(0,1)]) (.t [(5,3),(4,5),(4,2),(4,1),(0,4)]))) (.b (.b (.t [(1,3),(1,2),(0,5),(0,4),(0,1)]) (.t [(3,5),(1,3),(1,2),(4,1),(0,4)])) (.t [(5,4),(3,5),(3,2),(1,3),(0,1)])))) (.b (.b (.b (.b (.t [(2,5),(2,3),(0,4),(0,2),(0,1)]) (.t [(5,4),(5,3),(2,1),(0,5),(0,2)])) (.b (.t [(5,3),(5,2),(4,5),(0,4),(0,1)]) (.t [(3,5),(3,2),(1,3),(4,1),(0,4)]))) (.b (.b (.t [(3,5),(1,4),(1,2),(0,3),(0,1)]) (.t [(1,2),(3,1),(5,3),(0,5),(0,4)])) (.t [(4,5),(4,3),(2,4),(1,2),(0,1)]))) (.b (.b (.b (.t [(5,4),(2,5),(2,3),(0,2),(0,1)]) (.t [(3,5),(1,2),(3,1),(0,4),(0,3)])) (.b (.t [(3,5),(2,3),(1,4),(1,2),(0,1)]) (.t [(2,3),(2,1),(4,2),(5,4),(0,5)]))) (.b (.b (.t [(4,5),(1,3),(1,2),(0,4),(0,1)]) (.t [(3,5),(2,3),(1,2),(4,1),(0,4)])) (.t [(4,5),(2,1),(0,4),(0,3),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(4,5),(3,4),(0,3),(0,2),(0,1)]) (.t [(5,3),(4,5),(2,1),(0,4),(0,2)])) (.b (.t [(2,3),(5,2),(4,5),(0,4),(0,1)]) (.t [(3,5),(4,3),(2,1),(4,2),(0,4)]))) (.b (.b (.t [(4,5),(3,2),(0,4),(0,3),(0,1)]) (.t [(5,4),(3,5),(2,1),(3,2),(0,3)])) (.t [(3,5),(3,4),(2,3),(1,2),(0,1)]))) (.b (.b (.b (.t [(5,3),(2,5),(1,4),(0,2),(0,1)]) (.t [(5,3),(4,5),(2,4),(2,1),(0,2)])) (.b (.t [(4,5),(3,4),(1,3),(1,2),(0,1)]) (.t [(1,4),(2,1),(3,2),(5,3),(0,5)]))) (.b (.b (.t [(2,3),(5,2),(0,5),(0,4),(0,1)]) (.t [(1,2),(3,1),(5,3),(4,5),(0,4)])) (.t [(3,2),(5,3),(4,5),(1,4),(0,1)])))) (.b (.b (.b (.b (.t [(3,5),(4,3),(0,4),(0,2),(0,1)]) (.t [(3,5),(2,4),(2,3),(2,1),(0,2)])) (.b (.t [(5,3),(1,4),(1,2),(0,5),(0,1)]) (.t [(4,5),(2,3),(4,2),(4,1),(0,4)]))) (.b (.b (.t [(3,5),(3,2),(1,4),(0,3),(0,1)]) (.t [(2,3),(2,1),(5,2),(0,5),(0,4)])) (.t [(4,5),(3,2),(1,4),(1,3),(0,1)]))) (.b (.b (.b (.t [(4,5),(4,3),(2,4),(0,2),(0,1)]) (.t [(4,5),(2,1),(3,2),(0,4),(0,3)])) (.b (.t [(4,5),(4,3),(1,4),(1,2),(0,1)]) (.t [(2,1),(4,2),(5,4),(5,3),(0,5)]))) (.b (.b (.t [(5,3),(2,5),(1,2),(0,4),(0,1)]) (.t [(5,3),(4,5),(1,2),(4,1),(0,4)])) (.t [(2,3),(2,1),(0,5),(0,4),(0,2)])))))) (.b (.b (.b (.b (.b (.b (.t [(5,4),(0,5),(0,3),(0,2),(0,1)]) (.t [(3,5),(4,3),(2,1),(0,4),(0,2)])) (.b (.t [(3,2),(5,3),(1,5),(0,4),(0,1)]) (.t [(4,5),(2,1),(3,2),(4,3),(0,4)]))) (.b (.b (.t [(4,5),(1,2),(0,4),(0,3),(0,1)]) (.t [(3,5),(3,4),(2,1),(3,2),(0,3)])) (.t [(4,5),(2,4),(2,3),(1,2),(0,1)]))) (.b (.b (.b (.t [(2,5),(2,3),(1,4),(0,2),(0,1)]) (.t [(5,3),(2,5),(2,4),(2,1),(0,2)])) (.b (.t [(4,5),(1,4),(1,3),(1,2),(0,1)]) (.t [(1,2),(3,1),(4,3),(5,4),(0,5)]))) (.b (.b (.t [(5,3),(1,2),(0,5),(0,4),(0,1)]) (.t [(3,5),(1,2),(3,1),(4,3),(0,4)])) (.t [(3,5),(3,2),(4,3),(1,4),(0,1)])))) (.b (.b (.b (.b (.t [(4,5),(2,3),(0,4),(0,2),(0,1)]) (.t [(4,5),(2,3),(1,4),(2,1),(0,2)])) (.b (.t [(5,4),(1,3),(1,2),(0,5),(0,1)]) (.t [(4,5),(3,2),(3,1),(4,3),(0,4)]))) (.b (.b (.t [(4,5),(3,4),(1,2),(0,3),(0,1)]) (.t [(5,3),(1,2),(5,1),(0,5),(0,4)])) (.t [(5,4),(5,3),(2,5),(1,2),(0,1)]))) (.b (.b (.b (.t [(4,5),(3,4),(2,3),(0,2),(0,1)]) (.t [(3,5),(1,2),(4,1),(0,4),(0,3)])) (.b (.t [(5,3),(2,5),(1,4),(1,2),(0,1)]) (.t [(2,1),(3,2),(4,3),(5,4),(0,5)]))) (.b (.b (.t [(3,5),(2,3),(1,2),(0,4),(0,1)]) (.t [(3,5),(4,3),(1,2),(4,1),(0,4)])) (.t [(4,5),(3,4),(2,1),(0,3),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(2,3),(0,5),(0,4),(0,2),(0,1)]) (.t [(2,4),(2,3),(2,1),(0,5),(0,2)])) (.b (.t [(4,5),(3,2),(4,3),(0,4),(0,1)]) (.t [(5,3),(4,5),(2,1),(4,2),(0,4)]))) (.b (.b (.t [(5,4),(1,2),(0,5),(0,3),(0,1)]) (.t [(5,4),(3,5),(3,2),(3,1),(0,3)])) (.t [(5,4),(3,5),(2,3),(1,2),(0,1)]))) (.b (.b (.b (.t [(3,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(2,1),(3,2),(0,5),(0,4),(0,3)])) (.b (.t [(2,3),(1,5),(1,4),(1,2),(0,1)]) (.t [(1,2),(4,1),(5,4),(5,3),(0,5)]))) (.b (.b (.t [(1,5),(1,3),(1,2),(0,4),(0,1)]) (.t [(5,3),(1,5),(1,2),(4,1),(0,4)])) (.t [(2,1),(0,5),(0,4),(0,3),(0,2)])))) (.b (.b (.b (.b (.t [(5,3),(4,5),(0,4),(0,2),(0,1)]) (.t [(5,4),(2,5),(2,3),(2,1),(0,2)])) (.b (.t [(5,4),(5,3),(1,2),(0,5),(0,1)]) (.t [(4,5),(3,2),(4,3),(4,1),(0,4)]))) (.b (.b (.t [(4,5),(3,4),(3,2),(0,3),(0,1)]) (.t [(5,3),(2,1),(5,2),(0,5),(0,4)])) (.t [(3,5),(3,4),(3,2),(1,3),(0,1)]))) (.b (.b (.b (.t [(5,4),(5,3),(2,5),(0,2),(0,1)]) (.t [(5,4),(2,1),(3,2),(0,5),(0,3)])) (.b (.t [(5,4),(2,3),(1,5),(1,2),(0,1)]) (.t [(5,4),(3,2),(3,1),(5,3),(0,5)]))) (.b (.b (.t [(4,5),(4,3),(1,2),(0,4),(0,1)]) (.t [(3,5),(2,3),(2,1),(4,2),(0,4)])) (.t [(2,5),(2,3),(2,1),(0,4),(0,2)]))))))))
def r1 := replaceR r0 5 8 5
def r2 := replaceR r1 3 5 3
def r3 := replaceR r2 1 3 1
def r4 := replaceR r2 1 3 3
def r5 := replaceR r4 4 5 4
def r6 := replaceR r4 4 5 5
def r7 := replaceR r6 0 1 0
def r8 := replaceR r6 0 1 1
def r9 := replaceR r8 6 7 6
def r10 := replaceR r8 6 7 7
def r11 := replaceR r1 3 5 5
def r12 := replaceR r11 0 4 0
def r13 := replaceR r12 0 1 0
def r14 := replaceR r13 2 5 2
def r15 := replaceR r13 2 5 5
def r16 := replaceR r15 6 7 6
def r17 := replaceR r16 2 8 2
def r18 := replaceR r17 2 7 2
def r19 := replaceR r17 2 7 7
def r20 := replaceR r16 2 8 8
def r21 := replaceR r15 6 7 7
def r22 := replaceR r12 0 1 1
def r23 := replaceR r11 0 4 4
def r24 := replaceR r23 1 5 1
def r25 := replaceR r23 1 5 5
def r26 := replaceR r0 5 8 8
def r27 := replaceR r26 0 6 0
def r28 := replaceR r27 2 7 2
def r29 := replaceR r28 7 8 7
def r30 := replaceR r28 7 8 8
def r31 := replaceR r27 2 7 7
def r32 := replaceR r31 4 5 4
def r33 := replaceR r31 4 5 5
def r34 := replaceR r26 0 6 6
def r35 := replaceR r34 1 3 1
def r36 := replaceR r34 1 3 3
def r37 := replaceR r36 3 8 3
def r38 := replaceR r37 4 5 4
def r39 := replaceR r37 4 5 5
def r40 := replaceR r36 3 8 8
end Astra.CCase
namespace Astra.ZCase
def r0 : List R := [⟨1,fun i => match i with | 0 => (0,2) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,0) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨2,fun i => match i with | 0 => (2,2) | 1 => (2,2) | 2 => (3,2) | 3 => (3,2) | 4 => (4,2) | _ => (4,2)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (2,0) | 3 => (1,1) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,2) | 4 => (1,2) | _ => (1,2)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (0,2) | 4 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (2,1) | _ => (2,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,2) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | 3 => (1,1) | 4 => (1,1) | _ => (2,0)⟩]
def ts : Dict := (.b (.b (.b (.b (.b (.b (.b (.b (.t [(0,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(2,5),(2,4),(1,2),(3,1),(0,3)])) (.t [(5,4),(5,3),(1,2),(0,5),(0,1)])) (.b (.t [(3,4),(1,2),(0,5),(0,3),(0,1)]) (.t [(5,2),(3,5),(3,4),(1,3),(0,1)]))) (.b (.b (.b (.t [(5,4),(5,3),(0,5),(0,2),(0,1)]) (.t [(5,4),(2,1),(5,2),(3,5),(0,3)])) (.t [(3,5),(3,4),(2,3),(1,2),(0,1)])) (.b (.t [(2,5),(2,4),(3,2),(0,3),(0,1)]) (.t [(4,5),(4,3),(2,1),(0,4),(0,2)])))) (.b (.b (.b (.b (.t [(5,4),(2,5),(0,3),(0,2),(0,1)]) (.t [(4,5),(2,4),(2,1),(3,2),(0,3)])) (.t [(4,5),(3,4),(1,3),(1,2),(0,1)])) (.b (.t [(5,4),(1,5),(1,2),(0,3),(0,1)]) (.t [(2,4),(1,5),(2,1),(0,3),(0,2)]))) (.b (.b (.b (.t [(4,3),(2,5),(2,4),(0,2),(0,1)]) (.t [(5,4),(5,2),(3,5),(3,1),(0,3)])) (.t [(2,5),(2,4),(3,2),(1,3),(0,1)])) (.b (.t [(5,2),(3,5),(3,4),(0,3),(0,1)]) (.t [(4,5),(3,4),(2,3),(2,1),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(5,4),(0,5),(0,3),(0,2),(0,1)]) (.t [(3,5),(3,4),(1,2),(3,1),(0,3)])) (.t [(5,4),(1,5),(1,3),(1,2),(0,1)])) (.b (.t [(1,5),(1,4),(1,2),(0,3),(0,1)]) (.t [(2,5),(2,1),(0,4),(0,3),(0,2)]))) (.b (.b (.b (.t [(5,4),(2,5),(2,3),(0,2),(0,1)]) (.t [(3,5),(3,4),(3,2),(3,1),(0,3)])) (.t [(4,5),(4,3),(2,4),(1,2),(0,1)])) (.b (.t [(3,5),(3,4),(3,2),(0,3),(0,1)]) (.t [(4,5),(2,4),(2,3),(2,1),(0,2)])))) (.b (.b (.b (.b (.t [(4,3),(0,5),(0,4),(0,2),(0,1)]) (.t [(4,5),(3,4),(2,1),(3,2),(0,3)])) (.t [(2,5),(2,4),(2,3),(1,2),(0,1)])) (.b (.t [(5,4),(2,5),(1,2),(0,3),(0,1)]) (.t [(5,4),(2,5),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(5,4),(5,3),(2,5),(0,2),(0,1)]) (.t [(3,5),(3,4),(3,2),(1,3),(0,1)])) (.b (.t [(4,3),(2,5),(1,2),(0,4),(0,1)]) (.t [(4,3),(5,4),(2,5),(2,1),(0,2)])))))) (.b (.b (.b (.b (.b (.b (.t [(4,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(3,4),(2,5),(1,2),(3,1),(0,3)])) (.t [(2,5),(1,4),(1,3),(1,2),(0,1)])) (.b (.t [(3,4),(5,2),(0,5),(0,3),(0,1)]) (.t [(5,4),(5,2),(3,5),(1,3),(0,1)]))) (.b (.b (.b (.t [(4,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(3,4),(2,5),(3,2),(3,1),(0,3)])) (.t [(5,4),(3,5),(2,3),(1,2),(0,1)])) (.b (.t [(3,4),(2,5),(3,2),(0,3),(0,1)]) (.t [(5,4),(5,3),(2,1),(0,5),(0,2)])))) (.b (.b (.b (.b (.t [(4,5),(3,4),(0,3),(0,2),(0,1)]) (.t [(5,4),(2,5),(2,1),(3,2),(0,3)])) (.t [(3,4),(5,3),(1,5),(1,2),(0,1)])) (.b (.t [(4,5),(2,4),(1,2),(0,3),(0,1)]) (.t [(4,5),(2,4),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(3,4),(5,3),(2,5),(0,2),(0,1)]) (.t [(3,4),(2,5),(3,2),(1,3),(0,1)])) (.b (.t [(5,4),(5,2),(3,5),(0,3),(0,1)]) (.t [(4,3),(2,5),(2,4),(2,1),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(4,5),(2,4),(0,3),(0,2),(0,1)]) (.t [(5,4),(3,5),(1,2),(3,1),(0,3)])) (.t [(5,4),(2,5),(1,3),(1,2),(0,1)])) (.b (.t [(4,5),(1,4),(1,2),(0,3),(0,1)]) (.t [(3,4),(2,1),(0,5),(0,3),(0,2)]))) (.b (.b (.b (.t [(4,5),(3,4),(2,3),(0,2),(0,1)]) (.t [(5,4),(3,5),(3,2),(3,1),(0,3)])) (.t [(4,3),(5,4),(2,5),(1,2),(0,1)])) (.b (.t [(5,4),(3,5),(3,2),(0,3),(0,1)]) (.t [(5,4),(2,5),(2,3),(2,1),(0,2)])))) (.b (.b (.b (.b (.t [(4,5),(4,3),(0,4),(0,2),(0,1)]) (.t [(4,5),(2,1),(4,2),(3,4),(0,3)])) (.t [(3,4),(2,5),(2,3),(1,2),(0,1)])) (.b (.t [(4,5),(3,4),(1,2),(0,3),(0,1)]) (.t [(4,5),(3,4),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(2,5),(1,2),(0,4),(0,3),(0,1)]) (.t [(5,4),(3,5),(3,2),(1,3),(0,1)])) (.b (.t [(3,4),(5,3),(1,2),(0,5),(0,1)]) (.t [(3,4),(2,1),(5,2),(0,5),(0,3)]))))))) (.b (.b (.b (.b (.b (.b (.b (.t [(2,5),(0,4),(0,3),(0,2),(0,1)]) (.t [(4,5),(2,4),(1,2),(3,1),(0,3)])) (.t [(1,5),(1,4),(1,3),(1,2),(0,1)])) (.b (.t [(5,4),(1,2),(0,5),(0,3),(0,1)]) (.t [(5,2),(4,5),(3,4),(1,3),(0,1)]))) (.b (.b (.b (.t [(2,5),(2,4),(2,3),(0,2),(0,1)]) (.t [(2,5),(2,4),(3,2),(3,1),(0,3)])) (.t [(4,5),(3,4),(2,3),(1,2),(0,1)])) (.b (.t [(4,5),(2,4),(3,2),(0,3),(0,1)]) (.t [(4,3),(5,4),(2,1),(0,5),(0,2)])))) (.b (.b (.b (.b (.t [(3,5),(3,4),(0,3),(0,2),(0,1)]) (.t [(3,4),(2,5),(2,1),(3,2),(0,3)])) (.t [(5,4),(3,5),(1,3),(1,2),(0,1)])) (.b (.t [(2,5),(2,4),(1,2),(0,3),(0,1)]) (.t [(2,5),(2,4),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(4,5),(4,3),(2,4),(0,2),(0,1)]) (.t [(4,5),(2,4),(3,2),(1,3),(0,1)])) (.b (.t [(5,2),(4,5),(3,4),(0,3),(0,1)]) (.t [(5,4),(3,5),(2,3),(2,1),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(2,5),(2,4),(0,3),(0,2),(0,1)]) (.t [(4,5),(3,4),(1,2),(3,1),(0,3)])) (.t [(3,4),(2,5),(1,3),(1,2),(0,1)])) (.b (.t [(2,5),(1,4),(1,2),(0,3),(0,1)]) (.t [(4,5),(2,1),(0,4),(0,3),(0,2)]))) (.b (.b (.b (.t [(3,5),(3,4),(2,3),(0,2),(0,1)]) (.t [(4,5),(3,4),(3,2),(3,1),(0,3)])) (.t [(3,4),(5,3),(2,5),(1,2),(0,1)])) (.b (.t [(4,5),(3,4),(3,2),(0,3),(0,1)]) (.t [(3,4),(2,5),(2,3),(2,1),(0,2)])))) (.b (.b (.b (.b (.t [(4,3),(2,5),(0,4),(0,2),(0,1)]) (.t [(5,4),(3,5),(2,1),(3,2),(0,3)])) (.t [(4,5),(2,4),(2,3),(1,2),(0,1)])) (.b (.t [(3,5),(3,4),(1,2),(0,3),(0,1)]) (.t [(3,5),(3,4),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(1,5),(1,2),(0,4),(0,3),(0,1)]) (.t [(4,5),(3,4),(3,2),(1,3),(0,1)])) (.b (.t [(4,5),(4,3),(1,2),(0,4),(0,1)]) (.t [(5,4),(5,3),(2,5),(2,1),(0,2)])))))) (.b (.b (.b (.b (.b (.b (.t [(3,4),(0,5),(0,3),(0,2),(0,1)]) (.t [(5,4),(2,5),(1,2),(3,1),(0,3)])) (.t [(4,5),(1,4),(1,3),(1,2),(0,1)])) (.b (.t [(5,4),(5,2),(0,5),(0,3),(0,1)]) (.t [(4,3),(5,4),(5,2),(1,5),(0,1)]))) (.b (.b (.b (.t [(3,4),(2,5),(2,3),(0,2),(0,1)]) (.t [(5,4),(2,5),(3,2),(3,1),(0,3)])) (.t [(4,3),(2,5),(2,4),(1,2),(0,1)])) (.b (.t [(5,4),(2,5),(3,2),(0,3),(0,1)]) (.t [(2,5),(2,4),(2,3),(2,1),(0,2)])))) (.b (.b (.b (.b (.t [(5,4),(3,5),(0,3),(0,2),(0,1)]) (.t [(3,5),(3,4),(2,1),(3,2),(0,3)])) (.t [(4,3),(5,4),(1,5),(1,2),(0,1)])) (.b (.t [(3,4),(2,5),(1,2),(0,3),(0,1)]) (.t [(3,4),(2,5),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(4,3),(5,4),(2,5),(0,2),(0,1)]) (.t [(5,4),(2,5),(3,2),(1,3),(0,1)])) (.b (.t [(2,5),(1,3),(1,2),(0,4),(0,1)]) (.t [(3,4),(5,3),(2,5),(2,1),(0,2)]))))) (.b (.b (.b (.b (.b (.t [(3,4),(2,5),(0,3),(0,2),(0,1)]) (.t [(2,5),(2,4),(2,1),(3,2),(0,3)])) (.t [(3,5),(3,4),(1,3),(1,2),(0,1)])) (.b (.t [(3,4),(1,5),(1,2),(0,3),(0,1)]) (.t [(5,4),(2,1),(0,5),(0,3),(0,2)]))) (.b (.b (.b (.t [(5,4),(3,5),(2,3),(0,2),(0,1)]) (.t [(5,2),(4,5),(3,4),(3,1),(0,3)])) (.t [(5,4),(5,3),(2,5),(1,2),(0,1)])) (.b (.t [(4,5),(4,2),(3,4),(0,3),(0,1)]) (.t [(3,5),(3,4),(2,3),(2,1),(0,2)])))) (.b (.b (.b (.b (.t [(4,3),(5,4),(0,5),(0,2),(0,1)]) (.t [(2,1),(5,2),(4,5),(3,4),(0,3)])) (.t [(5,4),(2,5),(2,3),(1,2),(0,1)])) (.b (.t [(5,4),(3,5),(1,2),(0,3),(0,1)]) (.t [(5,4),(3,5),(2,1),(0,3),(0,2)]))) (.b (.b (.t [(4,5),(1,2),(0,4),(0,3),(0,1)]) (.t [(4,5),(4,2),(3,4),(1,3),(0,1)])) (.b (.t [(4,3),(5,4),(1,2),(0,5),(0,1)]) (.t [(5,4),(1,5),(1,2),(3,1),(0,3)]))))))))
def r1 := replaceR r0 1 3 1
def r2 := replaceR r1 0 5 0
def r3 := replaceR r2 7 8 7
def r4 := replaceR r2 7 8 8
def r5 := replaceR r4 2 5 2
def r6 := replaceR r4 2 5 5
def r7 := replaceR r6 5 8 5
def r8 := replaceR r7 2 8 2
def r9 := replaceR r7 2 8 8
def r10 := replaceR r9 0 2 0
def r11 := replaceR r9 0 2 2
def r12 := replaceR r6 5 8 8
def r13 := replaceR r1 0 5 5
def r14 := replaceR r13 5 7 5
def r15 := replaceR r14 6 7 6
def r16 := replaceR r15 2 5 2
def r17 := replaceR r15 2 5 5
def r18 := replaceR r17 0 1 0
def r19 := replaceR r18 3 4 3
def r20 := replaceR r18 3 4 4
def r21 := replaceR r17 0 1 1
def r22 := replaceR r14 6 7 7
def r23 := replaceR r13 5 7 7
def r24 := replaceR r0 1 3 3
def r25 := replaceR r24 0 5 0
def r26 := replaceR r25 7 8 7
def r27 := replaceR r26 5 7 5
def r28 := replaceR r26 5 7 7
def r29 := replaceR r25 7 8 8
def r30 := replaceR r29 4 5 4
def r31 := replaceR r29 4 5 5
def r32 := replaceR r31 5 8 5
def r33 := replaceR r32 2 8 2
def r34 := replaceR r32 2 8 8
def r35 := replaceR r31 5 8 8
def r36 := replaceR r24 0 5 5
def r37 := replaceR r36 5 7 5
def r38 := replaceR r37 6 7 6
def r39 := replaceR r38 2 5 2
def r40 := replaceR r38 2 5 5
def r41 := replaceR r40 1 2 1
def r42 := replaceR r41 3 4 3
def r43 := replaceR r42 0 1 0
def r44 := replaceR r42 0 1 1
def r45 := replaceR r41 3 4 4
def r46 := replaceR r40 1 2 2
def r47 := replaceR r46 3 4 3
def r48 := replaceR r47 0 2 0
def r49 := replaceR r48 1 5 1
def r50 := replaceR r49 2 5 2
def r51 := replaceR r49 2 5 5
def r52 := replaceR r48 1 5 5
def r53 := replaceR r47 0 2 2
def r54 := replaceR r46 3 4 4
def r55 := replaceR r37 6 7 7
def r56 := replaceR r36 5 7 7
end Astra.ZCase
namespace Astra.FCase
set_option maxRecDepth 10000 in
theorem hd : valid [0,1,2,3,4] ts = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p0 : Done [0,1,2,3,4] r0 :=
  (checked hd (n := 14) (u := 0x3ceadd896c3a3087dabad24087f457290a45be4b041b94e4af56e6fc98bdd6debc190225c5a83e5b7dd352a833da92bbb52fd7de29d3e4b9015b93d3a50b854b3d9cd18008009cee08e2249c36ad69f36baff5a317c29f3f493a0c94c86909b0eecc5e12deb392a10eb97093108c65e13cd313e6596b7fa256cd9799c0c0bd3541c19cd0b224f0cb9110b2b385f182e4b78d0372d895d3fb351079cd5f2d8f5ea2bbb7d9e5c9ac3df748c033a50f2e8d04e9a2d1177cd2f0e63c62a30afe503b9d43f51f953c2dc9b8737d7408ef0675cecb1699994b6785c0fcd11fa72581f133d40b48a4c31c936bb453589fdc1e63211923acb12aa2d4f6fe6cbd80bae1b16777b7626cd4d05a12733c1d2961dfe4ec3cc1a7a235de50db616a13d46ef7f54b2a359b5934d992b0ca5acdbbd234cf7e9aacc85bb55866c941c64ef216ae231cf562f8e587841a7c3a166b156a6332b519cc800f6652daa3419b9faaaa219ad6569c9cbe6c137d922dae85a46de0bac87a70712517fd90cda3e4b78110b305f7706b7a39d4a70e6c647e844e9a22f9340279f5bb8a8385a5b8b3dad57ab264b4f94b36ad0e3ff2841d4d66bf9d99d6657337232789e19e871929da228ea8fc77420c5a808044cfca6747c5f2dda96a11cafd846f6baae6631acf0ddda6b10f9834ca2cfc74f89e2f48d2009a9ef53fc72c7602f2423516ad6ec845f30e6be842e88ba17acc2b3bfd5bfbdff2ee2f5240ada5791cff194970c98fee9bad5b7b8ca6e9eef1a1fe5fb38a76d5e07ace2d358b057770eeed43d694e1c2b3d53e5c0cbc46fb6b48f1f1bb093c2f2640dfc3346462fe00a27eb354ced43a4cf4e751c4af3042ea1c03d2f026fee739df9a253aed478172f5c4716d8a99e0c0d6cdd082e0cfe3cf8ef57a97848ce1b4ef4ba83eb3447fbd0bd7fcae73d23248324867eb80f3edffa386e26ae992b36c837177f58fea961c986be0ba411e1f5041f279b5d516df82fb9422b02420074ea792dbe7f326a927a39feec520668c8bbfb358a7134236a00a7bf9069b0677fee273cafca2998b156d09341da7627b2b032e0a87c0437837c87eea125dab495b43a85754e846579baa044649551257f43e62ababf1de21ab6031fbaa7d02164dec84ed011b8f08b4c99d7d52849645a308cde6dca83dc0ba166405f67c704e6fd17fe3156c71e0056dce2664647b57b8bc328ebb2d376071b5e72e93c7f814d130a731ac794336a8ff2a06d812b840f8ed71bf0c8206e6d79aae5ab1d9921dc8208112179d67e3ab588078c291c66bc6c9b21ca664950562c858095e289025a0514b11d600bea4970a5e89351ca1471b9ebb579d7dfc4a3f82b03af264970730b3c0a722cf49efa2f9424d5774b9cde24f2ac6f75a3b54155d81931f5ad1b5797a109aedacbe048ede3a879d2c9c1c3495a352346d36fafd9483abd29759f8032d9cb8c6fb60874c049510862b059eff9c7b36916e2573eab53b9c870e2f0b305fd48a046338822dc93761032fa831d56eb887cdad22a7792de9a752ca62f26dc370cea2bcfbfe31ee20a6630eee699e7061de3ba74cbe6e7f06ca4ff9a13adc7a526615344ff9f1a3266103cdd3b39bde15bbb55c7463419c9058e5665b737cf4ea258ebe87a371c72563903ed6d642ce400b47a4a78b8536ef72253daba0af04ca74439c2495c1bc0443a4b867e97298dfaefad230bb125e1df37cc46ce6cb2139bf534d50f6739e5a12b995ea20b62c18db9ddfd4a7f07864bcae51e3a3cdaf212b0b0c4e9bcae2e1d7692404f680985cb963d499671e9e527194d69018311a3b682828ffd2da49661c5a029ba99f3aa34bbf2b472d70e2601b7ab70f9b93dfe7dfebf20ba3c3746873255a1b707668045e7cd18cfa24b46bf8e0fc66317e2fed605e3be4c36aa06bf8e7ee53e4191e9615abd757b0aecd6541b231ffbbbccc0deb5b85d75e6c26a2a391d14f57a409aecee2e4c1585121a7b16d2ed5ab30c1ba875afe3639ff2f17c774f05087e9aef63f21bf5587ea67ab3c94bbc8f32291f4b923edb76e9343057b284f8f24b4f355fcb31c106e0682e78c8384547d4ff5162cf3dd770e4110d4f210a94fe87c9c5170461e67f13299596d548c171a087e8a678fe2e2d5e3413263dab8c2658a4d4ebf18a71b0766a92451289d7dcdfad4e91b578849a7f35f808a84b83446274fafeebe67cdd75d8f6272d88142385942097b31363bd360efdc6fd49ce1c1cf1822adc6c72c0148cafcf48a0ee73914288b961338d1b043adc24fcefc624668c059fcf63a5591105e2fb1f6721beb22cb866d697de3d196ae3f8b50db841a29bef8c65b05ef9166ae3733747d9bd62791418032a345d064be3c2b805b1fb6d20e74f3a4d09a937042371d59e84be28fe0785817f44a0a87be527a8acb0e2b0062b9a6a1a32abc7cb0a28a7bd7d673445a017f4414f46734362b33cd67c6432d799160877a53df51f9e462f776d4ca7cf718d6b374d50bee46317f1850e300d5e02d1a1da89e17f1c26f5) (rs := r0) (by decide +kernel)).2
end Astra.FCase
namespace Astra.SCase
set_option maxRecDepth 10000 in
theorem hd : valid [0,1,2,3,4,5] ts = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p0 : Done [0,1,2,3,4,5] r0 :=
  (division (rs := r0) (l := [0,1,2,3,4,5]) 4 8 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r1) (l := [0,1,2,3,4,5]) 1 3 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 16) (u := 0x2fe29991b4aa0123b1d0d63016d6f646abf7934e1146c233ebce0b8c9acce8d4975cb95098e168474dc5f02ac09884da9856f78b5eb05d7522d50d4adabcc238374c2ee64324aaa1f74b6c1eed1e84e444306150e2f2429cb56ce2e5ebfe28fa56e6335b81579c2d67bc68a9101fd8f121d8fc61a5f65f796953d5e71ed75863d9d84c2d78d138cbe1664d95b8805efc967c03b791d857a38dd86205f2da91a5df596c6ee9e648b5ce9f658d48e7b437abbb16ca77014103bcf5c7ed9c47e1db59c6fb814509c62e1e527c08bac9c3f11593d73bf9a540739c8b81ef13bd2207cf29340c11b1637ebd95664e894f8cffa88ae48c6f4d2a7bf6c6b9c010d98ab8e055f14201083702a898d85ce54c3c3e402b0a308a0eeeb794833c5b310e3ccf82ae222caff75e1e4be640b48bf47fa91307de0995d4f7473facc0c1b736acb8220c711d80d822ea9901b0297ff45c12b69a320ee734ade48b46ee1aaa35bef5659e0c63b1ae9801766fa0902947813e2659368fc999ba54722eb55aa6e3cd33aedbf284f627261b3cc6a026bb951bb02697ee20120eed1bd0515af03387bbf40bf6e7ded43ac4cd828b95979f3ffed01be3134337f08fe7f43c83c4b11528273ac93953266c4c5861b3532915d22149ce611de9f81f0a6ef08f13ed92c8b12cf77c7c03be8d2c1fb9c1c4a2cbc3d33ccfdf888ffc2471f49267f7eafa28b030641445a37ffe75b3ca571b3e0d657265b6baae6bf8c97cc00251d7b584928a78288ceab09a9c51866b9ec2f8c777514394b5425ad43e7bb8d724437a40a692835bc52b0fe9f09c69f6bc3a19f2e1ce2ebcfc32fc1dbcd2c467951cea5bf1ff645fa81645bbf6fd05feb06d8783c3116f7e577fe45ec918da475d099c0ef5867efb23fbfc65d356542f97af2eef595cbc21a7a749c707e0e582b687c81584d08ded4df628e2fd8d075c0f2f883fc9d314634ece4af32d0b52dad74f41c7d26c1e79f6ce7d673e0164e254dcf0750865a2b5019a36497540ea012fc3ce661945e892cd2f1d0bd391fc8e9d9e8af3a1ecd69b29e2aeb038c1b199e4c54b63c5191c2dd7f6bc7a80243d76c19a215bb97c4e6b1ce5c3f7b529b63e128fa781624ec8f9b398f0791eeacb25a053b7ae3bbe05df5222881c1c79631bb87233452dfd783e340ac968e9cb1baf0b388c9b95377d546829b55ea86df009a8416a0e8eb4ad901780c9403f139466b8ad60ba9f08714ae30e4bead00049957d9243e5949bec19084a61c55e6ffbeb2799e52730c848b8c39d65433c41ad69a1acc0b1808d91ab06cdbb17567b1561651204ff4f9c87ae996f12c252fef6b8f4e895326101593d9b2e4c779050ace3e2440d28152ac3fce6d2e4a51bd1b63bd75d1900c111c8bc08ebc302abf79aa86dc8848488771dbf65d20e436c65fa3ca8fffc002c31fa57dfcdb94cc90b6b83e46099cd0d6d1b33706a11a384a313f7cdbb5624fcb9e2096b58bf15d24ade0fd6c7b5aad1cfaca8d8d39c5df34d87143fa01e1d983a747a5f3037ff51fee38f22106b2ec77a0d2e303d4021682d9cef7a987a7d83a218f955762c87080356231c0ccf0502e10d925b3bf340b68063772951cd5c00a21e97b7af4856a3c3d5df1578580f6c9b685ffd357c47bc808a237e15b234ce802eb2dd4ecc59ad2b873789e1a521e6e0e0d73bfe2d95c7a954736a74560adb75055a85edb434cc88f21038d4a121eb1fb221203d1ed3e57790d96140b4d4eec8e2860cf09456d6d00a638eadee7d2b4c331ac07b2a6e96bb08d4d70334d95f5a5d8b894137227f656c6fe7c2da819e2c9f7f5141774d506a487c5a7dfb8e34cc6730731ff5a9015491e2a7958b7f8d199ca17c521c610ad112ef19071be1f3fd38a92db1de1e350a28002fafcadad8722ed3eaa57f755f2eb5d8eef7c4ef7fc19f2ce54661c853f47e3d1464cbff750ea3a408e40ce72a12704e1f3c0b938539effbd77d5495150484a0c0b2b8869dcae53a04a052bd25618ae5d58a9cb0267323f75d8e7530e9f11c4eba58df1c4739c74004316529fee4f43080884fbf85c45f682c314ff1cd95de4afa13121fe4a7921dabac76a41b24c1731e10e9cfb42435b8d005906faed5b6117879b7ece9c004d70736268b879b268eb91e5698375ea76b06467150195356bba74a235e95ac6f253f73b563b32865699ad3e67fc39c0fb7305bf30e5f310bb1d0cb3c1da7d19f4f34a9cec716ef6321efa603667e4ae59ac5104f4f3eaf4357fbd243cdff29c2f3ed8cf413edfe23fcff6dd43de493c52fba51605bd078cf42baab0a2bcf7d9d3e99f5ce5fb51c00092c7d7de496c671ab984f1fad2000a3e6899423a0c62ae659548f27738a4a1f4ed79bc948e6f3334adc4c959596b83e0e7794d9c81babf92f30991185e3c18f734356480311663f835385ee9eaffb62de49015707e56d748d993dbcf6079e0619ce7daac3a19a345bb88adca2c6c5c56a2e2a48f0d4f757e3d1908e4e20e0f6405b197e8a4f24644e788edf03394aa81796812cfa468389da49113b3574fe134c67d3655453c2ca7304783146a34979d69a7452bf2d0dd20134131c3187effb9dbbd3854224149157725a45700b263152b139ed88f991258182a0e33821ff7793d764ab11c88d636c025a6e1a3db2463d81269f0c980e30ff32e571ee1a839e393e0ac41ae0f22b372200ac63719a31b832d9ca29decd3602d2ada8f04624d9ebbfec3d32ce234c92c30fa572411232937563d5cfee75deee61d1e2372ef6e3073ae5dcb21c0ffea43ffe155cb47ae6321cafb) (rs := r2) (by decide +kernel)).2
    (division (rs := r3) (l := [0,1,2,3,4,5]) 1 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 17) (u := 0x34a24080409c5df41463798bdd2e60e0a27385f7b5e7a225f6aeac8bd9a3dbe2c5a7a6cc91cabd42134273c52252ac8fc3a5a37c599a5adc73746f9b7bc7128ad9817c27d11a4dbd7d240795b9858b6e97bc464552a5b890b848a73ec14f2b35c52f7eb96db4a9f94f34feec88199cdf279de1fd19719e550d47d6ffdb54f98fa63f8b75c3eae73fa91ef3e657bba0cb8f4172a342065826badc803977f985cd595fdd269d650ecc627266f7e3563786a2fb64ac621619c6d7412aabacf9199a0a26e6d873f0939e28d0bc85134082739e4cad3440a8038a1e40e850c848b98711bb16e98bcc71a4d13945b506cda13db53ae54244a066ac35343a4209304534c15ae0f343d693f376197f064565069d5ec5bfde357fe4844efae2347318a9c92fde2f0e7f3ec0f77607aa6c3f1d0665a489829c61cfe1c222a208d0a77c8040982e50ddffe61fd206526beab503b880ba4cb2790d96af6b81a6cde7f3e338078df494a0054ab8dd6ce9c23a5d0adcb5f41716f8e24436ca298aa0fc287d409da54040a8fc3130843398debc007a346493595670b789d50ad463d9bfa95f1c22a61a6291f71e45ebc44efd3266185725d24bac518302d8b3a34dcce842f182e4fa9d475eb7269d5cd805b04f6b5955dc82178e9d7ce6d11608849fac578d00dbdff8ed0e0c29c267b199e75e75e5bcf307396ef856c7cfb5333c24bd68624cb4508296b9f9011aa8e00a0990757d851c2384247a4770a6cdc45b0cd8de89a6a32404e8cebd622485a2014e4ae948416c63b50341f30ddeee36e474c6fcc0f7795fbd39e7c22d9adcdf737d4d74a554e25d4039a3fb64797226d913fb35868b1fb1d3a46d46e3c7be9e4cd7cd8d35674bfa71da67d28b5653fa1d52cfd36806de372dcba527c2065cc07e4c4e821e783e0704c71bacd9bac9b7f83e023152f5f4e0f0c0a8d6afec4de6efbbd0cc18f34128098846199a0fa3696515c3e659b29680e0d1512a7e88c34f989c4be5153fba96342b24acc93ce26a1d64e3c702529a0b62ea161aa7cdbe6ac144c2059a6164b2a299908ff6fdd9ee24ffc3c15168268cb43ca4bfff05dbac44eeebc4138ba4dcebb445c8ddecf6e2999b9270b47ebd32c1d4d5dcc729e21e9c27d68811f5d43f03ad53903f7e170163b512973bfd4dbed7791e0ffa1745442d07cd425131cd6badfc77a6a48f6107b92ba53ce0fc2263d3d28a50b74b044e1e10d32153d9c277555c26d668d2693a07b2dcb0ddfa384542fb5d7bd6d81434d277645b5e9698e5edb5d1a6b7b8d7ebb75ed521615d9e2b6b198606016630e199dfc3e86659fd8d1767014cd9d876bc5d2cee83a1834f7426f63ce09386d0378ba390e17bbe56880ba58eeb690dfc4c899c7a006b6cee0914511b3fdf1f15aa7f8250ac729d69fbfc0c932a6850c499199a80b45158030aa4171870741af5474706f4d79b7b0775f1f6dab60c9f2b94a44cb2545051e7a083666bdc1dba30ecc5f6f3050a91caf2edab28d2c5759705259b656b324d95d409d0278309dd1d233e6902e9d99968486b78eed370533aa04c46507bc41c0affcdcf4a2d3e235d8210db4c1d0367f7ac4b7f19a8059b78f51ba6b9f3494f4680d9a88ec68888ab2e4e41ea281c6d44c949d6a2684c75c2613d671ee0d9496dfc824d201e22d01a4ad9e12dcb34fd418dae992c31d0e959c543b4a68e94678948ad958711d9986bb989cb48ba00c350c9b68a8e72d62f35f11703fe4dcfdbc49bc50afbf4a7f3002091abc80b0bd6221309d201446f0b35bd0b087052664aefa1e258045ac2d168c93acb396bcfd243b6e2c91c50414f8276da32ede386561d02191dba4bf7ec4bf42060f6f4f0729a354c5b380d41318289baf3dfbd368921703a5cfc4f67b01eca242bf2b949c567fffd9c372637c831c7f65bb072acef94871bcc1d065d162e09ab7513bf72f866f28540df24706015d491ea245e1379bf36ec2e7c423f8c4e017793a687e2d099847ac18d94e362c5c942627a31b0ffd6509e20ed9a144eeb94dc9eeaf45643d874c4d635087d8e328b74df01a6613ab82e53448135d310a4e9575504de28c9c19a631266cafd09081fe39323d9d1de5d02eff60f96796af111de679c02ff18c6ab306d6da11578023c3f7a26424865ec1a1104422b36dd18f5fda26385d5dc53434244b10668d140dffbdaf5d4a131e50d795abd962f29e6826f14e69c6c97b80cdc53bb8609dbddd94a18ccbc23c8e1a980c025e89b8e260f67fdc0f8deb6609b11f81ef0c3bfdebebec6041bdec242c0ff99feec7b848847ef7c2d81dcce14669179111379fbe016a2c4125f190e1cfa0b8970fe228ded67e2e908cb5017321a5475bf81d9aee8177220a99674232a148a5240bbaa2c5951b138e4cf65784f18c6048e15a8442cdbb840961c2dff52e97c3ba0a682a91cc6726f9c8bcf6c0641f0c915f1b9d88800013d82b3ab436f155e523c546ac926b0ee15ef8a01872231e5270ae6ae6e31ac52d4ec2fcc367f2eb9553667d06527f369d2bea92041a6382ca092d492b95441cbf4e0b20cf4e7da1901130515ffd3bd1427ae65e006a09dd6b9d061931e50e158cbf474d25e81ac93d1bc7c59bfe0d8ffb2a95c75bb0fa8a37668c14cf3d05001217540327ef9c73e5a4d8c711df7540c0ef80e0d515eadca47ad63f212a5ea806fea59e71258fe7ffec72a5a8fa65f60a20e05033069fabd9aa822d3200ca6ba21758ed396f3da8acd15f9c5dcd4142164c1d287238d44594372f9e51ed4f847993a18e629f845dd24926732aca77d8cc76ef06e4477fd82738f75dd152c1f48e30acd538c8234450a261780fe106ba6423006bded9c1ad56c600c20a6bc7df9ab0fa5c8b86836bd8f1272769a2c1f798ce4614fedf151676bbc4033c2e37d75b960cb9fff75ae689f5e3e08abc3b3f83702a705b2d82d8325ba5434cd154dd428bea8f77f58d32361db315e16fe3e02810ea1aad4d2d929a64a97f8f8c878c9b07155f883da6949640ee60e29700de5bbd6d16a5ee876a6a0d0bade5021da804bf26fe02bd6591ffb751b031aee2cc7f49b5715ed904f95dc5b73a118d35cdc2e8ca2211a6e5d5ba12ac58b4e4bc53e6d06e2c8710ffea8174cbe3529bd78267f4ba3) (rs := r4) (by decide +kernel)).2
    (checked hd (n := 15) (u := 0x2a2d6129b54e09eb2bdc382199b87a0ab57cd4ffa031704c3ea29153a9de798fc7e4896139d7b04dd909fa206aff59a5412de193d287851b2839cc0f07c1c42d0756da83501654e671d596fe60d82a7c5f89a0df02c3ce41c1ac35270d1bf0a5ea7bdea4741e270c9c02a6328abcc8f0ca2fd3ae38280abccfdea5446d1a621b6be6013e47d62932980f1eff38969d58946e49232f905314a9801b1f87957951f11c73e15dff31ee2effad793c2c1c1ae5a22decbf3d23182592a167502fddfdf8d08dd36950a58e06c26d15a38ac4513172f64830b0bed899dcb54d8b0ae5ca05d3998d99b2a0252055f919c4d5c6024e398db3dadaa317ee14026f4486f712acb8cf3dec5f7104e40d34f50087ace1ac30e07270fa0cfc5855b8aa5cbae94cd80b417b4e490d4b214dc8f6e515845544494a998634dc3ea4fdae24ba63c0f758cdad3ef65c6e7a7228337dbf4067b43bb3271434f5cbb99b8e6d9e2018867e59366073da340e1592842211e66821b450a2d783222ee98de085ac12c307072fc5fbdcb03d39cab1e3f3ffe5f7acfba5b659f879698db68870fc86ab30b95d6f6e3f51cd240ef970511c34b217114ea6f825fa2fcb444a39a1ce0ea8e4648e3827900c28e3517b424177fe410dc461472b808b455e80551cd4e1ea471cc0ecff0da3f1ad0c943ba017039a3edea0ff6ef82ca332b1d491332ffbe92d36ef98dc66560db2bd25def3f06d966767793ae312792a7d229a267f59692caf9c11000be4ca6264870c604076798560f51947e7b5ad817ab4efcd7e9ea4f9f8b31403e23b4ee5aa46dc7eb6e39a73731d98b4106bf63f53d21caebc380642a25e711acc332ec55ac210cacf794b2567219cf15f6f6a1078bfc0d091ae15d2e1aef8cfd1cfcb2f8e4dd2d5a9b6058103f61f90fb2f5ca931a8ca69acfdbc7568ee72f1f4677afc69535822a9eb14f92564d4275f9ad2b1dca65b7190b970e45c35470d85b0393f15501626619ede69a475cc4205f680e2c86db1e2355ee5d3a54b0207b864e97cf4a0aea128f37338dd2a67ba97532898304c5b0023268b67a52d7b415cd2e159259c78e264631c432727d2f7195e0784a0ac61ae94e144ae3379acf10bd23113264f54e60c646b353748c987ce00d2360aab0b1d5ba737d2ec27e9e48095d217a9d3f7b56d6cbda7040a3e5f2605db574ee978f7d46b65702cd380eb349a5aac5da84688d25cad93a3858fa9f1dff2ec9f570eaf1218572dd2974ac4182ab1e3c13d52f6cdf717f29f478ef64ca26e7ea75229b6757fbf8a7736992dd68a7911452b5bef7b0a42c63a22ce7299b704a4abdcb4223b8ffca107d4e8559e066a6012a25cac1b984a42c833779abf8d3a2dbc3c3d6a7033ca291924e06332268f689e74ae78cd85226315977649851c20e7e6bf1cd400431a7a07fe72134af2270db1a9f8ecbc3ae886ffcc40e7ea00f4057a438c8168c657ba156256452c5366a6b4752f9c2303b886397cae2657909136f7ba94a1fb24810cb5391ca7320ad800b0ec58a8cbba67f876db4cb272d57f67ce3a80c50fa91a50bf69381821b1da2bb872b1eca5c0eea529aa621c42d3adec8901a444e583ebe320e3bcc90c497437580f6ba8570794f451b3b73b6ef51ad8bb7f489e2a0aa240d8b905370ef9e710ad9d7e5a4a18c1c40bf043c46433b6e90987807ee7bb53986922a65d023e6587331d77f76b07dae416dd7d7cacbf21d43867b48fa1c36ed38285baba01148cced8c4117604eb7b9f732aea29298a3a2e58e3e57abbd269cd264b0dcd9d1faf2480a004909675a3be860e44124bbbac61830dd2e75c35f43df20f355703f478fcd6641f225d95271e4339e85feb006f4899d6db18fe732249b164c4bd0e1c30df7ca61315910ffc732f37f9f6403e82680c665ea7444aa4627dd85b094caf183c26d7293bfff69ad9bb9a61cdd229aa8f2a5864661b0c1ba35e0d1efc4a92aad827ea9181f382140c60d46edc6d559f048bc3806f93f2c55640151f922c8931913eb7650145a7b32ffde13022a0c1dac2c4c9abb6944003606bbbea0deeb3f1ee7bfb300b4975344cea6ecc5ef342245f7cefcf5e81232d23fe2f042a95c1bc942b93fb76124261a157ac23b615fc6f016998e1723aab229edc8879154697632edf7078e141e543bcc081682d51b2e688154b0e716ada30e957cedb045a664df530a514791630530ba64f2a02f8063b27faa6ca0d00e7af33b549c0200864c60273c5fd649588663783fa337895e798bb4b443a5143bbe03930bd0169d88a14badcf05cab835cc0ea5c79d89b8b96499e09278c7f440aee3d143dc6c6b4b6dff96c3981cbde06d49529063af4a9c13217f282742cfbf2bb7c01df4184f13e3d404834c98203f356c5383f8eea7ad6f308cd610e356668b1074026272ea3c4abcdbec42b8907b03b2bc0137453a3083b72cade930970555105c705fbeb2a189f56c954c1993c1bac53f289d6ac6a9c4323b145cf6833f50fedca97bf95f1eb24e88f745f52ff86cb921aea6b8b2f5538ede3277101dbf2018b5c966e84e104d190d2e7ccfbf3f89dd1aae116824eb36e0c68141920260f34808e359a57b0715f76c8347ee31326f020cc93607eebc75e55e65a55b3c22754c696173f3f02080846cef949ec3a28d0422f0dee4e3171111d3a96737b850a2c18331bb214a9d2c2ccc699d1b4fe67260d9fe7a9e106d03ca26413020bd5fbd90196b64219ad4eb66da99a9cff3939e41e3575f8d03a29974687475edb63d6cc4c6e7745af440dd5abea027495446404a707f4cf53eb4f932c3c9ab5ac2f5b7cc407777b5aa99963e51b52f170ea1cb8af5d44b96c38372a1934bc2fdcd75415a95ccf8ad598e423562576a676f7fc43fcff983438f4b25610344c219b34cf34ad21e643cc79d156f9ab250ed4a6f0ff569f7a5ad9a8fea4f8d9ef45b24c56db85f20460686129aed2d9cc6645baec8f85f24214e60f6c97809e88b016bd6a9fd18150e77fadded17a1fcc6c5437a610eebc0ddc6a3610e20162bbe3f1759e4fc4e73b609ce65ba6c1b7dfda86f8e57bd66f2b2d35c51091469b3175c37967e514a870910b7e1245763b0def49ec91b6013d0429ed33f43c1d732d7ed93e58db2f4684da8867a5c6c57838e27f5120002217448d7bb1) (rs := r5) (by decide +kernel)).2))
    (checked hd (n := 15) (u := 0x22b31eddf1b22b83c749a341f3f712bc81d191c377e774209591f4cec749e0995301070e161963830ae7913793f0b7bb8d45e1af78845628c1e753e60d91585af1163899c7d9e88a4e61580a59d1bd3aea3f12e4ccb2955de490d49e1729b37750c0b709a5f8c8a486cf62afebc0724663a69ddea9e98bd9a3a52d029cc0c09a446bdefe09034235202a2dc37bb9510d4c67292cefee4061624ccbf295584e61165c91a069b7ee4b5c626fc8aedde9455d3705ae0575a42eb81b3f8196d82a60cdcf13dc3c0ce46d649e99deb89387b8adc81474dd42e333932dc6e94e98dbc8b17e28729f808767d9d6ae50c9af5cf1988165d347748b20031c56bbd1206c8068df5acd6d0dfe6814657cd847b196cf71615e58ae5fd41fbd2a336a2851b0b8cd53e9431c0985e3237ead22f469d099b381451418d3ec6c71dd0670f8f79dcbcc8b175ae483b64e7153fc12aef6fc9f02c9f5861c025fe4071903fa6f1e27dd4c7100551ae0446511bcc325fb1f638a63945e49f76160446c3d05446dfb6619d219a749f38bdc3cdc5a08ca3ddf3b0254f60f7d06556907c522169937daaba791963d25bfd66b36923ed42f667da0019b25dfecd2b36c4cd0a58644c0e9f1328858e541ef8994674de1afe4fb8a55133041f5ad8377c230399c56baceea3887a4832b60787bcbc7eb1e82e779ac7afbe33fb4300aaf570cccb55a25ba65aba051cdc8423dd2d1395e62751543c221b681cdaf027bf75ae0a986db2318a38b7fc3b89a98928e0b903ef36f78f1d45a97effd5d8ee418149d203d888f28021de3e98a929ac5900a26f609794354e8cad9e2b5a95d927028089edf235743151e8f52d8c643fbd22978b6d3b3d0dd08ca22a3872d3c968f9f9cf73cebd64b5789440ace8b99930b0fdef0f4acca3e11d085cee2c601eed9a3f99044a9e1e300b3e3da262f5482cb3e8cb4483c383c759ce74944be585ddfaa546e74ac17fcdd44e0d4cb1be4d560df90fac183ae26f8f162163a91d003cdc2f37468c452d328568c05a7d3d6e990f28ff44fb3149a83677b310c904de43f08137cbd9bc7de47fe5237ef8773d21792efcfe4adb5317d21b86e3124696b3eae35f88a6910967d8bf29d613bae546b0b31fe9f201d88514fddcf3eed483575be4db223983d90777a57979ca3f7d494f1f44b9706d94e8d4c6564da188eab92d180d130ce796ddbf8608e35f39be80c9ae69f0743d6f5f287d0eed5a7493045aa0a38e413d13629cea523237a8c5f0c4d889ec887ff4a656b3db93ccb722ec9760236800f5115e546d0d2d6af632c74cbddcbe6b0ec34465a99d310cb1aed4c4b0e0ac9c20c7b712eb4844f214dcb144e239758f72ed2bf2089dcb01da01218a6b221603fc96eca0c7478fa51f57ab72f698abd12788f6d488de459b2e0b61c95b5809c77674e084f0523ce9c5a113789e019d7dd6eb6bb4500d4b4eb94264b478205a2a0424dfb13a175f9ebec5f0647333d224a53152be55b5900f0c387a20e4dab596d121ac5a88743b501401a6fdf490c70bca113914a1a68d53b9f1c37c9f1ba29ca281b0c560d6781aca3ee47854525f44e7f71b953a3d6e1efa62273d50a6f99cf5dbc4ee46a55f92bb28ba35e2f1058ac6201c13771ec1dab88c2cb79926a0cd7cd9639cbccfde1e6d217fb5d29474c4790030c5d700f8d1c2176010ef04c57ac9885a7832a637404b8caaf5dba5d0ccf26674ad3469fe09b9c47c962cfe1274dde8e3274e7c4b8d06ca3599f9328ae3132336f7202a1e700208f0723a76c147d03c5c686bc620ff94c4be0f93429e22db545ec23bfcdf188c5c950c579cf50f62efce9aaaa61456448a375398c108e9ef7b7922399ad6c4f26384c04b90f93e43513595065ed26c91373ddea97502dd516565760cebf56a40523c1a957eeba8c51293555fe836237f87a57582cd7744ca3a645b559a74f4d41b792226720efd535b685c9bffbfbadb6d570df477388f2914607eb1c81144335c6eb5a6f23e5bbcea2c255954d80d5de236a08150e4486c11ad8c104095426110edf4539a364cc840b2e2422b4d5a21974aa52a26ace566e9850e12b580e4d96aeba69582c4049e4511b86671a0f037691de785206af0d6911e7ba3da569088197839a45ef994bda8ec62634110a9484671985424fa0461545e3dfad3770b17864f1c812752fe01c5492797e84f3ffa1e3493d0c16513ea2c20b120aa49827077af2158ce94859688d2e9bb5094855d16559355ad40e1a1e4d1fb4c9009039180bb7739dc20acd69ed22cd280ff0ab952a49bb1b03038f0641c1be154ee7662eae08cad1f893a23c625c3730a8f717fd15562242a9d8343124bc6b31211ec6f643aecc7a17e47c1e003a35159d95c7de2278059c3eb145695825ca25f2f5286fec6dcfca1356dd63ade0ec4945208553d1826b3978f4a5c861d1023a727f19dffebd74b359bfca8ed8acd2712dfb91a5464c2abb15548a65260a7074aad67e3162958dcefbb450917b2a20a5cbf9b4e43f67dc8e7eacb7daac8d66cfa7de1f52e3dd8f61288e4b5413f241f17f277a35947c1ad9d8bf0cd720b5b1c8a89c139950ddedfa76ea0d96ebe047bc39d51066d530296b981870c922ebd9b5258cd4604476d4aed586473867a2517f4d68d6064074f118a25bff4a72d7a31072ceaa54fd2d8459911f2398e757bf7afbe118cae263323190cba344c155bb8c079f347ac144d531c99cf18867e025075495d5da6d9b68aca6a17455e3e2230539b4fb877289dc074dc1607bcf2db31b4f277ebcc1a1d028cd9fbaa907a14f8006f43cd50b57603eeb8cef83f7ca614e725d163827cce4526a425a5f2f1c567cd04e75d36e71920616d8043f2e75a96d2fd0b79ef41ac626bca196b7e3a24d5148a4bff0d5eaae0f2d58a92cc17ed9c84fc7559a3cc18f510a529aa4f159990f28f096f09c4801880cb7ae88a77f43352868edced3e5f6891a0ae0a904578169b2306f0e95ff591422552738ea3c5b93b702e28c6c723f0cecfb1a44ad6b0067f861eb4c8141e665ff821d171a6009906573d10d57ddffe710915918ee71499b635b70eb0eac6551d6dba4e7a7a254a25f97e2c14b87b5cb7ba961af5749928e5be7f096293bb728c8b3a2a7a677f328c6fff413c0eceef87d8941d2fbde535d38bd0c6ba3045e3d4b08226feed1b56ac9f318487536a7972b5fc312b48708ff185cac8575b5fc9dbac749f26d1a0238f210b093ec215b19fd35408af169119f567b885f07cef16351f074eccf6bb5d9047cd865f9fca066c8cf9cf4bca9362e2225550e51b5f50f5156660d2e6f892e3731af93fe0bcdb80e8b9f17c2d3757e091464dab2b163072144e7a9eba5ca18bb08dd0769309cce30487a06abc0bd78da006441dd6ef1225acf992e07661eaf08d13035b027c3c40a126236a53d1571e31e21f6dfc10255304d8cfd77eab53e3167c248c966ef0326efc16bcaae8bd8e44758fac71ec2e0918462249701f0e5ee98d37f5b98318e8badcc380f6a3d0deb3879821eb60e16e1af8c72a44dc5fceaa4ec6f68cdc760c0fde6024ded55f472bd9224e9493941f56d3eaf63118e51bfca9c8c3d975acf71bf32c48c9256ef9aef3445151ec138a19bc4cc0141ef7d9def4cceb2851cc0f21a6892de253ed28da2901ec2841c31092e237119389af207a2d211753615d629e4e34ebb155de) (rs := r6) (by decide +kernel)).2)
end Astra.SCase
namespace Astra.CCase
set_option maxRecDepth 10000 in
theorem hd : valid [0,1,2,3,4,5] ts = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p2 : Done [0,1,2,3,4,5] r2 :=
  (division (rs := r2) (l := [0,1,2,3,4,5]) 1 3 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 15) (u := 0x9f54d5828b91caf2a9ca760880c4f2534e8de459156409705f0fa33da871860627f64fcde27cd9b9cd271702af5276c32a6d6dec3db58fd71961fca8fd64855d2bae90f436448f6de62459351fd21a6bf5b895b9a2a653e8bae9a78f2d47aef02405aa5a30fec9aa2351e8ac064d5d449aa24be54d1c45fe95d01b4c4070a8db589d33c5580c54e0fd4c5339998e8942be7cf1658aa374d4799658a8f84b3fa23664f8af8d715d35f23674715c9e7f9d4aa3df628b3174549c56b370ec86d0016d5446972d992bfe6eef529f8a122bc15c53f09f5f564293653645cd5c2a0527fcd6476d43d52f31f069470e20a37ba603b1f88982592eadc91a463f8e3624eca9773b4ac13ed55d4f6a872cdea5b04a6084dab30f613608c0fe52eabddde0f20cba311e3de09235313c3afe3979dd694f996b0075a0a69ed6f8e3db4dbca2f59a16816f52dc4d85dfd0b162c98f94ebe00297b097a9bf9af62286960c6e5328908659f3217a92bf8656e0639c5f678c1668517d5efb1dfbd7d1084a05aa8c416cd66b59d4067871408e0d8b07991805793eeb00e8b92449eedfe236d5e8c4f20ea380d4cfa7f6e0d01e208bd65740aaf7fab5bfbbb6fdfb5e7bff2e99170bd916a49145bc7bbb9c8b8ea6dc3f763b6776ac0790a51114779a28871607f4858bf8fcb37f1c00f49e5a099d95e058282a4f04c3a267e4e1cc168cf242ca18fa4b0d7ef70e7df7be3717ef9a9eaaa1dd4b8043bb23af1fece41da9d602c16a5cd78ab5de11ee16b05bfdb5cb3174d0195183a787eac21699f5bc5a080513aa3aa4bd36e5c5b284136406fc302bb7c835278a9341f957341edde1ebc1f48d709dd77e1a6528abe719650f723076cc8fec4547a6654233d2e3feec97746892bac584f7aa9742cbde3119f7704ebf805a960d7c69168d3a4657995255d97a34e11883faacd7523365366fab5cde5f6a4cbecc9a9b92f09bd5a697056001ca576ad84abbeb7567b37d4540cb014ea4896dfadeb7de404b16e6083a35ccad79162556c577ee5501a730133f3cc6add93c70e55cb623f63aa1b4fe5ace396254cf820ff3a2a68f311814ec80957939d6f194046310274760baeab70c1145d0978535c87617461d0be8a34389d10c05020378561685216157528ae1c99f978f97445e806bb2e9aa104554137c190a452d61c0511f259ebb6c06637e5e48190aaa4ccee76061a5be2559ae169cdf61afebeb5da64a83c1ddd48ac6f2967c4579a8a226170c781cae477cb43f25996287029c7adc3a1a457509fa5997d1d3e21ce2ded83d3da8574384048149b36f8d7a9c6b162b86848549e0cc69dae38b3826a0666f1551da45ac6870c252eb83a897fd5a237393dc23cd4ffe6d91f1cfbd2d22297ce57a68ab1b0a26b2a4376421a57a807d599da2bf7c1fc9fa460869be4679c3a44e23b4b750834c42a51408a29024b697d0f1825824a7155e264948378593458f37ad58964359f8591822aa2ea72deefc95a48bf38fb7c75100bf457cba9546b06563517ab4db11d546fe984e34a46b997f120789ec2990331c59317edf1433fb3fb91019048a745b933ef046d50280c2a8951e6bdf6d2ec868b1ff138664f0b1e4a385a5e952382a5210cf6f5c0a30768fcb7864835eb83e22f164f2a3ad88706b8d7c66ab17fd69b9a88d27c55f4ccd1f1fab8431f92a853cad6cdb8129c13e868e9faf4c47ba7291dea1d6e7824fe958f9ff75d5b37a4bafcfefa84fb341c7c59c86860cc4d6809f6a0bc47ecec17381d8e65b9597945c780782d760fc133d610f520e8970ec11212a17d3f7cdac95d4b2e3cd7487ab5e8be1fab04cb4cbe5ca84108323f0da8a65b0643862f1150bd521ccccc9faefa4fb080c726c687fccd8a0031b726a7c13d16e860a0810bdd77d8a3d3fbfdf3cda91b782ed1263e08ae393a02904039d8c86a28c27a9a19d4dc9ea7f23c38166de46f44267d7098ca92dc3b82d3daeefbd29fcca1deff79c749c6784be28eb54d9155ad53b31a698be24e94a382ddab6cca8ed54f58915d1324956ad771fb899ad911cfcd1a2da7bac8f1c48d42e30cbcb4b5ea7677a034584e6fe490b479b2c7876b20db45ece2685fcc28f8b411a625b29b76b8bbb196a825462126318f7ff2a7d9aec525b2a0ead089967e9b99da27442f5d4335db8078c41f68b274d54844c34be362291b74f5f5aaad0a5ee792da971e8507167e6ae206e3f1a7f4102b0b0bc1880b6a6924f26be5b33ff67571144d4c4dd7cfd31c339d0519342e21679a4586b3196f37e44d011d183933f7f767efddc148a8902fe7d5a22500339cec8a43203ecf4bd32817c6e06855b375120ae2e82fb8416625a1c208c51f450fe700dd04e99aa18cf2ba1a617a07d9d49b7bd015970da267268847ce2dfe747195de194fa669bc872bf9584dd6f7100736570b26e8109ceb994259f00601e129d8b2e7eb98b081efe4f43853d04a94a394e9d33f1964114796093fa6e117f1358f869bbe07ff3a5a78ba26f3af5ef9922ff61ae38283ab1fdfd676d9ddddc44bc9bfa83b56c81a892a7de1265fd6d9cce77e99b30019e221fbd606e2871c1c24d9163abb5b1119b7f2ba046cb0b947f4a9b06dda444dfd527105da95e91466efa0465cd8e05b48bd6b1d9eb39cf2ce59b8fa179f5d7519148018d78e0628fe88af68f17c8552490a9ebee8de32d763f6b053a2a1a6db921ef4ababe18bc85f42f792705e0a0d6a8d57d5cfac05b91700d53d8ba085df22e8fe3d4dc6b8d67a6f255128dc7bff8de31c9f1e3f041de984380947c7ce22341fa288ab3acf7b604d1c130382b8619eaf3150e5535d810f34db5abfcfc298d48c2e270af19e1f71eac482ecfa9dd574a3be2b38467b940a821b54c2d27a40379006a411be3789180872e343e7d9b8fb38efc1d679640e820a7d33cf23a73d16ec93e1ce5c996493fcd7d60eb4713c97db8c031c6a6dfa4596db9125b4257341e1237be7d4a3b6602a7fb66fc90f4e0a1cc6644b877b1eea8c99410949586fab47592a5c70753953ae0056e4663e4986c59171ca70f7ed2e4eadf5ebe77b28846c57cee98dae2ccb207177f9f28bf6328f01471ce12d7e4cdbc51f291b56486b01f97dc72e2c8f2108cc48e6a070c2dcf3d2eeec90886e8c74c70a83ab6a023af775f8f0f014e50086d6fced045c2fa76ca67bf48d9bf986fabab0a025ea927653a2a88e1965e7f1693318cae4aa8cc038ab3682bff58e016906b7b01a59fcc4dbbe574ec0ad7709508f905beaf0be7c87189667eb3e8f7eef5a1249440a86f0b0e223eed27f2a613d9b1dbdcd865d89707ef2c13201ee887544af30bd6ff4141bcf2fedd10bcd1f86c60bafdf45bb7798740c5183a24c03f3bc537b04bc7af9eddcd8bea66041beaef11d54d6053308c408068ee778a5dcf45a785f3e83bbc030b25a3d5c2d480dbe265881b3c252bc09b1c8cb0d86985ce5c73dc879cbd03424412afdcd33d7aa7ca3b1b7dfc2f4aa471713504426196c424725e3ee65622cca08d3f5432710950518b2d8c8e3c14d95e5dfa3e0dc44767b574a70d976d7cfc518cbcc50efb0e225d559340b954cd1a2bc46e7d86f5b9d59c4fd99f929bdf4c0d480795cf77f64f199c716359483840b5d2ea18579898782bebe5a204ee795c5942cc051b7fba4d8bc90111c79afd8596104a2c8f9136a1424e3dde37376a4eb6038c72d68374fa9e2a498528bd63091204763b64a726b5e12a9a7df5d66485ddd81ccd6a0a63236e9c321fb7d651bae586c170d38d2faf35d527caac0c208a047dcd15cf7ba2090650ca3d1f3f22ceddf4533aa4096c65649bccc73fcd074fc76db97cfdc830f0309fd9e067153c371f6c05426d0ab91a45a1586531a20f31106112330c6de929e2abc40e856961b94d5a9d443cf6497fba66863c1d34447412eb13081ce9c9ecb7283adeb9d057763507c8a37a839b957d78a81f4863987a4cf70df9c4bd2e948e6b6a790b9b1e6e0d4a1c6e274bc24acd799efd001580eaf4a4bd77ed99ba83bf70103f15a1f4b189debae646c2ab32d4d7eda4d49efa7685e6091517fd4e2f3d1fd9b48daf8a9512f3f91fc511d6d17bd3b3e868568e106eaed6fa7779ddcbd6b3be488230f6e6cf2f025582f764bef82e0f848e2a7759a734296f1d71537d88419636b06199afafcd1cb79d605857577) (rs := r3) (by decide +kernel)).2
    (division (rs := r4) (l := [0,1,2,3,4,5]) 4 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 15) (u := 0x21a2b2bcbd5cdd53be196446aa145bbf93f6772ab583f1b5919676e1cbb6cf0ebf1af209fb533003e343e071ec21f3163b4a6ec42330f33bb7121b1d9ee9e72421af0ede4e48bd55586f64d1d32fcbf6e507177e6bee33dc46215076ee9fad83981a0908c39b015d57f1299013bb879c07712f9252b69b532eea4eabf92d21b75440d233f0866ef62c03f08125fa203f2b7910bfabbb66017ef05306bb352c1b3792dd9932a521e66e33fe072c443c787fa3e4965a2a4ca9a5dc96001dca6a1b4bf50dabfd2bea429941c9b06061b266955094f6fdd356dbcb5af6cd6d634761bd6283618fe82c00109f94b36f03a9f20b7ce60694a3866b41635bb0b47ea08fc895ccd1a76d4a3a724749fe26fadaac6c01d77d2009f7fa0bd27595a4fc50ced4eedcfbe0c5b79c4f5d08617edccf16df0efa2022cda4951164d83eb1e786f20662b51ea29439ef0ec54d79b080f67bdc2d358c984adaf02bb1b70b28159eb623cbd93e21d35a2cba8f69aba9c5ef86f0a48c40d88b1ae8e6be50788d146c0fc7a6c0d038d07f82b99c5322e4653a120d11c519f8e8727a6f8725ba94c55869f1b85e6b58277320ee208ac4c06b046a62ffc4ae77fbbf61d4d8eed8cb38c5cef6c258915d8a585d1f0da9e6d09c7493e0e413eb6b4c66a99c61665b64c57d4f43b966d97176da7c9dd2f5689b93be473c32eb5ab975b098d8e0d360454ec2130d17bcd0455facf86fc225753fbf4b0377bfd22b4083f88f5aeda941ac85d917117f9e2a448ebf6497dfc4620f131f1a265eecb7e7beeb0393e8a8627a74b58b5312e8e9498f04cd5939df233c3346520e84dd857b526c01ceb5e518ce83d008c305af391d67bae1557a1d6b83a64868d171bef79ecdcbb4ffb638684dd4ac3b04ad29f47e80a676f4d416f2814fb2bcbec615606bfb897d6e978684bf2fae122a42f3c2111cdcccd581986697ba6f18fb7366012c92a4c1c06655b0d84207793526e3ec247ee44d972bc4519706ee43ec12cb17a7581740ac47612f30ef68435ef86436a288dbe0ca5b4bc9d5630b2a73180915634c8bd5d6c8aef7b83171bb808bc12bf12ff5c6259bbae5c059cd0dee5b7a216feb6008dd01f4b39b1bdbe508ce88e48ff6d044ac0370de6a7ee8d74d2a0d990cc5080983bb5ac5303e45e374351e38605f88bd017f8e4d77a8964968dbd783a81d3b62461000c80d110b36accd23ab0c76d24a3a808481d7e57cb94d8d8fc3d7696a60c6842a7e064eaf95cfe8b6c697d0f139742a985d4d4784811b4e3091178171a6f3f6f7ceff5ca746f5a95403b6418968e80ec23fae95ac5c6f04b567e1404019fd13d8436612a4bea91c5a93015d33d55c010d1f91a08998b71a237539ae27777bdacda3ee1dd0b41d2f36d55f1caeeecc646febe053675e95296c2eea3bc4e99cd85323a87d7ee0ef271afcb9ae945ecc3d151fe8b4b5e0029dd481279e3b6a9e6c60c1ef69223f1a6985da4021e2e3b05d251dd4eb9937714c382cd4fd867c6511d4707f90188c6e794bd6b82c0af46b28fca9bfb8740a01634c4e3c424681f1c785e6cb9e541214c0023a3fdfd2443450e5d48a37c825803376fd01734e8ce0a382c1c38e7c2b318bfedea257549dcc96689d247dc83ab1b53ce4cd5b6c02021200d41ae37285246b553c2846256c56ce760c56319feba032f62e14d9fe68903c92f2a0dae2caef28d8a065f7b5547dd46c0116a8456f6f69ec5d65e798ac15797a68bc615919f8f59eca120b21ee00ffb7ad5bf8fc5eb115763ced57ca095fe0bea4a706023f06d5c2ffd65ffe919baa6d79c766bbbbff14ac593753035bc48120b516107d6f3dd7107c27a9431e41a16c8f3ef9f0398f6ad64f176e8b65f625e2f314ce953fa22b0938bb548385448712c86f422eb033172e29f5f7fadcafeb15c83338b247f85683a2945f520618c92c5ff161d14bab50981a5e310efcb43ccf90670bbb1151e4811d67563cf90f0b5b21785174e0099408929999c935cf7762ea3a7ca010430d0f6cedab1306cc25ff43f610f8d2304af78cf3af84b3b297d59f1f20d2a4912a3c6a120035a7bd49ab529dea784dadd9673ba3c9e75062bd9bec266c11ad47bdae84c0317bd8b4fc68311d8408a71a1801539f809ad381a754b9c3169a4af742e0f80f25d260235c893cff613932564f0786d5c245b4d7f8da322faee95fa39d0f69e1241c66f43840672bdf7c8d87e5136b3b1610503da73278889a0fee4c84a4a867573bf518a5fdb0cf15cc88b57fa46ca92739e3ea98b391f11a44f262eed4e072d14e2c8cac540c31bed82f4fa3845ae6c8a1f93c5c6fda0a909060ffe93fcc81a6ab3bced66de2b0391acfa5979e649e79000b057d3dc08ba4ff0b56d2cd66aff58ed52caa954db1d41a43c509350756d8c48766e1b4e9ea0a2ff35ab5ee6b11dfdceb59e0ae11b891060b5dfb9219223f3f8d5cfe9b19e45352008e48c83eddb3b28b91042e6077287a5cac302a45800f6ee66c1ba732bd9041fbc65c2770fd7e1919f9d9739940d335d651c54061ce2daaf2ce68ee4014dff71e8b5ff99af9e82d64ee5f56892db73441790a9d4e0c42eec06343572c6d2ff6890ba371226096481df26ab6a174860e5cad384842b25c55a3f9a5a2e5e00305209cc58743fa04d121afe05ef4ebb8bf4a318ba1a02595b09d8c2e212fc338bd256b67373184749fea481d9e3f92241a1510e00af949535fb7f21e1e870ae0ef84fcf3a5b85447ac5657908076d66d5ceaebe94146554758017b2fdbb9b0fd98d1e6f4fb9c5f4b7628b2991ceb963b01d62d8991d7c54aea867c7f9af0ad396dc08dabd61f71a65dded75f10af5fee8095dd1491e7dc516d270cf291cddf5db5c2c82ff907e68a2b310f2ca01b7693d9eb0b2e2c579ece3be365eb7b6441fb87fb) (rs := r5) (by decide +kernel)).2
    (division (rs := r6) (l := [0,1,2,3,4,5]) 0 1 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 13) (u := 0x2057499accb33900a19cfbc56b5a6f66d80e9bb94c73272b0e900246bd5bdca16d6e79f4f5145652f51556c5b7833ed06dcb6f1235dfa626079d32596df3b8c9efd923772a10342cde96d9b45ff2a37fefce5584171e29cee0adea0fa2b3fe6b3c77b8e68961a13d5bd482f4bdb61c9b46537ba4575d86932aec32fed57003d0a2943389e4488b216efded29b23b417c720fe23df94b152de3337d69340ad23ac20af3bbd7558bbbf8c3d79c2bf32b3d6f8be57497af54cd960110fee1e37ef93105577cc30f577ab9f742c5e4f95d82ff33a7a711ee84019f3b4e23506bcdf8b15fe39d30672d5fbb4c02ac5f9935fb89562545101e955e0672e8503c9c80b399705bd0b25ff0b6e48b60d19a08d433f413e32cbf7d10869ea13adc856f3e4f788c2fa8afee1eb19b471d42f2e6143160c6b92da941bea1da380a51ccc35289cfa964d08f712fc2cf37400ad2154a91f97e4da2b718d37a4dbfa1684de5ba20deac30a58a5a27ef61bf8f45426a2c05d8a4b9d7e854c6293473b765e84dc213061544fe488c4baf3e231e9244af035029e677b0b182454e7eb67590b45e4e82e6117dff9e84c8a0906805d85e87b5d3c669c6fd21a3b11ded72e080cd38f8f29eb25ddd0495413450773a904ca944889d5734131967580d68273572d57fa77ca3762919ab2cf59ef3793d461c1b65cdc51ca8bd7e1b308ee380aed868ec9d2d1970b07da8e46edb016b1a755573460e770b22d68a60c12397c1e39064c21a3fb7396f0a33acdf6844c3a720f166d7739a3f1116992edada7f6092c6898cd08cd734b9fb61af6f620014309e03f3711fd08b916f41d2f2f8caa74a985511452668f79d28414ab82a6aad7bb37ede6155e382888deeede1bf84c3a9cdbfa003833e5bb60142a3471bb8342f99068309ee170cb05b955911952710093cc70d0b8fd7c1deca3060d91841bbdfea7979d1668ddcf44e8511de98f61824d24d13a4352313cdb9c8873adbb3a91a9a7e9ede984e7275640f6d255abfa109b11d2e5b68b9e546a53cce40625e6cc51832c091143753dce5e96a386a89445c4b62f951cec1076c34cc7c28805e4c9ee48c95b57d288be62edf90e3735c95f6a2e72febb0658353f0b00512bb97766cd33a64c9fbeba0e89d7bbf94541654dc338d1f6addf1e93911311967085b6bb5aff6fd6c6975a8687bfb219067ebc8f577f21de5f78d3d6a6c9712151dcf37838eecb2e2977f6e3310201f29b6a766ec1e01f0f3c974fb86ffbd9bef9fe44492225ff017814f55dc6ac4fa38fbf87e3ab46f059516dd63b9d84217af5b8cf1d9788306005c581d281d1d763d5e4c9b6a3be1f85eae856ac01f28d679b3c0e53d4986e3ac7bd5624bc84d2425696f17f366aac3095b6fb38df5faf4afec7b3a6ab73ace633d6389e5404a05b5eb63905703061ca9519c146410b34b0c7270592e9601c4581a94743424c6d80b7fddf12ccb104a1522cdd1842229b3616fe76e4b84b88650cbcd077e7011487350db3333135040ad799db5bd2db5b4ab2545c06931ae1557bc1f9d494f9e3df2079672beb5b6b01dbdb15cfbcadd81d8774c29153bc88d039eb52a9acf68e72e8283419b08fc0068a81a46298783a30dd0d073f27cd06854d615acd94120d7dfc6a61b12787db8900f9ef79edccf629463085289a9d5022bc84100e634d2b2fd89dfd4afb4d3f909564c2f1c77dcf51ba8a086775de0d519085e3c51077997b7623b116389fceeae18928051a1ed013e48a10d4f5090d226d78e03153b89e0672d2b681fd60be9f11697665c58689710365080b2895eba1d804e518cf7453cd544ff0e635e06a8fceb79fbab9ef89b57fa3accfd85775ada8ab49849d9dd07dd824f59a88f72130962cfa0d8662a156360d5cd87388014d600564c48e60a39e1d9016f79fca303142e3cfe6d5b89bb8a6317287d5c8963e9e8cb52df77f9673448d8c911a86266fcb3186d4af191f4ce73b34c8e745c6be572e5908a3557f29e77191bcc9ac57877dc5e9059e7a52c41473fb04565da3baa1e9076d5c6c514f89aaf8768ce264173053dea2978c0730650e54684e55682f304c0d56a637766f5818c29295a1883cdd8bbade8f93abe434ce1c436aced0ccbd1d2204bc61caafb25d39a693802a5981e79e1225ff7232daf964aa275f156ef31ad36c7cb3c751ed8db2c9fc1092fe5ec486655d38dddd1ddf6fc37b3cae42b34471351da7037a296b6233297296964690897c39dcb664a2ad5c99d274b114d8dd23a3190b514bc88f3de2ec1ea6bed05bdc2d3efd38ad478e5de9943a5db6c8aaccc02a0fb73734358cedd39c620c1179f216ce77fbb044883a9fa0adfccf145c42f647a8bd735810f7dcca0d045802baf596f0289b4e08402037a0135633e786cf541fd8877dbb1fb76f678057a922453b15be564876a54e187a45551caeb761b0fc3dbac27f74c40979a4075aad463015210040ffa783d39766375f8346be3cfcabe68ef30b6d4a771b88598e65911ed57ca98814767316d2169217b57) (rs := r7) (by decide +kernel)).2
    (division (rs := r8) (l := [0,1,2,3,4,5]) 6 7 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 14) (u := 0x77fc5fc5739be16762358d6ab3c6ed20fe66370611afe3b237cd6934a9391dead5b37354a74de9a1ff52eb674797a93eecf303a1a6072aad8d30ab15308ab90e4ee1fb5804aeb268cb8d0bf861efbe32212d2699d1a40e05e4571156dc945d8de4ad14e26feeefff1c8d5ac099fbb85e17298f62fd0809fe7a2ce979b24f5c458c05501a2aa44f047b8e51231a253e2f57e03b93b5f1ff104a4619c55b1e0d9e80f1a91fb5bc54bd04edc6dc39f9f555c087ccfeb9847bf9cbdeb3c5efe896c15e30ce8c21d71e1ec8377f2550b2018da73387f006e318724f57879c6358a935ddb0539c9a0715add7725c21ed5d8341e385e816d3b139e2be895af33b365cd3c34af1600231e9aa964bc904e87f1aa72a5a3c63d640656458b7210613d3614d9ec68231c882a7f9921085acd6484eda9802276f9845fa128b9d628c0cc63b13243fe7bf9fb7b37fdff1c887dc2b30cfa5fbd07aced139a190ff459577d962672a81054f8a32baf98e999a3e622487e08cd165795ce8271add8b16959535f154b6c8940c1a9d5fdd39de0febcdf5d1138f4c32237410ba607e6c9beebfc39822dd6ec4f212d10f62cb5225f4f67d7afe202ab4f74ce27c0a4fce9ca006a87f863ee96a1fae061d7109481b7548bdadea0956f7abb9b90a135a54bd42946482043935b012be30ad8cd4b22dd1e31fe7d7029e8ae1f221382d17d27d56b2d45d6eba5d6aac5539ca5ca3b205e1eb7b9c46484651da43dac36e56cf197f65de8682ed39108607d7507f5bd9e8007218f06bdc52defe6961c40b187fd68deae30049308f59364ec5de5e3eed9848d048ff710133c93fb9a2c150b59a4246bcce0094f8d65b6c117df523f9f5970fd7ce4a2a7faa5b6d6b6e73c13b52a00cd12ece26d38c896f8ef2a559399c63e3a1639814c4096e16457dce172d11ac2e92a83d38532cd065eddd79f54948ef15ca50d6d6eb0b270f8b855ec9c22ee09589fe7e44957e2b2097532fbee12cdffb552456436a295c3cb303db5d2de0c9db8e492e38bd596daf849ed38cc861aa1a410c33374a5af7e7d53ff5166d205339d142423f34d0191cb774ef8d0b06451223c2bac0cbae4d12be65100db524352ce96464a9f73b88294549f63db2ee93d2e76ef494e2f1678110fe0a433307ad192ceff2e415c77e6e4bcee7a9491022a3cf49ba1de7ccba011b94cb0b189e4fa3bcf2c08ea7539b2fb7cc60b0aadaf174a20f94a591b2309318799d75f9098553dec053b3a10741a7edcf077187be35d4d7ba76c80fbb0d52a592d3cf5d51b5d17e10d7587b34b55a7e2b08a55198c030076c78c31572512e686646f2f6c91590c076222ac8bfeacb1488f815f1b6116e4279676e24122d9bb5f851bdc6ef1b71d90262c7e56df03333e4f287fbeab42100495b8439962bf8caa3559168c565d7a75efe1c5c8e799996810da806164b569a2ab2e9c8d2ea8b9b236fa9a4cd236e4ca67ff797edbdcb2fcb7551b98ae4ec84c32697750de9b40edc86246fe31d7a0e19155da8634b76c274471bc8ef0e60ed03f3e1ac4e9af2d9cfccaa8e4f32fb1b9bcac8b33bf59b1dc3e5cc7cc176e7dce303417ba4562fc11eae2de21106bdd1e8e2c3126322b73e2176ae1593a945bc1f0a66f4ac0ee112e351bd2049850b9ef0b874f50e6b959ace654d4e0d5efd71ba4b5261ea4587d9c94ffb75584ea7a8350e1f28570be34c40bdf633fc0e12e11ea099b1f21648b5b2741c6df6a18fb3d42497255a93aabb3bd70e570bf5781e6fadf99de134d14b42af01f7d573134282c43718b3e08914e28dd2f1ba6de3d595dbd058e93402a7c6088ed9dc969f0e859e9f1e41c62ed1eddff2a1ddaf82fecc9b85b008ed3232421d2d86702715cd2b4165190fcce5808d27391feb8d3da60e3055070ba68fa29a7cf26688ab2080154f7ad496f68f8e16c578d615b7fe32e1ac8d853667343ecd32fcf352e91edfaa12a6c1ebb8b6d8ef2c6388091dabfc59af645e807229cbb1133a2f46baac64a2122a753c50a656bb4213993ff6cffedc52cb74858876ede8a283c29df58b57cd20a48a4a69b1818d775689591de45c064860828737cc706bf4e2b6fd44efa434d60f5b6c85748cdf10dd8ecd443b6f0b87134db35a14784ed9b07ce8201086eb3dad0d386c4a79d0c3bc8e85b3f02a826006a4f0e2d8ad3c7e2d462c969f1be76723305d9052a0eb44d4419ed5d820cd5c045f262df971bfc68d7ea6b1a7ae76818346319aeabae2f6415b284808bed94e54b76649d0721a05bb26b88b2a4e802e05c5bd72b125b155efefdc9302ee92f3024a60d30c334868c06d1ec745673f9e6f849a995b7136854f3e4ef5b77faf7e142ac92b8a3937b042c03557d6c4e831b11274d4494da44ab248abbec58c7985105c29ee7a43ecac6a9563834ade2085ad659e351e0e82bd45af61ca2f56b92662e5f097ffebf2db5c772443157af3d6fe33165ae3301c624b2ddd5f548330ae22d4ee2678d5a2c89fb1f07f791e1d7786bd90deb079a2d2c192ce6159cc653a7963b5b77320b7893011f0b0a9020b9e9630420e094586d08e55a0b72f59d9dd0994f49f17b85e2bf38a0ca2472bf4b29531ab20a28c61747caac787c9a6b8d915700dff601cc7c2fa203c6971d3cb27aa294ceeb32000e78bcfdbf4c7a95c1cf4c3d904e991accd91834fbbcd9708ba14d3a0363ba5e8120948276f346a894670981170e776b7ced3c0d5c6476e834e1c4bb6913c963ffc8ac1828f3f258b9207e808484716a4ffa0812edec9c971e495363bc4f51da85d08ce15fe9a6d49733bbec28ba7497c9178371ef195c80f7122cab5efe6d1aef5d3fddead682c64599cd0d16b576f71eccdd3deca05fe9cd7b7f4bc37fe9ec4b0954c47670bdcc6987b21bd95a3abba40e93bf205e69c7df67683c4cf699643470a11d2a36e607b64dd2e6e66a4d1d7eba036800141df9906d1be4b16e43fe114cc6d800df1fa684dfadcdbfaabfafcf89e302839f33007a35fd953a99f83c13f17f1ebaaccf201bd6a62d999953a3cdc46d2d43275d7f56bda3d728d52bcc07eaeab0252f24bc6c49eec1d2dd750bacbfcf37033ad90cdf483ae5556cbe31ceae3dc3427bd8db164cb288013196233672b81bb664be37871b6375b496005deee0d00fc25f5f9ca26a2de6dce2b9ef6e5db150e4d362b2807a2ed0ceb6f8b76f0eb9c431c6f57363f236cddb3f6632d6517852bdbfcf974fa04ce69fd165eb01f83dc8a37a78cc074c2bd6214254dc6dad43610734aa8922b85c6a380c5ca0124c6dcc450d8759f55d99434089a97e8697b08a8517e66146e3c10cc84ac49dfa69de6d2eec74c9273e608c5398623307fb125a06a329fda3ad26e77021d8a623e2c781ffe8a117c0647d77394cd493163a3ca8338c01dabadfdbc6db1a7920f65dbd441328b529cd1ed38451a75b92b629b56a268508d7fc14c9c899153d6a7fc9f9ceae1e74d6903f579de4a732723eecf4fa73a3d7774aaf7264c4057d5f711a743818112a72659a2ed21d37fc014dd6f314cb7dcca59fcf4cd90d752914cfe0ffcd2a28f4bb33be8691df2209d0cf9af189330a392ac36a14245f813332786903f065f975b538fde76a6739ecee66232805c3c9d7319e57d172b4393b7015b8d10d5c14f94911ffc49c921cd1d33600e2af0e8b9e4c6b13b90691e7e9dd42faa32d24d288ba8d188843a0ccd7081b1aebbad8c2cfcfe921ef3f86ff985dae9c115a4ba59c120310df87e659156d07401bf47c2ee22fd78a32e26274a00c1448fec3d08d56f916d5e00387845884ecdac3c43eb85ec048f62a76ff196790d9bb0996320b0aa3e8b3941ae7b9644cbd7ceab7b3ec3fecb2a60c535078461036f30ce3ce375f6574ec2853f23858d975ad89a90cdfe35028e86230b70e7a3c24479f1eb5304a9b1fafa85839c48da425497e55907bc33eabb5d0720600ebffc799114b5c53f5501af90f9d8c3edc0d12e6d524e5caa7e84f5450b685245b82f99c7ce222ee0a1be1ef6e10fedf767515c5085490eede2a31d097f791d459824d3aeabff8a1a1a7a1d2aa4308e5568a51b0246b9df070c099ceb) (rs := r9) (by decide +kernel)).2
    (checked hd (n := 14) (u := 0x154072a466e9c358afbe15a1dfc7825943169d12049acdf504a35cf74ebe60928fbbe1812bccdba3b692d1e04c9c3254019e0c115a4ff1941acf68bb32445a78d2a46351dc54aa08041d1678c433d64e441c97ea849112003f124000a86d0a342b8b259934bf750b1ed2c0e28d4841ba7f9c5903e55c0b4febd7c5eb09c1d43f4af9ee961c67c37b024d92a29fbdf09ff3595ae0f2044c3366f24e93f61b06d2ce65de915b8fa59b031ccee8e472e9c1c837fb711721204a3bed1bbc5d5a581e654593f4aec4db4ba1fc461d7d7af31d07dd2dff671e99a4279d3ed854479f1cabe09ca6fd2fbac3b9e4eab2e8edd07dda5e91f3e7a1ea0a18e38a2c9a9dd8e9eb7320316b7228b86fd99371c39d36ed32bc3285751d150be75e1b070302b38ffe98ec0bded6550c2b2c91ad1f0b9a19c7a2a070890fd77924e091942259be1a59e301e5424f5d6ac6d3bca9986f663978cae119850376496f1e588a2acd93e9ecc2528c7a38ad1fde059058a974728a6f9792f79d0a37422539dade53f133a12058e6f68bc36063575f3c0489b4e9ef23dd3d488b13ac6a7d7096596aa696edf95f04b7e8f505f46de4caf3d3d97f0516ca1674e7d235833bdc00da4ab317d4d2b3777588beebbb49d82b45ecf7f9f54cccd229b05f0ecaf7e837d47d24731b34ba3c4d584d9c536405348ffb8fc42c245fb627435aa49fc82105e87f91a0f62d3deda0c5e35e14bf29a7100d6909019163c1c65c357d19a7e97152f6aca9649680d7adff5142af1949486ea1126a28d0ab57d4b3a2204f2cae17662801be64d8098bd32967f7a5a5190475fd24328a398d55b7a6bf3e0bf646e71959a1fac5fcf01eeb239279f0d22c113322b9a1c80a6383b99f6b91edad9f12ebce0bde4614d45aa70f5ee8964dd686897cedb3612ee3b170454fac41b03305ad9b45b88eb692de2a675304cf6b5b61625742a1a80e7c09572f1bd4ca44ad5387823ee78683ca53f9bf63a30641570add12b6adf30155609bda9a548d8d84e1d2f1a057f3243ac85487aed3c01d6ed76630cb878006f59cc20db98cb595159329b8ab1a40d7a339351d884724c8b5ea3714334a402dc5747c84e2c1b08d254ee3e4c6db349412e9c24da45f51a61905b115d1d18b9b224d16aa7ac84f9600a30feeefd9cad135ec6b6f45e8b3ff4c2dffc895a6b8b10db9afaf07784df345f630221e4f3397bcda8240c8fb67a121045251e33f8631250bc745df7c247092b98096da8a9b6f14b42517f5a6824313adad1e19bca0d52f030f937e019fec82dcfd3a50dca21aaccbd9e1225e314aee4fdac8aad2aacfd25fbdacc85bbfd62651c248843d599733b31aa19678e82e2ae34a02d48fc2eb77887483c24f179f1ef26a0f70e7976cc38d8bba1fee01d705ec5ee8ce7be19adb35cd5eed4c8e24a86f6aade94848931fcba84fc24a56a32b717e8a8835887332f4548530242271e7e68968e6dad7af01839682d008a10a8752b904e2f17e6439ab17200dbc2d6616b7623f63675d3090ca3a494ca9eead001865b45f1c78dff040f10acb6ec15491dce83d00f850e4631fcefdf9d8fcbc85ca9eed11eb3407d1a7d34f320d3616d530900c1880bb97e3ca01abab5230c2b7e80058e3353e0f0f039092f74118d249f2d699710f6c2f9efd2e3408fbc91743ce4c4990c707e2fe290ef42b5fb388a1f68503184dcdc2a9c2ea4dbf46c4a95f71d7264e1a378bc10fd793b7f0293f2adf98726aba23320962c9be1c30170cae951961307dc5a43fbdf11c918e7dea762cbc741d83e1eadd7275d92463443eaa36c8ad4ddc3e54e5924e804ec42827d5f745b5b9b147a222fe557042ceb55f72d5d099bff456118372a39952275ef9e2597cace13eb2a571a5c20db2ab9815483abc5fc6d46b11e67b16ba64ad0c6eea9c75ab1fcbc0b78677b0cdf6cc55d857fd7c7640d97d98a704c6a776e1570f716b0db55cec518b58ed9e2b94559ce6f8c9066741936b672d5a1362acf721df14b5a529488dd9710d29a0d8bb91a7ea561953ec2f4c7136247e4d2813e650b4bdd729eb30a3111d97ed328a979a00bd9019513c492b5c346bb360d65d23ed5a7ba93392a82b2a72c13b6dee54193529022a28f4dca1ad5f0f26676e9094681247f28ca7f28127151fff0e0765a1696181db01295a8a35192d04e65a9afeb4c35defad67d3900fc1d8a3a375e078d4757e75b9b08dc9d26114cea022ceba6090bd7e728929a5af5f4714ea2a940c6eb6101c1967535810ca9755ca3ec1dafbe75ddbddaafc7dea5ead9b3bde843b5df1793fe0b6a6b10c89237ef93938dcd6e34aeda50c86092d25f5ed6e65bca24e2a1ed62cd87e1ff9fa18eadb435fe3e598ffc82f7b45a5d51277297ed0a3d6eb65d0ae8924ae5d4ebb1aabeb82dbb64442824b757aa0d589bc7c78c0955adcc4fee05704b767bcb4795a2c684965dfd9342f0a267bbbd743ba0856cd51395c2539eb5f6178cd68294de4e96beb4a6599181d05d5399c4838b0d2420f564aab648c3bfa380623d310a374b132407c240d8d5e839b3f524241ff34ecc42a77) (rs := r10) (by decide +kernel)).2))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p12 : Done [0,1,2,3,4,5] r12 :=
  (division (rs := r12) (l := [0,1,2,3,4,5]) 0 1 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r13) (l := [0,1,2,3,4,5]) 2 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 17) (u := 0x414321902ae19a9738a5b7082251dc522cfc121c0f649bd29a651690bfe7546b9e2a4895b32d9f959a1f0d7a124b6da6bd02595e54c68a8dc3e5a5c0fdd349daaa46a7619f6f6c952c6f3381144144017db7532760fafbb147c5544f4ca7a79cfdbae3fe1e1e9dfda0ee0d44f915735ad4267c826d71f854d41038be7ade724b24d6a14d4be217c863f52947cb0197851af49a06d4668338074e7ecb45db25c00041802f23b452dd0e7d07dc55f979e2c97dddc4dd456325417febb02ab1e1bfbbc25c36f44566f580772984bffbea06a8a19a0bff1a3ffac352792f492fd61cb150b784dab26277b6d4b99abe6a56f8f2c0b00caa6f88c89068606891140f20c0ccf948e56dbeb471926dc019a82c3529ba853ae3f3108eecd4db278ef7dbac2a6f6c110a26951e52a5e58ad1ab81e209143e6f4a09bc690ebfdebb6914adae9504a6cdeff408be4c10b18409f66e4a34f8bb155dfc35b9e8ab98f7bd4c2910d493703a735e0fdf34f332fa9275eddf5ae539b84912f6f563a77252a3d9622327304e4e650b0858108d2c3c1a60db58443eeb3440531d91436331dcf00c5c36c20b5f184d1f096c7e269cae54185e26021e0758713910f42c65c9d5daf843a33d313a910a0a092aeb31f685e3b285a99008d1c41c6e8e782d147193e55a1d56ddca28494200ba4757497c50df9c553bfc5fa564f0315672a1af5574c737325305c677a8dce3c70379eb76a4f58ae078c16b9ae6440083405f1088f716c0da9d997c63f7859b48bb727c0ad8b59df374af5218e64e9de413decc14899281bda0e80df058e30994730bbd3087b24dd2b207ee15bc0a0ee2035563b917905663290d4bc90f2f669913c7cfdc1606cbfedc9368ed6915293533d820f596c2ef2a3316d5f06843d4fbd35bcb7bb9f9a6243c239cb181242d7037796210b44193d33496255b368bb8a70c830c6f29d4912d64ea06149b2ab0b762a7baec45d90e5f4370a0d24a4380c40a34808da81dc0403635af9b7f780bf079653c52387f8e08faf0b300ddfafef0d30c41194c7b28893371fd25754b3c0230b20c3fdd025303cca5dd1134ad4b9e0fb151c3eb377cff2522e269964567558e0176df65342e95e3a66c169e083904afaf9893136a6549f6da3a7cfe6e037d8172b36e1cf5fc37bf990af1a14380d94350eb11ac05c72c90513d6497be27a2ea7aba12f7b0fd8d6ee5c4d1889e7264f9b166a35dd4c8321af47c40ab81107dfc8053858fefb8315f7e9b9b6e85a575bb6648d971088983b2ab07b699b9410d96a82c3139f6c98d4c9c69983677301f99caee5d64ddf268d4d8ac7fa6228131ce18d27474401e10c307bf5143076f536b1d8bcd74a31fe7d0e325b9375d0c2f2fb119d97add0420ccb26e27aaa10f520d536444dbe707eb7f9742d6a691e60bc42522cb59e8e01ac3a7c3b400efe2ffb4088231a63d5188879b7360d98b5efcb813a08740f19d8900bfdb7007dbeb937ea08343df1892b61712cae309728ee4f0ebd755b1cab595124454598afd85a0a1e2445da3344a89d258dc5850233e191f48e9e4108bfebc2c356a688a8cda2f405c2e247602707442dd6d7ac6d081daacf44c6a2decf97a9e2fead3b3995486c0a66d3b4b3dc3bbd234e936d3582975151e2d0883f13db4c8dc7ce7a4587c5a546af7347e9d55fdbea443582713542cc8c13ddf02512ee3987e7cf050b80449a896c976e30f5a70aa5dafae0f2a1c6f42ee875582e4bd078cd1e9f191ed82d1f6add4cbf9a7c2324559a29003ccd27d7eae85b5299a6280f6f7a45e92af019647caa5e3cd2ca2c1e2117d4be7edd703a3d2ce44b22c965aff1797642f1913d93b041aa6de227e5651d91f6dac64242d2153abc20fd448c57538570660135e61b3f2aef10e1ff9bf0cfdb04819c85b592dd11a398ae32ae6e48733bf07f7242233ebf69329cf4c545ea4a64f2adaa08501091f37251b70f62b45aad00e06859f932b35e3a9e400a6b12221aa082e8c599b033ba90eed9c21d6a886c584eba7d0f0cb1552a394e85ab41a473f21b8f9acd5f826fdd57ee65e80b351e71ca00a0fc144e49423d491abc59f3a3fbe694f3fb071b520242e806067792d1dbd333c91ae99331fdfc11083872589779aba7024aefa90715fc834d32bf2841384a84c159e21edc6a748d25bdaf336dc050f50a5cca1cfce78617bbe78f67461a1846d9164aeed3e703969e0af72fc8c51bdd21ec98cf26c4b5930a40e7a01df2cdd7be4baa85ab0400cb9a1b764d4d583fd53513a779ba6750574d613e953e01907057cef8f59f8c65240ec718949ee7b11fe628b7d17fdb1a91f820a8b0f2b0a63c6fd699737dfad8a027c87a8a3b38077e224768a170a5d939676e09f3cc6b60895157c133f623d442dc0817b92be788d7f2fc69a581a786a321067d6357329d47f6c55095e854cd2a464a013a4776b2dcd749d5a91c55be1f61503ac4d6093d7d3b26567e556c11192dfec567910c07c3dd50d5d31e8afc886c1a49202715229879aea7cf1a525f28fc7ba69d40a7964f18e32312f29f5c7de183b22029849a84a6d3040b821bfca76d25f2e4ca82e72eab634328808f1ba7386f7bc2486bb799068c293c08d394428cf0d60961ace1b061930fb3c99d64b58e5ffdf4311a22cd52f052ce471866a82b035f462c18357d5c505139b9b2bf057b7c1f07ef3f0b733e26132cf7fba8c948e64af6cf12cd2c860450029854e45153f469b9d5f9d13edd14f0da0ac44b8c5db1d9258309b880c03fa7621c8fcdad058b9869e9e91f301299ef7bdea15db7d58573f47b6f4f0052b369f733952bbddda96ad0a20503d953fb8b0c8492148e48b84d3aaaa4e6420d10a596d8ec720e4cb4314bebb0b057822302de7c6d0d205992d194b1b427267f99218f298b9db8b34e1beb8a0f5bc5958e9c61a9df12d77416b0a6ced7e6f74a7d32db9570a52df7f262bc934253ad9eadec1b993d138d24c2984aa78cdaeb694d556637eefd8e4400a9407cd54d458faac61ca832bfb32684d822a86adb2020a22bac15da92a5685e5e610211450925c9ad3ab433f159f87b9b731f4bf857ed6cb77140a807f7fbd1d56aba7e325a5551d824d119adf5ffefbf78796108da8b7116f27685468ecc0680a1372fefb81ac2c9536e197cb11ffce031adb00d5a2abe4dd96f64e5ce46f124885d7d9e9d86ebe8f59f99752b7afe13efa0bd3920c3cc502291b39173ab50fb9ee415ec9a29f9c51dde9c965ae26b4b4d9d155cb92d7be1f5929f8f57b4721cb8d3107a18c8529ad27f6a8d80e7a707e7d6876d00a97ad4f5b72326100d8458c4188a00fcaba6cfe28061f109df681f073788a554ee93e1076c3cd4ef0419bc25d2ad2dd6ff23008de338aa7781098fafff3b9e138561d075bc41ca94e8b8887da06bf8955576d6a8807d5e21591ba1b32956c77f0e486d97ece8f2be34711f3c7dea426ede37b8d9cd522b59814a1dc5c481dad238cc2d1a9337e4aec5df62ccda7cfc96a966c408a8d2e563c93f46636d188e9dad432c988dde3028a425a0b9feb857edc84a018d2da36cf47c1583f3519adab8cb2a19adde69e24ad9dc2074783df3536019b91fd49c807a9d3f653cc3e56ca040e04af98455f4063a4b477409b47bedc2bc752f475a9577aa0027ca99894108b56724a1689babc4407ae7787e15802420a54239ee5c19fb4c59b3297f39175b179ab3ae21a2928994688b1316bd434eba8a2e8b93147c35f0028b3571b610da95ac8992181a140da11c606de17d394d637074bfe7ff7073bcff590af3d9674f875c76bc5d80a9965e7a9e0e3f1c0e72f3531f975a4d7a698065aa0735c32b10304b2eee1d3aad5ab0d5278247dd09782e4e7f9ba546e0f04af6ba2902489357b424b7416fe110dafba96b426d03a02a7ed4215b5a6cbf3dab28158ca2effd483c97a4af82bf30a912d830db7d8b46d2883d441fdcbf9a1f6c2fe07699ae5658db7a537a74fecac56092d673a3e8ce531cb37b42a533b35d6c80a31f478f2f5b318274d1e9e67c9a34849302fda86f3c27d975ecae3e47f7da310a4ec505dc684b451b7886f8e6da9d030cec460bb106db9899ebe1fa6c49ae5e0167530637ff40699eee07998e664a4f4efe88deb668d5895e123739e5507badc38a1156bf7cbcf3ac5a0ee922bfc06534ddfa45b0d0df29a4aca5b778db91868718023ed460bd850f06e07a0efb03291084c03343baaea76f0245e08a1a322da8dee5853b435c8bdd6611dbbf67e410fab24ed47673cb6302a1efb4cca7d774e3448ac8c8d95553f5552fc4c9979a1ceb85cc056d7cb12dd526d55290e813c4db60f005d7030080adbcd062eda6f97bf7d43faeaed7541850151076716053d14244d4989f8b2a1a845dcd81c63c18b431011638561d1d84b5018059d9466407a7c2ff477d66421c2db20993aa2e5df95925b9f1a0654b432bc91f1168c56d48d1343b7a66d5e9c0981d3d5ccc35695751cf34f83e10a19dea9fb816c2da849ab95cb1c637fc24de0dfbcdacd5474d367303f254acb33c6451dbe81357026e563ae0d048d1f459921997bc1c6d64d54ad06137) (rs := r14) (by decide +kernel)).2
    (division (rs := r15) (l := [0,1,2,3,4,5]) 6 7 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r16) (l := [0,1,2,3,4,5]) 2 8 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r17) (l := [0,1,2,3,4,5]) 2 7 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 17) (u := 0x109ac4c035e206d1a2092f6f2757094de2911fbc6d2883ec193940bc400744570f264d9faafcea6d177f11c7d9fc0675b17ecadc30e4f9970da3cb3f3301b7d266230339f489a77a8b50864ba183ef6c736d19caa6abe8e1ed30be6f2a1fe055f66a8050fdef4967de6a3dedc98900069865819e03afe6ceedd19cd31f86d407b922fefb3cd2524286c5d6d35ad5412d6ea2d38122acc141c9cc1b5270f4836c2ee32949ed10157a843dd6a0c462ab046eaac16c8efdb070828ad7be7e89b6bfc543ba29450273c45ca4e8fce23a471db3fbc757010fc3fae2f26154cebe3683581d1654c3a198e95e5526a22b3fb0fc79a532592132298c714cfd8e0e8a804fa64e495746f18e20f29f988cc80ba7c6f72bb06c683d0418a66e552684079488269b4c2198ab69387c613dd49e3212b84bd766b470c6b8de2cacc9be141e780ea30fedf500808e4f2344f79ec61da9e360a2e29aec0ca013152ab5f9dab17e19154732f4ee40c2441b01ddd36ec8d81d4c1b8aea92c3982bc0c865c289a5477dffc4e0988e7feddaab1b1676e3a4d7089d2667d8b73f8cb862cca0ebe8b3b8200cc351293d010af78a9a9f08e147bd73e4e82d55168f17f0b56ef4df214b41b8038ef4a9be8a929cce4c898fd2c87dab2c3a1de840c6fc654bee539968879d159c4b0c3a425ab833fcd295e783f532d84a2c9743aa3d2c51985d80515631bfe5da2c5fc5eacf90191dc52377d62458ef7430e8ad35a0f9e93fdbc11338a9ee30bf4cc2932148f9b208a81c610cac76c69a084f10a73f871562f5134fe76ba1e42c2001ccd1c6d0c28d74c848913b6a4cde4429b58bef0a92cbe5b43c228f005e6f9415719de2672c4924b5999818a70d1354be926d36c4a56c0bb3398163288f734cde3f13cf86fbfa282414d71ed235c661b1e3f54ff05ec3d7bc3f552c07fc495e3eb70d1a1a0517158a71a805fb7729006ada475e843bb3250ff1c9e6f4023db634748b10b7e68515df27b9b658bbb0cb171cbafb2c1c34550e94e82a43655448c19016b003243debe524eed2232be9952f8be41a8f25b38bbf076234ccc8388f8fb4799f89fca8be05720768be52f77bc441a54a8755210fbb1fbf4308fcf1b111e068d978fe0cd27bdda6b408e587577a74429b38e7005fae6009959fc04c0a69828e4c352ff3be906ca75f66f92a3c874dd829bd614841744377ad5535ee683159e9490293e92351f2a90ca08874d0fcc203420477ba8e3975973c4712a256cc8735b1265fb2e99051d0163ec41f55bc14e5c58f03fb9aaae70995fd2b1733c89a827fb3aa94f883e99f2cac4eaa0a4e504efb1eaf6ceea1f1a078b29b8624ab1b2002de1d2f69c66c0c33c82c4805f3f8176813f5c6990fa6653b834e5460a95dc29f31bf6fefcf2e7742b6af8b38649c5cff636e2cb15d9049d853a3e0422864e2305816a43f5b1f368077a308beaadd3822e160d2dab883fc233359b39ea3669c0140170a7020c34212b166a498a273261124dbf6081ae969aca18e63d9295072420c57bb650c2d91445bc7a23fbc230f58b7d2f394cf60faf527bed90b02224849f6849e01e0c15b397b61ac1fd91ff8757a34bb4c63e3ba5315bab7ff0c9f10333659e52276284bc4850c4b953cce47c24448881d1401b2dbe98ffb0b577733d92759e5ceaa8a596238d93ffb856bc45546c6d7d64932232a7565e54086a6effcf15f5cbe359ce2eaa8afa88660a22afecf629a00ba8c9d12b4a10e280b129cc658a6a6f3e3253c0fd3d0f7ffed8c19d1651115d2336b987ae49b7173f3f4b8ee7668f766f22ea2f333d7eb10836e476a1639013d540757b033d1bf2b56ba823328e5aa7206dd004a0a697ea4d6efcdbe972e866550b1d038585cbd99664a6baa02fa6123cdc347eb08fd7d502dfdfcc160defa434a69092a4bfb01663ae364f88d8008372b75350d04ac41d4898bcd0a9b9fa9e36ebedfd16105f996d72f63a26f80012f4582a4e0511bfd9826a73623597b953549fd760d31515b5cbe12c3f9278a3c0d85d973c0a3ca05fb685a0a1fa393106fa9fefad796cbd86fb051e737c5d67cb0bf9721f06d8f08fbba4d400dec73c74bd5fe858b03ca7523eac201a0b17a20f75d78d7523f9bba661c35d891d873b47d3fd8ddeff06d79fc9e2f4d2472deedd78db9731c69a0144148ee0870fbbd66ea1883c28d9d197236a408a9ed676680bceb8de02fa4647962200e8c1dc5764a6038545933283732f59b6eef169001f8c783f8aa1c89df0d4636bd6ae33982edc041c0ecfd384e29ea1b852dd80e114d6060559b1043c880bb685b2921c0d6007a0c00ea28850d0325a804b3fb5a86490f5938d78c0ad0c01de8c994ea22c05ce4684ec9d76070bc7a6942a279e84e10a162a23778d21dd7008ab4022dfd40f100f590e5aca8cf3fbb241b61081ce6b697793af383cab1b53e25dcfcb856818c7353428e3ee064675913c64d5e754a99912ae74b35e1f20145f0d24174c151f156a5a4839ea68a098d1ad6acea9ff361d8a50e69f08581d0f0ac2ac1af95b07f8ab42480eeaa568850b834389a1c58000bd1af0f5dc67cdf40531585749167eb0c91f1541354c28aa5da5c292517f2729f64f9ab9f7420888ffc4286c306c12c3111b8c10661e29736c7113676e91fc988bc422d1622484d6f1dc933483b1b3d4484ed675ee91fc9df9e8f080a27e40368666e8dc0d8f52e495b87678d82075087fce5e227f1e661c3358ffaaf15360ebc780a3efc6122bbc8750ab3af7b28362a530c26a307d5b8ae82f70cc8b6958317a34183a32b2f3efcea8a18b6be9ba04cea334e6452417934799367849350c8f33c8baa73705292db9af3ff9729d46b67a93373b20ad64af79161c42759a141d704eba29025c365f47c99cadd7d93401fffaf6c49536bed7f6fd51b7ef0d815991cbff37e2058b1c886109331f418e421d0957e704f2061662089160706fe5ea9baebcd10a9177399a78ddf238a0e1246fb01bc41a1d31f31ffbffa39092a5ef3184dac1ef7995129c4f1e865b4385a040336f2ffbb0f4d02fe1e18e73bd182951b939b7bb885014f9ebd7d775ec8007ff2638a27cf9d8bd6be134487f48ef3322ec1bb36fd2947c46b34eb7ca1677a5d03e3acb415551b22a6f0e2c316715085b4dcf40ab838460276e064e3d4ccf54e5c83a248b3f5fa196a103ecd33396fea3ea2c0d8c0b02fafee24748ab501fe6af04814) (rs := r18) (by decide +kernel)).2
    (checked hd (n := 16) (u := 0xeb534bd57593adc535bee4f850a6855a4aa44a8e428824ac3fa0aa197b840b87b9cfcc863271bbafee474f6d05bcc4d0a05ba46b59e80aba2771ae3a809fa2b68f5bd74a815b756c28d8c24e42181acb6c1370a9ab3d3d03a51c65dfad8184ddaf6ad0de526902a0994cfa6f4fb78225874e5f13ed4a9e96a3a51b38715e8359eea55862b65a1c1f53dc842a84de51e15b570dea741cadad9202457929748cde267bad76794a79a663a5b2344304cfe82b232fe6009f6de47f8dfd5471ed95376889da28b694b9f35cccc0f0531f5a6998a1a0053df2ac10616c313ee767020aa8c637f8c1f10bdcb08f49f75f575f348a9cc07bc51118bd741a75c505edd2aa39c523760484bc5eff3288c32dd51991dd177273bc713d2caae6d73c101a02efac2907762a071b11105bfe15afb6af37b372478d70d64f75a1f296f3e5a915a095b4ebe619e55fd31dc5acc7f4fd94958134fdcb69c0d0221a126cbc68818341a5f94cb1db4672acbe336b487b409b945f5efb704ec76000a010208ee73ce66b9a4e54f735f20daa3fb5a4e2de5794782f2af6d404b99a526b9b8a02a2010815e54b77506c9b76759294062627ea02bc9f3e7edfbd8bc36da8f18e290bd1f6adf619f054597dbdceb84732a5c1c4e561b0c0a36ebdee1caff0718f3e2074024599d02ae92e9811249ae3b1ebed8849bdbdb75e5d3259e238b128d9a407a889e9dbbd8e963d6be8d37a608c3701dc0941e267f1ae1c32cc9b1acfd64a178a6c87de68506117432fdd043c68891d7630676edb07e4dc6f7960e43563cc722f4a3fd4ac7287e10f8d1622c2f0e97586623e9a02ffdfd91b3693a352de90eaa1ab2af43f1871232c00cddc84ae3e2defbcd5310cc354ede72cc0c1f502161d21f1814348d70cf5791b8e45b794bcd92740aa345a0315fde14753c9a860b3cd02a619b32f2f4c95e81c61b8e9b6a43dac9e3d4ad0cd1c7e3a32c6d0baa96bd3ad48e08c1ff0a47e178c0a0c2218c0a16f93785c7363136dddc7ab3beb625c13f9b32dfdd8c7f49e59c449e638cb332232c4655064d51d15daf1a07cf81686f3a12e85128a2edd2d10df1f6ab10770a202136952d84def96305efcb43e5da3a4a58fd3248b6263642fdf94e9f91ea7158a175b74213b14a51a9859eacfd0bec29e5079926a5f683bc231af8f3359b5989420deff2b575143f681e933061bc3446a464d1282f1b625fdd8c9393f8f256ae9dcf20d8e6002530e409c7246d39dae7a4dacd31f448c3cfc649444ed8c17f0e6dc8403e5c5e7cda8b0d0aee458d298f86ae3f71a0d9046c97b7924cbfca5471499bc4aa8f25af3bda2a8da7bb06fed28c2bd28ce0097442578340e86784e0c8be408dc93be089d18ea7ef2201f0fec871b99d5e217e4eb4d389634363314a87bc08084c163848e49592d6f61b8eec458f190408da25fa623c1a5060f32d762ab7d02d5b8dae298eda143634e105fdb456392b7bfe6a1f0b52e55f8f45fa563d65d1cdc3839a15507a083ecc78d842be9a3efb66efb5af25a7626d0001286ec7fb101086cd152c63b292f82246d5b4b5f31a7e957229ab1317501f4435e182fa12aff22e17e7f561f3309542558e539b38211de88915eeb8fd154a9d021027954c6e2b08f480ea92a33cc9c4ac979de7eae3d96d191f8792a38675cabd1d1231dcf3624ec731fa56301fabafbdc21336af78862961a86da09cbbaecbaeac3ed2f58e4ae7baa00f1ca62c158944f98d41075fb6da1132776053a891072eabba927a416fbe8ab39a4ab6ef96f9353abf9f55022359a65831e421649fe68fef97d3c3079dee5321e91631d543f8e776e3b82c52c3d691bdd026a6e4938dba05d69c9665a1c7ffd5369d7a01292ac573339fb629886618f5cf78baba032c957e72eab7bf7214f0d250006430ce60faba23aa3d07612b24ba77c6572c97fb6e362671955c2ffac9af7b8ca3d034762d321cd39bf3cd4dfcd40a48df8d735afd825efef2c59efd33a7aaa989f19b1d21a14df2fb4200bcfd0aebd383e144e92b705967c9bd2f242872bccc8db443244a232b076b7504278e9649110d36254908ff96e7f1d7c97ccc1870db426fa1c8e89d344ba1be14e8ed5ee16a1c8d27f2ef959bc2226be4527a0b002fd49f167824a9fdb4fec6318bd9e9267d39e0ed57f02f09aae48777490d152ebc9c460823b0146018cdad6068b9333d0e8adc6c7395d9b4faf9b153d2bc8b72f1ded32cfcdb0f918624b5d9f2f7154b17f0aca773109adc9e341fdb164f365a6cc6e) (rs := r19) (by decide +kernel)).2)
    (checked hd (n := 16) (u := 0x2035c19b0193dcb8817d74a5a2726a40b865deee267bc9bc60cc72ee0f12bc6827737d63f9fe1bface3eb0cee856b428a813ec6f251ac7150919c32c38672c40dfe02ed6f077a6ba519c2e72e451b7696cee1086eeec1751863c789390513e76f6e9d8599fd08f8657f99698dea4f98a9c0f56b98296830fdf3395d5330019149c05b6257fef735e1186f7be6f815f04f91df37f762fd52b732437a6c2d4db8485b8005b512618aa97ecd76d4b5819840dcf6107f35b11b44fb7f4cc1a894be94c40553d7317f0300ef5cf26ce7a67f0df15d15dd23181289c82847bcc96fd9831c457a637252f94799f8eefd78bd23e6c32fadf745e07a0a165d2b1bcb7a3da5d05fabb633721ff4306b3da01f34ea08633912b5638c26f673318e2f19ce6438ae2744c4ee05280925c16d634707339e1ee284d6c8014a70b9dcff3f680fd64c7086061f73226cbe800d750df9869491c8f0cca8a87b7abf1f205239e12ce649ea1b035f26ba4fb565d05e3d1a61f4498fad8451b15eb5984a6ef15fdc9552b75db5a1ca402734b0e499db266a1e877a7cdaa31f91d75e40055fb6f91e68c169938a7f09d99e48c51a79e2a65d57d75c6d1c95da48763749608d5e6bbe0b530e35d4d0ce4c31e83e3367be85542394f5f484aea51ca86b216948cf03100c5e1fa0a289b9f4307e8c92a3f3a4440cc7679c46e78f32a995ca1459faee30506be1caad43d87b424b1202c13c3332e60498ac53339d2bea212979392f7556dc0a393b1f21bf335be936f1bb0affcb4fea91b8dc5bc829786b6dab8dc57c5c5594a8125e19b31f0955137ffd09595bbdd54b765afa002d8801680766b69b35b2849c5de65e1b0bd2a79a9e206996a1edd701fc83416fcfff3074808c173d647f7fc91e287e0107f3ca0d08eb19b3b7aca7d1689659088dd9f9b947a16cc7622656d46760e094744601f59fbdbd0811b9e46cbf9f51a74a0fc2a5605e5c1171aba1066185bdbf94c36e5d372fcdb01e6d8815aa9c8023776d79c9c53085324dd8ea7462cfbe2a15b842ee33afc24efc285d78b94305fdb0403a2f202a24a7ae9b320e8d016c360b060b75ff0959597a98b89254e5142970ec753c3599a85cede2fd9a55efb2b11fc94c41f708c18949308e0d8c09193cec5acf14f82c4d40b0af5a6089703b0210756fbb8e321774c6187eaa35acde454e9956bc15f7c8bc9f548f0b7d4d94216aac0b63a6dea9b34e7e43d5343a88892f15ded91f93517dc92a490a6b686c08cb468e2a9613d0e18832a0d85e973c31022c6fe50bac9ed2405c3fd9525fc50fc4cee7467c0546742978f43a8c8a078b3f0d3c53ae8820ad0c6200814f0ee208f48039445a09151e6701e6f357fd7187fe6e9028fbe21da21dbec4a0932df2b4f0e88e582d8aec009aaa5862e17f29038415e98231290863e0869867d0775b61099aa62a8e1527ddad7962d0477e795bdc22a1486415816f1c1527cf9ac8e7bd1d65ae491a3214fcaf4a9ac13edc5971d59922596ccf75edc8ee31c731347e75b02c8a212680139e22b550c7de8d99517b173360edb77c4b39c2dc6b79ce45652d61c9147bcf1e124e2cb3cf240c6aaad2570e0e13f53f9dc2f106208f4e9adf42fb159988d29c89fb57a0e00c3346504ed65349494444836bc478128c75b406c239f8c2bb26c817f99537e0cc25612138c3bc0ba612e740ecdf31828c3875ba00f223685ab27d19582be001b61e874e7c36fafda79b88ae83802609b5cd96dac4655b4b90fbf03d0506881dfb50c1f2c7b38a9d8fceeff45ee175314697f9a95c8e9fec11719f12e4fed2cca9dd65c0a73079f93cad19ad1515f7a730481b705dbdbbdb41d5ab39aa529d0369c8ab98f70b9ad87d1eba0289d24256a5a7af23abddf48adb8d9869e6fc9b33768ef28b85010d8c64df312be4dd9753e93126ef37831711bbb67306e1201b26b6198955e1cd4406ccf2f895b75e3889113ce998e71ebee55339155cde31366f6a904b726a19ac6fbddeb3e75b0e5c6099205f62e2ed858445632e801d42ad52b40fd8e5b95e8109b0672a3de0369e796e9a63e66d4d68f202f78857db81f5cd7f3bd48475967f721d0c2e1f2e015d30ed291ac492e27054f762924b735cf529af786f319a2e84d2fa7e08aa888ef37493e87452d8ac4638fb55c8f02cf422e8448f387806bf77578a63dbdf299384e7a612ecb527880587544d445e45d64c4461bd9c812905863be423925c3562335eab6e6a9717be083ab9023177df79f96b71f56ce0b2631c2ca51e99dbbe260820e1bcf7fa81cdbcc4586081d5f3c0136ee201c53133758f62f8eaedc794490a2e4478ea01ddfad1be1d3e30c381c68d64bad8efeee088d2bc36853f36eb96ca0f08fbfa47cbeaff1bfa49ee61cf8d0a51bdf58acad52b4caca255814a04f7f061aa70397c88ab184a435d298bb3f1d22603a38e8dcbcb0e085b5db86a6fe5ce61ff3741a31b1ef3fa192a403ed3288d0e81c448ece89fc97371b6c848b80b3ad8d6f70644e5d22d288ad59f730cc029a9073c7051bff568071bc87f9ae1a5a7ce73e542ad6b0c6caded5c19d5f1ec57c84c849c3d076fcc16eeaee90aa614f7a6bfee0a5f4d206621c34415019e080868a3afc01dfe2311f3b9798d74bbab3bfbd91fc2d71e06ea709c659889f7e5f67957c05101e6c1d8bb46684f1b51acab8c1dc277b196ec72caf482a31e143e13acb51a4af09c2538cbec9e36c3c17c996f24f200cc0c013b90b5be6cf9ff2c37e5bdc33b74833f1667f37e0f90c75f5b6489b439bd3f18c2d421d8683f941ab1fab8dee41e471f87fa2d3bed3449d264d2055b6ca7770a1bebb1e1954cca5e64e4bce4b0ee2c55baa44915206f1553bf8b93372fc6a340d7da8f559ceffcccfd439a66184f099cced0a9e6b79c3c304b706c6187ad2958922d55995443ba5e38dece4a51f1911feb50995da39f415a6b13e6365d4b6ec6e4b2b56d9b3479f29a02d988a4585c7db28a54c725ac633266c5e6d7933777ca54c3a5c3cd059fd4344788eb0af530d7fd25bafcedc5cb632231896249a17) (rs := r20) (by decide +kernel)).2)
    (checked hd (n := 13) (u := 0x300439cb54edfb4a9cffc34b285d957b9f15e20f806af56155f0208b3b14d570229d621c9aee66562bef6647de84df8a5dcfdf92825f4a917e54d0d1befe49a48e73218fbde488e2d03d7731f97e643d75042cde1958de03833ddf51ee2e48113624c9f96581b9a2b6a3e54ae1adc5207e886f9ce4007e8faa65b40d1a0877077596144198faf36128805bc6c4c8c3ee9e6622d5aa4c049309e4bdae37c28534b9ca9e45b82cd001f2ec5fe7e942b375b9738cec809e5245cb77034d3c5c7f19c5b5736abf91399d4d05576c973c68725f13f40d6d25950712fd0f3c0266e1d9767115ab983e110bcce97cd7d5a88312e1f57fb7b7f19f43b42d1b40c9e92a12f02fd494b723777bd6c159b919695a2d4aaa24933a2687e52f8ceb985cb20cca8970c9afc894f2a2fd0eafbeaf8c0f571d8988505293e08c9f57b952e4345d49d9a424076358cb37b5f07eaee6d1da1a85de00994c87600daf701b8c7213876a234d2f42f14cd4fbdb86c31956d6d7260dab44efbd3b11ca7044b5a489abc380cd7983b2fe363b09f1ebbb46ce4e821f509d5b45723f09cff52dd007f603eacbe0b8864aff59f10ad6dfbb09ea190a57744c853a7be273f696b2cc37c6ec7d468b3a50601c28cec600dd198322ee9929f6b11c036eb12205e3fd40d3126d131a183b19c5cab0e8dd1d682ba9a5cfa58854e381876e825573ebc595f5f98c04ad5d7a8ccbafe0a8bcd0984f3288d2a5d4502d417d9c60608072f4dd31d9471cf0e96bd3841f3e8cac4bd4ae6263a056c641c77ec193e0f069f6149f173e2d4fe0076f2f5049f36f1c2bc15aa81b9c5eb02051e28e78d2ba50f9666c7123bdee222b297f2031bea7) (rs := r21) (by decide +kernel)).2))
    (checked hd (n := 15) (u := 0x20be95f71c14f80a64f1740da99612ca8740145ac918552a24aa581971489e30bfbfeb0ddb17cd8d642ffb75927d4087d90ea2d98255af3055b39678f5194dac1d3ea0df30d9f3d8f7f89e65d100743af2dadf3c7b66bd0c87dd8750ffe06dccf1214d8d25596b58e9def8dade24bcbaa32f83279de1f3dbd89e398065e7c2e479809b95daa2f1f47cc2106f6fbc424856e4144968b6ff9d0009315fc21961032e39d83e0eb05b1fbde3a7fbf41020d232e0cb7a27fc9ddc4acc2cf3c65fdca89734d49ad8588f09e3ed7186f6f0ce3d7763af4b266dbfa9e73fa275fdcc3a39cf90a8eb2bb51031185e3c3c26e92d506cb3e047c2232715c75078688f934c84de7e3fa7920be97a366af3d77f0b57fd0a1a6ffcd801684218be6f9c82a78a0df97361fd86f28c8033129e3b3718d684bfd8daed424af1dbe522d12d9278129bfaa343c8c5e1fc89988dbf5295c760cb112890f00309ef394340b93c60726d92be2c22d52a9d954277e80dd9e3964434a4ee450233b8d8c4c686e64477d7c0336180684d401972397fd7287af4667b6af83f2e363bb55033a369a10f1248ca0b0f7bfbb0a6f89676d5bbe1b22737db8660073717f9b2e4b84528009d135f2d399dc37398dfac0237008b97c3b5bda0b1b9eda21795fbcda1fa1ee57462814d47cc7c22caec5150af76b295b116a447a8e7eb85c6b607cd3d1e8e182047479e486ef347c77a109ce8c7bc128b0cc77c676791d0fabd3b97effff53451e508dd7870fc658b4437b34fd7fcb6562fa10a09b67045f216190c879e331a2796d7b9eb16d7ff66a9d91b1bc15fb0351c42ecdc7755fca67de601bc127c41016b0b2fddec43ee5c49ed9f3e760b2f048f1109717528775e7d4bb25d8031f52fd86f13d1b69845c90b9a86da7dec2acb02cadd927812df431820e49f69a6563ed07fbdf318c2971a60346ad0958071314bad90fa05d6e810d029dc2611bc42f0e674d8e13ab3961c399083434215d8b5ade6b8fdaa6d544badb72569c8b634cbb3cea471656541165017abfb37f0cceab6596a6aced243a1f412e654e952a126ba3e4e3520297c8290f4b65ceb579192c766f8c90e92241210de1bf3723996955562445055a7355b8b21e328a4fb31daaba0a13c649e35e9450d45c84d91bfcf1b19add582c289a1574abc75698bb5aa2ff8723378d57271c576cbfe87558d70060437c8bf181786028d85dc7885de39f7a9c3e5c5b59b4b4a8544f1c5d45027c5f2487b680a76b4201cc8d722ba6cf8d7d0b4ea5d407c06f34aabde0fe64ea2452c4bae6ea6ec952d3a411c4f4b6f384736a44c0015a6d4d1cc32ed783d358b59b450f2712f9073107191c8b2fdc17d0dc1a0f6c80b13caea9bd95af75d76220da7714bfa495981573a96e7e6af89247dd4d9528af3f645d8ba2b1cbc80d979771914629f047e10324cdc9ed9be04cafd64c41953a134c3ae7e0db820bfb4450a323eea91fce16dd5225bc52a19d5b5bad8bace82344813b1bd9e74487af73005d8a1acd76185afd00f9bd73e05fc12d8a2768a955d298a18552a27eb102952d61d1e1da7ca44d54bc2c2c36a439cb7e8f164bd93e1651c204b0d9b83e7421ce1e6d46af039ae0ca8b45d2353a511431032047ddbb32cad69f138a04cab65edad7c8a5afb1c6c16eddfee6c31162c4d6c74111d18cf0a755f37e740806bc11094846fc296efe4df731ad0f9820d6e926d0e27ccf94a92177d4e49c70717e45a3b6fa0b97dfb08f4345792aa533af472b36e90494f6ddd9a5124b3e5ebb564b032a54658615a0e97bb275870cef39a54ef04c84ec84d6bffdc9f3a17a0f6aebb26c0a9875ae0725b2492ab5b82e08ec009c53ff92069f25a06e159d61f299572fd55ab4a90aad2ef72747c7167619cc301d9087dfdb41c01defa64543c88483195cc8fdb6fbd21c7a3f0117a9a07362fde26699f0abe7f77e8b4a5df5d1118c80c977b247c07ef8c7fb626db2d442404b31b7ef90ad83d91ef0cfc1063bb1f9f26aa668dd3e0753ff6fcb7d3ef760cb43eed957ad854f004f14922581885b59e8266406d70dfcd72cef8d1464e0a3db88d24a78efd07258e6ebfb183dd4ef18b4f2493a6b33c3bdc1a83fa14fdcccc822590bea1954d1b01627d3e7ea851ee7bbb5156f58a93b27234f4fb4ffacf9036b5d760a7cf6c71a37d43619e5e7c2352d156b79219883aa93815347bd781d4061a456870d1f45a2bb65b0c1607f5122f3627a336a6b58077141bb1e778277532f5de51164ca2186aea803e180684a29d79dfad8b0797b935a271fcc402d3ef02fcd5e7bdcc0cc8455e9e190294423d80bac30597a569b695ad462afe67c9aaa0036771ee2e69d030a3bbcdec74bceb5cea382eb8bffa5f14af517100c5fef601db696a86763da65282c9789e08bbf23e1334e183e138b97c0fcea344416f68dbbe11f8424eea28931fc8ae580f5f3da3c399ca6869c9f8d91b95ce2af75d11b35d89259f9ee0f1d610c299f055abebd914d069042699c116993c6ed9a9c73b38db6c34313f3bc2904861dfcf6ac80f221897bd4c80ed36bf920ed860df6bf5f0c12b40427938f8ea60c5a16d1f930a9f011a7f196c858ac1a7e9308e16c3a7206e9f4495fcb25c27c05e5939493f197fdfc464a5574bf8f4aecefff5946adbf794c1ff0866c41c2b0babc44f90f2d78fad2fc4714931bcb43d860a634b258b2277542b843dc83cf8b485c6a1b8757b7bf9a3b924d9d597b4d6f340477b2f4f3294784562048d4e71a7b6b408541398f772eceb70874c6c165bbca8d9e8734267cc27c0eeba3c87abb7a9f082d783db1a5da7e079e034b22d1655349a7b511a303b4097915a18830aa24137452f509c7b2a43e07180d31bc57db0dcfa5df837dffb3b49c567ec0d31fc92ac16da226a9f49c695485a064c57e7da5b39ee40d9329c5b9e3088709b22687aea6960f3588e6c28ca349773642fe0e7e977c2e4079820cb6cb756ee357cc8eb174193397b803d46696cef7b88fe806508d3503ae2f2645da86e42abd3a83039e58e14ea35e6329bcbdd87694d7ed9995c5d5fe573a9fb76b802d9368ca68a1984d2d0fb036d06b8be6504fdb750ce9487df3aa61b787abb73cf48e0c1b10ea56b6497c7b6d2d72f0d77adcf5334d62b103de27dcda0113d6279a61ff09f13ee4e9effb8ce126eb4e41393068ac2e07c8b908feafa1bd18a20af06de9f482e700a486a12c58d529ef5931bcc9735353a157bea6c93f23a38bc4614383252cfbaa965e862f3672ef96c4e80aeec35773b9b07363bc7aae2542a1db439bb9e976ae54ec3ab2e671f25edf5342abb931427d9f5ed6e7177c2cc0c2615414585561ce472e76581506650b9c110f6a8efb0821abcf036e5aeed3d3acc17415db8ce9b9f008b194ac9ec34772c1a725a3327c51b795133d7ab2039c592bedc3f00230e538aeebbe4cde822be47094d3c68ff613280d6102f8ccff9c728d7e6d2ed37a54bd6d17da122df0589efe2804fe447aefba474d58fef2e1a6254df18ab33b31a7452d3cfd02e6e9a5d8dc7daa2302b533cbf2e0ffcc3369ba00924d52ce98b002014dfb087344a4fe0c1b19e387f94d1f0bba6e0e57823d490380b5b08283e3c263d3d3b8a5ede9e4929061dc2eb99b786fd556552fc1561aecfd6fbe2cc15839e94239db809eecdc474d2e470843fe1eef18865c90729f52c8038857fa65d6247f3cfc31af13879764bb5ed2eaa29fb48f770298fb5358a50fe9bf38dd1ab87ec03a74e90011251a41c1ba629f19876d98483d75d38b244ffbb651abd00f964707f6f5bcc54ffc8f7b255aab7157c1457422223aa95384873de0cc5319d15eb07b69ece76450dd71a8d11749506fc210fadb6a3a25291d6160f513afe5e561b85ade9cdc34288c81dda1f7e9dd0638e8265363029753d8e287b544eb0db5a813be90d5f536066582a5bc56c07a8c266a03babf1f4434ca14270470103ab5bbf112c425e5cc84ebf410fd93da8dffb42a53372d3cc27724b3219da6ae5bb5c5c7696c2d44646fc76c6b3180f001ec06366a469e08ea9e6b6cac72b418060978009577c9c240ef52618a6da953fccf9059a2e49ce6110ee2edb282cf9998bf5ad77fdb3144d506375ce0df805a210625a111a6c4ac99cfb6d486a8e0d051839516835a5903d4f767ebb2b1da185f97848e04c0c6835f7b252b9561d09d24184cf636beec997fbcd6afe3455f94e8b4349b071e60f459ca2a8bea8ab45ffad02f6d27f742a19161deb37199e661d1f192558fd38e607) (rs := r22) (by decide +kernel)).2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p23 : Done [0,1,2,3,4,5] r23 :=
  (division (rs := r23) (l := [0,1,2,3,4,5]) 1 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 14) (u := 0x117410d939ab07daf353e61cad34230f2ddc8e7913c2cd8d2dd7fecb1c7c4d72e0684cd7754909b3e12d61d025ea5daad89a74dd6f75d618916ed5f8b8608d48f2fcc7013315d4a1fa6956406e340653044b4a84c14b00c0af98d78b4e39dba91fe8c07e7afedf3964e913b7c1ad69c92e2d03c476d7e6b4d12ace13b2d9cc0661932ab023c0b1f847f59a9a415c88c5b4c44fc1e3a3f80b14e72f80e968788cf5fcaa445d90999b3af56523b40e0855d3217df2f4ca7fe302476158f0b11a647a315092df045eb333249c53d29cce2e83e03789c0d8b73e7c96dcadfbaa695cf2076f650e76df8b0e8611391af51c5f967f6f5068bad718e6d07b0a0d0e5a12dd390158d6615a82debe82c0aed378194bf58befad7677fc0ad70e214fe5f22f6a0b1cb39da08a97cdbd96f4af114370669868c8c3c05bad8b20f5cfc89ac11a27d747a48ae60154f2ed7a46da14c29edb47f6cde9264d96344852daa227b4ffe79ac8ccaa3987d5463384774125444ec745a212ca98ed5a4a984f4b0bf719a79ee115127913b6fca866eda1c3ae4afc0bbf6b0165a1b3e3bb5424147ea7ce2bf49bd7d4be3d92ad022e927d832691bbf9a9dc1aa889b0a3d3c8aea923fa8c9c59c7c0d4f8e354702d381b6bd6d374a03bd32e2672f0540401a28d6acaa223fc292d28bc981a6181ba0a3e1449efc6b4dbd15fe2e923182114fc9f477307d2ab0c6328c5467d1612dcd2402ede8c0cdb0b3ce743775d899a7777313a6eb67d2037010245cec048b508fe60c2220b5f627a985bff9a9bd1a314be911d815640ad64d8c8ae5fca3dc1b10bae7a505d7640254a4fe6d16172d00c634c1628a667786332d2327ff88a47a2c09705ca13e666bf24a0e3caa503f179bb1e35144c26732655e27562c5cc67a3178339d650044884c40cf051dce756bfed4689352b373ac8617bc7da2b2d4b8b3a97316487b4ed09ad4d553162371b9fb0bae9a891004f39afe038d285a6c40aa980dac4fce1dc524a366d0a3369f1dd3f5a66886b8843176e26c93282c0ac483433969f5aa720ad6a97d1d145a2a8fb9ede458251fb4cbb36a2e89cbfb4fd08a19758cf3f6a148bb1b6270bd5e51d438d366c01d4c32c463e29117000e2393a9492deab0ba0562db698ee6a05afad347fbe8e8d8612b7e82dc0d464716e89de193d3c83335ba639bb40612fc32d1c293a2034384a8d9908c11b3c3b385184b5bbe0c02c1958e5db070532b82d8991c5e1ca977158fe553063f1901c0ac91e44389ab4f1c16140d54e83fdefdea8b0d0b986657ddc4fefd1f74fe5d422520688cdbcb2baefb8f6c99aea4aa0a792e13a1e9f0f6925f6d9c03e655b3de336d46e4e329c97b1ada0d16801d1415b2928b1dce85a9376801632ac2c56de26a775840a85207d44386226925424b48ea95754b6d71f6dd685a2920e000b60ccd0660b1b22a9e43a5dc60b89068903501d5971aba86a3fbe84f988aa27c8d06e674113ae327ab6a3183926b59a930a555cf3e5f5e9e5cef71133ad69fd0defc38b6ad1568d05b2c6147ffddbd302ec536c2ea7bc467224b0b09373efc4d5a4fc8b2f183fecc1378589c3c56d58d58bfc7a9db412debb403d0a83534ba461206022f05886e75ed50e16fa5b9090532ad60aa57589a1686313db0d3169be6db37bc55a52967b03c096749dee13c82d66b19ec89fb8367fbdf6e3d9a6ba662ae020d93d519cdd140715bc2c6ab80874b1368bec37e942390479e3a62daf6d7d4a39099a61fb79ee19826c79d3b6ba3f9cb47bf071ae9f65dc1913f9df0bdf787448c05325880feb57a398074a68abacd41ef677285e1994f245957366f2d04e091639961ae42e498179ff4857394be6c0230d235fe10418b14eafce35f65d043e7abfbea8ff83d0e287d31958b43a069c5ff6622a63d229d262b2e5b954cf183cbab6079d49f3e985dc347cef4878551864b97f379ca737006c995213ceace379e1fa9480e0ba6f751608d4d7973c3c8bf010ad6396b5c08323687ca2dd0c3095a9c1208118d8b0358ce9e57558420017135fd365ee41c1c9b51ebe29c7a037ff6357e6cb36cbb51a1c426302a5daf27e245a74abb34df1b1939ac1978358a415f428b4463838aac6571fd2c66af9333ee5bc0e0373391194bd16ac854012eeeb56ed772aa7e3c579719ff16b5cabd01f0b780381fb4e5a27011505413d4136eb7ddab23196a038f67d28cba9acbdcca8ecd6028fbd0584298b7a9740b8dc17da5766144f6a13eeec5a7ab67efd43d91f260e50bd22b0369938413fb79ea7ec42ab25bc9512b8b2cf03e372a191008918b942a365fccd63173289328979b381401b18520042e35632e9c044165d351e1c2719cd523a2ea6bee9a02539ba6477120da1836f0d299a727aa95102df22c62909e13a91c32b0ca9ee536cf65b99273c18d87cc09e889c4ddfc84392fccc9530d09817d2adb6f6f50b9c00fbd70d2ef17cc50070c27aff201f235d8ef0daa91dd5da7233dbe7ec47785a3f1eca7b67f88d3046be65e2ef0261ae4412ef9b43bf67c035ea9d3ad0221745faf534bccfab394979cd53909273d2d60a8fbb57f2661aa32a4ef0fe7c258fedfdd9f5d33e12e60c99eeef4d2b89daf0460817ff5eda92e65202fb6e0ca5c9619319d1a4e163df6d0bad80c8b3c00c673f5cf7f13893c4f47566c2443ee6bbd4f1fa932bc6b574b6c17a143988b195f96d2d4d574e4471806000d6a2f39bf13a79d0b66d1be3a4e54e6156edb18c34a0334ada23dee3bc201bc2bfc638a941275bcf8e372345730476610d5b778ba0c223cec5dd19e1819c864df501ef87e2571e8616c3039ab170f755e6f7613ad488f575243ae3b1b1c07ebbe8e8643f4a26956578532c65b808d0096e8824bccd2b27872a39a4d206bd132bf560dcdd75134d5940091326ab584a2a7dcacd418ff3fbfc8d3f16a80a9141cac8b8640603f255368087a0c38a09d368a43cb46ccbe745f205ff49c67c550d8c4067b07076c6ecad31ca7aa73f8a6528c2db65111d6d420f57e1ed3e2da0d29542cce45b863ea5dacae49e7b3ec02c34b3cb2c1a9bce272c893bdd65803ac7da75210c15ea8e6cfe509180019507429de719169520acce9e42509846ad0121ef3b2bb6076ca5b0cc11fe7094007) (rs := r24) (by decide +kernel)).2
    (checked hd (n := 18) (u := 0x5c3cb32c0c2f59231b0208a0106e453b13ee120b23905f6a77892b8268ff03bad1b8e6cd7c1322d80fbac5a4798458e4402c97e31f642a90eacee0fb87389c745ba44e5c526e3da00c658f2161d2264e220ab242ab612add66f5b4e85c7d4f6489f94da66b00fe2fa1baae0c3af0e660fbb8bb269145b162a7a3e6f71af1d7961669f8e0a3e2a7b7719c78a597b2e73835740050ee215d17e62a8ee7cf7af220d4ec4ee70558fba35f96f9da6978d00648ff54f13cc552c316800e125426d459ded9f0f7ab266501172b178403203f3c9a0ada9f37bf6457617a2f672b8d81ab8767d9170ef161b271a92e0b0e398e02c5621f59c32207b598c23aae40a4ad5c0eb90e701bf2e91503f02ae33b7863c1e7fb2148b420d0eb5c086fc51f102a17c20be6e0de4d079520498a0766b04d865e74cc6ae664ec56fd1118c6a0a8968214b94c30fb5a91a37d25981b007110b10639de9863e6f4e75131e0bc025f441d8345697bde97a2bf7a5946a3cfe01675fc572f60a2a64a5841819718bc881cd169b6d991cb8f43fc429547be25e9cedbbf04d06441234f29596db9d9043f98ba7ee7e0dc4e5ec755b5dca8304b79fae5c642bc28927f8fe76ab863bd63e46d2b4d523949196f08a93c400e776ba27df6da6a3c9f671171c2d5e0d1278dd5b83bdca6933cc90d3b46ea6a1faf3f81705dd3b150c268ec46668309d5ec6212bf9466bd9b3a822b7d991e11bbbd594bac83cb62ee1d89325885878aa342b49114d8c589a12e6efcadaaf3d18bd5f73a2f0f8700c78cb1ca879457f63f8db56a5759760ce605c9211027587f127a4cff1cd1e777d023f3caed34af4bd957cff9f725eaed7833cd0696cb370f2b6884ea9d4b2ae3674ee8c953a82c003cdfac0f1abb90baa083859ad515edde55e93820ca95efea8f57ef4969594f9aa2438e88d4ae497d2c10d34bfdaad80092bc3fc13e4d5ccd557327d5cd3527606f3cfaebc2f453c7fbaa4f6570570f0a650a1a2c853137272801a0e7cafc434ef98fd8c5d6e59836d3dc8fb39f78789849a203850173e8d8083331cd5074884fb11af347ee0d1035e2461a3f3509cec02a6cf39d4d82d618429a5dffee2ca45a1105bba28c4448a03c9a56b389cbcde091285c0dc852491238ebc0aad8b8e65ab89b1ab3134bba162448f60f5ab16975df0a1118cf5b14d1cf4c86a2d7670a2c68cff4130e6e1a18800820d63797696e287395f4190b8fdc129f99c62c48d8bc940756780f8f4cafd611c3e4a9310008f63e44c1ac56711ff437584aaee2b465f5b8a1b3fd7774de99071d58f0612949282159249b20f6624757667acf79db81ea1dfc6a375fd779d3d80593284ba3efc98b57525488f231d05e17a559bd9b72c915f0bf60c4645776867c54cb1e5779891ebc23315d859b8c6b5592a589d709af658077b3fd0e05a118a391bd8e5ba5b4232d3cda2517d7dd96dc47df70e5ac53f9a3718cf6a1da7734b838dd7ad3037923480165057ade86e130a7237eb9dbf61590f5a71cc8003183d25406c2f8bccf82d34a38cf00f90afe384caf4e08e81984eb012967a997faaa8f4227b7afc7a78ac160bea2a46c449ed848bab6708a4020a8c6d879a4b20c862c449296af409bd667c76e9af972ea6ba2dd19361a793c02dc747b2ef97efaaac2c476b025bfcd4960b8a40d0fdfb8dde8ca82882ae6b90979e181e5d7b5ff9fa2ac1994641eb33dfc47b793eb8cbab7fe62cb48689b93c6152e0f100fdc4d09b65ad13440cd0536cf2a6b8c7a2a96e1f7febd7d2efbe49532fa4acc292975b19832a9240cc6fbc7e07625eae2024513187d39a0427fbffd81f628a098fc3fbd40adede1f0eb3f89f71fd0b836410ced982cce29c4c4134520042eb69ea7e21c34476bd34cc5d13536813f2873923c22d416584cd3f5875e5c41844790258e7bd10b7cdfd1433337a6f6a40c31bd13f3dba5eb70a5a48a7ce440fca949825da08f0dd4ec1843aa2e543c19054b5781ca77b5019ff0af856b093ccbc41d247af077ac4a4719e7b4a62fdac7c5b76f74987ebb938dff3a3c045991886fd4d8f21a6d56c84fd3d7fe36195c7c4d869a9ffde8d72517c1c51cdd031003b526bcd0d3db5a76a64046539ed0ac4d6b281ea6a30e5af29fd279e4660286cfca7c9fd27d17d0808b6223a33df01247f1a1ef9152e2ba9307b4a2581c61ba04a23da42105b59020375c1c9759d57c0c00eec70cb36bfb30db71d18abfa71d5f47435e65defb4199f502dbb7341b47adca8c8ea7d3bb0850a2d14b2adbdb03243b5d7764a2013ee7261b847457009ae0a1111ba6202a812d8c7e31cbd543a08178239887636c7274249a1c6bf570b57647cac5d3b2649dfc6215a8096368a3822fc8f18af2b7d7aae65524e047977e2904f886840137b92cd6321af91c169d953a345198b640a7b7a203853ff76b6284c207825d3208d5873b1816ee245e07877f7191dcba7a1335913dcfc0466ca5ccf7b4062de544fd3a2e50c4e78ee05534a2f4d6d43f27fb1d98336c961756e96c86fc33245c2ea0d6375b178a9df586207390d0a2802ac390ca8d9fe3685919a4ce4b5dab0d75ccc4d1d74ce6851ecc4c95dc86e37148f505253e5a03e1f2424f347d4190a0a655d247e01e36578f4d802cce91492ae4a1df2fa49f27cbc7057106af77f718b2065c0d4e2b06641ea7b599ba31bbb75a3b634505c59d3e126c88e3f81a91ee8adbe8873e044053a886eaf6b57ca29fa3a10897cfb67f6c637aa0df76a0675b3eeb8e3a3691bce75fb25cd8c189a9aafebf5852b0cfc3d5d727d47f1a13e9f9f6148f8947d8a7f584886cc5bfcc9c350e04ccfe63540b3976d9f02ebc6e9806bdd01be3da256db41b8702b057ac9d1bad3c1a2fe5972b8ba4647fe1a374cabe1f7b6b98f7837e60fd61129f9256905b3b2a25072d4102330fccf20e875d0cdc3fd1cbfb6ebfe5eb16d2805e07e6222a6a590948b26c635320364ff1330590433debeeb3cf6393df422bb58677140bfa8ce93dc6abc8ed0d3e4d19d6bb7114e7f392a7b6e2c316d05807cc564b115cf1d6792d500ad93a0b18cc86aefaea15cb5294b550fa3e7d2a94f5ce97171740c2d7dabaca853fdf8edc8924b9b42f9c6c1b4add12692edd18ad6a1fcd3d936f1ff67312e01431324f44a75519433678291caccce403547089203ec3d9b158c89800f937ab8af10b806553dfd2ed1ff42bc1f2c6fe634676e765a7a8553f0db6fbe954c2d2ad4976856bcef48cf209fa1ddac091533a810e7324b204f7185c5c5239f71537cc039c68441b8ba1c30a271404154cfb597eb646e4be60387d8c01ac3d98804a76874f19c924d7017c02a47adf038c192e2072e404d79f77b127c71b61dba798d85792e7267acbe9ef5d2b40594941d4a21a349eebe79e50fc6643826686eb8da760e1beb135b16bd83497afd7ef6b4ca1144e284933261e7da8539985e83d272157f19ea0b11fdb9d183567e3b63d55e262e6a67cd992fd74e0af677731233f29e9b0639ede8ef50d063143762ee7c645ac01e53fa59a40745deaa5e772c8e35aad792dccfe5b3a1d7b5078d6a2b27f4646784769d8461b46bef1d57d825d1e4df8941d1fe3f751ebdb8ed7f3b6c5e507ea36e5225e25cb0d47420c67df62a95477cbd93d418b6e126396100ef3294d0aca42dc8e0c64cd506dbd9569dfd240e626d7acc747d5260b8d9855875e1a3d80b4649579018ce12bda64610be337f24838f5cafee704631b9b837d9f8d5540773f1e19ab74d8e0805780811a797dac25f2ccef06f0fa19b5f4b2b1027317feae144b97111d97e4c00a82eac8a27cc313077ae2bf7e2675f7d0cb7f6734db651d4ab955633c5d2b165f6c983e9082bc5c65d68bf3c09c37628dc06213feef2fe9fc1a02ad0103d1c5afddee5e6d0125ad13a1f3b528e4b36b765d87338dc6b3a8d1f093a0bda71dd115e1d1f1afd486a8d9048471cb85f9f31eb51e96f4d22e871b9910c6088b59c6234cd64332f50cf637ca8347165361fd81cd3d07358ae8c198d0ca25d15887d221993834a9953b52d0abb1cee168ba0cfed8483cda36fc777953a437857531e8c2785557d19fde479fcd151856d2d18e8cd06f746bf6f88cb0848968fb3e67830800c26a1446496e0718d299688b317998e90696efe5eb656784a35c92e525d64df39d0b19a1d54483968d4ef9e207ead2ef08fd36b438eb421d012e1ec8eeee6ef4525f1ab6dc430af7bc1c87aa56df6ae3237b79cfad3f78ddd1bbc23b46be00205908f936bb2be502d2bf96c8ade7195c6c766e10c6572be7bc5bcccf00a0498d3e9f55a29afa2d31944862ba27621c12ac6a7e7bf2b384c73963c3147431a82c626a03234bf43b7c787cbd8c608f7d0269d199b9e492328380ff5c4be2c50cd967220b1c3bde4cb0312bdd43091453f26b7036f56739513d985d62188e763058abe98482d49902b5f64ac6ce564969bad117751f7482ed894d20623a2873cc300b410557e2f4b482faa7a98adb72c12e993cde87aa29a0ec406294b48f0623e0dea503ff2bd8a3c10ad676595dda0ea59c8b9765f116212cb512c895f5873e7fe97fc) (rs := r25) (by decide +kernel)).2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p11 : Done [0,1,2,3,4,5] r11 :=
  (division (rs := r11) (l := [0,1,2,3,4,5]) 0 4 (by decide +kernel) (by decide +kernel) (by decide)
    p12
    p23)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p1 : Done [0,1,2,3,4,5] r1 :=
  (division (rs := r1) (l := [0,1,2,3,4,5]) 3 5 (by decide +kernel) (by decide +kernel) (by decide)
    p2
    p11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p26 : Done [0,1,2,3,4,5] r26 :=
  (division (rs := r26) (l := [0,1,2,3,4,5]) 0 6 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r27) (l := [0,1,2,3,4,5]) 2 7 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r28) (l := [0,1,2,3,4,5]) 7 8 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 16) (u := 0x83c0f292ba4a2bf2681bbdd6014134b3c385a3de7dde0223edcfd4b43d2fb23b192d3022da360f3c32ab2f91879bb670b7f800af3e0d5756b035d61e0b6d99dd5706e46fad0e0426433692541fd8a1ab4c9316b62fb5ed17690cfcb6ffc973427de4d0b490410da533e8bca44088228bdd7eb43c9399ca8731eb2bd2b73cceae8194efab1f487f9b64368cef47ce12e5bb170503a73d55def5932218914197a2fbb951e9bc1eafc7a016df897d40446447332379d77f53c02237b339dcf8ad453b7e884671c338635aa97f874ebdb2614aae78321b41f746ef8ccd1ace9f26f19c533168ea70ca6ce26fd62a8848a481d4c826c25ee34c159c9102156980521da9e14166dfd08100fab978e3a09b614dcb2db7a7dd2957846684c6ed83fe3bb547889b81d1201df498bc78a33bdd35dc8ee1bc39145e379f8b27f94061a9176312494b66804d24dd2590db00cae5ffa927e627a51a17e5d0784e437fe0f67f7a0966760c4c84eb1242b8d992a58ae3e63cf8e9ae803286dc5fee447a7b6523a40ce5a9b15cd5c0b4e8562647570897ecaa629a4116c6ef6cd7514c285f664b1ac392219352be7924ec405a9d55947952f342e0abd94c045f60aab213a35b89116f21c926a9e060983e9015875fd950235d92cbd7401623ab19c0851b3193c0db616b1ae8e5eadd4451ecd444df218c43988f7589bd790fbe71d1917df6c66138b421e19627cf8a8bc16434bc56150f7c3f43353b8a857d014682cad580800e0957906c8fc7290e2a054ad1846bd06993ad5d1fe980e1e5060a6ab8c55f2f0df9a5e19bd498dd1a0d9e7114f808fd8bdfe9450530867cd29e39e6140f5bd11eaa4bb23a5007b33383a9ccd42761e45b0f1ac9a1251fcc5765592be8cfe3407d655c6ce14d30121e0ad6358e84b451886c38a2b0ee3d80defd8324ecf32cd3e281f0af403d3b97be3fd80f1ec748309372159ee0dd6d4586627e70b2dfe06241ce3c2ccd834405d853287b316c25587e4ab9f15f229824902801f3611359a55054fc41c9efe711743fcd17c16b06fcc359bb5e4ae2ed4b89e429155f36b11873294ecaf60713b3c20746e208ea0d2be5056ccb5f4dbe2d99791c6eaebb74a166cce37c8de38b9ab882276719a4874dd18b5bde8460764c50ccdbe8ccd468dd39db3a7667ba95bbcbba6078a41c429490c072e969876e7ef087d77a491dfde5d31974b41a06e638a84e6f100b82bfc6456669fe15bc2dc4a9cf61db69bb199dcbcc8cba468e2eda903a2dc7ad6c9ce43360de27f2a723b8baac0383438cbd9b4039718085b0508a3d7524cf59c771e5ec777d9f8efc55b63a181cc2500e0aff4de0032f944f6e17828d41473e7a18858ff51e6801106c68f29a402750d9e8db4eda8e4cf8ee016ae632de043e0b4b73ae7ca0d87565a9219b7fad2196b001acc8d19bba807ec4223669498dcc2a9f64f20c652ca97cad663bfa487ecf90fc782ed8ab9e295c8bbee8d1ed428f59c9e4ba87ea0abcfdcb09e34fc8c13df407b0669bd90e902a13a52b13e8520b833e5dbd5974a8d1fdb2e5c2eb6c912775f71ac143fd85cd1ed33184c9ec7f53308dd61e43b0ae6865669342717db83a3fc07afc4bee12eab94e334f0114da3ab07ba93a236107254008f9e6248d5064efa10f2e3488bdd9bc10a9313013366534e92f1d03242eab59ab12d636e66dc3390923002c0a05b89b64d73babeb253db4a2d505b071e0893b5dd91ff35fb5a9d29fcbdca9508d9b5a0d4537c03fbb16a704bef26fbdcdf8701e48fc695f080c76617a4fc1c80b9b93a9982402402e8801f6bf1b1a2ea498d5e4b902a50a02ec4ecf1bc37fa399e72b145573b1d67199e0f7a5411b5ac76441cf6059de3968541d4a0034f194b190a27446a3493ba0d11853e167c5c1f8f5ecb3c92e5c849646f920a7c4668f8cd4f3b85b5e1785693bac07bd8a29980cd20d6ff45281450735e08565c02110af4c83ab991e6e09c99f25651b2eac11ab55d25bc3461ed87674692597c252dece79fe4d6c3b47491c71b50ba7e84a45ba3d098087a8001b22540519416593488c91d4624f7802760438312dd458e9ca24806b01b6c52f95ddeaab325411d4b19b0d17cbac234c1e9ecfb0a1f4bde5efc0625ad2664e0df8df2a80c829954425eab2e5e57f42d89960bad15b361a9b97dee6569eff7dca5d50975b6768495b034e3e530f96eeae75daca91202d225ab39b4241711c9ab50998bdf80e5ae89483d7ee794d688d5c34e15548673a8e561782fd9ce8875dfe4cbb0af1c59368db75588a1ba204f7c7bf0011d31f1a8b580466be1a6f126c6e42d9f03e4d916c7900341fb3beeec535da8204019185c23a48ded2de910e18335039e371733032bfbfe93d2665dc6456de56ddd5daecbf44e9caa84aee3111d8464a54e94e28c4a06feaeb244d69d154eea58e31418c3b07b63c34aa27c0ddcf40d435022837a3908b026891249198bc913dc43f44ed1ebdfdac280d5d557d1b1dbbeb852da9be0601a437ebfcdeb84c7ae48073cadae16ea5c41ffaade3a9386b78dda812c5a73dce7918e8c9b0fdafcfc601d3e1d09de1c0b9c01016173a209789247e7d920eaa0a9474c81ab7dc409ee04c38e1f5c4ee658a4b8529e8f1e9cbcd601d110c4da2e5864e0b4fb607c64efd1215142337caf4845870973ea749aede8f85002e03775114) (rs := r29) (by decide +kernel)).2
    (checked hd (n := 13) (u := 0x4db1cbc49c294c0f85c3df0bdb6b9283c9da80b1aaac8bc75c6b9c9ea3aac3ef3a17810692bf62c8fa80b6708f12f6b3986a6c69e505d1e6f79892b2ef6476ca555b2d2f54a1e781e3cc911dc0dbf1d6a4bef0f809b6d63e1fefa52b4e715b4f644eae1dd036303e2856a5bead6048440cab64c7ff0dd88c0f6ef6ebbc72bad0f9307a3cc0be6b498ef23cacee7ea6eae65857b12aa8392dec931f3ae6fdd698a959c393ba1a6d13705e5a63abd828c97e6ac77cd1043deebc7549fb2705cc75a92962f661292054020e2347c601683553a62853aeeba9ca69a2cb627a2279536c08a1ef898b41419d4d704986524f3a7dc1c780e91aaf1153591fd61718aa2c9e864c871269cf850a95128eb146a3d74ca92e8407f1d81bef70082c429f622920cbb902daaf9e79a3b3ad9d103ce86a1135dfa763a7a31a1b91124355f96e99237de95d003bff6dea47b0d43f0ebf24738a6dd749acbeb598e2ffa2b98bfb3b163f5f5fc8f7712b29ed9889d15a91a90061339792c305d9b1a932b5c493c4c12faf1477d41c8ad910404abe7742f26aef2971e1b341c7227eacc19b40b5046c570a534fdc5357af821a3654d15e1e1b159df59608f510e0c148cf13b574a13dcc520f6fe8462a0b4e922392e41ec43469206378e664f0e2934cedb56e0d0031f4fd34ce09244d3e56f7053af0aee00fe24b320c7ad0445e61c3baecdb86c3398fdc7deec1d59f0699eec5e648bab13c18dec9539e50b54d5ca7b94cc652d1dd3206b5be0a9f2fe5af47b6f98101689094eeba91d09277dbc03f988b6944719c82f31a9576de866e311022c446738c452b663a7bada3a4a81a85177dc8ef1c4135fbac9b841e5093ed178fce371c4e14c126b7a348e3ed858010df4dd0cc616d2b0ce6aa323281403d14c0321c7234475f1d811f93ff653602ccd787a3c8106531a25979316fe385991fc016c025f126604eab1f78f09b2c3ad50e02095eb37c7dfc38f0466791814957a84f8997d7b2198acb2a6d8aebd99147802150680ccdbbb575044324fb442406adb43caab684aa701fd780dd7a7c94af0a0f75d1869f79df27e41b7cb926d656af7a871c7dbedf0604d8db1c6316804ebf3ba85c75c85658fc703e302abb3e772f933fb8cd5c38634674944ded91376c6189621d52969313db312e2347555dc432350f8eca217fe4e9bdc95be8a5a5dac9f849b0e6017e9fed356d084310ce74ab55fe0e07157270dfffb1e562bfd704494316d522944aef2eb83a764ca8ac7840e29f2f611c804a3cbc90a556ffa602783d5aa4b5761862bffcdac9fa935d9e857240a49e1040e57e806250e13bd3b22fdf50a0db0a456c3a812b1ff239c529c0a86c9513d3e26d9f96c546e9f76d54393d9f42508f03ed08c6638faced3613cff373946ed0762617bf4ae696029a7910eca97df8cc443ea76d42da73d2e7ca25e7dadcd850b3e41a5809fb5bae79973f91d81adc0023d68d9036eb68ca277153f9307514fc5c6602183389030b1cbb65bffdff1abcdc42ebe20bd73928a0be7220e6c12e462fddf4057a154343a62b2b3170c958ef4e08347fb8517fbd72bc6ab201672b17982e5698db5faabb983a65b743f93971ff05e395c47f5e00d4698f39be9e10c2eb23f3c51775a9e861ce486807f8af595639b4c9526683d29e7fb5325bf6dc1b00ee6097b208494841d366a242978a6349a195e9eb1cf8f4f3a6729d6529c735a081726675f4c39774291480982fea88470545ebd7a720bc4d2a7473af2e6a7cf85385537b4b950b4c032a996e4b57646099d739491fd9a9a6053e3ee25ca2a7ad167b51b19881077aaa7ac28361c28afa5605e5f11c14902baf9705ceabc4f01175aea999196e2340f3d48a1e87ddbd6f4860a828461052e49257b17d366245de01f0cf0b53e8d409c5421d338f51f4305347a36e2518e22af41c81cebd36931d843860994a345c1e94337a6c454434feb215532b3a59936c4fabd0804af5f8c03500c1cf257fe49cfd0cca68efe1f04a61398cc5b32d0fb079c25de4caa09c870c246512e79ae75a63a45409de7ba1f68bef59b65d8b83204a1d7778701d3c4b559fc3bc88267c4e978add0767cadfbb8986b531d11d99e0c7941133db475409921ece96255d395c8c67a8b84252389ac59fa2e15851b33ea0ff6d8aa79e5a82d35ff295b5b8d9c800b925f7013422d4a2b20d1d457e880afcd1ce993ec778be5f14c04eff273ec6fb82fafbca4a0a059e9245b14249ab8b26368cc8bd86b161c1818c6f8a4d13d39dd21db97c8c0169f74858d2d35397a0d313b40415193e65c9d095c839ba041aebe918d031dc99e7431242f94b53d2b304d7c2f89efb59bad06ed86a1fdae0b934b790f36224c0558b902c1a069079c2e33dbf478bf9cf06fcc33f4ba1ea0e1c1d04e33b46c520e312cc3e3c3ff4a250789ccc9e2fdc142ed68eae3c2d8d5ef58c217c613bf6c63ddfe4d4ad5389ad9aaf62101191861604a8730e546139fa79dae38b9713374d658422ae7aaf56f3537b747f25f96708e791d9cc8a15874e5b52a922cdf5954a3f7113d74db02ef68df993c21c842c946d161f583117288c8534cd52a1c5b44544f8fe303c1cd68cceee1d1cdcbe358ca1e60c1a424253bd3fd64bd5c2110b3ebb66582eb5e59c51b242a06d5943897ab4ecfd8f93def9c87b4e8388e6352069841b9679a9362a47d71756bb3aef395155afbd63bbc9629fa28f6e56e3622927840b990879d59e956ab258bd6711a1e4d89f1ee8613b89e2aa1aa18d616de9c09327a63988d4b3920e9a1a4943a4b8a449173f47cf48f4f7a30061a2dd49288a711758b0d98638e85e4edfb8849b3ef1845ec4a0ebdf2b9174b722975b7eaec3fa67defb0fff611786068506ff38a248ef3aa26fba0493492d0d4ef00ef8470c9574bf755c6da85ffddea8a7c1b9ddd1ebe0a2f221b9d52b8f6906dc0597c1ae0a330ceb4c7fcdc23ad4e37cc575705a96cb2f5745d83443df1eb4b424405f2af3fe095c893a7ec8bb5820f5ed7922f7e8ae08d83f53b24da9809ab75a649d25e4e58915d4b673cf2e3781f1a4c9ef3c10995488ba9b3ab42ab78149895e667484f5842f91cc7bee74ff6e8e929337b4ee8945aeb6b3bba41f99e0e3b0e300efeff86b79f5ba7abdf652a75705c705035316c5b9b136b546aa19d2d32a6f32b1d289970653f6c7205fe45dd657ee605c14b957835678f4d8e06320234a4d0e7ed09448ded1d1974eb05e22bdfbad6381fdc49c850fdfebc800b9ca63eec0e3f82ecf8967f4c77787c3491b7bb25f6b46c6ed70d024c96777ab91abcf2828c18defff0eea2354ab9715a346b41c1562ececb36121518783992af3bcc3389eb962b6c168f2254bfed8976a55122a6e7876d021068ee532172d70ebcf72a3bff9a4a3fda6f1c56fb88d5a6028a787eb498137f5b74d279efe35d2ac0a162b70c08d701abcd5c5d28206c921a143970fa5d103d0e76644645c7b1483e0296d18767d6b08cb7186df024fd573ee1fb4509babdd30c47b238eea3d141d714ac551d12c9ca105f0c800e80b1a689af7078f2beadbaefc93fd7262a2304938c9) (rs := r30) (by decide +kernel)).2)
    (division (rs := r31) (l := [0,1,2,3,4,5]) 4 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 10) (u := 0x48e80302a50bc333f64ead40892d999f1a6ee1695c77d125cda256dff7fe7a912b020d239cec132687bd84686ed04abd01ba6cd99380a03475280ffc563574fb20add879be8705553a1a9bcce449702f3766367785c93c0f6d405327d94604e26962384a864868161dcb9ba0c47ccb1e28d72e1d4321e79aa8394b4f8477b11db80242fa8322263b182a10974df65bda0957b8175c1f3bea90370d39007da22c77e696f219e5b6576e0f92b8ecaa141b6309bf9856d951815d1053a091276af6bbe8bc9958619654681860c0f76effb87a224b30838a72f7b80173d2a2956339be2559f128c285824030ad9575b2eda223c37d0a9c78ec98000bd45318057a476790b5f703af1c71ea24b74ff3a949675d3a2c3f6a8d17d67e8c83539e4fc5f02957d2ffceb698bb7e078f9d8916a38353bbd0aae2b2e1f38eebd6687a284cb67777e74007177285b4f7b957d798ef4a8d6a8131258acee31ed3e38d6222a555b7ed113e55738256a43245e1162ae56fd15f10d5f7c1654915c3f8688e44262c72a10edab08270bc5ac909b305f32ca382ee1c45295363dd79e6a365ce4d3dbc9adb827b6bed4ffa7183bac38bf56bfd78e96e4a78117c5f3dc4d7633816c7203e5a897cab4a2fa5ac898f1d13a63fc46ed58245398879e13514a990cc7d8a17cc3290d5df849df45d2b1e5de0ae6cc2faccd5806678731c50257f656031e16c4213409cf3ecad2d218dd0e79483bbd2d2d38490078564ada7207bb76310439b5) (rs := r32) (by decide +kernel)).2
    (checked hd (n := 15) (u := 0x36b58b4dc2840633ec6bd757bb85d12341928be68572dcf5eea0c28d9e7fcc01cafdf5548e3114493ec19f6ceb2f62432b1da102e5d98b09c89eb6bf5e491edbd7ece5b4d8d897264038be3383d775acee793b9cea484c36927a8d1b1b2fb3ecdc884afaac0d6bc038457b3f8d8567e76e1792d864c710e5323c0ad423f4da375dbb1fbc6dc507fcbe7aba5aebe1732c78bdf792e37bfaa90bfc40bdcc477fd83fc922dc0409c2f4c91bebf6e090e8ab5ce03a6c956a70596b26d624a36954ddc62061a051c702513bcff4620249090798ac48b760358afe821e5fa74bf54b4c2e03d8ca6a60020cc35e69f712a0b94fcbef881fcb703420fe04e392d0c4f782b3e4039cb5f8d5c7aa48f4c1d9f1ee8ed79f052007c6bf44ee8542710410eff2893d61f0f73d041baa66b349ee0ce959572f4ec3138e66aa7b8191f4925e2ff9e412e7d4dd7d816a4febf0ba5b1b7486ebd3412f37aa157743db42d4cbdc74ef04244f7b54400bc14aaf71cb720fd7c3410a61aae21af310c6bd4b19ee93cf4a5b2f2ad1a134e940550b899cbbd4874264f902308cbb9ac126e817ff41b070905dcd76bacde3ef3d69b44aa5f2b95547e975ac8f88d4b7e5bea01b5e36084bc78885c693697b90247e3f9c3763543f12c09f97b0ed8daec24cd05ba5af4f8387996700275a1196e66e22f913d48bae866ae9695df3b1c8021053b0fd1778f2320f26f2be5926a2c010b79ceea74c4e0503db5eb3c26710083ff6d2ef08ee7d18861e68825facfb5424eaadce751270e3084d6ec90262674095cf9d38457037aa9c1148421b74304fe93d6e9b0989c7d5b02ceb55f52e2d57fe90c4d754cf34dd8fe92c1d4845b0294de72636f44e27394c20be4cb2c0e1798b34ab7738947a89a29d0f63db377c371c22689bafda57fefcd5ea49a54fdf753dfed283e0009e63fc342b99092c66a845107ccc367a04dfe3f56d69e2f9f0f9dfee50c185df70a56af4fcf1f98da5c6a0cf2696565337e4fabd19e2b43a634d06a143d4e05968bef59bcd7bfa6b664c9bec1384fcbb0fd98bc6b731c139adbdfb422b4442d25615de1db9a9d5a4711e885e4147d08feb493b6b1ceebe0d0b627fd48daa820c4f654edbeeec97c2defeb7c586e1e609a13c73478f1de86ecec3ed9beafd56a9abde8c4cc1aa37149380a94109abb466ca69e6dfd3b4f48911413d73deb48b417f9cbe968c3ed77313ee7f1cf5f836a2b056fe8e8fcf32cd57f49f6adb51a63149ca7fea9bf6d50dab43e8fb0331fdbd7408c9b34636354983e565686927a2169e21532e825b77a590a8d16ccbe0f0113d823a757191800deb41e8ef0bed0e2ef87e78a9077bae582f8e417a0042073ebe1b3f9ef2f7a5c27d89a5b5b0d689ce3de9e3b4102e2f93a3cad5e912eebfe467acb4414f2a3d2333344a62de25398f38c1b7fe2f7c2a6c6edb61fc5faf098ce3c1e32ad249bbcddb120fb265a4d1d2cd2060d9af5b89f68f7fcf72a3a47fdd89e5755ae2e852d5e96f8be739cb778cd2bd832031b041f8216a62b3d370e5febdbbfea3a45dd60e0c48fc0f4a166f094b03863a4aef2ce5b37696f2adab060fcae7b8e98fc92e48c1e732896640e9fbfd972f6800567721f99af42d5c1b4d7a76d50fa24df9e218f76c901f66db95bf4b54b434ae725bf9fae8d2c545dd5c22a2c8d0796de76ba5d7c8b2ca68f86e35d87cefc103710794e90f932366cfb5f8d6cc717236bba6bd00b1b9c661e4c9fc06884e2c1c154a1934444df488705c4c1d6458cbc6c01958bbe6a8280cdabd914131a4a9df6da554d0bee31b8fec69d116a03a131ee1a54eeaa75ac791009875eeb170877835271f6727baa628b76c5796ee1c53b9784ef95da5bf66fd0ee3f8106a02634d91570ee222635cc1b2af20c15bb3846fc9dcaf4cc2ff03525966fe249e43cdb4f8d10ad25eb6aeb5bfcd8abb8a608cc6cefbf6622da7c4da8cbcada5622840c8c49535a0ea5538abcef6caa3f4a6d1fe7228a75947a8864ca33dd4b74b04b40f2cd99d0c72eae639b661318a82f1a51a01d1b59cf3a5ad4eac3bfaf39c4fb196af5f277a2cd40d3abc9fa281101bec0ccc02f433585bb5ee2a63f4ab360835b5ccded1ab5f557b048c6eeb3b9a87d7d5336f6ec9fe8ee849339307359cdde0d1b64cc0397b5c099724660c60cfba8453556ccbd3b7ebab27c9f3e25f14eea7a487f08d7adebf8e8eb3073d5ac8eabba842240cb4b9ddf7da1236d9ba3223149ed316ba971092931cb83102c0308d30afe495ab38549801781a93ef62de5dd321e4da0098ad9030a9bf71fdabd34d6bcc985403bc2ff1e7ef9744973c7d0d506efea4f72a0cf5069134b920f59790004822769e48ebaaec5b17026c9b52dd204c54a07c09b7b8f9039120deb12233ddf55b2ad3dd175141e19ba8d520596cc519e5deb3ed1a58732d95586cd75bf268d3ef4fa91f8b1e494b0913217324ced0d2cb18775787c3dc4c2805a7cb5f8dc5ae7052f826be8893a301c4e511fbacb7bb5f34aec516acb33adc5af320a02ba26733c302f3e6a042ff33141c164be982c872d7e4fd6406b9b1b8b166346bdef7d4df67f4cdb11aeca06fa29b3f1f72b2cf47c617661b34014a2711ba7541d1587aec88c1790a4a5e7fa7c2c72fc17eb9b87d8dbec807868b009f73131c56f13aafd68e0888bbedf12f4592291154b21b18fa106af0bf7d7e6942edaab8237aea125f5b677e63e10df3fa3d22dbb7b4b892502248d058b1ae3c0a0479512df2e2fe47c574492a89f4415a1094ef6065f204287b421a436d90aa8f12a19aa89c3125be4c5feaaf183ddb5dde95b6570f95a5ef443425463bceb384749f4bc83a15a1e9095f4c3c36e8d0048612187057d11546636a06920070a18de7a2701998cce8cca396eb75a5bc9acbbea07f68d2f504272bef05fb6b7a925ac7c719f9dc092554775c344dbdf0c81ebfc10e49b1b82e11f84d41549a9f1766c17c8c2a74cb40085814c7dfc2560c0e3ca24224fd4b9650f28f524ab47fdc630dd274665595a3cd9d6a37ade19995da426df1286353ddc37058e0a48a77dd56712c0fcd61f63167d08c584d75b776f23876d0dffb6bd1cc4104f288a4dc4436cac7374d4c1726d545875fc6350db48e3cfb1c98fa4385fbabc3cc0ab0490034562041c7bafdccdf927b6d2e8295a9e655edb2971990e7afc094ec6b00bec14b0d963c5adcb02ee3a32931154ad1a0936103eb044599655f173fc3789d0f9aaae9ec235eee9099eecd9c6f55c0fc68a0eed7d9bf9d720d44fc271433ec00a396b7642685d302ef4cc389aa5d74159092de08d15463c0857d67a2c584d8b582bf048c18686b7f738c424f76ff17688374d18c3d1e16e0d4d44dce6eeb07e0e12ef45a537eab5cefa0e0db6d75f39be2a05273bd4e1f06f356c73b6d82a65e054cd05abff8592cffcf7ccfed20f7fb25b544512acda29c7903b4d7178a537f3a6a247fc84b812b5537b98c8f029fb5f97d48307d6656f064adc1a940d3e9b8ca65ee1356099fe534f429d9dd206f99154002d41739ca8436dbc8b80bc6e1186ca894ae4627437776fbda75a6ad329578f270a1a0ea32732c8cf45e577f539730d56468ffa1ce3a6c7255244028d306cdd170405361e2a93975dd3ef5533e22b049da4d4019dc31681143feec5db70b76fdcea5d035b3537f184527dccd381f21e75efd8e865d8854600532d6aff118eb8d5fe792878cab44fef996570749e09f4888db52ede05900fa06d26d79cc12159766ba5e92f0165d0e45cc7a21a91c8fcffa9ccc9ed1570385a392040d11e59a1b36e156cad18e667fd2c574d041ac991711669a6a51d3448e41c47098ec4f5496891795b590c1b07202285670251b32b2b2167bc8787b1592a5abaea8279972a28a639c12658d2a35f1f5d2485f1f91a36087b79cf0a87f7d2961903c98f11596577d4e754ecd7870991eb204564ba42fc7a7cd3e06a7a0125ac8cc85333eaded5b402b524f3e4e96e2d637d4d8e3c51cd3a0500ac017632b3fcbafdfd6f51754e58d543a2674553aca16512dae347368a4ed8e24a5aaab7f849f7f070b8a74b4a0ba5e8fe8b66b66a104b4e0c263c15db8f04120980d52e311cc13d1c4e97ae3f6cb224ba759615ca6520395591f8d400560ff19e32a84bb575fbed96f906c988c2fe2b6f19202c4f7172d81e087bd8192c8da74aa68ab8188c9c4691c3be5d79cccf4412c05984eaed576a1cd5549c2085976a8d4d799e47a4f97154c2f49e520e3711ef4099d7512d04e79344002e2735864c37d9482edef0195e10b18511e4a3e01d03b4646955a1b9085b5f713ef79af13f8fe1227bbfa157818e82937afefd621c098f5854329c611386afd63ca412a842fed8f270c533b26bc01627fa04488436d61d447bae469809f29df99628ad3f9a39b54b17402c1f18cba86e420cba30689004cd0a5cf8b01296f252af5a3c0795868dead3d7875bd1b8d2a89abaa3ac1998d9f0f5995321d365c6c966f71c76f4a4d6287d42bbfb5233c82ed02d2032cc7d20a21a06fffeaa64c345dbd01125688859dbb18e8245c911d5062406510a8e76904b9ba88943e427b385f7744be5651007ef412c6bf231d1df90a8ef5d0c9747c87efedd9faf947a7785cc26cbd7c0b523353f1200770fd959e5b47886e7c9b2534b5b2c32c5378b5449fd05f9b4c0a21360ed8350c793ba1031bd5e66e7379655d9778b9c1deea2ba324036fe6d6b8f35a69e3d77948ebf88b4c16a4461caf297996b93a947e65cd04840030e3cd6b0646f7a9758d9dfd40d31500362e271094390d191026aabc836a873bca03229c374bd02553a4ad69a6d866c8a529b552becfd8d7e8a0830c5ad4e73c57a84ea86e1c9931be9733f3b534243cfd4ad8fc8e40beed2ee831b363467ffa04052eb8991bb83a5e3b661b03c4176fed66fb6bd7b1642ebf8dc29f697eb59bcd0f9d95ccd39940c3b1ba27a7a23d53eefc94eadeecf203d67e997e4c8aebd4c9c5ed1b5c990a2cacc91df1aa4166e9078aa7fdde945d57256f888655545feae45bbf4c4a6ed7904aeca338350696b780dc14cde3154aebfb31fc9fe0e52ced4806456ef67f4febf7297380fafd6028e3e54bbcd76783b7fd6e75073712d0ff97490bb46755cda0b8ee2491d6103ee38a7f0a696efa276a900380e3735c6ee0b4360c36bf977e3d60c9f57b15768976a12cf766defd86d4ca1f7fff1f4ff164525131bf5c27a161a121490cea8c70aaa6abf3bfc59e621341e5c45739ca464f3441f9ab91ed03e5fadb026edc97e7cb9e497eff1609a4e026127284ee665880e299fbeff2bc1cd57e8a61308a8582d200720345c9e3c345ad65351ed4b998e1a8e0ea68dfe64b761d5e920ca3a2979559f802d2fb031375d6b2d74f988034fd2ddaaaa19eb260f67b4bf07c28fef92e0794b85099536d1f44d5484df11fba3d8e9a2404651694b5da28339020b4e24142225f85165f28cf068060d22ad8b6079931f6bbf92973d387d65a14861b05ff49c5d7da7941a1ba24939e25a363a5d62141623277a504324319d902aaf4fb8210bc6bf2cc787fc75b6ebca05059785a5b3df3a28a53e94d97d6b9ee776dc9956a714e7c29926b85b1376fc5ce50ee0d21da94e99e1c9af015b0b5db638479891dfc5a0750ef411f23109b38f04dcff7ab7ae55a5fa1a67e82712b0b955defe73c45663930b5b927b13a24103b9723d9f9b63bffe07afb17b17d0368c4ba8a74078c79ae18294b09b8e60ffc7cadbfb663a74caea90d9de91a3ad47fdeacf1294edc) (rs := r33) (by decide +kernel)).2))
    (division (rs := r34) (l := [0,1,2,3,4,5]) 1 3 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 14) (u := 0xb5dcad944719aa4c3e8a884812d911f7ed94dd033ee84731a4c6cf1306614b9bc34552e33355277fcb0d05261d52aeacdf5622ec215dae543e4e381e743d0e21d214810448c9f40f1aa200b888a3d877704986e6a2477a63a1cd8e9d2a68c384130eb86056f0bc7ea2f076d56ce8768293c8915a053e274b8eeaa89542ab4ef2020553e96c1949c122d42e038ad3a61c8f9dfb528357899181ae9b3e5fc8a3d0a946ada383406065006e4e09adb17001cd8ee1b3e63ad66045b48a4d2ee01620cba0f694a2eff5778c6277d617450e980166d6e6d4891454519ce6af146fac46e39e493d42c16c2d8f3f84ea973661a2c84594cf8d0ec7472fa8c561d6ed6e9754c80600b45d80dca132334ca58dffd5cfeb4f66af4419b0182ec499d3bd70768af41dce2e1a554b0ae5e0fb6e7d00deb67bcad2d79fcb2e5872bcb731fdbbff8977d381999d7525fdacbccd6e26f58019c3bb3264c8214e5d1f2c4e0e8d5a9f8c382b92abaf4723214296ee9f74a5c07731ab78b702bb546c4c8e9694e1deaa3af86e05b273b3e76508eaf6776abc5b99c78a1c7e12c3664b10be2513731a56007d3c46af24ecb30d84ce784a1e2d61b9e4a9cac80507e99d918b784965bc695feaf35c2819353de48e96b8738eb26772d6cf9bd21b340a56edfbc2def360ec8995aef716990a0c6361e8f69f2c913fa6d9a871ae02e24ae47ffbaad8ffd453234d72adead99635f0145132269f45daf466aaf6c58356693f400113000a5b85212cd441c55014c3a4f6ec2bbed35605e5f56c7b065b68123a7caaa52a1b9c19a17a9ec94195502728e881fb50ef72629cce086f12986d7e83f603b3e7bf446485ab6c67dda60afc9be8bfa8b1fb926b96f1ea834824c8145ba7d2d484ee0ddfda40d0a032db930c9ebc3a59bcbcfd08a0aab5d9bd43890bf8930085f73e13ac11f993ac5ec4a72c7c52514043cd2470c2ae480e47607e7c4cadb1df29052b5c3853bb36ae03a2d4c9a229ec1bfefed71282e4bf59a346a1b78236ed4e083adddeb8d7780cf578efa075876bfd02fdaed4915e3c5a3c718cb569acc6fd49723c1d63aa1c51b8e57c8466a39e5e35799a74648421684d2683d9b1f091c9a61a8b98b686fd48f5724cc2fc2bbff25c87b4999e6ddf24eb9199cda9947848465e984c81df21497b5c497a77fdb68eabb4938dfdbb2ac523ff892870f84b7c7c9c3aadd96f87eec998fc9d055b87080bea257d50f0556afa88036e4675d5e59ab334b74152fcd24e46f44ee2fa28a3560ce50cd7d34e71228c727194a0ace5c410643acbcefd2d874271f9d6c551a59f8382751f35480e12f22d5646bf1f17f8742223b26de9b02dd87959509640e74eda892acc227b30794e834887e6e98125a9b865bdc7227612a497785df348e827fce647196dedb4d1743bb13e98273355e8941ae2d9df0ead81fcae3f19fc06681dda9b35f79af84590469d89ab319cbecd6295edf87231003ed2ee990a7d9cb845917880aec3484c73bae1f2c0912e9de12f4aa23b7ce5014e78f08dba14dbe1f0022c7e14480cc46cd7f9d8d4080018e149f1f8d6b8ce5fbb32c7fba4e0fd3f808eec0525d6c27c4e53a9544a7ab922b2592d01f5d0709f72b2e26b1268ca760b26d68acb7bb8df2429940b7911db11248c6b94d5454c84849dd566c140726b25463dfa203922b1485d3db47b6440127ddece85f8d410c8f35c163abcec5b8d36a21ac298702ca88d1ed460538cd1175cdbe811edc8ac1e581d38d10b47d66daff7f557251ddcfdf462375d19ca5ee6d133708ebe23a35cae7435933e10d78b51f95c794397a6ea9571dad05416f424b08d5f54f67240eda7e787f75033df0e2fa84919149f4c682918ae113a27f56bf85ac5ccc983310d266f43adae48a76154ec743664dc162fbcbc5af7c5e4ca5e5bd6bc33b1b9ab8779f28ea56565ad6498720c89be45874f475db846cdf39ca77ce3908ad6b7bb26f68133587d52c9d0890bca43e544b7f89ceec54c7f780af29a23a2cc6027ee754b42c7873fe17c831bf87c96ac150b30bb80e16c85c5dd8315b3b02810d97cd99615af0b80892609b8c2aa0b19ca11c4bf7af03ecae4238e3c318a8c52311ee275ad4834f8ab980f0c0cec0e5e144cedf1dd0f9ec8e1106151361d9816f0b00c3900a4cd364009e0b8185888d128ec6d1fdf9cf740a4dcfdf52785b4a548a8d87c6e218292e43ce64efc527aac84f7e6d64751bbeaaf5e8ee5d621320110e67498d298d16fd836b39b39f83667f42f3cebc083b8ef9b277b57214a7dc5998a423c6ef303d46821640d182c7dfbd1b9c6530aec51f72bfe3a582880f18196a1169929e7482e034f2f28fb4b6272509a2a6f2a919912a783d9a6d96bead83f297e1b41e5b783ad8f2dd9121123b7413a0340e53d6e48ea4ba98097521b954d07cb05f1f43745f2f1079d03f10485904ab1647adc81d797618eddfbe850c81c1cce6b6a764e0fe20bfea7a566a45a6ce89130ec9af9a7a6c7d9ae628d987f0451bf7f6ffc1f8e6a419f5a71fd5006fb61fc5ef5055bafca3448b6698136263559a0fb2198d6593165b545a9764ad6d208ae2d4f1f59ee166f87f9dee66a6733584a9a8fc2d329d1523ca89dfae346a7cc19235b70a90a1c50a9282568f9c918bc455b6b0a318c7a0ea8c38c73e87c26ed3ae780cbe96ac59b24f75c32f7ce09f7b1a043c9bde30ba485bed89c13f0c83823c288a8bab3550e31c2e946cff825dc8d5c52f70cb3bb7b00103d9e56b7d54bd8a22af7ada1dc02f986d3dbadd41ed1ac234e6e08ee7a4b53381accabcef265f82455d567db2ee78de10d569a6910b3982868440d078a343b8be966e45aacb6455f46c557e9be993488c728bc84022dfe4d84632af4e1b7a99555ee6c2f74444b3585a8b930aebd2946b14eca6189348bdfcba4793afd8aa95318706b32aebb9bf93284588b7b530b11dca10a2ff28a12111958a71dcc0c89362c6f0970600d62c85655a6cdd6496a21a737fe7cc514ed3f6f6378dd22d924be67301e94467c0152eaeca5f30df69ddce4a43884203130ca86a4c02c1b54be967cbf479ca3a85f6163e5c9415b41e592e239a49b296000f27ab479dd5a659b693770af30934612cacc657f693589fb4a2cc0b6e328e2cf778946ad771c2f154af14a007ea1b7b62bcf07c9a877f2e0dacce486f4a653354c5b482e38fb49f38067814c0df314d7cc8c03c2d35689f63c726ce44a229f57c911ba84011f285219f260b74629e7ae24aeafbe72d03700bbbc7d09fa680dbc0cbbb8b1b6967b571783ec82a356b4acee0db7c91d415d64e1775d6d3e624c5b45802fa406ebcf650cff03ee3baa4ad0fab89e8725700aa7d566b59a64266f8f7734dd84e9746a136d75718e08c04f9cacd6634b7fddf277c0b3803c84a202f7d84c38d79ff392002324a2ba97edb6fe03e0ad16be6e9b39d4b4ce3cdf68ff87c9c0b806770c2cac59f9b13bd14cbae6318e658f2ac033e909c9ee22f0a1634abeef68151bf9c2823ec38680ad4f47ac85d7c7ed6e73a1b75c8bf2934ad1ab8c5107892230a246ada3bee6a5964a75a7cd888bf07195b75751ab9a06f00ca7eb3afda8221a2f5cfd4518eb7dec408a6587e11d470bd162f05aea3d2f43a35559efee439d8a20bd2cda965a6dedff2074b9068a07a891f8f342471f88d8ba108a27edffb2361adc1fc383bbe4d7d6012b7ceeccd17a849d03fe9586ee18aa7eab5fc07596b8e5fdf9370c3c09fae5e8d0c59b7b9c6752a5c842224eef535c9d3b7d54fe165916d6d36178f116b29ae401b684b88871edb4518e5b06731ca27d77005fb4b96278038443e72174ac34e41036727932c2d12da58a7b91caf01e3c70e88e203b62678bf3cb3db995b65658acaa8317e3402daef2daf91abdf73851b4aac2d508b0002ae7f7d6ea434413df886229cca98bebab9f4f3b967cd27c8009d5776592ed4993e8932e0afed3c82e4b375f34d119f0887fa0976dc89363ff625b1e8c40936a1be374f9caeab1789367e08487fba1850dcdcc588e349ea2581189568de630199f438af8457e8bfbd2ba87dcaf2328016729c4fd121fc2b520a5bcc3389d3b65d7b576a26d20cd87389d1a569f5a80e006cc4bb582a3ee0c9c795fa0755c80e1b0c1a588186183c3c45ee57642f2b73b65728e3c7396a7e31edde17b1006b1ac0767e767287b37bd517e85addc30d38167022a76f86475ef125c41d101d64efa9c1a729e2ac038ce124d70d00a077dec60a294e0e94bf717018512487d3669f6da8e152652549a2d5beb8e1ad44e81ce9ac6e6801a0dd101fb5a3fa615ac3355d22cf0fb1b24cd9deb0e85227996b2868df6924ef0c2ea1e0e1bdfed46d5cb2ad46838276989a675925a5034eb34d6748ff52a0bb8997517b673695d00de4847347e015b1926affc660162383d66e8d5ba6611) (rs := r35) (by decide +kernel)).2
    (division (rs := r36) (l := [0,1,2,3,4,5]) 3 8 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r37) (l := [0,1,2,3,4,5]) 4 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 15) (u := 0xb66d1f9fe283c38482e13a4238874866e796a13983fdc9d696400b2449bdeeac6cd8d071d4e52c27d233253556346255609b4cb0d1c4b7e541ab50aaa1cfcfbdaf70f07f37ad6b74a4890642b6e28a9163ede1c0b045b43089bf0acbb569585aad7fc296e983cfe30a01989fdf8eb52a4184104213951f64c4d441dac6acb26fb53361f82715835dda181b0429eece61b7db3f270400fcbd715482f1bd1f6cf5e59bcb5fa65244f1c23ed519c24966ecb510c1693574a929702367b76e0fd9f0a658ced2b37d03c24b238f776b2525cdad9ee09b88796efab9eb126ca8f9ac4cae85fc7eba95ecadec105f415a7cf02933b7f9d97ab9fb9936afd4232287624b92ff5b6f94b3184fdd8b3e42de14c4cc85b10c4e94716bb959cacd1bfcce142994d9c75132943e082282e7574930bc8bcb1527242c228cd4617e65abbc2776daff770a581113e1658ae22fd0d2a6a89c40aa04790410de8e5a542a38dbf81addd0b9806ae9ceab38d47a6012de082efea87d6cd6703b3d07f9c1c1bc18474916739822de067ed3eac91a6357d3cf9aea15acf18daed81d39023784a8c778ad6ae044b40a61163ea3dd7df90da41c5973c4790dfafbb3c3372ec9b0f47d855eabbfd45dc4370085d75e02f4f5820624516882fc504b7e0833c91e8389dd1d99696b4dbb24d97628cde2a83f1a154fa4dec873752af74ea3ae91da00eed57651c0f7fe6db7ca225d6285d5e6203e89557e5319dfa1052b8755104151ab0be96c99b5448755e9e12c866c5a37f4be79306528abcb43d649bfeec8bb2a52c6c60731068d5f4c2bfea944d1cbb3509ffa5fe323a608bf6799ca9312aaafbec53bf131db0f896eece8b22bd1d300ec7f4610e24c319da9c71768abbaa8e4ad3661920f410d47660e6caec390b71600b796eab5b6e81eefbd2a2e3796b08a6509612833ed75dcf42705a3ffeb889a5af288f40626d8fc6b1e77ef0486e0d59f27fb0dfc010de88694ef0a0da22bfe3070d517fad384a0c117a6b485d3cc58f80f2f5f3832b58dac2a39a749403a86be6002f08f65fac509f475f49c4526d00a089aa588726e12aca32bff35175027c12939e24751d334f90d2fd2f3eb869a3dd946695d0d6ed1ac0eb88da70e19f417b09e39fcbc876481080cdcb1182888962f75497402d7fdc699e5eda95db494b0413af3110c4cf5f14a0403d418dfd2e3aea760f7e6832d3c472a1f11a3a780169fc562e3d26f5890227aa591c94e1681eeb627c6b349d90f5c8463f804319773df2ffe8887862e219c721b1e47f5e5c15ac406a0c2433c4e4936c6163015a9cd15ec376caf3bce6f141ffc1508b6fc974dfb5974ba9a60d9cb7972945500b4939f93cb93dcb27a60c925f63597c51bd2d0bd2ca5bda20c4c3ddea089e7fb6bbaf64413e72c1896ee333224abeab553a28961990e43ee6a662f67c999ecdec2627f05f9003d9f36bf865ff3e8131829a0424a404e7205e377c38bbc024ae87b17e23386e606bcfdc2304258eabb762022c7693e9ac978ab7f6d24222f1daecde98d6cb705db2ccd45390fcbd7cae8a194771d3437bebcfb2182686c1c7a40fb2b68b16814e16d52d5f93a8e213629d666e61f0a0042f455d7293e243ccab576e78831c0ae85aaff66e2403d2477c8327ad926e5da5c43c5079386fb5ca808d0c9de021b6a16be9a632408a64405d65374aacc273151985b9d80de9854d29e4c67ae1ca35d24086d446f806c78a9a0f312be60f9e24b99a36dd92ee3402e84168ca0ce0155a53201e57220ac837ea02853039ce0d0368fafc0eb1b501ae5e37a9cf2f1849d04b76a54ff132795b1d467c924ef56705c1f13827959a85acfb1a816dd9cfa88ddd69893267bddd3bc1c0833133a97f8b71bf50978221f72cbe70d829b8f46d9320546b2947012fa06da0d53a789c544e876d2544327c7a1d49117fa592c676a1905d7b8f2e664c59ed5f189dfce750b483f9683e0d0371f4c8ba0485920e057454d7577878f7a39966d7a3836f71ccf33f6ecde8f297513acad34342cf8ce82964846512fddac96a65802691e8a7c45db2073920121cc6d73079db5e2877593fe836e3cf085708ba19ba36e1a25022741e97605650f7a55de1bb30d581a8a670e4ada50d0ee4226cd1907c79a4ead8ef23ee8b1d2a71e73691008b746163ad4a91d366427929104a0328d60b2bd628994fb64e2eeb7aa9acab64ff4b1528f83cbb47a299570379c3143f88d35e06e7dabc1ba9c78670d987f68d65c4ece61f95d15a423f69bbe34367c2d8a7e4a209ad4bde87a3acd33bc90eb75a2d1704880ebf471e3f221f35dc305ad4b8b7678cca95bf5468f6823eb32b1725b213149c1a5a73fd08c0611ff7a943e376d090a47e9ac4b34f82fa70bd495c4c9145ac2b27dc1c907ba6c91a5ea1a233668b4612911970067fd2341cd7ceef25c83dea93602ce5d273c231cd1f582db2dd709e968506e6e6048aa164c5540561badf429c295f417b3e6dd3e9d85ba56d73248bd8439210dc3585f36ad81bed2a033589787adfb55ead257c5fa02ebec6cc58825153f187905366fee75e9b6af8ef1e0cdf936a326a7) (rs := r38) (by decide +kernel)).2
    (checked hd (n := 15) (u := 0xee1b856337931d4dc4db52a2fa3e59f0ff119043cd7e6a536cb83f6733a9aaa730f76f51df2f277259a94cb4f35d611c3553ecb9cb537ec27f545dca88fb097d2c5e45c9b949de3310641cfd075ae5b5188fd4749a1661ae8b529f24dba5619eb2083f23fd0e346c6006ce8c4e325421267f56cd3c9c873f5bd47181734f84cd864608525f204221bfecfcda4ec39a7c13e7f7d93e58eefa05db8a7d2e2455716889a42b77225d5d9c866171c0af68bec0bd18e3a1a0d81f50a325784e56506cf7875ad5ef930a9d924e2ce62379819789e5b5136866af5507966eae2fc956165dddac7f5aa388d3f37b3f697e0dbaca88117dd69dafb19c3e0f7eaa8593fd84a17ed3980cd7f91726eea7e9de5583935c769e6348b49f6124536e264fe74737272ae97d5a01de8689a228e3ce919c74025885c1f7a530de9548cdfee9ccbceb4589325a385fb6f015ca13bc5f59214e934cb090f6b1c65ba96dcc3eee2122259e8b75bb3ea003aae91a47f669e3d48bf441c0a08b84fd13b198bcdd7c6cf9341de4581f718a31f2d61cfc1e6c7dcb6219479e7296151e72d5f1fb583595e0fa2c3cbc111c0cb59bb3cc8a4762ed66e4299f44ba001cd70ab6ecb0a1e85ef144ec26f01751c9ad4e02b3d75f38d7ac45c70d6e56db70fb8d8a5238fea5712173bbf837470fb01cce6e9ab8f6f9c941f0ecc42c701e4aa1082ca0d60fe04f565b7d6d62d0b84b4bc6f16518dac1d8bdc5dabe456c6e1ee5a8849184eead7e14f167b765024370e60b29fd415747831d9a753372aa576859ffc6042d512b79c27477744b202149460be73a0c2933781ad386feda31100ed02659a620cc4a67abc78babd1478b089037c91c57b158b8dca5dd3248567ae2aa3bd5cfa8d34992f3f136ca23a2a8e0eeff470c65a66bfd6b50885c26ef08eb4b8270343efbbd1ccd468313a2300a9456f2505f5307884be5eea7dccb4ddc3652fc4b93aba92aceaa89b5e534d55523c5083b1ab7b34cef7eb6331ca3ac568b67803799ce3a7a002be9cdbae0fb1b6a5cc34e84e6343cd0e4f9f0ce93de211853cb38c02498f8473add53f2a4a99576264365a5503a2082f4e29376c84207382cd7a81f123c5af42b7abcd7f0dfc43364db0433cf50daed41266dcebfcd78fbbead8ef4379b141296abf65cc4071827e1ce894971d1482aff64f5e1f36bb4e1d90f247be6325c63e9e32f86880f94b3e9b74ca7f6814ac74c6935bc7e7066f186631f8ff0b8dc2f1b55c980584b4514bb7b1c28c531ec0700f4849e30f05c18864440e2221cf5e799c0ef0af3c7eaee8b1e2843d7109ec23fb4ec1f73f511b6b03e2b3b272445f318ead29ae442605cf9667b273b420f2a61a6a3f64c53d04f4b34f88ce135b70bd89061d1faf3242eceecd15ac7e90b88f73d6eba504ee3eddfa95c048cf94c2acc35a60607f14c0c370de537f9862df03d343bf3b98375b47014ed6a4c4c9ed2ea50cfd61f240ab0ae90b222a4fcf58984936605054d9502f6d2f152711acedc3800c85a527c97baa2bf10c2de7e411503cda689173bea1c39ea8c6666fb60fa1404494db798e2e5f8632aabd63d680a3ee57139f0075a33693176e4db115fc175f867c5fbea5704117988a623b6b1864cc5dec2b3852ad2532be1493d27314a7f41d9701e5d78e1b8b08e6f0e35bc21c06b6cbd13a4214ff2450982a2ea99a5f2dc699ea62eface387643e55a23d0bbbfe742f1e6e9d8589a5d715c50f3670ef48a3f85fbc5ca17d50f7e0d0d133659673cdc16fbabaec7a8ef8e05b9e73d1d4cc95aae73959cc027b93c2b823e89cfeafd73cde80f2e7542a8159c843e7d5ffa2477d0382132dc66963991f14e983ca96b45fa0e20e36975d449a0eedb2bf4711ed8e1ee6814a0a7d99caaa8d0d0a158bf5ab6c10b6827e24b791d62c307da198b2d4bbac97e45e0c8c50c621e4dd5eedd43937e0f8052a09b564e6479cda7f09f6b13065d8bb43a47df7f0427409dd4995594e4a45c544fa6ed21b9b715e28dd18e022d81e8ab9f14ee1c95aa327fa69192e208434a6d94eb5ebcd4ead336cecd161c29904974a673e263367b1415f785e6c9c305dcad4be03969d107279e043dca1f06aae5a38fc0e54024e2da61513c21896efe0688652412695074774080088538914976471802cfacc9c0ae3f60eb98a61d2ef82023d6f48017c99af48a6d7662023a0d1dccecee4ec8db322f52b1dd8a53bf19d43186573ed62bcb67e952129802ee2ad956df1af51308e84948e12966a94ac4959f9e6c7a21ecc701cbef4f2fa6f4e312993c6f2d1e9f8b3130e17b98f3beb92292788c73c30ba2a9262c154860de4e6bffb203f9ad767e7350a0ec1f1d0ff6225f54ba5daf194e79d0b52104af5e5cfc235078eef61056e3c8fb3fe470d25c9b5e94c1b214721a07e51448a10a655bfbd912ea7a4f2180cc216e14073db2ce9d81bf9e6e0f791c2d57accb39bf71689da5095f93c1deb7a900de37893659d803d7c976d73009eca679994808a9e5d370aa1284016db1c1ed40960de4191955d158053d0ff7b4e2272e6ba5cb1388e5c6a339be93ad7a5e50a4d9a03a1f2be22126a81f831b2a16e684085efbc7b581bdd7c320260b6976265ce08748cb78818378e4d8b75eb62b3c641b6f084de4975405f2be07defc67d9517ad1a9147e7867d0e71597886f1cafd44aec8a4382b58f2f77d5eea2e9c0fa995d7a4b6581d03e962e218a602c7e1eb9d7de821848f2c163995a0f064ec47b48a98d4d5bea459a142fdc31e545365b27054cbf190e2bc63ad3c34ba10a0469553bcccf8f9009a96f0215584a9f45884768edbfeaf8d39a60b679a08bf755544f391cde125db71aaa569f154d9e7d239e0dedd992f6abd8e55c14cdfddf09f89908acdfc7f4ac8bdaa9d0e4da617da46517ed3f1537780352bc4940438fbbd48627fe75d29d7a82e928acf0487732da6abe0a926d0b8d474b2e4bc200957b94d08300b75c4426fd8887a4cfc9f9c3145d0c435e4617f9e5242a9cb923555249e170a6ffec526aa33a0af2fb687c9de526cb6772456cc929424b9d122cbb49cacd56df6d35c03df6f5ca3b7ba74c1d67cbe011d8ac40c94e7fd5774dbc8433069f75ad3a8692af7d55cb95caf252caff8fe6170893a4b01f979a30e8ebf0699bdaa080cd0e620a15d11b3a7450c5159abd8c9f2b271e573272c11ac339c44b9b9f6faff448110e5f88a174a0df6de9c7c3889dc91a29ce04164fc04daa7e2fad5aba8c65e8d5b0bc96cbb09ae2fbd75b2796c75800224131cb288393eb01f510b4149d090430c531db3bf8ea4c75152e02ca77ef42e0c91bc3ea7b6a74d77703a69d5a202ecd8d0cf588003d738013de1e1a3df18c895c5bb11464099cfb71366a7a81462945ef593f657e4a7072552393aa5f0731836fbf7a6b4ee43345047be5a5867764ccbf7e768828143cc87e2ae0e424ff73a45f2b8cb10288e8289dee00e047e5dbf584f0fc51bad1812c70619e5a69719c5167ea6b05f86818f71b5c7d4fbca1098561a16b8efe57f251502d5b4b3ea09fb057aabb187bb212be713c3eb3cf390698b2bd2166e1c930335cb63bc578bda81d4d1162001a438cd4dadfb971e45bd692ededc46b83863f75e3212fcbe5d829afc6e79ac6c0a75cc76a6e838e9a4217a39e66bf946cf878e98124012e50ea437b8ec25bd91c8cb604d6e7f52a2f026942f10a53b4e9ab99372234a3d8bc7d88b7233c6f95961b0b20de1d4f64) (rs := r39) (by decide +kernel)).2)
    (checked hd (n := 13) (u := 0x1bd6247bfc298dfe0dc474bed05f43187e376daeb2f4d40592d02e14256179eb999db4ff94e36bbc714772b6db68d5d55cf8fd4eb3ed5b8424c6abf4885196aae274a462aa8c52983ece2c4e2400411e625130f8ce5afa9cf365e4def325195f6458455a1038d2a15072bd4f145cd2946eac28317500cf1ccf653fb9065b0901a7e0a74e860bd975083266cdc1a546eccdadb8b621897c66d4d90f845954c3f047900546a5fab8912c463d04d35677d9507a4e21c553f0b4c646d17cd3ea078f3f555018ce01c8c619ae4791bfd005037d0156b89fbb0a24ca4da37e23b9612cf8b47b17aba6a44c1fb5a627626fe08172234ada88b09716e78e27b8a122cea37dbe3636749350a43b92adcc169e1a12ce8cafb27f3e51325033b83f13395d8cba93976623c14422c4ca9a2a11d9ab8c8457a6a85f5350a692a76d51cc0b8a81b35547f1df66cc81172289b20600ff5fcc9d539eeab422bd7798c807caef877108daf1cb1dee1547981984b0e5d38eaba829c5011173bdd6dfd9d99a8125909cf64335ae5e9b9a0a963ba660404bda78e0b149a54548242b4a15a54e9a4c9a8d2dc2161f9ca35cbcc6a9ec5d50767c91bef241a236fd0ce3089e3f37681c3485188d709c11412fb814c47a4dbabda9b55af52606c4c36acf5221743e7086518f2aa970a0f882b8b5a9812f90b7ec995776c651cf8dd6dc8793ea746b9c134d0341b775630f32e6ba0b44141f56d8985a815d7b80c8209fdf9ff9015a0a3ed7f4c3a14009f2f4fcb93b845378eb82b7026ea9dd04b472f9ca4765abe7bb09bf53ad65694800ec021b099e6a8a43744e3dcd69f723aa267df647341bed2109a7fbd91b406589a9f75f2fa6aa72bb923d9a67d3862494ac4962a0018834ceb3bbe3b8b1beb842c798b39f902649cdabbe38e56368b1a8eef3e0046c9f2f08ea3a5bf8a71b004d2be2f4a8d026945593e976499254a26bbdf466b4e36c19646bbc858c140b998558853cfc5aef9c6e031514055526e5c8080b4a0b57ccd7344e48966ccf0e44d83b4cd93bd9a8ecd85daf7862e3e936310634b50894fae0e5334409a992b8706ec0bb3a717140dac7745263d555c00bff6f52b75d966661b4db87b1ef9516c99f7021b7a788b4199a97ae1d1b8e38ed6154df1929f0cd782b9f26ba782433cb397c0ec93246e55b5c8a96b29bca63dfa44abf0717c11a7e6714e65a2846209ce064d42e958baa81b404d1239f44ce10958f474f847b865ff566c85b59c669a7e37cbbf630748a2131e574970c30ad3f85c4a9c5e8bad199628103d5b6a9db1592cce59088baeea3841957f9eea9de21ba4f06fe471109519259ffba90f1ced2925929e5e6e2e4af74d82edd2f7a5213113716449ab8c08d8570345caa76eee4f748696fbba1c34009164796ae0c86913097bd0db8329af45df7b88fe1c326669d21664f22d11064467e85d074a829208c4bbcadb58241c34db86962239de0a532958d24831661012a332b5695dd2dd1b8fe69cab3a4d9ad52e76e2d9d9c8edeb8b760572c7f65df0934b052010c49ace4eedfdef693b7d9ab290dcede1724253d52be5dfe3481e7b8d34e6e5cec4d168d9004424c1efc4dd5af10da845b31dcf95f696b3fec0b59f3263d00b4cd75077090a6488d951d00d105e003f8ba7498fa331c1f4e60077af96896542b78f44ce9c67a3c8f9b32530a6bd2a756d22867d112b37fdff1e36c612fe84b9ad29e2cca1481f2bdf1e96afa8b375d00890409d731be5d3f7d007e9f53b5efa79411f55b63a0d9beaacf6e4f407da7f7ab397106152acac1b049084395510dfd641e90156c82b42075e3cffbdbf91010f1f5e94be4ab9e247eb5dcee2c009f25cbaf4c64e5024d9a69b526597f84fa06a9e8f81b4f3562ebdda97263b615b8744ef9f95de6f1ecc24f8dfffbfd030720925dc9e6da61d8048b11b41d653322d6c50a572bf2aaeaee69f1939a18472105d57d491843b754cd625827ae28babedce3c0ac0ebc3b505067519df8cbdd634c58882d88a955f577b676c15367e566db8cde34b39ebda83e5dde442c0c784604e21fd2e616d0c16a800b2cd03dc91c7bd87f3b3e473081b0acb47f25c4b5c20d39b415ac804e6c3d3c5f4eb0fb7afb760762eadd83ff1d135aafc152b2feaaa92a892de489f68485b58752ac565c1e00fa16658f6e9d53fec89345418e9b231ff696d50d98e4b813a28a20327c580ce1d677447bdd36b7ae9db256a406c8992242d5709444f66b5b0593af60d47c398ab55145b099cc76489a58ffa4f0009e4308e080651994a648a855cbdfc5d2f7b4f16a58b9e5a94f1ef8be260a6f9c541bd76918fc9092) (rs := r40) (by decide +kernel)).2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p0 : Done [0,1,2,3,4,5] r0 :=
  (division (rs := r0) (l := [0,1,2,3,4,5]) 5 8 (by decide +kernel) (by decide +kernel) (by decide)
    p1
    p26)
end Astra.CCase
namespace Astra.ZCase
set_option maxRecDepth 10000 in
theorem hd : valid [0,1,2,3,4,5] ts = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p2 : Done [0,1,2,3,4,5] r2 :=
  (division (rs := r2) (l := [0,1,2,3,4,5]) 7 8 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 14) (u := 0x77a1b627b2ce9d7cc4a0c7b5a158597b964580bb9919d64493e5a86a262cfed1e35657b5a1b4698b108dd273e7af5b3e575462d13ca59956163235fd16d9d6b036d15185c5d4b2df7737f80ccbf6b4326e7e77bb06fc10adef61509ad6b1d52b5c0d82854eabbdbece783004dcac3a993c83e2441ac6784a12beff96e89e4d1dd69648889b46e86705ab91111c20ec86be662e490139e3957afdb3125b18162ba20759adcca5175cc803a35b5e5941227d38acf9b0439cdc77e504a74e69c6d9e97bf876fd9f2f58e6a6bf7b982680913d9703b4732207244673e44ef6b0e9eb1bf308018681f809b5dff6e9a3ddf8c0388124023b34d14eea2408237601603c0855d76c88f7ff31b54bc8eb62d08d0dad9d80d5932cf65c5818d6c11cc861f8474c8ffb086a4009786be180fbb246979b76fa7edc057fbe8bf8b2b97e6d25b514686565adfe720c86a9a14c7b4054530f6867488bee8bbbc3b7ec98791ec4d4b8d117823c89144336ae85962f31aa148a678f8ee7db35c558ddbe617064e45c3c058f00b6d1709f969fb52186ea366ed3bd58978bf2fa5d8f15196f45846f16dcbdb789ccb0b18058ea6fdfd6778e986c6a02e2fe2a0f6135a4975f723f1e76e41dc54942f68485a2cba25d9545cc63a749eb7a83e447ee881c11e9b66f72afba5321c70124d9c639f6215f37d2316ec9fcdca5781bcbbeed280cb0abf72844c4bd1b9c352ced21f3b2e7a4001047099726818f15ab4080393a5b2dafc4621504d829cbece4d4fec9e6760d4f375326b2ce0f1fb78034fb74de59b1fe521ee5eb97cc1c424580551d623a27f4cb528672504cfddab70528c922a475a3f8875f32680ef23a69978f0a9fcfd0d3210dc500da318ba7003482a7dac84d8b73afc205251c0e7e65cf9edf92d2a4a59880489365f48a0b3a8c4318ab862c481012ba67a0dd1657141e077927685a947dce97ec5eb7b9569fe3796f800936677655ffe7ed0321b7dea4bbc4bc38be8b31916b89bfada61e7306e3aeebdf7f0fd2c934ae2cd7055bec480d9a8b700a9a7eb36af798e50ea41dfaeb6bcda074f1d256a6e9544c47902aaa0492e8adcba054ae10b5b36ffd8d7182b17e90587eed0bfe6196b79dc43c7224b0a94adcdb2838af8350366e4f4e2fbfb80d3c6cb56a3d6010b58c6c4c28c82033568772fc9325b7c2bda7fa136993680eba9ff41fa25300f4404909d6290060a51ed2b51f346aa4064172563206790e2f20f64079548f8e7d7016db0e59a420bf93e941bd947f0f889a51aa35f28754ecc749a5817c7313089791899be1232fc51167c118ae02208cc13fdf90a3fb10456d312037168c6ce2629d5f4704993e40bf8a6cd0bcf437dce852d40978ee2e3708825329e5da07221757d37be9854b99b3077613dc299446aa640671746fd474c3e2182a3bb7f887536d3451144e51ba72ed648750650fe502d0bcdd1eff4ea837d0bcb87647635759c1e469e3f128849fac9581413e362abc16b440bedc4d18bd706cc54c47d68a4c805b4c3068746c6976f82a68293a74a00941b578383f6aea4272c40e28e5d82a0e89a57e71c5bf140a7ebd83531db0ca4bca2693ce2bfb4bec9cdbf9bb3243a7e77f3dcc7214a9e3dbc780e57e58e8828fcae3dc59630d650bb771e483514699ea6e09cd356cf0ebee9597ede8757f3d32b0cce0653ccf9c60e0c40a184d9ae7c6663f1901a3e503cada4cc12b385a9bdc60723007bc48c1e14c1812e33e57edd3366be3623f06f1cdd209f67bcd97f5e60334e981f7ab29aaeb54d250ebffb7264a352327b1d704aece41f83a2b2244d30303dda26a9290d199bcb767663f1055b007d8656d5c0b11164c5424378c02ed4c2214680f91633e0fd312a6b9432425798f23cf4a8766b2d91c7e35e2debed878b716561ab8b03cdff838f456c5aca1857b25465b6c9ec8dcdfb5487973778a46970e2608f2c8ba1219410f245157e6c3965fc33c4dff4d737127de8a9219f8ec51d6251d482a7cb41df2220f8cd58621ea5e4ddf7e837515d1956327d18fc68be4ac92002a26df6eb879ad6ac97715e342cf75bc39b76891c866b1ab0999356d1f4847ac2ed18ad84c16cc4015d52ae1e95db3646b756b37f27608f4ddc89dcb24ca1ed53a57f4764cf8220873c43c0ff58a86ea712308bf12c12a7d41121fde206c5204c525c811a20a3f780a155c62a1f387024af21fecd7da27f2e89362301a0d2b465bec979a13ceac1d45f23403e90fb0248a41816fd0c55a67fff3ee16039162361ecfc2ee3ba169fadc639d6bcff12b567d6df90c00a4c02af6e0503a29439aa2b18e47e759c001a1616aebb85d79add1684d4232e473f8bddea0ec976aa10447fc02c5ef9762ee3725043ef9a420bc75927299b94bd4bda2f95321f567d62b27f5413f5018bb345d4c9f44aaaea4882087de415272db35c63427da2b11d4daece9166a1fe59a165e84638b549558f21d8b8b8b673cf2bcd0b30d0001dc30f12dfc1926ca4856f273324bfd2b342e4cd877871a5a30529ec32b8917cb59a54f631cc30d1d60936ecf3bd98a4525d15114566f7561b7e06299caa9b35966f02578245802b581b7c5657) (rs := r3) (by decide +kernel)).2
    (division (rs := r4) (l := [0,1,2,3,4,5]) 2 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 14) (u := 0x7bb4789550cd48df15072c02c4e9383083d79bb0830ebe1b25ed553d7da68ca0e3bf8ebf26dbd99c62b6662dba8461a1a5bbb536b5c729b0876c5b37b526503d9dd49e74b0c2b7999c4b93bf0302079a911163988becacd892a58a123643ed8cd82b453d8cdd5fa1c81dea5ff6f4e468821a66224d45238c77d5215a36aae77812ac4b1ce535b9c4e2073714bafde44198705d9734661fbdbef6f3642b33cd71ca3c3b6a1f82ded767c47dacaf36f96f47700a0aa15d197ae065b80fdd6ac61a7afeb3574895d24d261db30dd40b895a8249ce16818715487e25b362a0df53bbd3e8304c4d534f0f691a155311024870783b285bf0f4f2e4ea4d7f4cf9768cec8f4c64b8e228f4e83e077c4470a908e38a6b1c45cd2d2ba468f8b4a4bdba6e3155a147362c5e123aef9ee936a30236415d822412f440bce182a635fdb69ead64f01bf466d23c9284f3ebe035e1d6173af9874596aa14533fa621507acd0767bf4c4cb5d4be61efa051368cbd6014983943f5ca56237412b902f0785e9e195d0ffe8c850c38d168ceb246e16dcd8d056b69c01976052c53e9a4b2067a3f23cefe9e84284697b67d44f09e548b56e76a8c867ce659966b9b552cf480f698716cf470a45b715b6160972b377c389139f310299aa35ac5230caf2ddd896aa8a70b2fcb330d6fb02fd7d648ff5ca91fe9023c6668a6eb1e8ebc2de5c5159437386abef277dfa1e2d73dba4e0ac98513c0b571d3b1ead00de78bcb7b60208335dc0d470604cdfe371543d1634fcb72d18d1530e48d7d20eb4c66126a188c04dfc4521094185645a80e1bc5b751cfe3feeb2eacd78f056f15e98f95d56d00a5e65c6b1ae60aec23b1195111d7f3678838b32ffea905404687fe2a2743c6d82ed0cb32076ce1bafe219291107d0b55b669c4e54290324425b47bffd016c54ccf776b2859e3eecde780c32f03c16bf0c272f3fd6189dab8e191b05482b8a82c4ea67d4776bf2a8407385ce27deaa1f57d631cd5b081907907cc89689619ae446e9c1be7e265912f933fc2c035f33c1da3d916f98ea5d64b4436fd73a5c0be15cf55aec78683731eb2af01f589647c365b54a7a49c611728f3a59fb41514afd2c3f0b66c8baf3fb17d60eda614d7e904a82b1c7d38b0e44b446a4aa7c85816443d2824e02298e14fdd9e09e1c7688b38eca23a0a61b162e9e7a09e99d690b6b9620de95adfd6bd1d32698014c93037b97ee85a0af7cd5d9495d0c6d090f36145a7cfb12cd7b26ebc4479cdafda6fad7c86b671dc6ff0b0f2136af098304dff17aa057a6579f521e44f6072a019fe00813cfd22280a83d75034aceb3f56fef29a8337d39729f6dbd0708431a4507ba1f4a1c7251cd63a5536d8c1d708282b9bcbfd1b89e99588b262c72fd166e4e29b23e41bfe76178b5d66397d6db75f31d19a485e23e3a4ba3580fe809169796e8d246285158fca5abc9ca6c0e205bb3d18183e9ef5ae89355f5d6996c82b5af6ab9f7da17aa8df0017b60dbd15aae2f69dfd6a3e1db345608be3516271b4178c0ee4502988444807f69e8e51da783a98e2ec441970562d223fde1cf33babca0c92e3b712428513e5f1d2a338a3c89b9e1942de8354afe733b06997a2ca20d89de1ef1ff88f0edbfaee7cf929fc91045e72044937bf5f32e24e946a68e97747756760d4459078afd8a5ba0f00a1dd28db0ce220c6811e6aded56ac9ad4422a12424e960c6d85c2af12d6cb2161a08edf05603c9b583343e8357b2e77b7fc94a3f4223f892bf55570110786e6dd079e2b5f77465d62c58256a6850dc3d59ee3117d405dca9cb6d9d8ffe0855802495e535dbe5d1be0bb2447a0daf5ee99373f170118ab4f573d51754a06880de74573b085a540491e324db3d032d3c2ff0d03dc42bfff7f739e4bbabbd0f5f3be2530357db22ccd6b8333d63436c78193296eb362870f3855d8f71a975c12ae93b8b931e6bb97202e7106bcdf68f8ad857a249c37572f599f36086f6336381a068f80fe5b2d674db858cde05afd92a4df92f6bba986fe6029158118de4fe96bc45367c4783f322b0244bb9412f9970ccb88f6385cef0d8f52f45a8b0037f3aabbf512abeda7952a3b202c43a6bccfcede34b91518607f8ec51e7bbb305dd358368b7bc686fc2112c9c4967e4fc22b4b3c34b524e43cbf45256816a90f3de9cdd49c7855c5079f2d727376650ce18b18d4cca5d16e742dc65aaf4b4b718bb5665d45c565f90a9dd33bbd2ae0718bcdb42a3c9b1ec5f19350193f8e20da449afffecbaa10e1a8457474359a70db9c8020088b64ef989a03c736a55c59fe40a0f9cc2b2aae5195d5f378a5721bad7ce32f3b72134825b70bc081e2072613b952fe4a9cafda4a5df80587a8aa5cb28a1d735aaf047a063e4107f17ad38c3182a1dc7d71fbf5ee5f38768481497ccc) (rs := r5) (by decide +kernel)).2
    (division (rs := r6) (l := [0,1,2,3,4,5]) 5 8 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r7) (l := [0,1,2,3,4,5]) 2 8 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 18) (u := 0xb77aa513713f6f7d6f954c026a94168b0bfa12acedec97d363c6e133592310db2320e42868b6a5eb45323bc3d4ae873b73e64a27e90d38e1c64596f4463aae656dd445fe37d9572fa2f877d08edac7ea2dd23d1faa1684bcfb38cadbcd0cd714810343054aae0d868fdc497fca1bd05dc3456bed7e8ea848db4e148284d56fdf61a41eacabc39ea9bf6768642b1aa9cb66f0027b1b48c72d090e5c08718439cad37f76a8b298bbba555e4bc770a030dbfa6230477c16a1400c4d3c9178bd6cd1534ad144ba08966656ab4a09238e2f46b83cb1c6d1a3daddbff8f60d1e22a57b8389fc2f7cefb8edc5af25b38cdf61fac39813e7abc04462132cca6e94ec7af95eadb9b323c3cf3c5ddc09cafb65f400f7ca9223c81beac6dd5a8c0e7c1ddf327ff4622832cdaf79473d8831976a224b61217a545e42875a9358f328b1bf3733d579a241d87aa904034bae8605462bb21c1ed0f184cfdaed20e9280f92b328cdd5264c1db9b12acf83f646345daf61ce247464e384a6de3c48cc8d25de6f2a50a29a689ab63eb8f5b09cb770a90d0de974017c20d4faaa3319193d639236b6a2d1e0609e0d0b18e0f2708c2e6f212b8fd537664b8c0a6838ca7e810d9bd1b0b264441b14db2afd638b63e8f7f4f46057764a42d62863251e1690c56556e90f42f41faf4bd6ac103cb0040c2bfaa15b94b6e0e3d6b6fb849a2120856b994eaae920eb83f803a1480b7690b4a8954d36193c9b51fbed9aaea309798fb409f227ba7fb3dc5ce5d2de8b93a92e4eee049b35c302a62db9ab57075a8705c964be142a5bd895cb8699da4119a3aeacc5d84fc593a4ab531a2559f1d79b4553abdcb20e0a64b12933e5fad1dc1cd582117aca14fcfac315ae14e1dd1682e27a90b60a0f2bda9c0dbed0261cb4ca4d772e5872a204f2abd5832bddcbd33fa07d4309df68c1b317c153353724f5dfbb46474d3c6f1f1e6742abd9b3578676a25db184d5e74afe3ca9196b0f3867deaa8133e68fc97bc39d8e09b27f308e80cbbdae1e5e2c8b125cfade39146a870e27540eaec71dff1c56bbdfa1119b9b8ebe2c902d36d1467bc72beaa40949b081a5ab30daaa6995e9398379ec3a8cd6f4e35ac3813b4acd19a794187d50760c2cdb131c26dce299f25e594f884b7fc46df97ada64e4963537c37b3cce418adfefb33bef5f70d508ac1045cf085877accada43b787e812a37bb5d169b626f656ae73ccca8643bc61b7e84b31cce17ccb2d13e622acdbcdae2ff28a8eb2461c1502e0e5a7f2dbdf009c4e624816c3b40dcf3d96d5eda9e8e80d072fd846cbde1d8c2afe5f55b90f536cf1d1bd5ceabbda5cb4b6e4ca80286171bf60cffc690c13ab4681cf86492c83aa5d787b254f89efc37054a7d5fb381e9b866d4ba3d00522f17912065a5220ed1b43b881b89448329751641b17636ed2aa4a90a89b66848e0904fb7846ee37da2cf865fe02bbe947dd6e51110afc54f80ff06bfbdd4e6035646a4ffdb90fc63bceb6cbd153488987aeef347aa78d020ebeff31f5e9836d98529a20a7517dbb15c184182eb9317b2a309144a1dea22e7cab113979a29c51b475516684c72954a44f2a23f9f56c0374a229885da91462857faac44d9181b3721c41a49d62756be4bc763ff7bbaa8f5bfc35c5d37c78c0c9e38969a3f23b3f13a259a38427e3b9e0cc2b6872f9d323bf7f368e2facbed7041c72337606c584ec665a8a57dd1959bb8c8cbe59c12a68154261428e472713e4e2675481dd6878712360604c75a38e9c1281a0269af789c8a37ea03cd3975210564abd12993cee0a9ab946c057369385cf4983d8301c3d33ba46ce522c80d45760593d60943d2d4b261922f70877e5f97e8a5fb2ac8f5a20765b3592bd8d58d819a694e75801f2f8ebfcc43874f980ebe1e6e571365bccf723990aaf9530548997234fb6a0b9167b2123bab937fcf457c496051367e22d0ce76614076a5b2bb89b3f649f101d941bc1644a376c8145f1c5b3681444687c9ec8185cf7b43589d8981754ab7387b8fe0b8d7682bc253adb608209b76d09c12495de15c156fc2e7c0ccca13564a960bec50ac75b415bf0fa51b6987b2aa4884c2b3dcd1f0e3f974ff661705554b947c9df36a1b26ea0b6cb124092ece71d73a91e2c4ec9d856258aab4bcac8dc584c0612f2bf8108c4814336c85d21588674075ad39c045098eadbf12b41f606c704e565b1f575870331d477f9ca80634af7cb357fed0405ab441abf14ea35fb9031d1fcfdcfa9e76f57623bda33855d0ef5c977fe2dfe791dfad6b536e5a6b4cddd846b3d02b73282d97d6229ccac73dd0f2c0623a02d1d8d02ef0823bbeb35575ce4078281aafcab64c4bd914ec84ba333db021597475b81aa4ce78ada2065eb5b8ee88f422c1e2ce4af7a04d525f8ee81ba8fc58b01a58bf128461db84827d13793ca38a4fe16209ec4f6787485d553d2d31b4b47999eaab83eddba3d5ea54c8ee79a7cf47947077dd2bf6ea8d20ea3915d20db5dd298b461bac5e5d4ae5b0247246f3e68687724404ef6646dc476e64e54b62dfa1cc841da1ec22c2f339ef9d96d75dcc6688f95f4bbda5fd38f6b25c18f221118c738e94c3dbc8d7d1a1872ed06c87e15c7c2139f7b12f00c4a53d90e608b66d543fc598bc17569b0cadfff9df87012e2c37391fc9889e4f6332e5bf21e5a8f3b7555fbac3fb1b13aefb202fd8528e77d4c3687ce116fa460ec1ec2704c49ad3e39980ce70f263271c251709a4788eb563b79e9c753ce465d471ab405915b979a2fd1137e6e92fe7100300f24762fb3e60bb7c61f1b1aeda5e10848132d535a646a36aa0773b0757221d25228896824db83f134fcbe577a4ba05c20c3b9ec8e593200c62e859b54f456fad1d1b6af3d7ba7a05d18e588036068926560917c7ae2a7faa29f089b410b956ed182299954529f7ac52e9772d2473b8f59db4d699360a75bd384068e1e8b79867f3cbbb3b5558497c0feeee48c54ce2c6c8fc3e60ff801b9989b769383129b4af46de5a48395dbfbee2936bd6391c035f39dd51c8e56efdaee2c2e1cfcf3e506855c0347a991d1a543eaae8782bcbc1305c742f3037321b70697c4342c2fabfcc3bf7e822583d4dfd468fca38f63a4aa1d41622765131232b9350e27501d2b0deebc7b7c04bdbd087d93c23e4ef4a7a556dcbe2b251d35f5f749789bb6a9d7257b98538dfa383986cb802d8110826a41a626f38c3018e0edb3bec9794ba30b2981d5b060f1da3d55b981bebec773a6a7c611e90ae03e9451a23d082bdcb581e5680c591f20563d63dc58561fa7bf013d29f774e6a1a13043aeed4f605f7825b8f6b167be5df166b48d054906cf42d64be6aa6e65a146ec21bd83c88e83a3a9340cb3552969fac28d495730b8a7c2a552ccb66d30613bf8b09763a3e48d257041ceacded62281062bffc0a74fe88af7a13ce56a01f0e2a9f2cb2b43b8e93ea6d8c4d9020aa9224d2988e589e5ecf92e2cc7fc3c07a68efd238aa0351e56966340cdaa6430afc4d95a05e222209adbe3d0bde294cf844da3face70cd3fa8547fb72d825ed3e43f8585f352c80360da9134def65fd2b2cc717394544aa8ac0747d93acb1e9dfce0a030068b1a4a0c56a6c509e2a9c9f876b3bb036f4d997418b804fc4e9090c384688bc6d1d27eb52c9e48567330ac72b53ec114d41914704d59d89dd11c7d0c5a89d018d37e80d286a3e5bab3b89f88de828696d70708d59294e82eadb405d9760824744125d3e92ff6e8) (rs := r8) (by decide +kernel)).2
    (division (rs := r9) (l := [0,1,2,3,4,5]) 0 2 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 18) (u := 0x523675818c9354a812718fb79faec358809d48abb0cf6a6e204ba1a9a6b7eecaf18b30a5daf3098e6f4354088c19c112a7a12d7c40bdec6adcb782df76ce87163ba8a894c429e517cb4029b82842d260424523745ed4002788c79e7935aa912be569c1a0f7480f0d13b520c2365fe7d8961e4cab6751ab4306cbd0df510f7cb087d350b2ce86a0186f078ff77031358af01bc5afde6c50f421f2062d59a1f224f95e2facdeac9e04580b3bbd302339205c1b8b92617c541c3f913f0f6cf7297a1bb7550ede7fadfe52e5ca020489bba517243d50fec3de68aabc8e28c2db6af167a7d3d4169aefe2a192e5a3a5c6fa30150e87597fd42408aea730deb58dc92d1f433a365e9b027832621d4428a7174ed9dbd8dd21b7e75a50072bbe970b2b99881082dff5b555a1c6986b9d4f05a1b6e5921fb6c94686de626304c7251db82d98000f8d8612938b5361ec232f1bc5fc57bc743a1af990d421edd110d6df0062c4e8fc3c5df697250264a77d20510dace74e3ebb49adceb32dbaf1de62a75220662eee0ff074705cbfb64d4bbbadb1913618b24bbb3f455b314c5f56d1447e4288c0ed55f323f8f284e70f901bdc137b8c51eeeac5924ab535e3d99b5ba2baac821c670e6e3e3a2e11d2257d8d4249f2804fcfb727f1f7db62127efb595d1006b8746293e52d47c889fd8550f6740099640dbd57c22a059897bdfe346a08e06a8914cf2197eca97db767c8051bb93b04d531c652561ea759a8987a4ef0e74edc2db95ad7f9f8d0ccc02952f92eca1c867aa78cff0eb778a697ebe35104fd8ea2890d5f39cf7e107760d4ce6766f8d237feacb40b681ade3a641edb6daac0dba82626a29cd53b44a95601b8b965304d313eb97dff3b9588b4cc6c083bd2681660f6155decd428ce9eff0f1a1ab781b88abdd8055e1c384387c74bf763ce710ff6a098fede2e2c180b5f5a7da9c62f2e06fd9331f7d3059bdfdc48231587911f3bbf96fe7641a91d46db90c59033886eb672634c55c37456081831170c5e80576761738d5b33ec0b3b0b951226a98cac814242e60b1e3bd7206ea0b34d9f3e38700df43af1a6a237d12c09d3b3f957eb9a49566dfb7ca98303fe7fe317fbcb0709ae5569b02ed8f07c7ebb48636ed727660a6678d21335b61471cf52ed6745e1ab0d6fb1e6782f512589febf60f047aa9e72c13d0c9ef26314902a21432ae7bba0fc46e05ee2741ffedbff7e7b172b18f4355af05486523476dd140933a55f927c2994e52c7f5d3674ceaf28408669dbe0e80303f58bd21a79780e75848bf9274b4a62e45417c6033e7af82d7d83322d792bffd981c2a080a48f266f111355610208229120cf8bbbbe1f2bf791378a8905e3da9a781102adbb312ffa9069f4af7f5b68dda7bdf96a0b1f9e0121694ffb3a69a2502c456ccd3841f0a642b9d4efa3f6f9484a689db33d8b7c27d1ff6b2f547e6876204b10e6247a92e38d9dc1158cc5c6a1d763519afd318330d7f073f47409fb6222022ad45383c463753e7ab9ff0c536150f856785c893392ba743c54f015f2575dc0ae976caf5fd923fd4a89074713cbf03905e61324173551490bdafa82684297b56c133f357647ef4d3e2e6e6080456ab41badfed7c0c11792e0b79e47afceeb2d939f23a0c287ce6ee0bd5659c6ae13429166430f4da73ebb5ec34b5ec8f817e6bbf1578d7bd33a8b20a11d09a68d59c62654e32e90a73e4e4bb631060ecc13f0c62ef82a81b7f49b4bc9b71c9bc8bd939ff62b21d815121b4dc6b5832e9683d11d9bc2d643d40193ea0e7d85214ee33cfc2a5fb26a1b73bc84cd358f8f14c7e0fa7c827d8b1765bb163eafc58ca00a406b3765a17cd04d4f4f57a46647c324b6e4c20832d0fe305e4fe39ee5a11bcd48f9e1e3f8bf0d4bfed7d8b946abb9f2b84a3ad0658a82fb037b54b38d8f8b6f802df08c4941269a2a0aff6d0561b195f899201ecaf1ad56fa50becca0b0e87fe8da9a1e5bbeab80b984630488037024ab335fb4bf5e98431d6d02820b0d43a1636a4c65fcf943a93d3f54d024fa19eaa32a8de1c853539e491b67e803181f1365b3b7ca40628a5f879298e7f6834b4079cb1794e0c76d0e54a2ea9eb1dd0eec881f190d52626b320022360bcba1ebd1c8ac1f4aa9d038e48ee36b8518e566567ee9e25d96c344e20487ba7af08abd3f854ab18201608bfd0ebc1361d8d5dfd49ba3ced731e0f60d78fcc547cdce00634f006ee8647399a30b90341aed187b91f3a018e0b18363013f9d9975ab2ea24881e1a7193e8221aee305f1d2431651ba74fd3284a64c30e917b421439adc88815ced10dd0d80ef73ebe0edbdf6ad4a921166a682bc13692c38ce21a61ea8e549e364157350cad6709cbf2f0cdfb05b0294e62e809b87103451395af9b905c7fc43d6fb4bad946c83c601611fbd32051234f1c55c70582ad5d54c27adeb631dbf585b39d1f8de86087e7ac6680ec5090de1a80723facfbda0a742aa1b0f290e32446959b88ac333d67d9f4f326ee7dc3a707681593ceb7d880ee5ad457ff765a8f226d4f8eaae656638ac3001c1200fbfd61fc5490724d8752c232817a6b1ce37e373e8f27ab057d2767b773bdfa0928b1075e26bfb3ffe837251a590aeffbb19f37a47ffbe6b18c039ea74757e2cb4ce2619353a9b2603b9e42a3c681bdb9a93112b0710c0c666404b90b9093b65f4916622a0fcb05102ff5b7a33baf2eac48d4109050b593094cc2a403cb5086090939a84b57c15cbda19ae8eacd4afe678521bc1f2cd1d1e0979220896f8c13f6a91e32f7296103e7730328c439d6d55d06c3d3ba4aea7a6733b0a3ca1757ab9c12251e1983f8c8b8ecf6b154eace5db83bab473a258a8d9541c268920462606d391ce15ad092ae2b3ac32bbeb7d13e47c9e8fca34f15caa7720f11ec2aa0f4f6892dc408abb7bcf18d4e52b0e7c93000947b07aa2ea682515f0c773882aa20ee2cabbe8a129dcb36f95a559416cdcea06c27aeeafad8631796d4a57204d98991d1b7f088b71c13a590c9ee9c53c79b1bddbe37efdde8c21236ffd9fa0ca6bfe1772af76976110248b7eaf259711f2d39a19dc0d279df926c4f6fcaf78ad3f0b9100d98608206040192d65f365dbecdbdb2fccc63153dba6848e3c11967e1709dec9b795bf5d40bb17cd2cb7822def2ca4516b9e2ca0d00ae5e131acbfc0f12898e24f34a75de304d00994bbd97f47ede8ee715a5c62820ba25ab04bd0265ddf83b99c296281f655c289155a46061f9a0af6521cb9f7672babcc90abd686bf06f5bd92eca0e189797b7548acaae4f19aa65e27fcaa37306380711aaba4049ab30a01dd6cb9c56f1225691be327736b3ff791a728c1346faa6279fe9eb5f68c874cb62fe40e9a223601f6e25c74f67a0c762a6a04607b4528eca6d0e4a63495387e56cac43a6559ae6f12929ddd1cbc2578683bcbc8bc296c0c0e978e1fdf1759aa80e9205eb8664543a07cb1f5a5de7af25aee9e1bef418b8b4c271ee955543a3e4b97566d2bed98c62de076552ccde49282c6b968def40115f20879e13f93b91799c3df2fa38cbd59432cef0a93964553ae9900fb33d7a2202f1e3546618646ee4bd6563f7c425c3daaaa470cfa03ac69751eb17eac43b96e284e0ca6291603197031f0be96f140e3ee67063e8f9929e4a9557bc3f65562a457a7571ed9d38e2ce5c97d61ff745acab86e2df488cc7696e83ce265193b945ee33369d229093f11bfcba71b4c54ab4693cc5a52af39839ce542e1c9e032824c100ba17b9cfcd1f03882bdbab0af71881e3a64596a2643effebf4b8eb42ec3bc4e09994b283d0f40504247c8c3f592e3c6a60e3f443769ac2741f2ef98a11c470183dc5727c56b7bfd3b5f0701db440a2e24ad49ce04da6cd3d2084dadbde1b984792c2ec42e20737297a4e5a92e9bcee7e3d96d14b35b5c71d32d5495e87be4953d001815f21a78b98e0cb75bda5bba3c4e822c90f4074606585edc4dcd92ba2ce6d9c21cd07e62ad010cb98756519028170a4867aa839772ccb6b462f08f8b8e65b1c2b247bbb18113716a2b149d271599dce458eb8ba332070feb8f0e87972cc7d3e49bee53a0e840845693aa92715ce1cfe1b0b641f3564ee73a6daba3aa8774c1ca8ba97afbb78e9582c059a8c9c1f79e6) (rs := r10) (by decide +kernel)).2
    (checked hd (n := 18) (u := 0x392357ac0bc18bdec3c0f8866ee48936d6abbc210958e62f83ab2145326012a97eb9b4321a40fb37a63d45d580ee06d3a489ab0fe769a6404af00534c370649c19d15b51362d74bd85fdc52e147d3bb6a80edfe2549da50b10b94c804a279c1f1c54319c813b43f793e9abc689426020238cb40b16e08b6654985613b7de8686d74c8da1a5df216329c1957f13b707461ae573d55e55f9621ebae715a0315ec3fd41202e9bd443beb86ab309295e5d95fd7b57f1abea292f41e46e037a43b861d049e73f6c7abe88494c73a534d18b5b8282f8314ac8f631eea3726a6bb2e2150ba02e4180705f633f29e02b57122294232b0da7ef8aacbe231eae69fa9e14cb72aaff33668ae67ab1fec1703c9612bf34f35460e5fe4a1ca9b7f515c80d87e2cf9fb68c6bd39aa82ff8819fad73f2907a1e2353552dc2711acdf116d28563047140d05ce01eef01c5640ad847901a28f1cf577f64fb909d1604681fdab0adfff0ea066f9e72807628d7a24b1f1d822045977279d14550927501e66fa027509b4dfa4d910dc7fefc2187a5db2756b63de65dbc001cf4a799e2526a5f07aba1cc9c2871e9c71abfdc3a789178d6963c16747ccef63df89905f88091c78ea16609b89ce15e81c19832e248f57e4fe6fb5ee68a0ce67524f78d7fbfb75ee62979cdd5c6fa55f48766a0f0f0d41901dd9c3c3da7560c1151aa1356043f29fa8adf1be3821dac747b1a035210fb0465fac4cd358128c10b146ccace44a75ec4bad8c896a8596acf7be82fec52d43ca06e89e418c5ea17e297c9e9a6e6ec162886217ec7863803722cafce56be2de8f38acb75cad0f5526625d084207702d6dc5fdcf085278a1ba771c1bd04dd3a5f9050ab4641ff8c75a6efbc54f1745d7c1059a8aac06bf806e6bb6b41251967cc4741a6a8b4cb10455fc83e05e89c98e2dce0b7e9e7a7d6f0ba7604303c5c40897bf5e134f639fe5f38b21d18313f278f93e8826e2a320257225ffb7b3324b5c30b75e5ab234b53bc235ffd59756bcdeb9a7aa1d81881824a292493d879e6c2980e5cce9778f0bb2733a658fe1ca81a7b19b6ddb462e332978f5047b9315890e071d5c5f3da248f86fb03f13c7180caa046c106cb3eeb5dd2ae1a32ae32a50afbdfbf2ed980d15ea1715f23c89ef065cbe33cb4f156685f686b30e5cadb73cbdf277c63e407a5e59e71e4a2a28eebf766a6ce4e9e08707d91ad4bea88873f617a4cbd8e1e68e3b49d1738692f5d8a464c0c0b9c7fdbc3b7c6b9cf5f57c8632dccbfd2aa4aa07b74f04873c107fd0fe8714476daefaaa5e6683efc5dcc705839c043e10c6810e7d7612cfcc46c28106a6946c56d75e933de2f466bee8db42d11a002b5ff27ffb50da1a644230975c05b92c96a6ea2cde5c924f96786eb0566d374051c91cb4de7fa580d12e241b596677780620c8362f9d17df434324d34ffb3080802e9ba7b655ce28d802a324c0d616ce5c1b82ba88d4696c1872831168c8c8ad64dbe9d31878cbea02ef3b8d355a8187f015cacbbd5ac25c2420a044915672d035bd4578f22b6d7eb9f41b9ed2e8e672fe5f6ad6070bc96b2d08caa23c5ad34ead5910e5363d211a5df7368cc7e7b89d358c4f34c69dc717d08e0e101e057e73ac2152700df878e3caf4c90b6c1280274b12ea213026ca10ca8dbec413b836da3c9972db50fd7cf85b710a9995e5c19866c56c877f568fe9d4abe9f19afe0aa9f8c5a896904c2c1051d90cff7db645e72aad83f8cac93bf3815124ad292249411eeb82aa361f3d5d3b5b3ad95086b1d901ed9044540b49f0556862be70d75def5cec404c2bdff6479f8e0de7143c388694c061816252820915653c1f96b022d984f8d4e10c0fecb545928a374b21634752bedd822fa895619a1d27f16004145237285f33f66c7ba2889ea3dc7c63666a4ecfe688ca8bf89843fd9df6f320817b8b13c7cd7e9305d5733c89fd129b9e0314ecb476216859705da0a929d85df4e0d7eff20e1f341f4e9bc9119513a0e6a6808d1d51984b9dac04c9030b5f1554a353e457d348c3474a2caf735449097a6d7da94776660b5) (rs := r11) (by decide +kernel)).2))
    (checked hd (n := 16) (u := 0x10790677752827b95aeb472551cdc4c06484f3fef84f20c0ad546f7f8d5e32d4a16b1f2144d0fbd1c5694388a93ea89c38f9ec367e17b220447b4559a13b5f22a787506a7763110be34ec99c687aa3f97f35ddf557c8d2166aa99a57a743d39dc513a810b0278d1165bfeaf39b95a2dde144c74fa5fdd3b9287ed78a805b13d303f4459c15b4f5516b40ba2cb84a2cd9e9ff8e51d70175c809e8d59e99aada92f67e735059513801add2fe538cf99f5e5a71846cdd52a34fc5104a139c3ff37feb9267db7e9b05a7ecfd29ebd72d1a95b2f63fec892f58e6fcac05d75083e4913043765bbd24b9ae58e3085b9ccec3f733701b523d73b5f4f77fa16be3d3d418b044769093e4f1718c02bb466bcbd37801238164a9871ff83ce6928d5330720bed50cfca4638f27d4ac0ef4ae9ee1edf381758dd75acf8dd39119b210bd68c951a6b7756bd113f8dfcea171daa618d26a4ad50a1d73c6f69e05b8276ceb0462dcdbafad2be3d0a450666ee8610c3c9e3ff1e1839a8f964144eb6558d9ded0973b39a1ae840371f0e291706bcb24c0cbd18f078a609fb7c4df9778974281cebd170a60e799991d98c0df74bd71968a73f2b0e1afd019db4cdb5607cefa5c79d0512b198d4d3b65676ad7ec60b86d6fcc475d920257a81c89e5c2116ee69abd0a1efb930829e5c4e82a6296f6849cf8e9347a59e2f99c6f3ddeb5b0abe55fe50a6ab43b47182c2ce1c4632e395cd158c525a950843c2ec28a0f0dae18d3e4c1c4ae82f02fcb5b336971284a202e7b34d60bbd78146efa529752a39917fbd84dc9987fde792877d29c54b2a8d7fcaf162c1458fed08e6bf4662501dd70b178f1a86f5946bea9c78d9cefade0ccd3a372fcfdcc6759860d5086d037957f9d42c87cf96e202b6ce3072c1bd64c744b930047fa6685a4ec5f74350755b9e09767f16f29e8c533bfd41d86ea32d78fb9c549d68ccf3be6ce47fb3371dd424790e9eac03ace7bb582be447e65efee6874578328551865e29610b0fdc8bee8098270da492e56d4958d4450c216762d32f9affe4bebe24c42dd604050406584008febd6b9daa105b0923f979c9d24efcecf8896e006ee1577e457012fd9e624bb76dca8dac16822f9cb2fa6c090c8164ea8a65cac44ba48950523c7651ae14429dc35602c2dbaf0180e0cc731c0fa7ba41a74b48227a39923a6a72073095ac3f69a1bcf94ddec5ddb3cfdeff40f6cef74553e81c2eafba46aee92ebc915bb486a031978ed85d626376a0e3842fc637c97875584f6d103c42538853a534b50eed0358b71b199b159bcc6cb1ce950358a146ea06040cba0f4f954b4c1eec8e1efda3d05b14e6ffe61e993136a13fb4661d83a655eac49e7d95d9002f702a770d8c2737e050b54a78d480d3e4cc094a324a11919ad8c5ad1f93601def4755278311da9ffef348debaba808a79e69bc98f99220e1c85b2a2554eb554a970c1ee803b67ffcccb4d667def8e8a1e1f096510559bc504b419f395a948322bd6053eeedf1f54b3c7b3311a912f1e28397432bb081e94dcf6a2859c91d5074a369a25178fb59273dcb3f1c7649f90beb2552de4903c76b6b38c3029a3b18fe644940d9817941f604c1adc8994d2b71dee9dcfa1daa6ef019b11ea1c44c3e58e43164631a6e8c45cc302ef4a076c28ef8c77cbe185bc2048cc9cb33d150af7e2ab07e23fad6e0650536e91a29ffef8bb61d442faae18fd306ae3c5b786d4e6158d8216310237720b85ad6165f129b9319ed161f37f1b97563fdbf5ae44074986b10effd703ba3dfed60ec4bfb3609a77f7666292d55b7915232214e7ffe66faaca084dfaecc7b68136b0d57a93577b72f1895cba265296588e5d48717fa7b7f3cc1a36dc44c1f5029232f2faf3b58bc793a9719b3c66cf811250f40401462d2c82a9d5a2b1c22bc3c802c70894ef5f64cea8503aa17416341af15e78e6b28fc403ca6b126dbe3abb553042bcabd99878e388bccddb2e4d056b0062c8938b81a310b1338f5b4a193b93330fcd836379b569e24730a8a6647f78a1c75079d4a38f24ad75b1edaf7711d5f29884352e5ca8371aa092d2d2f3ef09b7ad2618c7be61964b3aeb43aa45c329dfe2b3c25c3f287bb0d364acd984aafb78dc2242b24211bdae2020dbdc29f6bf082cd626cdea1de38a924819c77c42507b1200c49d447fd06bdba0c5d27c3f00443d983fa6899fa7f240ce731bdb3aa6f3d55bcbfc3260f0e0d7e4aebcaec723bd122686d1569b90f09ff4c22d616f59ab3b0320a29d51239fec26adea6c5c5e239dc50c9439d67fe2529dbc66aced81f216e928557e358595c0e8dd46c633d966eb9dcd2aba98b3763a42b3faf68e6a40766825b62274b0e5e1c28bb07d787a7e6b1eadbe31f4c809b91a8ca416d5cabc4b87f53e991da13b8ec6327ef5d2) (rs := r12) (by decide +kernel)).2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p13 : Done [0,1,2,3,4,5] r13 :=
  (division (rs := r13) (l := [0,1,2,3,4,5]) 5 7 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r14) (l := [0,1,2,3,4,5]) 6 7 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r15) (l := [0,1,2,3,4,5]) 2 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 8) (u := 0x9af14a279629ad5d3ed19023a42f3073955aa235a3ac1701eceb3e07129d14b8e8658521cab01d940e7196ca3e73281cf5b631ca9a7b3221b51c6dd03167afae376e912209f60b5380b9e8b4da60529ea3b16401f124d09a891a95aa1a245ae6a710d451fb7e96d2b9626e986d1781953285d9278ae70b651a4aba484e63377c3d905ede30d6c859c25e220b0532fd06cd2224e) (rs := r16) (by decide +kernel)).2
    (division (rs := r17) (l := [0,1,2,3,4,5]) 0 1 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r18) (l := [0,1,2,3,4,5]) 3 4 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 18) (u := 0x2ed7978c1a0e932f192a095dab86bbbe8956eca04e770dfc20eef67aed8f43af251994451e534314c7eeb06e4bea7f1eeabde8914a9a163c1b293c5f4686f98cef7df9779d5d58085eb7de3838f50fd989e332df4ec84cd6d486a4395bb62366dd34fc54bb0f41d6d5ec30538ee988e11db778b757243568f1560e981b47b6e623fddd1d4e1c57fe55a9e8201d91003d94ad1f0f222a9729bd4e1d6990e3365c44bc5a55485aa440494aad0527648b8e03c52d71439b4c9ccfc3f1a932a33b41c2468a253bd027a67ab18e88ffe702df88c583da12de96bccb503a5e2f7b877655b5c23c99d79829acc089da081b84fea31806ce41a8da8d89607ef937f818ea2db4a2ed190cf6102a4a566ab0ff7d1fb49decd9940550863b1525732cc50d10df3d7b9daf1870e3560613feb20d7407f6f4be03927fe514ae79546fbdc439a9a5c8a09c90f26eaad306804058ac40c8c614f0178f546ac6cdbdcf55642ce07574bc3b3fa306060810a78efc59db233e236aa224844f9d822e6de09888c1bb7b5196a259c5f7e3e57b9b11e4fdf7bcf66573a850bc45202ac337f80d0edf185a87207619f8d8b7cf0f79c7d590ebf54f7e44ba0fb01e83479e1004b5003ab714452cb21fca9aedf2d424206dc360b7f9737d7e04b14653ceefda2263272067e6a96abaedd7552cf0a47726fd604c89e8dc805a001db2d06922b3bde3b6757c758796971f3a3d8365f558c1e582cd0ab7ac69a92655705c821f45dfa177886689960d7efacbc4d60eacb1fc256700e0c3dce70319fcb09bb8b7400297a79fe1976c9cd9bce50677851f789bbdcd54e1eb025350c755d5947a3f5556ccdfca869067abd0ec5fe091826194b22d7145d226d41246289ba0fb84e8754a747b271a9701140ea45d4cc123fb3067d353634a309571bfe593e64f2f252c9187045ce6ea799ef3d2bb6336b4f6447f77bd6a9f06ebae112c27b2c2ba415614b5e1f16fe23f0f884f6b334a3b9ecc7389b403300d309d033e7d4c80ab7d6a8b88fdbe2a301d58c6326f86435f97091fc0bf8329dff62463c0c50039c069484b29637cb8f6eb25484d5c4417f37928592ac30b48034212dd3b02e64f34b341b1e5e5381001c207fd4979622671e668eb983f28803a9e35db0b9f70a18399c347aeed9511b3e3327480ceccbf86fdd57af913194991a285b66be161bab552a25998b100e73a8e8da91d6cf5a85a925794fb2be84f4a8da679612f5bfd2c56e596ca29c573cac457e3e669f2a7538e01e8e07bbfbdc6f1bc8a0f1cfb71d37d840d0dc47d111d953944095995f29c54a80e77bc63e75996f58d0744b23101e91a44cb8d11a99bc985260323517c3243eea1f9b2474a82e27ad06b92d3ea613d09a7dc8f9709633b887cd6b38ca056b208f6799b1b72a8ff80c0f28cf0082c042b6228d248b8bc57da523614815952bff1af0042a3d844f63589f7c584585108a6c0e2d10f654625715982d81f35d65677f8a2474fd093ce8247fd3fc55a0bca35129f95b4101e063a3aaa8ec79f2fcfaf233ccc4d559c9eec2804ddedf3482738acb56cadeca2621f74695749a1191c36a779fa6d7de97524af8911f5f069e2b65a6eca7a002ef63716e518a4867e5ce535f6315625ffbd57041dd95d17e341cac567dfe6ba15ab483686dd765ca3c5c75c258d27815a23798eb16e8cec1fbeac2892500f43d745c8697b43afbe1ce156b007d4079aace5b08fa328f58f90e982b7a498ff5da7367323a88e0dc74cbdc0a7e682cb7bd71f5b872162a2a081913c52f77251c951d5921a8bfbf803abb68e4831ac5146006d5d2efffade6540b457d60506ed3f549a167e5ca2ad04e436e5e295a7cf582337f2176f11b8696951727965eaa84f99143732deeb09446df8c3d71840e54b912ef1f8cdaacadee2920a3abe470022605f7521445a2d3f84a0306fe6e12c4849b172238d3d060db60638cb8bcce1426c2c9a7c9499eba7342e7f68c19a361ebc817e46a9b81700a4eeb2530918965d8fd964d1bbfbbf64f8ff273315adecb4246f092133b3055faa0767e3290505ef37000bfaa1dad5a9f7da66d8bd74e366c3bdda5ad7d2966e6df3b42810811f3790052f73f812c95fa09db2c1fa0c3829e5d7dc1dd2f8e60c49207041e0b4fc9375b984906203326d731407d03ea0c9ef6328b9e138672c577ca46d196bcb61c813f41822fc37a859d6be40ab90a1e5b3d53a5ff3d0b7d343e449598ec7ea146b7f493de1b9eb50e78bea1a7ea640723bfc9aa61707f030ca73271221d555b13ead53a6800ed8c1506209e073b3807c36ade25a1f214a3e83bb30c9ea37cbf06f7ac5e418e05fc9a657c5b8e2c66ae54c026afb55552b0993b28ff8d23d79df3975ab16e7584047476e4938bbea939a4a5d7a6a96c40be7a3fce33e73be89bd97b81ad709a02ebc493d9af8fc8d7beddf381cd8dc206a33eba6c4d91f1d6ac0bf70a7b6a1c164bbd5edd0ea7e4233749e0b58b67adb32949fbef3efac56a4a70de3135d9585b7207ac7e9194811e2552f4d8d5ad3bbdd2c5e3e85e0bec61fd9a29b8c19ec019004f3bcee4c687c4473bfd47b485843bf30f09bf58adc88a67e7dee2d5fae0f4d1dd718aafd944985633d2381b72413cc31adde17c23806b841a09929d7cc65655b6d3ed7f7a17ffdb12aaea5fedf27a64675f085fa679f557e92f93549d9fadb149e119efddf8e5c64b34e86dc33197995cfa2a10c6caef567bf1b3d28111b9c89424b8225d3ce195557ccd745c0e0892c328510895d785e9c914a1489220ee7cc7debd9911a75d79995e168752657c2bfcf5d77f5b03181fc0452f54eaa1c39e5b4039029bfdb813f482c48bb02c19e4462a39a3e523609fc8200a927a1f6a0c6148d6d011f5e0021bdda44902de1e6e2414eaf647415ecb406df5871fd20b4005be9dd6e49307a1f6e99c8ada6dc3868bde496001d8d7a0d201271bbc533ebbabd0d7f3aa3f2e4cfa6171586ee6d7f4ad62ea9b80e1173ee30e8bb64ada6948bfed2972af94d005df4591205588721c7b2d2f25d8a6f9e070e30d2ba32e82b70c9d3339341c8491c42f74a7ee7cd70f845dd2f58910324c911581046dca7b62d3247af5905022062ca737d3270f1be9b6ded57459aada507f6e236edfe7b118089ac14f2a9a37d12bf1c73ea1c1f92d856d82adc1ff619f84942621ff18d577965ea1ba50f0a96b3bd27e9c886b3863247a880f3b2ae7b798c13ab00152a271754906208f8d62174a3c2959b22322b41c7c473b76c3fa5f524979832b51b4522aadbd1e41533f5c3833a7b272843449599310a75dd943616f1421137a5d022ddc43e3aecc92597a474378c7ebc53b6f391a7d64102dd3079d1d9be7dfac6b0bed0ef2be77a8a07d3e471110b67d0f4cd70aff49c1796e689f9c7ab4ff1c36670098cfe9d473147963de268886a0475ab3ded40c27bc2998e02d9c89b2a52923cb30fe0222af68705d4bc6617e1437d534413d08e52edffc6a76366e06248ad8f5c018bd6b5d1796f95811181fc8b33ad57959f51057147cf8cb232868a415505060765158456792d71159df221e6e20c18821bf5b8548b10e5bffd5be90fdbecf221a45bacb186b08dbfe9a579aef7023e5c6416e9430da8c4930009512a30fcd62b541ab143ad7b97e72a5420cababa3d16cba1746cf6f3ffd44ce56556952c9b9e33d1698de9d158e430614950fa631991e3b84370c721477747261b8fda879c4c2c4064a5fd1875219c3bce46c0793a30977fde0ee5d70d56df887f16a2dea1b5e5a45ed677f2514ee370ebbc3df07e737f944928cc76711c065c2bbeebc4b6f5) (rs := r19) (by decide +kernel)).2
    (checked hd (n := 13) (u := 0x2c2e92e99b1317014a4a1aae41fe3daa1e9acd00199cf2d5a9164059ab89cbc77333f70ad515a99d0ed41bec52dca77bb892f9c76cb363bb8c2314fd6859a3134911e88f3679cd03825633c69e154ea934768fbaa51aacef9bd148f7218e669809811a4f4f8eb1d3571004c56060dc38c894da23e65fbfc839878b128c390ce0238bae06a825c8e9e36da168d79c14528af3d7932de668c4d64c0245e23b2e25c90016bdbafee60778729b1871b9259dcf1bcf404a6a5a3a1ec2aca4f7e2c18a79f48ceb397a1ecd6c2aa6e8b48c01a3c48ae8156f4452fedc472e94317e7b5b1e7703afe9e92f5510281033d3fd044872924af4031669554d99a199a44b874c325bdd0c71c31b1235ca09c06aa15025a1b8f664520e60970f469ba4108c46a2aa286cc9d6e078457239e6afc2110e30dfdd2e658490868bb0a897205e6031b691fb7284f2467172a054e989b8aca3c5be3d7973c1e8a228c2a1876e059272b7c25c87c6e206c876f1d24f97fe77913d32300d929a130b27e415bfcf8fbc05425aa4d2837eac93bfbaa79690d28368cc36d3add73e24a60735148c20ea3eb925d432908b3081aaefcf1ba11710485a8792ce065effa364cb0548d98d023e3c8acc3aad4b293ad61c0825ce5b35848ff110ba93f22126564b2d1be290aac5a528276528add348fd82ae65f74a1e815d87f2c4a7dd924179480498154c60f405f1b99b45082264d09e768ccbd9a3b1f66a37151c3651f70df0ef73b4293fe77b271f41ffdf5eb483f5ad8a624399655c97e1c67efe56d5f2caa08d4c7ff5be0609288b9394471c72fd7e677d3756b57f97666fa0517a3e29e0fdd00099302d3b154b79a9cd4c0b7e97abac6f74e82506628124653e181474fb7c3ec327081354eb6414500ea3cff3f4a94fdff19166a4179016f939a89c66c4004a5524174a2bbd36dcf1babdc1cf27b97b51a4c0010aa5a629f2f51b75ea29c7c57c8941d027e837ff506775a92609c077b5a518e061fe706450d0e2ad68419f5da2fdb491bb20ea4af3417fe830e7b12d0f8b021044b14c24a4a1440d3e9b77ba5ddc54211cf78e081e9bf507fb006165eb0150d7b18630d0e916684cceea42b480036a90b6bad00336f6) (rs := r20) (by decide +kernel)).2)
    (checked hd (n := 17) (u := 0x4ad2dd8e5ef27442d46bcad07754cf2c6e7b7b2443f551ba96046c9dd830d2ca34c49e51204d56ff664554ef96723355e792a90253be2ba4cca615dbf58544b20be1d7802ab234dbf3226507cff8863f06e3cb31e43bae45cac87fa64303ce6a8654ab5630cef40ee32f1a787721c41c14d92bf69f48417f5b77b410d612f65173841552fd076f6a441824364968e906f17554e9cfa277f30a64079528fcb4e3ed5491c096c6f3b48a925a282d8d07abe7c8ce0303a0b5584d4a5118e8162151bb64d8e18f9a0919d03ad17a40a8162c40f9c6d7916d871533176d294735abcc677012821c47df25bb25dedbdaaf7a8929bc44364e815badb54c91af98d1e32893d2280e96e405f0e98e748ed00b40050534ae612dbda9f8a9de497c27c113320b3751fd3e477a1a8c8e9251d25839e18791af71fc822859827d7357fd9b83d32104550be4912bb2c3585e3e35285bfb24eff9b361a6d8ab65aef233e998ab72fa3b1d6f79970ec49ed2de4397f7ad7dc807b618e834a72705bce93514df4708a5d5581198d3e55e0ffadb1107f0292d4adaf4068913421832f2d9ef047bb239d2a90e92bd582b00b6b81fb33a7526bd3715465567c3966886d26c4810ffe06d94799d343bc00ce6f72e0c2266990be22c719ef818ad6554ad34b19383f7d7dfd5b92d3528028215f92b4340cc9ad7b0edc07cafa35934c9750873b877ea14ca5c4d42b443c787b8bda7f0b46c9ef4f2278856d19868728c9f17a183ea9fa2e75c7cdb3a39eb70b76940b86b13dad30a731206090ef04555f3873033123a0ea7bb3ecf2456b92d8e17091a49a4ebd962b4de8ee80286fafecac2b78aedb501e785bca4bfcdc32d995a044d3ac9e308ddf0f3bac0b5e68138cf9497eae5958d0e9e493383771655c75eb1ecffe39bd878f4c313590255ea066cf3b9f54c893ea5dee7f6bf07b89b0801f19fafe273a4d27dfa8d25a0abbb5d2bc1f5b95b76e4bf61281ebc1574e8d2de66a5adad054d206493594f7d5bf070ccbf4feffb915c1f26af45dba9ed55873dbf1e129712fef37092b416a16fcaf07fe5656e64475edde41df61fa46ad8031cdb1af507cc278c190c6cec3e08116c7cd4ce6200463b63e261a2f6a708da671f607d1e6ed2532a759257d9b4a48bef91e82eecdec648f41d8b7071cf2d5e5a225a32e6e74933a7f763ffb59456b7674318132541ff5756088c5bd366083fc85aafcef1c2c275fcae10923c05193ffc80341eabeead10125b18c070c74770f1a4032f7b3f2a60c8fdea22fd20a81d5d5a0d385d9a4117c153d14b54fd35b4895b2592b4dd653cde7e1bd7f7c9d231eefcaa103923d14875f2dec0f585060ce793763ba9af298ac577664a9546e013eeadabd12ec2e027ce90284aba86281c573d166f45a525a978dd90e1bbc3a72ea463c1798a558972952e1434f4d4e18f86ace65a737e57ac2c59b76b0f66f9a4b0d9c2419482b6b436c084ac770b9459785908ca049f7eff1f2b81a1dad2f7494fd55d4bebe18a136e2e141204f8d498ad7ebc105d061f21fdbd14f9f18c59eada112c47484a41a1810d475e13ac45742b7f17d1d83229c7811e62e96a5a22f9d5ad635076ef862e571c552140090b9e4aa1926f26cbaec31d3333ebc91418c503916c8587f6b08b6a3e5da659c6e4069c77818d9c88769a177ec1c1a28ef795bb34a03b32ca3b784f44d08f846c75d04d9a7a83a5d04be6b9978c4603f11f0284f4396efbded80314fdb9dedd041fdb4c258187ed5ec6fc00ff3f18a42f095063acefd3e3d4f249a175d27715116d134b03e65e029b1796bb967043d02afe4721ca883126d1433d5fe3ffff8c62ab45c428b381f8790807de4222fa2318ee0b28d35700efa00e3df9c4f9faca91de59b9bcd370ece818d154ac93cdd913e3ce72b78e9017b286e96c4d9eac6867eb7cbebcd12cb1412ff08c587cecfd0aa0b4626fb24a7aaca064e734e53097dbb39b1cb09093b07aaac411d8602aef6577d3b287bbafca136bdb2abbfe760874cf159b9e7dc1dba819b5980db8b9799d8130705574607a32d426b8c641c559a9608a8c3d00400821906a6f9602fafe9510f4e8faf8c53924771faf575b69a14646f1220863f223f5286800fc1c2c84ee09b9e37a9fed9abbc3eb622f5fc530742430fde1e895f12915c3f8d8f5dc9a5e31d62cb9288a932cf54953d4c1bad3c86fd72b7415a8924b08cdbe747d497b9614d274b86c9146170400f9b13e74397fd21d23b396ae00dbca2a507b64bce89532d3f1635e73f3046f79d0c0bef473c2675d9b4f054df20da6681a825cdbdfda90cd887d91e8630ae599f1d1270043f4bde8542a477d00c01385915e2cf650160f589cc589bb086ab154f46d18f8ac2757e5e39cebfe61fd993a4dc2eba2d1d039bf33ef239394a606231ea69efcff11aadca78235095738f42254570cd50e80706deb18e6a56c2bf77fa6cd6cf0856bc8c0f497cfc1f2168f31391ea9642f8863c67c07711a00a16384aad1deddce94360d3342716a4dd44fdf465479c7eaf8f85818ef4c3285d2754adf7ff4900ffdda09718f578613aec83724fe9c5b9b956f88f0075b20c39948b413c72d7093c019b651c52e998382a1af66da081bf5d103e77d5d0fbc2ff2bb0b180ad58afda2ea5d970eb2317ac05e00edafcc04ffa54f7a0b07a2ced2485e9c06db0e2a65b9ff7d0673c9062d5ca244abd985f6117ab44de74c99b9f03b8e9c72f1dfefd5f421de27140fc23cdb34b2d806321fe7ebadada7031f3b75882b6a87a0fe699d30dd0070ceec8650188c4b369acdabfa753182d5273930415329c6a9255ba8711383ed7e05b35ef78acdab3f3482f64da5e601f3d81f603f685df018fe4f9832a9dca3a5a97d74af511ce4c1d776dfe913e5d029c788e11102823c43d461b826d20923aecb71bc1697881adabdedeadf248b724026123c28acc3079dc6214d6786772a110c78cc21dd0b0c18be7831e68c10b93abe87964d175c7f0e843b0120a41126ea230d359486ee3569ec0eebda0bc4dbf224569e8dddc062bbb139e910f41b3e64c57c43b3d9b949810cff0e7d59cbc851c94d6f84bf13e1bae91d0969d20f3319c11ba55abe4d602cf9889f939a7e62b4fb48ec24eda20fcd5b93c084cf926533beef28e4226c9d97cc910120a0da95d755fb7ef52b4f75a944c38da7ab23a2feb9d1c017eee011766d6eec1e217541e9be313b998234312b3928c3abfca5605bf1fd6e59c4d0ace89ecbb8631e4743a83d707f5e02a4ebd81f57bb71577380a69000df909e9673cdbdc01e7cc81c89f1f7c70ac189c98b637457222e22475394353fee9999cd21b93a0c5d5952d195380f64813ed3fc929bad20e01db284be79ff1dd02374606a1ede542eedb26d0cc61fc979cb56ba0e704dc21648bafe73b2f2b511158517a39b07a2b263901ae7ec3eb1ea6ea42bb71d89413d26e695ad1d9f55c80f11f939991bff08458546cea6ff068b990c0d8a9b74e0a081e8f62444b3d2ad65f9aed54f5c2427476889fcd4d5ce157cf5ca1b73b4b16b5a3ee22f9cca91595536cc60187dacf1fe32c28b2ba2cc4e3ac8d33379c1c9802c0ef9b44a8d3f576352cfb7944704d3083c1dedf2a0955eaaf2385c82a51c2a4733cb7fb51bc584ae162b3f6b6f1cc428bdb4dd0a56e62154833775280c75b3d5112e8b0ae5aaf1642fdaa9756d59e73d50967b4f3a505956e4e5da529f9296538de8c9027639f25f8204d998beb5f5b81f4559c7a2aaff2a4e4a8f18ea79a2a126efd1009935e36999fa2ec7217a34be545bba237e94b70730c5ed04a049f9e8b104c2ab94d62ca628a4723a85940ddeb47bc623da392e32d5d46803597c7a7b88c8cffe2523e89cde91ded59350291527a90c365b4be9f3a02d075c03ad06fb4c52d169a2fa150271e8f009b1577ea1e589319b55745ff652eba864e8feaa3e97e4304beb09e4adcc9e5744d54d869b3730ae418a0b88ad6ed7754f265268f6c57699e8a4ceee1283aad17f3a78563d8385f180096cd481b13297caa90a625d1b0a0e95ba1dd1ec9ae21615e3f502dbafa418402ba252b580d0ee894b0b2d161105b132da7b75a50ee21030bc0b12ddb01a7604dd708c6dbca36f54005e58257d1abc07d0c5ecd337940c3c0e5c92fa72641a2c0938d4d1aaf00adc7a6ccad3994f903927c203bd05b6c200118251eb3cb2556eb6f491287f99b8479752edcac083cd583d13d08ef9c19d55489c6db040955d20b3e67517584e9378d9e6f61fd5771ca6f95849626d2f205cb723292011d45e6840af58a5700f9db84dd3ed949b47d4c35b27e2a439a61bf82e10d919e5d1667b8092097f529f27043d95de10a1021a875e1495d129ffb01f02ba95d6e2106505aabb887f7daaf5d31712812673eafcc0dd85f712cb74534234601f95696a9b3bc1253a42f121241232dccf66edc1ee46cda77416c01719c955e0e8d1813e1ecb9) (rs := r21) (by decide +kernel)).2))
    (checked hd (n := 12) (u := 0xc1f949206da017a9ca9ab3d5227cf0bdf6ed1c3c1d8723b4cd8572e4b5751d51c490807bc32573a6b21f66287de642a7414f3c205f474078481ec8c41c3c9c6c9d03cd0e3fdc53c2e5555ce79d898db0bb3ee26721532097ae1cd98308c5fe05974c1e6051dab850dd4b0bb69095073f9180937c1e9bbaec5048a3516f34d3587c464b760411199da85fcf78aff2d413481d3e9309cb2b8fba2d125b510dfb4d217b09bdbd7526afbf213d8edbc9e600467bacb056eefaf501846fbf365b35226f9dd098a1b924f5298f12a2373cac36e73162c7153a4fd64d4e3fec6f57d75dba4acadb00a3fd8e2e9da5b90598e3047b17fb6f824f5347158369f7dfd32f5d58905511a6aa5dc309322c01ef6403dc0912c7ef26885fcdc65f9d32c1a13e516f56b40fd313acdd14bd0ce932ce505f53b4d3a93626c2ae34e8e7b3de92e0dd3202619f1807ea70944f10381663257358740355af3693575abc8037fb4570661495a9b13bac3b6fe3c3a99de1369cd3813515e9d93915128d3fa46b3299efc12dd669d401513976d1020198c507390a2d048da47dc19298181e0f7060e3dd6d7f7be5f739345d88024faf2163a66b31da482ecc434bb90f5eb31f9e124238d15abd6b5894635d39695cf418af91aa1e22ef6b2366b39e5e84cc9bf5bb529a437b7167452b370793e64a37d8dddb6c0fbe28bf45f05de07e7982d6de1d03caff4ba1ee81de3319736fa774f00610f6545983578e3c602fc7f48f8802aaf0880595f97fa24699c3b31c062396b2c2d990dd0656cadfb6ebbe7594edf4) (rs := r22) (by decide +kernel)).2)
    (checked hd (n := 14) (u := 0x293639314259eb56de0f18e8c9aa75eca0deb8331bfbe79d812642f4a1dd2f5f6c32425f8e5a687611a1473afdce571c02720fef02aee6072ccb6778b0cb38ef666c56520e65735ce9736b50714a3acace73d66029f57998af20ded0834abbc88ea34abd8c30cd748c4295ff1290781670bb0976da1ba1d5fdcbe2e0dddac0e9f0d364189f1d28de64b39ca73598a504c468b51bfdb380ea97649a7910ff33c078a1bceb2a17f0c553ed2bdda50139b02f79c272f24ee7fdc2fabef4e4dbd5bbf71a91e7e99effec9a79621cd07beed3b838738c4b9ccc8649f88c4490e90d6831a90169a18d821afa697efea6f31ed2ffc70fcfeccdafdccf70fec965f9e10a9b503ddd9a89acf370934559ccdb9b585af8bb7e2b3fbfcd5aa2fea26e185ab1ca47f547dcdf1f4800c83eaf698e493b1ea2aff7c01475ec3ec17beab9a6d9d4df172de6dbbc7ab4d98babff5975b7ef947629261212ee6c3adcbd4da4935e1bcb54475ad21df431691e39cd2a62daf5cf35a528229fa8d294531906b0292377c5f5486aac773398b4b63b6d37953cc822ac9e29c1bf85897e99904c50865dfa0587e64caf9bb8cd38efc34cac19118d3d848f06251fef6708a9f8142390d7b624d1cadcfb4e2b46f4471095526275b05aa1b1984e4bc3b2ddb098d95692ef196418e4c8f0499d6c4fce641c126bdc297a759bc1d3ef556b50efe1ea6c198f46a994aaa6bce0f9f6dcf4c422317583c692ae0ee18463d50cb0ebb64d06f82ac2b4415001851659084c2061bd04eefd9b6c86b664209b6085abaf9767f7831e288308d42b5c7af7ff5a627507090119728035b14edef7852c5519d4eb310febd04b9c86ae48782df1b045ba96e5d27a7dd675e4fa9e363059ece60c55f9a7c1276a20d1d9aa699057d88aaa3f56899851d0cabf5e85c90cc7c38ad411358e06fa9769a5629f3b323164b42d0018212576498215c6af63ea5e879b95ac001e2c0dd73a9d818bd5e48ebb8e0ff1e6bd4f9bc84696029ca2a626adddbffe25666766f31c9bde072b707864760ea9b850119778d3dafdd246158c8231678bc4fdbb8e362fb77de439d6854446cdbe030c4dcdebd7f1773771d89759fdcea99a99a3e01589eac0ec5e6d5983ee4d1017b3d0dabba7b3ad7ebf604fff54b6fdecf5c3c6e7df1ec0fae38139c67c91c2d358b0be5727631561cc9cc04f54add1001f1e884ade7cf00a0a5b9967de2ed5b16ab5bd36ea35ea34a196dfeb8007be27aac71a7c072753d7acf240369b5fd2eebadc4057f155812385f2860ca12b129e003a5462c05829f23c422246e5f8857) (rs := r23) (by decide +kernel)).2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p1 : Done [0,1,2,3,4,5] r1 :=
  (division (rs := r1) (l := [0,1,2,3,4,5]) 0 5 (by decide +kernel) (by decide +kernel) (by decide)
    p2
    p13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p25 : Done [0,1,2,3,4,5] r25 :=
  (division (rs := r25) (l := [0,1,2,3,4,5]) 7 8 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r26) (l := [0,1,2,3,4,5]) 5 7 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 13) (u := 0x6d3ffa44fd4ce744a0aac6f0bd132ba6bb3a6e0992c1b1a0b85897c55054ba695dd94f1a9cbd546e805458dd584a9abbe9e79a3f8b204e9884c37c749cdcaa58a8fdfcace99acb889f34ac25a55cd7bb7a47bd3eac31f576c06c9ebae56c6c58986b01cf6b8223c907a5aff5bbb8ce26631fe6bbe80517e6522dcc1b9062a4e13b409948e87149bbad3bd4f2da559e2f6037d7228e361054cdfe4af91718c0dd9b52efd74964cd4ab7540bdfd4b19a60f5e70b814eca4b9e061bbb7fed073ec278fda761e49134250e83d694fd3077f3c83c83c701a9849270885b3f6503937dad069bf209e5ac5629aa4d42468c1b7a95829a55690c6359acc1b444620b48adf6c578feb55493b91b4fe0c360cfe69e391291a78c88f30d91c939814f484215901fee015bb365c64d010d0cf0c73e655499123d46a3e5fd82d996281cc3ec6996d88155907432be9372d188cc8dd8ad7fef14c3a68b3510adf0f667008f01452d7be9c264fc7a9e260452a689a999d3e1d45cc145dbc9fb0767cb16147eaa1f9a9b19df3b1c481fa1d516bb72628b612b07dc4260cb4d4ccc2883217bf414755469ea9af3ffec2f4dd9aac9f79ff9d152e83d3805a7e890f9468a89f42cf8bf86a1e3d3556ae0bec12612c4000cde4cf032b4b34c7630e73ccf7a595a2a48d6e1fbb6e1a5a87d433263615c2883e98f805e8a94a54cbc0865782ead60c3a2134714d98856ee8b88e99ba2fa26b966903f4dd7813b0becf6909f50e2be1e1b9140c9caef5a5c319982da05f2cdabdab22e7a407a98b106aff150e9e3b1118db9c1a325128bfe622f0d0acf3a5f29b3c8c7508c391151d590f9f62dc4e70521dcda8f85325ad287529f79e5cd7e4bae99ac7ab1b2cd8323e677290c70856373e9d3916ac7e9cae4731ab5c77bea504628de0119777017fc12b761238e10505a380dc5c0f7eee5535b9af3fe90526af0a90d9055d820cc95f0c1c12df36ffff4930bf1758fc875cfcbd7cd474951d90dfadeaa7a50e4f8c90c43ccff87b5266de4bd59e17dc9ffccf359c04b4c85efa82482a832fe04ba11dc880e10d45d48f42752e75b00045478f469f7) (rs := r27) (by decide +kernel)).2
    (checked hd (n := 16) (u := 0x4cd9c0c81eb83f2fb3a78f732642d63572916fe39594f9d70d96207904c7b1f27b37e4d68d02c2142a72cd511fe1770e8c159dda23988799f1aaeaa006af3647e18d173624b1e6503c88874c8ed34fc53ccb871c4848d94f401a2ef0c0818db12907ca10a4ba9985d5640ff61e7cc78f68935155787a43c8c6c97d859921a988d54b9d110a1015e871a3687127194d2aadb3f333659d8dced43914202f0ccbac9c99d4ba0feeebc19a005eb9ffb2a62532ef5df4f4462b1edafbe8dfc2f260f47ab2f76f17cbbfe7b51752a23d4ae6e1a237c488351c2cc447481d2d32e4abf7d6b7dcbf7ace35d1df5c7a7389536c4dbd0c7a1ea9e772d008866b4f564f5d92015f509d798a2876e3795e27d399f25e0c52fd4e11d84acf0d6209ec29f95ba5dbb87d8fb19530cf19fee6077c60b927584577239a53da83969aa2d58d8c6473f6b5a04cbe7cfc5463c48125ffe1d37a1caf1543e55ba06da2d52e8eaae54caf6edb15991ccd06f5b656113d5d2ed2d1daf63f521ee8dc3fcb98ef29379b1c0101049187bd33aa86801889ab85fce92c2caaf56844df746b116808805729bdb01043081302f5c952484ab4d1924e76bc8a6229b30baf42664401df748966e50befde5767487f9f15279b0f59596d6a100e5d8ad4d752ba15d27b4af9edc27dfaa9c7153a9ef769ce7ca69c104d6c49d1f95dfe2314395cdc93eea2012847972765bcd8a6621de28e742f242f7b154c02fe72b066c8794fff0dbd8beb92bad8232f9778e1836db5c25f2f9e2f767746135fdec2a10f628add303ca0c3b623195fe9cba9707c94f4f45b7f4ae6710e9b2a395702da8c5950023b9be8de97c18ef53062da094943502e3b95c6d6d1d796faf8801615cb8f93371309fb5c00ad91c2956ae7de90ee351deddbf9092a1d51112af675e56c58215cea3f0a8a368796bb4fe2c65bebe96787d907b7a4ea5700a86c1d1cf77a66122a5d83978b8e77f0900a7eab186743b152f7eefb6cd17f68b09b5212f6fdf6d185479cff6d337a903063590d6a90ab9f9bc3f2967637c7e64359c64f9eda9370c4e0e4adf8f8a626107286b716d934124d22cf31992b3de35a7f940b88b54c013ca0ae00b7b5be9b9ff0d9c9e5895dce522b7156b60ca0d2d6f461af6eef0057f7c05c581f9050f343b35921ba18dcf1c805017a24b1c008382b4470ba8e4cdc11e59f0e8f66d69162057d0be9572e21c412936b69573523927448bbb68abac94fb414607f886f7c0eba55410b67e073c09d89eb16e661ff29a8174cc63b6ee20265f573b6b4190bf75c63ccef86807537b6e34162b51a399aa3176608cf3c636d86e36c2905df563ceaf9189004673790f2e34cd54cd8866c1922c0f12719fda8c388c7a29c294cc0c06aca12c6e5f9c465bf6369361b9c706d79c87e59617766bc8598e59c2db5c308d5690290b2851d031e60a4c8253617a5e2cfcda22e77ace5f0502a5c740fdf1002ed98ae1f3dce30f9d034acd29062c3987f6fec863deeeb6f1aac9fd7bdc63c5b488af7ed20f20454cc9cc53ce6a24d175ebc19cbb5930a339eef801b1dbadff9c87bd9a57de08c1d83867bec79af9e54f7f50fdf35b3969c170f73fb0df8e475ca1ad663bab2d8c38116d343486567cf8c6bc240723b2e7f15fa5e4ac3572ddacf213a83662dce1d5422e4a9a85e23d4bd2588d0540823078174c5f1a7e58f66b69e126e7a7e4d83e15dcad06ee2d7568a6bc7c7d11c416804131468908cac6857946e4830678150b2a23218b02aa5fd441f69d3a1e0bcb1b7ef6dd0ddb84c32b7c6a84f727f67cce8a14ef26cb16d2d78ddf75d2cec8ec3be690f7a5dd11f80f938cc157f38b1ff6c7c3c4f1d4825cceba853127499a7a879df39eeaa0b3472e58c737bb3febe611499d7815bc466b39c892ec7282a7774cae3d251df0f7df2700261cd72ae4814e8f002eb767906d7ecb761e2961144ede051d0a0c899baacc4575fc9765e2dcc75b6034311e3bb95e775dfca01eeee14d0caac1d00265f1eec1d665c35d89116219716bfaf61f4cba36335edc46278a56f71559d1911b784605bd7fd517577a7441e21b97b260162d90dd5033e13ef5f3c12ad7760ef6962e65971292f25e0cfdbc0c71055678d957a06ba51047cc74d270ea278daaa88087d49f3aa3b1ca1ce8236c2b574c2552c33ac4481d5835234f2e853da6aa9ea84956e8705e64c371bc982cdc89dd086046834bd2d48534ef0c122074c1d595ee0659ef4e8d29a7551948e642e1d100d0a63cdf056c243f43340250dbdc69b7eab09dfe10927008b2a67ed71675c8bfe25173fec024ab62e3a874f65991a562f325e6f221c2b5ab12e12f62c6f33661e7c5b4bcf03b8cc1f70d02b3ba233c0f0f351a39743da5a6a401246c78887c99045fd942a83197ef1554f8edcf91265443797ed870786e8c7b986504be6eea78df2d0316a0d0e46002e69bac7bdea210ae581d92a18110bf5a52abb234fa8c5f66d07870fd0f0354818b1bc68658be5a452b0e9fa2e543a603423785cd6e57de3daa45fc042a07ce93d9073f8c5354c3a741f874017a6e9151e22ac59ec7f7964fcec8ec5afa0f22fe7a140805ec2d7d87c10f1e29062e94cd49bdf5802bfcaf318b85b7150a5329685c2bd83657260192720d9fafbf7abd8842254abf71370fe17d7fe4669b2ab96498a5f00ced6e5c943763c0080168b52b46a4c2a2e369a4ff8e824ecca9e049ae9b6fdf7028bf4cfde6abfa35ea158aac6e78be1562909f934d0e156fd54001cd4c58ce99d06d137ff872f3a2b06b5efeea1ac00cad59d76768d363a447ccdab04b40dec884ac6ff2113bb42d805e7fe9cf5aedf71100ee841855d457b0db6bd81431dd5954fb2da68ea138687ac3e72381e36281083e2d20b96627fab16425a5a6bb87d8f3a1865fee0d55618f7d5eb3995692ddaa18430fb1740b1a9471d2352ff1d424f7f9bdfc24242dab3d457ec005c35468bc2c769da0475d80cc6f7e9d54d6150769471910211b1e3d3ec047da4473b98594727f086335ab3a62ad10ab8f7d0b56557819a2dae25847cf7528d5945972ab621f5749b4745f0b0a2826c328973b7f1e62c2508d8f5a916bea6346a74d402a61ad44a73a384d222c8014be223b7e22c1e454cffa690f411dae6149589f44ca9c6014b8c1c72985fbf5218b457a73f3d415e7587f0f5ad4f1254755f38a92a0b81101482ee5fd20f92af11bc9ab86186dcf2e656df67cad8d7abe350c90590a311710080e781b2760fb9cf16295cd089929dc659ec86e9e048b972f82b4bbc042485558c1db817a838b1056a31ce246cb8ca66dc6b43a9dad0bd2b49f48e6a2370e184ab3095f2f67a18ff0fd49de5382809f350c37b66f250be057d45fcc44cf2ce3ccaaa906a5ca4bfdc66a005c6a476868175c5ff12a031d31c534ffb46771809f87d4e40dd7780975a0bc340d5b1658bcdbe1b7d0e34baec126fad52e6a32696183daa0781032e9a98e958ef84897e52b66c2fee7696319d80a1d723868668f59b454565133f12ffa8454d33bc15539ffbc47eca046e14057894d29091a6bc9bd9a063d0cb5386933eebe2e5a719136c9467415d255090a373cf8ddc9723c59b194b569018e5487eb11b5848ce265c31051612914004b25f1b116aaa0cc99a172fb0e60a96cdb000a1253b4b2aac339e3ce78567b6bd9a848907634d5355ee30d6b5da6daede6945fb5111c042ece21ae78bcdfcf4d8f79a479d7dfc602e31235be2a6a400e2dbbce91329f1904c6db8eef14a80783b3c57a3dc31ed5572d6ec6a91b17f7743607e5945ec7df06c437e74b0918fc9f8851e8bc0411ecf5efdde9613e077934bf0a4bffd02442c46a8b85a8988810111640432a27f57d9ebd6d246185bc42fc3efe48abc7010e12ef0a760be191dd9db34bf185cac4920510fcedb22d1746ef5abe5abd9ef3ddcda7678eb8fcbf437ee22b37d5c883dad6d56b1d9e90dbfbae279a7f97436ccf8f1e889ad926558381c743ef48dd421e9f2246ae6c3dd046153c835355d24481f311d71072bcc8828b07152bbe08104d01f15026275eada4baec57c95e7da08fbf0bd08c98d1b1c8181cbc8fa8ba7b97ab646ff961b8fc83a6351bff3dedd7e5c59846efa8a7605a9ad27348c90978b4c071a5d214a520c84f365955eaa1cbfcd4c0e7caf83f0e63dba7ee06a975c0877d8fae286ce093d9055a30d226f3916cd8e8f5ff2b1ac7ae122dce8413b77add32b7bf7b782a123ad9a5a31e54723c90e8e0e94dd32f66557f4ecd6050a7e968889f08844635b970a70e85997a60379fbfb67c29cc68ef788e91c09143a27d60acf1f2a2b90dbb7e9d03722dddb8d5adc31a33bb41aa10761c84c6401774df149957899815db5ea26ae918bec4128350abaf4a3d6fc77dbbc0944f74dbffbaa046dc9c1102e41e9c128579beda03ddd298fa8e890093eaa190ee1892450fd7f3c0cd9c9107958f10b4c222db661a0d50d3e0bb609c939712e4b8d1640ac1b5e6d808d6d75642c2a64f2a57e8fb6265650b16c37ec8a296a1e47633d625b01c5afbd3b668e00762bc3f857242d54478fa2bc35f5317a77e4424934cc5127fe61a39e9408394e6f7584d189a7ddb73eb55326047ce60595cd521bba67fca99ff2f3ec430e59e9b9f775eb26a45c7de3e0bcfc1b7e30060c75715cd098ed7e50d20096d5fe3814330d784306716dbef70b97bd782500c2f3ea5f3913b01f3b694bdfb9e914e87cc42af621e588657e3ec91763fe809e32ab7eb11b3e167882484c6705107395000c3d13f944f22cbaa0c7e1f75ef1de19a9dec5f20f5294d1223c144a158f345c658319e87a13fe666e1ae802cbf4f940f1ac505ecd72b6eff230035af4b44da470c7cdb8b65b24e516d57eec0714e3feb8ce68e50986aabe210d41883528d3be29e14d63451bac8e9539da9280ecaddb1a675af2702ee3e52fcdb27e0fb0bc3731e4007101c43e6d2cbc5ae2ad50e4732077834e44397de35b7658d8c1d6aed063fbb06c03636195d49514627ac4942da3aabfa0d2df1dbcbe312ce45a020166f110677f3a45045a78771dfc24ae3a96eef756a093d53ed3ff207584f188ea9812cc624f721f547b006c3876c62980493d611f5577ab716a1152080b496fbe3f3591064ea0bf2c642407b3e1076df208beee46f6f4c7b77df05a6f0afde93275638230563778769d2b8cfc481e28ae184d8caa42c9f75a84ac531cd16c5d185f3f9f58cfd3ce1afda566c09351017abf4a9a646e08d2c3dec054609fb3f0b67740ce8cfec9916bac88d9b485bca2305bd45a19cd00bb48275295f35b1bf738a8796a8eb6b971425a20118df1060aa9618e412c96c509dc565d683d341e3e612e1902ad2b50415badd646873c61ca859efb82b1d207f997c8630c2bf8c836d04e05a5e0ce9d2a52f11b1369acc1cb2488fad901d26e488b4d6099c58055c2253859b11fdfc9a8221d0329d2a01b2222f9d7b9b24bf1d2022d06fea9c2e2c49cf88d5fa47f63e39303dd69a881efd4848abc59b4d2901dc40170e4c27a496b1b89c6f9e6922dd6dcc315e348bb4a5eaf10c28f173338b941dca5522dec8db184be7c6e32290676fa79713c6c0b0b84245af5d6a9d032aaba6f245b7d7b15720ff7e0e42b0a1d305982789c50783fed476d4cc499b0e89f72a26f370c31ff8a942980f3fc58eb56f96d784d749ed229e1e07872b57ee33626196d1778db20b5) (rs := r28) (by decide +kernel)).2)
    (division (rs := r29) (l := [0,1,2,3,4,5]) 4 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 12) (u := 0x48c271251b9548d480ea02bbc293d2b4ac7ebc5975c533d2084205164990035d2e6bb67dae84c2aed3cd63a11b47140145294e2d4619d567cc8ad5e7bda487cba95ea06d3b840f9b128b4a043b7b28b43896d45591667298da2d463b7797b6186fc944522ef934f131f9b5ed49b3b3ccb345b5a14dc3c5c52781d41b0da5f2eaf86585ba2ddc1f7f79ac7907fa89a97a7247c155ef215cc3ffdcee42ada26ad1ea6a6529159986686cff298a056e5956d8eb6ae943beec85a5da8b305fe63474d88b19b7067010fc28546e03414f204ebe2f2417d374527a7d0968cc3ca69ad60f0e37882162d7167afa865a974dbe0e7e5224894a22f606644a83141a18d11f12b9c4d17ec4375767457c2862b50cafc1a8f5749325a4ce9bfce16a530d63f210c44a37e957bdd473f2b280d889513cb2be56efca4f0785e8523107b5b272a36b832aa20d584ba2a072c44bd73a8502543bb637648db65d021b5c0bf41d48f6a4f3913ab5c42b61efbf21c1d96a072688f6d2ae7e3ae34b9262f07c68ffc39198a5c40a70f9c1ebecc536d351643071b01724dbfcf5a11ff235382de4a5fe8daabfa38ee7c5c55cff2bfec9faddf4f1bbc43e5de0bd7) (rs := r30) (by decide +kernel)).2
    (division (rs := r31) (l := [0,1,2,3,4,5]) 5 8 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r32) (l := [0,1,2,3,4,5]) 2 8 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 14) (u := 0xc3be798f0945ef57af734fb872c9d132af15fa0b4c0838140d7278edf959f1f008f24b8b6cbc435ee7242e42f8899b3bcd76efc382f933c499149a5eebcd4d13fb4c1d1977f2a1c64ebd14333cbb8314fb1fd87fe8856811f36dfa3dad4c34b1023c29054e1ea7cd082a991ee8b0d19458d562b926b61b4b1c2f963a378dcc389ee80a7f8822d8a35578cccdd681022bd6c8034e81cdd51fa3e1eb37eef7e86df92df51e5226746c3ee454b852c304918fc705a9dc76a980684e04bd73713485bc4c02fbd6fe9a690b3fb75e1b44f0b00c185717e6ac1f7787e102761cb061c30c2e0ef685955fdd013c9cbcedfdbaeb2ec08330dc29add6a29e64129834192552d53de456779cc5542379ea90d0f25bbede5d9cbd87471213e5ab4a6852c0a4617bc8895e167928b3f16371035dd41f3424c4fbdebdee224d02026a34427e6c015539c85e367cc12f3405e667eb886ca1295785a5900f00a71da19aa788366661bb3cb54c2864e6d98e30edb02a5bbb9a11c05b49d9bc1e74c6250bab57713364a7c9e2d519677dffbbf6e9a55c3d059370fc587ba458426ed4326075ce30d55ef8575a4849c5d677821cd4f4f68dd977dc19bf2545f57bfa0f0c79d67c761015044a9304f2056d29374932a7c64cb02b66236a161fa9df4c093c6396ef81b0d10e793cedeb88bb36055b9a29f6934456ea08d181a4dec5a288284280f177a9a69a687c491ab6811ab4a8f13e62d12587972f34b359e7011d6f112e4bef51bd6d59dd40d1de64347ce2809d778edddfea318a8acb3b4f91af16d2f0f5b67ee418153dacf09b8bebbe51a057f0c4ffad817b973bbd1a70f433cb2be691643076e7b88166e156014c2dacbeb61ed3998a23617116a17c6a1ebccde452ceeb288eaffbb38d603b6d02f1386d621387e2232838fc13e3193b3177d6ff5f54a76db94fd8b05ab57031dd3545ca07d64412a629a29e14733b1eaad78edfb15bad24e6cfb4ad63e004c8fdde801522a0ed9540c8e9e94a6ec4ebc349e78bac6ee64e4981014ebe0fdc93a4ec38292d68c66669d5d4feb6f4817312d660eeab6912d4230e6cfe027f53d022486880256b7900e6ff627d070d97944ae82980099c8a80fe5adaafa5ab21b506c0f133b8629b49b4b870502badb302e286e9973fb6367a8ca7efbdcb56027bbde91eb9f21e8cb3d44f2e78f62894a4c433b9448cad716dc7354b3b853a9439b3925113fba4a6c01c8a940866e3f44de48c4c5251d2df1b126c93bb4c1a3afe92e62007ab212f88acc3e792c22ccc01af942be553663e8817751537fe0c323c4ae39617daf0ff675f098431dda6a86e962551e980a10121354b3b673c5d218dc7d27c90abc8bf2d2a5f8cedbfae93966acd139a13d59efc27cc279390f7414fb9a2af2c6186c74b83460cf21d98d736df14253d7d252f84e5adccdb0bd7b70a80466c849d4aa1fe6974b884adff63ba86282c9f319a7c9696e338bd2e319a4f036df4fd602b4379b3c6201c23d6f6a6886151b6fa9c7b5b725ff5d8e06ef0afa5e9fb6b8ec7cd36c6d66e0e584d1c1db5e4132981f3a05226b670ed62ea318cbeb8ae9fc6970b8d67eb20a7116e2) (rs := r33) (by decide +kernel)).2
    (checked hd (n := 18) (u := 0xf2edddbbcacc57716253a35ed22ebae8f9808d11b197cb2f765e04f2fc817ebc23cf6fc8a6e5b2df55823fd7b8383505a7a1bdf507e68324d553ca521013b121ec639b003ac48c6c7e063654f87418debb20a517d5ed30bb9630971211d9de3b82ea5f301004ed7a51e235a4bfaace28454c05ca65a4f9ea52a207e99aa198cd7bf9fc418e2885f8bfff228111db7d487280fb7bede09cf99cc611edfc3c1e087b494e7376d47c5dec5e72e459c592a8eb276d9cdf843caac1888c4ea765bfbf5d73e427e456ccbda0aa671d13d3e3306bf85530609c57172465804b97990a0718de5bdeafb5f78b3a024b9516ddbe93e3b14a992ebe694c9ea2a87494ca613e5f6f1a624c3f135e4b206fb21157b5b907322bb24e7af366c1e2954f656e3c543e258a9f1b42ac6cc9b4d9bd984c5193c4e97589a624c5dd9a427732e2222ca9c265710d7939236f4a46a81220e3e5d6d640e682a443cf03a9da7077193d3abd3647c8f1558fbefe84892391adbdb36f39db92a803e267e902d81c5b15f43bbd206c8c82409f3d93c6c4805d9257905700a70822b1e72638733df740ce94076d0bcfa74d20f01c67b07e61fae79f813c2573b9959b31c7fea9ddad1be0e31c84268685f792201ece08423dd9449367f22208eb7ec79a7f9c39c6d91f0c96f973cfb1017a3668a26dc1758302bf546fcfa96da25d8f547f0615c1ae59e1f30baa00f57a6ebd2fe7126fe312ea45e44a8f151fe8ddaf6d4298390f4e070bd1104f7e9d59058b6b3c04a16e45c62491197b61581da634237282d66c9a44dd0a8555e2a55d1b51723e441bdac791ee7f39cccffcee10c211bd0d28587d31500181975f54a9732cc86ed9d3bb40717a62ff0ac0f33365acdf1f0f441fbe1404316e3f8a35c45dd11948fa0bdf7f69aab52ce056f84a6beffeda233374ee7eaa401053ae3bcc72c266744db089936b89ea4ce0323288839b3d6fa88bdc86cfc83ad9adbcd716ac6dfb0ac2cebdc085c83d6b7aae5e964043f15e178ac474426685c6f5e55626653f0cbdfc6fd2854c2a59e96d91cd23de332c55afece0540938863d044f0042ee9921bd4218aa5da0aa153b93bcfdc989f87f860e19dc4c5dd943a782eae943c808e46d8cd20f20f1b41393672884a81b65eaa57099bdd94a2696e8ad689327c12fe47a616d6c9cd5f0840b3f972217b3e08886e24d5ba355bec34ce39384ee71c5977b6daf867c2a42cf711a7ac3f79f2540bf291c733c2bb33d3e6b0c87623545677144320d342e1c4080b0f020101ccb39fd5b0547eacfab9686260903dc964943ccc6a4e2edd4a3d861d38cb16fb2b8af252d0a6968515cc649e034e7f8ba585506a3bddf8f09cf05cf56f9bd437d15123dea46b3d2a22a62502364ab00b6027a9e78f5fe68c5b1ed7e9e02bc0beaf3cbb7ff570d41c742a5c1c1f123dc3cb2b1844a877f3f8bbe7c6fa0eaf076c3c85ca87e4df288513bd0471d1bab4942e5ded892c21a7b3c885970dc3bf4e4988b4b25655d0dab3026b63e8cb9df75e307cb090b6eec738934f50f3240321cb602b4ce7248e00dc1e7639ee9a17837b8d8dee0e21a5338e2e0d8dd5fccb59ee7b5a1a778af211254c66eaf9bd38953cd85c46d8dfa05a9987c212a450ac1ab1ae865d9afc7bc5586b7137172f00a1ad22cd47578168289dfb997da69a555a90ac3e7ffe5a494a96d8276cd65c5b85f54472f24cca4a5798ebcb037839c035c056b869b922a09e32b53f2a2b509af4e0fd66944d6be5ef4e69b13249e73ddc8010d2aaef72df8e9586fcab3ac209d5a2cdd9d4987f08bee19da66cf0733f5d3117c3c190a3b47b675453986a68c50d07cb71478b243340a685dec893b996fd554a929dd382bc83ef03e090caa4aa2e3568719b66f754871c677bacb7864bb8ac321932733254adc92f426a9f11e220d701a690f56bc88924b732a844cabc78230e8c2c2c3d47ae9afb59027f83d49dc6ee3609870aa77cc184d17f4337a648b88c625ee65efd046eb8b09704324f5a9a2c77e11e15a24cb828028ceb344d9b0415214fcd346c544229ed81c864bccc6d3fa37a785aff9672e1920b109205657e28bd27cc71f2f39d1dd821b76396018af2c475c2d3a1d62f9b6c77ca93b7c87d19b1a6597d61bb27f71f025e5e638036355e415a14257d94033f8f21d196488b98dd9ab16965351772e9a4262733a8c954431f3598830be0d8bf9f00a3138ce7b32ca305caa874112babf76204755373c6292744929af806fcdf0319b070c48f0dbe7a76a4c91043c3ae60fb0a2652186f50311b03f14b5c79b17a134efe7e94c606cf9ab465825d6d1ecaf540f6578061d43268b5f81829b1026d3f51d3a67f4d22523e8a8c8fb50402f0ae579ec0c8d734e6147bd030083a7fa4a0daa0f34fdbc15b99f324702e0e82b2eb39b2e322ee6b3cd16f35e66ca62d22cad0363f49796411ad67ede59725c17fc27fde06824d721eaa5a5dabe9b599875b8ce41de6e4fd595b6d7fa7bab619cc263f3610806c6a06c65ff4faa3e347d7a55c63ea0f64fb0b9c5edc644bd5ff2f0dbb81e30d8f9753790bfd4f316ad53fef8e15f94d9d457e08252bc87dbf2a20d4157f2ad2575bfdd70527b84a01bd731ab9f0dffc9c0a6e1f39b1b98b1edd320a492edce5956540ebcf17a51a65798498eec21643ae11cb8045e22b1ed9dcaaa8917aea68ccbabdd3fb8b356abd020b49e0b71acb299e79217e8399f907e3a839dd712c4ad4ddee235da63f011e05818a3cdc3cf81fc86d3bb041fae32d5682a17f9d854ce7adf6248c42a8db08fe79c73f0411dfa0dde3b6f644f00cebe08807aa7c0240aefc75a387a9a51b7f9f1d8e3be871a42af46a1fa679c4e2db0e2587ff613c40fccef013f4ffd19f677935aaae4e0d6092f590c833a7e8ab1e68b2154dde86bbf23083eb6c7bf23abbe5d0701091849cea44698773c70bf00608f8b109cbdf566a57a1a24a5f6c85867103a1face5f153c4347c329acff5dc32a60e5b53c4e0e38391bd25cfdd2b6867cc54e2a2eafdce6acbf0612f144ece7b760aadceb4220928ae60e2b7a89386a3246aabe1f078b14f732ac7402b30eb3abb6e531755b5adfd3babfdeeec5a493dfb8eb9419b5dec76617ad883e388dcd1a4f66264e49e30cbe15e26f8b0db8a26650c7581968c8aa904e034d66b8731217af5f24bff88c94c1447cc59262c3086d35475b8902eaa54f3018da79f18b090ab82ab5d2785ee2a63ace0405a0e7c01ccb410f8e3e9cd5d743932652921bf34430682cad2fe0ffc7b16d3fde888aa9174d9a367d337c497136f8d51a950f7189288d5fe3f9db86c6a0407721faad2cf20b426d82e49d3f1708248a6c93490c870f1da79bdee02295da3ad88b3451b1f5b5297dc6a9825ba9ba6246fd1605b4d2e6bd68d7b0ae19307808a7b1f4a0d5bbe35ac18fb72298c99a67bfb3f4ef242db0ae5973d045c0c47b2bd8cb814d37e91dac266ac17a551caf6b4f2192ed681f1d9a03433ebe5720e51af7b670f5ddea5df844a596aab9c846180f78fbbe774f4e0ab11c764b06815d7a284cc4238b2a60f91d3a59b60bf8d42c95f2d2cbfd124b6947d5504b284c0551e60ae9f186ad1ba8df673a2e03d5658cb4fcb9925f2f3c3482ddedbfd09b575a567647993b2042b8a7aeb8197c11b74b1cfd11d6c77046d805da354c4a168dd62ae7111f789d4f5a4567e342afc3d612b84668fec952443f2ecc17030af93dfa9411e822e218fd94ee80226d75b33000307efafe88d4950a8bdd898321fce01f22b06b9fdb8548303985b46130b11eb0f710ead896d92f8a5d1ebc29619a1c8960946f224af3fad449db4e98a86002dcde565890811c01f79c4ff557ae821183845e33b31b2b434c622a30bedf5a6290a5b50f264d107600e94fd965715c4131f3ff24c9360453ce1d85f2b6f12d9b8c4420e886f1776eb02cf57c5830e86c373bb02c6a10b33863561a76ac10e2fd079f547f0e28bbe7f391ef502f470471c02b7003584b8a930eb9ab233cb66a28863c6d63ed1f2cecbeee4ccaabbbdcc5b3fb72ea861783c10c53f29e0e061b42854f2745e5f7780a6c8c171aa4f34ded3c2100dc8ea7437c7a1dda5247a5aa6ffbd7f19109979e0ae62cf56ac1e155fc9c8290fc1622296d1cf3c8b223fbdf37c301d157eff24fd1df3b5a156ba1cebf24dea582ad8d808469b240f071b960d9d956898f4dd4567d9c217d9e51dc763ddae167f2f257439d6410a5359c5e58b6e76395ce690614d5469d0f775714295ab6d317b5b3c885c88b0a691896a4931895a81cd325b65c87d0b714a7e79b62503c5ca74e41be83cf9a15214006dec5d8f316a2d0b04caade4b3a3d554f9934da0a95db96985d8b3ce9ddc7bb8a359185436a6d97e4abb92cc333184530f0dc4a42a7e09a4b0aed9733d4b1df5686fb3db4f7e98a7f18e10e5b2c5f62809b387d64e810dacb63256816e9ec96cd686a277f5efe1a45438ccbed8550a6fb7ec652a91a6b337c3e8562489f42060d8679161c2848b157f65048daac3dcbff4e474824349d794851686b7335cc157fe8958cd2c92290bcf6897f5c9763a9f539d1210481b38bc4c9f5dc3b6e5c869d6a00683329cd5c3e8a5c177a69b1e9182eef4fee829a72b8a86377595ffa49896363a3d03f7ee26a0cc1d6f766ddb997cdcbc1cf725d8242a5a22197a6b9f5c58a2e453974c9dae23d05d352039f4b9f7758b15f4dd12470909b8f4fe55ad02ad196a89952d1479f9c4b647b7787cfc5538fb79495379c93a657ac42734519783d117fe20c073d89799d0ea02ff384c8a5e0e2aecbed0ef57c44fd365e9e6be652eff1882f84d94151d59d184fbf0da329404e3cc3e0b0893cf84fbc6fce793af6e02fe30902c759c37b047602c5f959fc818ada91483f5292f443270fd45fc4c9eb05f27e4c25973adc3ed9cf08a54ddac8e78cc2ec74c27dadfa5dc3ec658d8a8afdd303ac7d1a598f93fb298a72ead8ebc1428d7878f8a1ed64336967d1a5327daf6c4c05d01a79d2250659ec2ce5f48f2406ccbed3fda1df8348aff01dc4f76ff6ec6399b1b6e0a7b4d5b596aed8f6eaaa6151da019f0df02de21747a372fecc2f033218513e49a7aa59ce88cbf8efd88ad8a0c148e0c56d4c9c15f865dda32e37bf1c709346137889a5049ed6cda859e32df543f55ae60078d285b2878f7be6842fac27b8e93ea9a14f11f202ab66a549b9b587bf4cd2e55d49ce039710a772aae198e696fb2f4b0907db3cf7cbe6f12e3659c1ec0d3016dd9367e7da70f294ce6cf20ab2df954472ff8b9776bbf65041779a6b9aebd58a43ac13974f35798f366ad99f04ba51d11a8d6c3c1be22e474f1b546c2371b596b734ac8195301dea607591ce3851f07d1244962472d827b769935e59a801c35b03aa8a8e43d50ab4c9ef75add2fee0af16a0c1282d783cebd53b147e00189fb3ce3161a84711d75eb30c8f19cc0b50d482ebca5f50bc35c766bf48ee4e67d0849350eb192730d66de542447a54fe00220e8a694520befbb56f57ac75bae9231cd977eba44b1e56c87f3ba4d125e52450a13a0fa73f1c0cca1162cef1540222d25eb9bb950c80b99cb9351627372d31081d6f7dda3387d41e1ea1d8bfdc850b141358ded834f302e55ccd200ff7aaa2e18d7ed00223c2beeb361c64283cce899074eabc70c6b997176fc872d59ffc783702aae64c93a10707484c0874fd55db8dfa06052c4a0fe96dbbcef065cbf89c98d567b0148d182b92be88c6a003ab234fddc8c74ffa743dc4b6b391596510a683a43dd7b0631aff2) (rs := r34) (by decide +kernel)).2)
    (checked hd (n := 15) (u := 0x18e1db96584568f0b963db21adef1334d138bbf774cd6dd713907ada0ec8d2ec89f304acf542b4e202f01a55b98ef99705a4dfcc32289842d28d447f67bb8aa4299c8a9df750c36d6791bf95364619f7b448389ac31311a34d409d52ddf6d4bb054b666b696c73b0e92b9ab909fde8bfcef41b0914ff4b96c0630eb5f9c271301477e45f6a8377027145a625299da380e4aec5f00b1cccf4103844c6a86cbc55c9a5491f73a427a5011e86975c94371058393ab23ec239298000c1988189b862eb90fa9ac9f2c9237e273f47ec871c832000b84e4a69a649bb35aceb8e17a75e06c0e4cb97285c1d995c32960bcf64f2822d300f7bcdacb3d39fecd8f60a1e97d9e7e1733e6b91b0331362ab80a9399a378d98307afcf332e952c514fa40d5f277cedec30d6b8e5ba7a8d69b131edbdb478df4168246654908bbc6bb1ada560a1c56e313b47c83471d9e498dc72098266f63a6e28d402f28c06a1219da39521cd6c811916ebbb022e8d3c9d2e144d757d9e9eb6b39130dab9b5fd1e8ce122e0bf3728165be086d3ab5124cc0eb71c52bb8dba583db9638a3159747a249b05bfc02e50e4e9577f62cdcd0cfaaa6f5fb472562b43e67416c59ccd104150a43620b4c484664d1a889cd8e5503a359cff3c2b60495d209de4ab6e963758d575ba8489bdf285a2d5feeb7414e4eb11611f648394bbbc45de5281f2559432fe79f078ea18296487eba2bd0bd2e6762af60591a31e58fbad55045e636b4bdf0b525d3b8af8ac9448885362d8db0a2c96b79308080e4f79e61617f1babad1aa97a9f6d7380c246af2b9133bee242f6c94983498ab9e8e070bb206e3ba9b814944e36c767d535cba22cce1c077bc7dce82fa3605720c524a412488fd2e3f6402329b9400ae1023fbdb13acec34a0bd8155fcb854e9bc25bcf55d6547c1a1c45bda0cc35898dc8219db1376c0dc3c5e922055a09ed5820b5fe79894014962cd676182a67954c8d01aa7b7dedf51a200942c6f6d8130876704cf70562aae7f0d965c3e1e804c0555754b1323d33db4e9f7ad4ed89381c186c5f92f596570f7711e4db7d22c2eefb7dc444f0d8e003cb5ec1dd976e9f4b80642ea31156be671d720c53408010f8066bdda2a2e92b9dd7141b7adb54ba7c41f6195c4a3cbdda887afe15e3b322f8659ec03b8f1fe33da8d42b9ebfa98c465fa4909a244118e39fbc44cfae8aadf88919aa59ca0d7c4ad2d33b6b444f588ee3fcb9ae175c400fe6c310d220751e546e9ef74837c9f9954473ebebb433ef67ccaccdded0977e29145c3f9850784b5e6f52ce60e05c9c21f6fbfcf2e4521c6825eb4f59a8a47d8f11b3699939ad9a82dd384830ff92ecbc71404073a4d985b36256bbc342692aa6c3f0d77166e19781e891b72df3c1cf3ce40d60853239f4884c3be42661d8212fe5dd33a30cec2846185bc3563f312c4f255f02e64506049c9e9d20960a45b4a292c8ac14e2af5283c418d4063bb5f9b7dc8fe9a5e509bd531a9be370928c9b6affbb83dae2c1ac593faf46f5b409aea17a6902d048937216dc687e3505801fb8ba1f9b8a700f3a590d1c0057f161ac86e8ccdcd7b239ebe67425e17b292de5f10d60db2d759fd53297c60f598d2ad32588a71915b03e4902ea25751d9d5c5b70e078dc3c4f4496b413884e4c11fccbb9eaf91253644e49b4295c34319ce28f3513171a0eab78e632c126f790326af42e861d46427b6fa41f360e9783eb317138e9ef8f218bdcdff388717a71045fc0951e309d4e8eaf4e96db320c2496f731db272d429296d032cff4ca842d876208879227adfe9b4b408988115f6db9ca2eb81f603f2395c73b6110685e041cb84c6545499b0eb7fb1324ae026156c7026f75e3a3ac28e525cfdbf71d3d3dae24d63f05a340d848754131445ff78a3c94e9c2c5ab14ef94ac8c619b65f8b183c172740f78a27457161ee5f30e50e8481037e5534a195be4e5d5f93938e285c02d367aa6c399ef3881cedfc4601f94e3d0e44c9598f362d68d9e103324c12df775ce68366a26c19769be79a641a35744e34a9c1b100a6db3e6dfdfe14fd05a0d8f1039452a5d5a7b8656aad5b7cd92fcfdf082d2e8f2c6bbb0b09e773413ed009532e9c57c544f621f0407a602ba2f32d0d024e6a7a6f0a6714674b19374108bb4b366de938f4ce58303a0a37e78cbcf5315df164d2ee6363354c64af93a5a5ebcda93657f12f7029425053d213780f856863e87bbe1bf46592f3dacdb3e17725bdecbf2dc6ec081c7335061c470abead4f9ffc743dcc0586df8377603e7464422b282b75bfcc62a320d4549824089143c6ae3e996a93571fc111d2fd5f3f68365feb1f92a6c66ec027f338ac08c41f36701d19e90ccc3f4e8a0766c827eec3913ca0fb8e99c9f72854c8607224c42aa13bb917706a1ba5e95707271278f774f03c833d54bf49a5e05519075da54ade1ea76064f56808c63f5585be66fb38ef6f9f5b0d97927b2fa41470671f374a2ba7785e35e248ee851620ff280bbda0a2d7da2b90af47841eb665c0b58416a852ae63d486784c158ce35c9540a4bd840b3181dcd3e182d44aea206560f7de4d3145f8fae9fb4a8221fd5d8ff07983d0cea7491366269f62ee1a7b8fa9a36137ab83ab37ce49d3749e20e0db0053931f9753f159e60d981f6034bfec8bacdb48448ce05289d9a39aca1b5d0404bbd8c7) (rs := r35) (by decide +kernel)).2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p37 : Done [0,1,2,3,4,5] r37 :=
  (division (rs := r37) (l := [0,1,2,3,4,5]) 6 7 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r38) (l := [0,1,2,3,4,5]) 2 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 12) (u := 0x4a4febb655fb8130b7ce50a0d75d49d4454ed82d97e3e591fea811e8cd5c39737664a3934ed19c4b97c59257313c9374903d65e5d0fa3f9a6eacf6528f62cc1b99281d3ceae3e2bb791e323665a938df28821692776a659473c654d1059ee6e642cdfc2091042948e1b6114ae4151e2a8ef95818319e378e8792c1115d86765040ad0890153822fd46715b1ac6ea8c67e23c7d8c165e6195e61b3ac293a4f5b7b3babf06caed58e825dd6606a33fb5f82e87e0ed329c679ee5304843366be07d26bb6d28ed5b7d854aa3772f09585aea355f10c4113e68f854af93f26cf7581b3c90594c889e681da3909857e1a21fe70e7823467538517507fc035ca376f406a3203a137d2111ed932497fc92c06dfdb0180624161b6956585be8d3d854392221d82d31fd07567b436624a8d6eeb1f085f817d16d4c32f7852e6ac39464b535dffdb79b72dc630f3348b4feb) (rs := r39) (by decide +kernel)).2
    (division (rs := r40) (l := [0,1,2,3,4,5]) 1 2 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r41) (l := [0,1,2,3,4,5]) 3 4 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r42) (l := [0,1,2,3,4,5]) 0 1 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 21) (u := 0x8834fdd93e7bdebef1abb0860d98a768ea4abe8f5652967e1bc5f2d9f7351768e11e7aecf47ef126d66488c0a9c65feaf40c5aff4a10a1b256fbf18eb90e826025d4eb62f70b507dbb5e1602e75d227a68363cbe16e7c9105ecb15131d37f26488415f1f23a752d85209b65b018926d501df4d54cf6b53623c2e82898b4ba653b3c2535c9feffe934955be18bb9fc85b73f2da5002076aa46e87fcf120b32eb1c50d6cf31da32ed245b467a1dbb6db98c62908b5aca3905ae118917b3ece2ac0f466417cab2a9cc5919bfaf05a3933f618961ee5b39a90e3d69ea030c3a2008e3e90d76414319f962a1f88780d618c4b97168a457f3e185e8bab99f463e89185c92500d34df137ec9316362d2080f28aa1128f1c1b38ef78e39feaf88c5e0c533ac8c951106d5c293687a2567814cb5603b959e3fd85bfa65a96bd1ebf26bc9a356e4dfb77938097f93808f601c0012d271f6d04121c3f0bb6cb10810a58d64a1a33c7042f87274254d1360daf3e8778016471a4dc78916fe728a2f94d79612012c7f5db5f1962160a95e1785312f3bd4de9a8ce16a1564e8a8512997a9b447dc98b4524a4fb8907d9101ebe8aa1db132103bc03225f946e9fa077adb861d888be42e5def74edf839167ba17b9466a0b328deaf39ff8016a578670a3998674b9816310c32729e675fe4aae5f1be5343dd6f12cf2265e7194eb2c39aec3284b76d5d15a946d74e9fc67a7a849345df384ae488d48a3a4ca2f7ecb915bacf57ead66914fdb3289df6d9ce0574fe7326f29168e272dcd59c6975a1e2f9a4cd54cbfa5d9003acf548ee1697b9d8f7e5c9a04add6026ff786ab253e17769191bc0f90b2c730b02a770e7e76c1d252d358e3df68cff1fc70f9b35b1aa05e4b8ff7db125b776dfbd3fa5672408750af7aff06147a0e11114638abafc504c7327d5a19abcebf040764aac77b5d8b4da533b612052d8651177d23daa0d5a2118d92c7c42fd34e2d08a186fbc7d590f26910a99b6b03965229325190a5e88c6c510c154eca8ca27b9a7b11ae64385badd1d475d7d19fbf9c5e43119d3ecb66f64abeb32a4049cc3bad4bab9438089f4517ca64060911c1dd74c0909df28a9ca5df52d0505b74adc3d121d001706abc85c80be02aab70326fae7d2ddc21a8d13c5f2200920559aa24395e9b9cf631307d27ab00eef42e16e0a264a31fda951d4a2452bea931b921c63c5d42996239be828084279a115f082e4c45beced1e5b14b5c4c87d3345278f53568c72b96e98f20ccaaa54892883282fced2cada84156d6ac823f3f74fddc9a2ab8a970e1587492a9519eb7a0f7fe48b7dbc057d7dc00996db4c83c6b198e22181e363113b81ec2ae64c07a9b32068b60a2eac5ca4f62b6288e3dc3b1596f34b95068d3e95b3117dd04b0d0d09f02cfbb8a84d0df964cc67eacfb80e1f66cbe130c487d9801954e0adbe1f7a9d7de2d166e5248ec558404e9ad25532ca298a1960d1473a335930c48dfafbadf2f0467f9e55ba6b601b2cb9195cb2591f38a30ee07fa31a69fd31649d9b33a1f12e73a86afe0a833d173b5609d245289cd97c9bcc28dbe785bdc475f3e44689b0fbbf2c603bb0b8aa9cd21bebc3b9e3b3feff14750fca2cfdeaf82256c8a71771522270b13cce53b760e0b0e94e0aecda0c99386e4256535b5c63c0b6bba74002e299651037134fa2f1953889d234a7ae846aaf314d6def0a8aa85fc8f70da9a6a0236a9ca6dc5bb4ae741a7413b978dbfb2fd74ebc5ff59aeedf7a87d9e4dc110b1a250c295f5261042af96034c5dc81aecdfe615feffff0523df8a792bb1be7b25d43bcc41288496e0b6b3d0bf6a2339c83d658ad40d1afec036ca8e661ea451961fe3798899d7c45a549605a6cd482ecc48a03635af62cf55bff6f1f8cbe663c68a0ed806292994bc31aaeb5ebbde7ffef13d0e6e67fafd68c32db3be47f99eef2ab44214f7aefe27815b5325d45a8001363e66234306cfac77c07b9c6d8e2c2288298fa5da22821b7310f5f502bdb5c1d3fa598436505e010df5a2bc1d8681af4483a4c8a6ca9e63c6ba4bbd6bdfaa6836d1ea6268305158f61cdb6c9da270645f200a1779847e7b67f146eb4386d5dbb383d8339a6dda528f94109c15a405cf8385ca454eed82a8706b6b2b948644f7851cebed9e3285b66c88ec2a88a25b0a3d94a2b99b3a6693e82543de46e37853af15c5e23e02d59cfe69d053108ba3e7bcee540b829a147a5c84ffa4bff13aabedaf994977174148e6dc891ce62da8d8682e6b6ea7ea5b4c74958c22eff98e4cb8000bd69ddab063d06f069f866b2b45a19218bfcf9f8fa335e87ad2bf2776e0b0846d2a3756ebe94599af7bc5d2c6015009e6371f432bb487e08df89fc67595916a649bb6fa56da539578ee6e2237a0c11f30e71a8e5bb476aba6d8dc70c5875115a5a84108136353054eaa2db65e2bbb560eed10e02c2cc6c3267b266365b579e0efe3ac57989e53ec10bbca63d1dd8992dff2d4f203f053f0b2cda817d0a2b0bda3a079311d60a98873a1c64459be4940e0a6830ddcc3a2f5ad81474c46a608390b92a8a7baa7a355d6aa9d339960075567d744e59ba57e1ac291bcd40ce355f08fbf4261ce6b303bc98f2f309fe406af57c178dfa69565a4eb65e28bf0c9f73edfffe03f2a49ff6f55a9deb18b38985e3881321a6f6419ef2b7bb5dd4cf82b72cb40fba83ae54ad1bb7f4aaa97a64682f95f5754338dde1fbc2491f2f194d8fd5f38e799003e6f5295199d0b349551832dd8e73ac7180d583a99cd59894e5afdff9f2b951fcc730652667bce2682e9e23d7ed03e6ac5afdbd166507248a5e1189bc9cca0b25e663a22c0d00cd3bd4ee84b0c44cac4e0352dcfd39e17a847e0a6201e595aa2c68e2d1780e5ecdcbc9314ca6030b6591f4c793256814d6862e1c7816f61aebe2376cbbd5c2b82c3da3ef3726a4aebec7fa7642b00838939ff436d7ada982a9fa20d908d0af1c51d8a84e63215cc1c4551e1b763b136e67ac000f68b262e867ecaa1b325a7fbec97c9250a124d12f4eb1339686393b9f12f608ff59fb6e93dc946fde26c2738c85abd025e1136863b93fe948433d02e2fe33b76f5e53416bd2c17d392028e98e081baa2d68afedade81341b5bfdce9c12edbb8a2b7a8247ed663783feb0fd41be68260d928e469f64c56fe0c2ff39a86338f8722f532bfca5248468f684d5d826798ac3849698395e24786c23aa901e1b6fbd4a96e561ec4318eba00c1f6ea06a589db74f88ef496d4ccd8186a5a6a9a25550b9be9025a29a31914009a32fecb6611af91b61228abdb9bb01927ed5dd8ec664f739789468d71b24ef0a475992ab030780880c470bfd2b6ce374695a5f801b1093a25ccb3222d2f0cafc7d9a67e31057b512a79bdb0b5cc976c643fa01a1dc8dad1d16261fab12f7d13db870acb397f25029185ea0b6d40d08660e597b1710006b3cf888bf21c42ae67c59936d30410eb9363237cce779de197803a06bd6660ead4caf0661fd59124e27d3c24e4c7d075fef0c30fc3223fa48a60858707cad80eff8e1ca85153c64b6f7bdbd94e0fe4c433a61b2b29038341493ef1b6c9604ab07a021fdc5ea31d2e0af026ea1aa88d4e4d3b2f33841a9121753385e451a93e514c572b6e099c2772333023ece14dc6a6cd052229a47dcebe910681733b24642f058a95ea924eccc121cc72163a053bcd1bc1ed397aa4d8bad6e88a16db984b02f11b4148c98a16daf4abda046d27e6e50f7579e58e234ccd43466d06d060f8e35b54058f49287448978f8579eb14b15f1d0910446abe60f3a81f9b9d765cbeb666b9ce0fdf71489a7e522854a41655900f0cada97bd5359fe4c52add64358b2fd5b978493a9cc26d304e55b8dbb703b167a775b07046b03a0ec6106f4abb500f65e8968c555558b6b5bdf4688a70ee6fde00405221652c17a05485898123a68686faa3d2160210888f00ee9f2da9af54c4fbc9c1b20a03a1a3366754b79cb07656784e5130db922601250fc40d747b4efc8f67aad16e40edb7ff00df3dd72fbf5647fd5885c647b4a1b141d20b4627ed71e52cf29590181a5e9c13f7ddce7ee7209bbd4d0ec91864b2c36b6c7627f1a3ab93fc623b5385dd71cca70bd4188a5d809a3c7fbae3a07b9ad3ea8fd12167f6c8ee49ce032e62326f35a78103e58e47fc57514d45f0d7e78928d9c832ffc89182496ba7c46f6435019312a59c9886f714fa41b9b17781fcad5f4842c9e1833335c4c6986e3f21dc2258a981a80152dd91cf1e9b5afc5406dc7e8a8e92ed4f86e5b75075dcf3fb8d9788488d5e5994921aef7af86959565fcda521ae08ef106517b8994537d1fe49b3509e7d9a32e94b0a5c4849a3e64da6156e9e7f9b14aa31eb253643bde947dd97e62ba6951c58c3fd3504360972c5d9ecfb1f2cc9af0269f3cb5e1a40dc288aea98ee5d32ab110f0ec60ee014adaafc476f9cb5c022119333954f31747a12de8bc3c149954cc8c7dc88b885c5babb60d8450779ac5df91430a332b42ba7ae6c5166e929a4255e88536e451232bfbbf1fe847cef5c48130c8e3ba10916402e2e9c0f11a5bb26804802bec17ce6bfff8ae9bd6a21be7a2994283822f3af454fdf149e0cae811d53d2ccbe30e7bc68737a4c4a2d76bb76339c105ddcc5a6a2b3b871c5d6527dfc4edf67069aa37f0a9c35a4fb6a1d0fac0999ebb5736f5f5d654b7d73046ab9181e625f25e9325a58d12bbb430b2ae3ff8a5b41b65bb16f8f9e0b399bd754116a9675f2cdc735a050c7a1efab60397f5e9db880a7a7883842de6e7d8f9e50d860ea9a289940bc35522282b20e57d8e649805a94d95d055066b84efa894b73b9ddf9c09425009d3d4ffbb39b342758dd7cac4051625dd63ac006c81942423cead2c1c1d7fe4036640a62486ec150a6449403e6b3535795e549394fe03cccf6b1a01bf46d76ef544c8f934b8ccfa6909254045bb930b6c6052564136ee) (rs := r43) (by decide +kernel)).2
    (checked hd (n := 15) (u := 0x19fc3087ae83b5a3bcac13e66ac4b0663b7d81d0c919ee357467281d2dd1ef19b2a4e82617a027535e4c3f94c87d5398d49f0a199a2ea8b82a6ca3f5422f6cac99de000af19eedb4b608b87ed32543a0c2f5fe354e4fa4758f5dc705d3c4894b24d7b5326b2264c77f1e239b99ac0d17a861887dabf0c3d0e488d0f9a7c80e547f8fb6f63554fb21f80b1b115781efb739e9c3d5613f57f725f62c1fecc710fe5c40a5d126c37eccb732a1f2393ed3afc61a57206961675f317a9457d85c16a5df5d77ad88c835cd4e8b188d7a6b3c74636405a5d50277a1778b0d190465071942fd02258fe4e82089e1fe90ba69d8482cb4b89dce5cc0e61f35e5ad63ab00c1d3a7fe87bc68316ed131516a406682251f3dd793566037233fc6aacb10a8873657d31a880f2f951b5e115130f53ccd30f4ed2e3f3cf4978d5b19593222163b7e55f10fda18d2fd6590009393fcd8b40c83c596514c4f6c8ad69178b6c180551ec7f7b025f9637916beb079d629cf90a613173f72a24161ef8f7f1c744e7fa5e0cd1a9fac869cda1574e4fdffeb30f51fd9c992e357cd3c31f107168fd2d39382dc574ea6ef2a71d6d208a48c571d908c6ceb406b0d694e60e5127cec4c2401414a3824b60c8889c16a13fb5a1775e570eaef3d4538ed756622cadccc12fdd44ff2f423c857d3bfb63ea37835e54ee3165801d70bc08c75393a5a68fd8192e63fee020113a115d2bf5987f691d7bbca753375f193672521ffe208b183038d948f0bf3730920b6affb254ca39af3c7f18f3893f0e7c2baacf146c18d20e49c637ac2afac72fb9771eb6a184b194d08f2c5ebc1c3c40ebb06ba5faa9d65439030e93a9034f4dbec5720976ebf11d90c9ed52bac0e3e48907ef6a41f2cabdc8c0888e48fa421730830acd0f89bd1fc72788a1949398a40cb7991b4dec636e4b3fc6ed9c2cc97bc158a5b18bf221700f53613b97859aebe84b6db16f76a946cf938974d16ace5ee073aef48a145fcaddbb0c6e79f19e2b6b6dbe9e81a0591a975c664ae6c56da5a8b004eb4e76d2e940e0f97b643ddbb2dddb10df7a201c70a6051e452eca602c57380d0876c3ee108a7a8ac95fe1dcc5e8027492232934b6c8f2b70e39205966a253ecbcca527324ffd24d6a5e1d5c53829d3f4028122deef61edc9adcd5d240379f66391618b91a1392d4893104f058caa102e72ce57fe641667726870bcb8cd1a36b9cd30b09f6a6d760e8f97475abfaa3c040e3513e040d379701549c7492cd2655320b402796d4114f5e207485b799300e89ef5bcdf32bc120e7f5d00ec5fe136ad07b2ed61346b40c3eaa7171ac487bd0269634763ccdff0bcd9c11d6d9d91134aba127736232e23269823c12c7954f83d7c64f57b6ef8bb5e3c90e0be96c9c31e27acf2fc3b18752e3b7e86a2db8eb0511517015660922c98992348471dd78ef7f939b5df703abda83a92b459963f85575dbbe6586db9f716947941b1711a2f26567849599bf975cc5cfe87f037868971f8c265d8f609e38bb174b9c41dd7c1c4be3052e9b865d42491c73ea488291177dad9659769c641e30efa705e2fdebfd7660fb457f1532441e507611298509ee37eece933a4e79536775401043b4177e) (rs := r44) (by decide +kernel)).2)
    (checked hd (n := 17) (u := 0x15b2fff615eb7ca3e410ca635844b17e7c534113b940ee63b550fbdbcb73c4932cab2e46994f9d346764de63a13324f269feec4c2285735bbde801c4acdc8588d633778030c5d22758e6a3c00870e97d6c49a5430aa4c185feb1bbcdd2fb2952c93f6f0c1401cd6cf80b3aa311517f93ad5c950dfc32415729a275c8e3d8ecb63963b4adde686e8d187c56a124e657b984f5a723cdd37479abb6d7aede12373ea5dbb54c96293cd4d0c5d4170a7a818b6142c7fd85b63389197226afea90a793d608bbe64eec4767983ca545432aafc41e28545b47b9d83ae6b12a703ad38fa7496d32e271c9d069159b62355849a4f1fab3ef6f16e3860c9cd5f8dec60d47152204c9710f9accc89ac0c24ec20d6493f81c046531b1347fea22986bb481cbafc3fd1cb354fe59f426dfe49de2e2d44f2cb210394152c7b403802f8c5a611d9b8bed1927df846eb1e25c9230cafce848df7b32b8c911e9a79af66fadc1ab138deab3646a323b08a64ccd88e8472844173bb9006123adfb63f2a1e6792e22b1f1dd44a501629711e8d300b417b49e56b9fd021d75d0093488e297ffdca07daf23460e55af984bf65aaedb6a3029c4b0c7422aad792530463ebdbf384d40a7ad27365218b55af4273724495b67e096d4ab80f255c4dcc4fe821a1f9b1f653646b1ef5cbe53138e767e4f5b309b3426c4b66cc219066fc04e0c434318877bbc3baf4dcb67dc2d4dcdc9bc5cd3fbf40a9d23a21cc231f60d30713ec4c96a596e7c3fddc50a235f5722fcace82231c6633151bbaf1f8dd73027f2a54a6618eaecad173bc2528ccd1da58fc80c1e1e080774736588a81887101a706fa5f016b9025048d1abf884c453c7b1b0bb286740a6c9040353229d41d8e5f637b1c5f93b622609b8379b4734c29ae3b1bfb3742d75a6193f9f2a58ac86adafa4e992d358f406d99ee4ef17e5bcb519992acd60871fd75c940be03d1ff09e93e6451767dc4b63a64f4beb5062efd41f23786c3b8e2e9cf0eb50b1cc6de6dda9bd8fb73a110399bc363a4f4ffc399242d5f5a85a1a13789594e224c19acaa15c46d4baea2c3dd370e3410ba7d7e669822042d28b90f91e49c9f6818768133bd421c41e86b3106c3d8d7df87e9fb04306c8ffa8eebdef82dcaf22b38441cdc08250202ebbdb394ff6c507a0f7a871f3cca13da82313d777d6e6fd4caa01c127df50037dc46dca3b05805f1fed7875e522f3685e059a258ee2cb02e3ef93d61dce4f81973fd01a4129852aa311712595e9b37fce719b1d3704829e2769dc06a44d2c7766458f629ae3b724d90454a1f0dfd09e1261c0bf9fb1d143afef9ab9311758610aa0897c8d99e79ee33e070054520697056c1a2ec89b46a2fc4d7d03e95ecee0062e6f49d5391f2254f362ba08779e831984e4dce216c929f665954c21ed174a3f77bc79e7957b69116c58e4dba62cb44bba83461b3e74ea6348a88985d9dbdfeaa683ecb5069e76e5c1c6d3a7ada81fc75719ef87b3b121cefcd43fb95e02998048dd9e7003b703867fabc159d384c656f184b8daf3546e13fd5f1ce1b03c012c9c2152f5c10e8b99a00f41613a7f66cd06558aa3ead8f43b3b5edbe274450e3b25fb38c26eaf9f2df56370a65698256769b4bfaac8de21cba366c0e07d5e7d7b601610109b2307eb3777b3eb03fe40b50598e6d8ed7d06aa33d6ff102737e50b8fb32afa1435c08781d74021a9c0eedc14877f10475f0b67ee56c8bdd7f564e7f0218a345bd0de2df109fe9433d936816d6d111d910d17638f371da5737d1fbf201b91f61e67332339680fd87960e773b1e1812d58c9e516d570e8b00a08e475dbcf0ca081e0bbbef2deb625c118d538c63329424db3cc50aa210ca5ddb6dfa0e4ecc5778ed26d77aca2ed70e96804035f12c4739db3dc07813d30df1bcaddf196f80b4cb03990f288d4d4c7e80cf52c9f97f03df28f6f5a4968efdbc7d6a14d280918552b339e8c0f90d724273950ca65efa71ea50e1349fceab65815ff13a77b2400f8f49ed45e7f7aa22d3fffe630fc590953cb42b06f02c202ef3cb5ee9e998d31280022c19c571be709fec21244945bdd488e840072cb5d4d06895697c9ff106fd87715dca1c4dc9d01c4093287185b24856a245330947e853b7504e59c06bfdfb63278c5b1f4f8cda25a8b24432b58db85c8e69c393b0cd56c3b24a6232c78403862dacb8bad98edc69cc1ad853b3200cfab378278e51a483a36a617dd2b1d9eb948dbfc2bb3ffe6bd026ff8a82bb44412a8f886952f1b83e8e3dc52864facf89ee2eaf0fdeaebb82fe8402276a6d157ae6065107fd97d2902f06c3626f084e6a6950498ccdf84abdb010ed6462d1f1f3488f4033fc7990eebf5dab446f68c154e24c5e9352a3964bc65006ebfda0ef8de5cb937c4b1c8e04a320ce2e9fcf22f081cc28947eb64144a6607bc7848fd831f747f861849dde710f7bbd9c58f63826c36e768db23e0967913434fb04903f40b588c327662c32e3630d6f517522f5552fcf84aac2cf3730fa1994921321885d15ac47bf565a848c59bbea790e3a03aeda7f5f89ee9ed294411a6a981a2760a088eac93daf47121562a3412ec2a65a3339854e07feba02b413c9a64c7c9243c85b5b2961e29a6f6123f8a130e5c9c486236566cdd505e516f91431001827b727810fe77779ba5fbc813dd1a01f4abe32ee8850b4120c4a3c35b71eb717b53820d23d2f03464da165b1764b38ed454ccb09b4a8ea159eaba2f99c565218c601456adbff1036120d6fd6065899649453a6b7fe62e66c74d9cdbf1c881b6c23eaea7f3dc79604b49c87512b7d8b1a60c5897bb2f4511219af6dbaff82acbeb3310dd0588d549681483f1b8bb70322121ec36af6fe2beb6550e9f62ffd21c4710778713d56ba96f79b877fa4c51572c465e880edd1fddbdc7643b0d23e14b267d59cbddffbfe0d07f8bb407430dde00917b3aac132c71637ec0094ad4ca451e4f6fb4e7f5d174b505671254ada6937b586f5daa6e6ff4b1f336667fa50b1d3ebe62306dda88a5ef9fe63ead19980ce92d153f433c99e710e9a2f19029a78ebe5475661e1848040bf5df9177f27b4ba8835c246aeb8d372c4cc68531e5adc9a1844bafdcdfaa13351ac7faa6109a0b11e02901879fa4251fc75905e8d487d11ee569bac8d72379bd0ac606e6b9abfe7e77ac516d0806c3df9683eab2c5c8863f6a8229f5a627b4f355f4575ca976b29a4ab5369d72944939eb9daa8d90f48a79f4a86486c83e8349e6c6091405c4d0cf3dd839660a3cacc7c9ee780fc6698de67f5528d9ca7f1a7a6cd0f914dd1502f5823fe324194b730233c322c32de3a2b36b68603538bbebf563c4557fd43a46952691814cd9b24123ab6f1372ac54c40702b57ff4402b682270ad639dfe8aa062122fe06a7d389d4145ccc97e93b207b6d497ee6e016fbf6ada13969af7585465012ebccb8164081f8baa4b08e97d6a3c90539d1e816f3598b1c5d6a3c9b94382068db502e72b9f2fc37f17658e808f7dc8d7b1bfaf33c13b8070f74e552cba51bef6f5c38eeb664639d5447857559b014ef372774cf593e15de502b8718057404e784044ca0a64e9999913b68f8bf4d301353d992e3f360d8a317504bec2e0f03772c9630277628437f0282f520ddf1ae2633e30352307efce9683725be07fba3d60c93f5a99a4b38b280c8a8bb11fc1d2de9e576b94cf772832f4883af3624b1feb62ccc1802c623522ba07b4bd4357e439e497b8a45f2639dd3c997d7a17998c9848392d150d9134a8476e0b76ab5af638822b4e6d64d0e1907e0859c5404363637b537452101a60e8fc02790dca8c50d425becb29cdb716e38db3c0ab86adb03aba382be1) (rs := r45) (by decide +kernel)).2)
    (division (rs := r46) (l := [0,1,2,3,4,5]) 3 4 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r47) (l := [0,1,2,3,4,5]) 0 2 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r48) (l := [0,1,2,3,4,5]) 1 5 (by decide +kernel) (by decide +kernel) (by decide)
    (division (rs := r49) (l := [0,1,2,3,4,5]) 2 5 (by decide +kernel) (by decide +kernel) (by decide)
    (checked hd (n := 23) (u := 0x239b4fce873b31102b9ab2df454e6d71b85009e0aa836745f405194c62c6f15adef57395c32f5bd1d1590cc78519f6ddd01ed7e8941e3776c604ab6674402525636da0bc75fd55df4674db1ee4bf11b451cca3d1664a6e9066fb1ff7a18ccc16a52c05c5511fd487a8f9721482b1b8d71a69f3f56cf442f90cf2fd479b822e65025dd625e839a5639eb70b55c034092a9b2b1be752bfc3886b6f3b0bfcf1e9ca7f4f2e8ff462aa9a905b8d3d320b661b956d64c2ce103094a47f374c2de48220b3a629646838a600c6e791d71f2a2747d60c74324545f8ecb1dd8d9bcfa2a3eeb00d83df406fb268ee969f4b6ea726a055c6d56d6200ac44eb9a3312120622bebd22a71552fe2e4a6d19b5a112d723c399da6bb29f37476a6e11488499429bb6604614643a41fc3d8c181a51c5f774d77c5c11b90b1e23e80fedd6912c8fb6ad21ee6cf0e894e0ddd9d3fe5923ac9e55fc1c6f3a2ccbf2c18d03d0fe5acfeee641f95fa21491e909899bab99c8303ea7613b1e2e18dbc3ad16120ffe62d1092dc98f3bc7cdde1c268e031f768d864a270573d4079abef5ede523766d6496af53e32fef191e74ad161d73063329511fb3f8948443fd2f88fb860998fe407e9076300c08bdc2beace3bb0ca1f4dcbc504299fae5b8119ec40087b2da941627012b283f6a9089acfd6c13f6cea4ad4643b74732122c10dc88b925f402c0530d84ae806d3340664e19800828f90f800bc18ac0ef8069fd5dc1c1e23f58f0f3171deebf2799e66f1ab1261b11df2f50acea128b3d5218878a47f784fb02b21c9a999770abf4b222cb1e6fd2c782fcadd6a1915c0ee4c4ae808bb49757d41c2594bd41ad9932c109f210a249f1b583cb22dcb6757fd610f533db364cfb4ce49c213e8ba65fd35f64500bbc89098ddd62c83bf86b0a71e0295dd47fb68bcf8cab5049bcfb2655801214ac4af215b172aeed861bda9e961dcaa49602cb8cdc0f338b955eb98ae48d382213265c964cd9917a3dbdd7e8d6d3815270000bb3eabe94e82e0d7dc0eade2bf32e150d73e55d67e0e0bbd7e55b3953e9eeed4bc64b2c21dc567068779969e7b2718baa3e1639d4267e9ccd21ff8f3361ddc4fa8b461f8a683b176cbb7b22b170690b25a50e34c0dc6a39b1e4d281038cce60ac0954d4be9ea2bdfed955cdd90775892e4dfd5f64cf202cb38497356b37649549aee929604dd8d91ad9b78fa2db50d2247fac8f1e6311689174dd125b5c41f6e4d30c998fa5dfd782c5b8f467b37131b828291a3d6ed0bb5cb67e1e1ee92db1e71c9c0f6636fc63d09e413af0f1d9c28b864eccbea1fc17092c7ca921678a2f2ea44e44bf444961bbb6052a4f6fb2c89a1cfae14e92dc0accc77215ef64da5553e13666c8c9594382421163bab477007aebaddbbb7bf8601d20840e0303f48d5d6bda074aee1e814db18ac911dba5347d3a535bd82aae85c2e76d184f372b91663ecff5be307e5fbf23cf73d1c91e4644ac9d21fc1b73b0b3314f5d7b1beda8a6cb7196baf9c985ee6d5ad326d459a09f53d2d39f55e6ab1c51b5e3a1c7ede3ff7854fa0e6fcb2d2de668b1b8fc097681bf21ad40076ab9611b913ad700b3f14d75c29e949e0a01ed32b16ef9456e6a909d41af66cf8c4aa3e3354f496bb0e0a39452dcfd60007e7f792714bf12cdd37ddd6130666c5d11574fbaf120cd6abeed55d9414194fb7ae836abd10b9600f6340d07682d835026b3f951aacda75ade465bc74f587c84549f127277df8dc86077b4fe729be612c8e039d9448eeb62bde60d5f8be2105be236b75939ca6f9aa279bedc2b4ef6690246fb4b74061d28b0b75665f879f28ff67afc6443e0c6b4a3dace958a1ea7dc81b1fa5aef2707312ce089f4a6409714d1489a379cfca9c557320a2023338d79ad13b71e3cf032659fa1dc3f687d623dcf53eea5de143f271bcbce463179a501bbe0ac87bae499306836e15f846d3c189c2058f2573854d8660b952da47c3dd30cb34b6796e88a48e389fee91d8e6f1cbc4447b8b4966659c49069536bd7066ee84e95964fa8730a962f2166353b10f132845014d09e9eaff8fe1a45ef2148309841d21f8de1ce7924afd1f0b60954bf8484a6ff1e646926c3e15f261d7f20edba3f701ca3d509f88ee7859452aa44309ac5e0bb40642937fe709b1aed43f74bd5d5e2a715f472f32331e718eb39b875a9dca4f97e065479bef34b3c06daeb161ac0dd159bb62a6c92df59edd575027468e9a7ed61c5d4be2fae9ca98e1b5d005fc1a9c08fba7dc44f087bcaa8d0f59dd3441048413134a77c389bc52b2dca5879894707025be109e96dfc0dd5ba148b71bfdba5d4d070f9f8e1da4acea1cc6c763c409fad8fe1abeba7acee88e11c0fa32364bb23f65d1bae975b22e712bc859bbeca56bf6c90400ca67f7f1437ded5355bd5440b043c2fc993ea6e4ba9603de5f1a07b9b4c831db3e6f31147916e6cf7cd2ce6b6627fa0731f3a5c0909a78d5fd2372885ca7865e3aec5329b7f8e0bad9d1ac6756b00b3dd35562999f95c415905abd05fe674a30e58204f40b8e963807b07199b637b3a637a3a2f86e68155c89fba63501bc2cb5718afe2c826591e319ac0b7b4c0b44d4234002c51275c4e1888ce1078eaad290f458d7b6f9be0b58be5cfe06e5b6295f9bc97be64248fe7c859e63d931590cee0370152b5a78c074199b5874e5139c9e8bbb5dd63c2a225199c32d7772de94dc8239c666606b54e4fc338ed87b4d6c559c2041d984a28ca7e63398f591ab252c2ccb1538344fffd345c5ca1314c108430ff2a92af7d2387cc890ceabb0488a80915c41b1a9ce4c84cf90fb5c0ad51df7f24aa9476c9d13aff6e7cef57ef923a9126f5fd39a2c1b5b43000e938eb27d7fb7bee3525bea8f7faf653a0ebba74f35ecc88e0cdf442ad09329b086910c2ef6432ad3fb41ba5ad5e32198045b2fbecfe0f62c7eaab7744711bdc6b84dcb7e7ac524391d0ad23a737f8dcde348699bf8d8fd0b367e0aff75bdf3277de8d8d70e3f695a2e85335a91c70bd0905b4d5984758e6b602b6b6f14f6fc1c17fa437e786d655a8a51c6434122344793ee233a17deea3e62a00fd823b7edd4db12b267b5cef696ac4da88c7b70c43b5c71669b84f73fea0c123349be8d2eb9b23276952624e499619d2fc267da79fcf67f827740487c797bdf0e52fc32d630f2802a96dd8f06f1cdf08775467b4f56274e2d13393d5d6a5d1a55e6c3f625400c07135e19b25721e10ce55c0d295481f17e9b3253194cf0738c34b9f521662a63ea634f4595ed9cb2ff0a169ea4628d1d25574aec8ba4b412e2b7758c85af3134b502d4051d904cdbf7e026e779f4819ca74f47c6f8af4b61aedff27e3dad46edeb9463d77e128635fc206a737600d28d0ef7b118778b6b7e39a7a03ea9a1c7f371b7bb8f485dd39ba103a720d0b2301c0e087f75807f88fd905f4c8082dc239cf87603451e65c1a239a0fc110537f26965387438e91e19db5cf432845df1d501ab1926f968c3376a43f037120136e912ff35a5132c7aa04234a818b9f81f938d0cefac8e3793c3188f47e7cbefaf7b717cf5b1f0fbf9dfd63ecbcb53086d79146c89a459a1836638cc7e36f7cb5a1c0f97b30d64c06e3ae87c7d42fc3e9858b106b9d8cdbb99554c1fc6b4d06ec74fa720960ad7bbc21132889e7d46f991973357ebc91b772bf6a8af9ec4d2ce244f01db7a872598f7798f1b94300dd06cf841885f1750886d123db165e8b8690e3de4a354f862a578fb5758aeca0b7a21c78e) (rs := r50) (by decide +kernel)).2
    (checked hd (n := 21) (u := 0x1fc85dc851d004e3d7a0907ffdaf619a4e96c7489ae44641f322463a6a07663071df9f2e89028962b875c1298c158e5b443761e71f1dfb098ab41778e25fc5a5cb985fe5b88189c6ddf5c7cce79497b28610d509742485905965d2ca2bbe81ca621925673070ba658d14aecce564aa8296a7970d44a1f1954c6e49c116b4ebbb8546177c6576b87b4d40b9ed1214a82c6f9836cd216ee93afe4dbffa33c0c880315f457e50fed297d0fb24c5300121a26c6655a3f8b690a87703c81a23918725d5d6466f43deea460b1dfdc3623ac3be2a04e0a939e4899c1ad3584c7782d928da3db0001e888cb3bddb51f978bfe7cbfc619975696f02e2f9f9a2117e48bc2486ebf8366a5185f2f09d0cccced9df0c5303a0597769f5d4059e50ee12c80fa1b14500b07203bf4d2ec8188e19bdebad9203ea695481875e7a16f90411917c56cd58a175f52dbf9eef8d8375110c325c6474c37cda36c1818f68cd6657eb4208ef42a99631810902797b7de29865e3d20f9a258e9eba8af22814fbee0db1306d5358e4c4ae404efe5745b8f3072731e4a4be7d8069eb454bfb31434b0a4b12c7afdd39cb83afe09dc77bc67bf29694b93a50e2373c8133afa124b4bfba9ab3028881bc26f8f129396ee1a0fc0ffbb7107cfe5dcf45f0d727e7a1fe812bba0e81dea3523be94c486034578e2fb1695baf27c88134d56b1b96b9d3f6e85662dd7e807498f16b08984ff3821237822f6d49c93307a0a9a8e43a9e26c76e242d9e644e961f10fc946a336838b5cb684403d68748dd609a7b4ee75d6c6468b19821091f19c55475cdd37e96d5faccaca2900b025f79ab27c79c793309222d78690034deec83002f973bcf9bac7f2b7d7efdce542ef9691e179fa05b87723fd2de633bd76278ee9e59672fc61578cf73f1793818a3d8ae89e92b6ea8f5878465cc424beebefc0ecbdb4526b22314bf36e40e392aa90d6f17ca2bd741f4a82ac4599137ef805d12d81ac47b4c95fabea3632f07d5e24c37a4126042538ca1710dc45ec204b72ab4d0afdc8f1d1fbc49f8dcf2739c084f8ada0c44b6011b160dc4d920d8be903d9c6fac59beaed393d3baa0bb845b70cf7f2d7d1ce63cd67f9d4fe1f81ba10ff2079a6dcedc54ca4339abe79d689000d3c771b975bd03affccc4d35417b152cdc0b08fc43850daff48ca83b561ba1c6bb559a2cd1411b2be1ecbb68e999ebeb1dacd4d2d93598e667d82e22d1cd83c49e074a247c6580ffa098ce5495a708d0ea8952760d751a738f9c81944f36ad03038f83dc66e16a81fee2105e29140e879ff54df64d517b3dd8b40f6eaef8108e5b7a778be40b1c1dd9717ee998fc01daddfd93de463e5353dcbd2676dda42e4fcc765aece66128cfe11dec52f7700021d333596ec8a67bbed997a31a7f76f8ec1e493c3be529a160e738d518d5c83eed13561fccb603072cc71beae47c4cde8154cd77735938ed57f042560464e301daefc93f759c4ae10b52d1189012aac4b34e509dcd40dd78ed702fd0964ad2b907a2fe44e8a4bc0145f077d7d52a8cdbb7d2cad4f447bc40fb22f672941ae35bfbd15523adaf726f96052bed9f4992f41acc69f3b71e92380089d5b42b0eb13c852443f3d6936006ba2c908ba078c9ff30c11b3979ba9f0adcba13961312f0cee0766d57d1f2751a73e429e8c478b6bdc9517e19d851698a2ab13caf2cfd704b498c22c7bd5b3d7480261f9295c626e4c9f65a1c4b01810c462d0cd70dccc0dee3e3527d2afd6e551c12db06e7bc98c21b1289fda581a069e00cd5483a356aa6e14cf6104f0769cefbc3a2768f5559bb5fe4fd1492c976a752e705f9972e4e59bbd5dd26dab9c94d5175414883309266ee73929ca09be82ba9c9e7f77a3919d3d92feddd2e92451da40c2efbd50b1756a5fa662b00d3c7be3f0fcdd2109d955c64d2644b0be781d9b7634be068bd876a27554bee4bbd64cc302e98fd1ec12adde200c6ca62a485bd19dc604a8c39bccaeb23ec54d82bb0ffe1b888a1f1288de4e3c61b072c30ac27be697a27a94cad2428977afa413632a4518e026d15e92f2fcdb2361ef70661211adeb64111059b82e80e27c297b9ea396856f9efd90821cbb873015a4ff80f9ae6262b5cb6f5cbf28dbe34c46eaadcfc23e8b3175e93b9446cbe6461c95df26b62f70daee11444dabb1e0ed2021e370689a89f0ff1db27b6bd43871df48b16e44b61dd9e4656cc5b7c63a318b7e0fb4f616a3de14a106b4cafbd75bba5af47a5362ca88d3ea0f04bedd69694d437c25dee47af53c95facabeac8384f08f3ad5b9adaf3031053e87e231e4c25013753a2f612e883c25ea425d4fe82f09b47b9b933bd43285e653a0c6c030b5370f47e986a356cd6f00b8f0e4100796cb47df786e9e09dd1383001a617fcd84668f31d31e743670a71651b2c5d138430d1d101d76f23f4e1cb7719d786f6a0619c731a7b2bde36f8de6cbceff25a125cdd150cbc7dca2e5aacf64d51adc328de3feacbdf4ede6dfc631549d199f6fa524f3de3c32f6bffd663e59329e6a1b4e937bcb6c5fdaf9fff95aa54131b5648c12e33e222e488490d0add9a55d73381b37e9226c34967b2f14e27033455595796c623d1400fec99ae87804aab897c12d6eedf82e530b4500018b69d4cc1a269565e9afeb834966e15dc64bc75c6e2bc08d67c197a94233a6af4b8d59087552d8ab80656950740e8b71f31820e6fca51cf19431310e67a802b6ac7086572bb194108112ccebaaff8e4aebaedc896444c987fada31cca280c14c5de013a2ac14e1e35191985ec7a7f65f3876ef79465892686109a1f56027ca9142f3cf7e7ee175c73f5d1e7e55125a19b938d0425bda67a00e2270b12bc5d9d69f73382bb41fa0d0e228abb4b67832b5488dc1af9fef88a198d388f38b6303470f198be07c8126f1887b8c36e85e6d19874a26e47b085ce45b41b1295c0bda1276c012e409a41566388461dbd12f6f03041a3170fcb5ae5603be6d3ac3426bdc00ee1902040f0e61cfd1fff34a9af3b560aa22212881c6cafa2c0644c5f8d937e7f5236b6fb2bc3345e3c0eb507efa582dd1772ef892117d692ee15c0ef76273a0a40244f228076e7c02728315ab9b267fbece974a509654e073fc5b1428b852a69adc1035e57e93a910bf8cd1e1cb6f03d2a0e05caa94b43bee6ea4118f37eee8fcd44d00836bcc3cf2947b7c7c2a4df2812747436665958edbe73e02ac172a962413b1c84d9ebd58829bb9f33f4fd95086be49d2c26d2b9e7758e8cd12e578b433fbdabee7c637feedbd82d865a2ec91640f68a680354343914f37f22b53b0d38287512c0a6e929ebf58385caf7ffd88c768d3d44af31a9416bbeb9f29360484b5a06aa3b5a3691e364485a1879c2f129e365c80908b7c20efe080d28157c09e3cf65051eccc4398d9322a037426018065785212cfb86b2734053fb2b6e1026a24c78b2204b515c0aff435984e9e13b31b2a31f1e8b17ef9c2dc8da688f64d16b56f052615b2b83e723b314cbadc1516e7ed7e23d2475a509b2d5b95851e6fe1ecbaa13068ded2271c7cc41f26e114adf4fe8e0bdf1b62f70b90d5643eeae7269b38e7e13c6dbe35ae229f6def3c8246031b96246fa4a596062a7d4f66f83edac6a5fbb8130ba91ea3e9577b74384663e8b078a6f65f7cf5f14247cf1c6ae6195424e3c81cc4759c08ef41ad465b534971c44f9bc9e5dbe98bc56fa28f5d8d9a6fcf79382633dece3773b58e08ca975af837b229ea4a593bccb15c73afba18c2830fdace20b9cd2762f56804ec101367c0e3c6cd4fe420c5fba6a8b45999772d37fcf7e5468c72e102c7020c972bdec66963d20b67ff173f8d95c9d11e2aa113cab106bed57097c5441fc8150ae53928188c32085b0b9c66579cf3bc14399b94a38656b53af96eb9e50f91efbc22d5b7c30984f0e4905d952cfa09dec32eab0b5d02208ca58d7e0378a2ef9d9d98688100fb67814b51c815b85ce267414fcd1e40a362138a49b2de5acfbad5d780b2928c3c80573083a0216733f3c3de091badb03f2b89f29bcb3c1e55e41e48e162caa9585fd7c2d27f87520905cbf71039d9d2a7e036b52dbf8986f3f213529148200dc92f09665b60ba1374607f71aa37d0ecfdc04639c9ce697b140b312f117ed0507df98343a0c3f1a3e92060886dcdf83d45ddaac0f1a053bc0849e433fad03a7766596fceaa12baa37f5098a4c3aeb6e4e777612edbcd46b0e0f99cdbadc463110e7351aaa519d1d8706cf10ebc44bdc82e61670ba53f3e5ebfd7f28b0ce97b688714584a9e8271dcd084de51823765b0b89fdc85293d24c0cbd669a09c93077a5828a6d20e4e7c0633814f7b1f011af607f16ebcfc346bdde0dc59b68b27086fac4918855ffb8e) (rs := r51) (by decide +kernel)).2)
    (checked hd (n := 15) (u := 0x237f73d922c6f13d2ef98041f4dafbce9e6fe51752796ff31dfd25176cfbfc489204729d8101a7c9de1493eca9236aa4469191c0f1593ea970c5498e3c7ed17e5593cbb46e4f332ea571c20e9a7df1e0bb15678a05cee98c3c4ba4e03a036e7b986739a9c6e877fc5256bd8dc3496106d010052f5c6d65667558098591fa23483e4c0713f179c1a187252b5a71214dac9a20f9ec8da653354fb915e8d796880f90ef0015d2a08766f598d5fe4ddc3c1641b7277a6145aa980c5edbd85bc69c382a522662bba03144492c8ceb0fa2493e7310c9ce9ea60378a42a197bbb6ec5686de5c6f2acc05fd9b2e3fb34c8e089e39dff701d5b5fb4dba40ea571764fe3683e6df8474b33e6f988a7a15a57330a1274dafeef2626e55b37c16d265d97198483438b6e543c32399ae22accb87408b7eb1c1c239b9b1e81f91f3bffcd0fdf91f838b7679309c7974c5b41027c0a8ca2b53cc30d06b301f96465997134b25d2f28407d825b51749fb2a665f35bfcbbf93baf68452c90e444830b22928a28fd3453729e7b545cb6a8e1518a29481438d2a550bea53bdf64c183aa3dcce08f9fcd45c51340b72b558d67e92fe8f62d9deb6d9050785ce41310134c5f7a1ec39a0c2b0c0315a849981a98cb24a8bfeff87e1c35cd48736ce43e269656a201b02b5ef4a1903b76c35fd48bbf62cfda2ae7fff328d686e21d89fd92d8cad6638f2a7cdaf29149a4262074e2bc11985fef948b66408512b0300ce1312c77f89e7eb0d57079515ce6aed98687dc2a94949fd778a3c71e81f9d81722fd5b75afce811ca90093b24a21cd7ad6ff9fcc305574b3c4fd996dc01ab58d80f3ed3a2c655029073d68f5f28dd95d56772f76ecb7cacefa8c9426aa0844e11b150b6eaa38af4203fee26855dfc5896ca4f26ba036a2ba9ccf4d43656f07e3fba4a0b7faf589d35b9dcc498384cb55f6db49e8764e67a3d68f05b57d5d828316adcc7fff265a361e08cb7cf3a7151bde7f252f82aaf5c0bef60271cefd2bc0b0392e424eb55e035a3faa057e610b109c5c21cd01fb1400bf4f601d6104687957d0d2533b1e7d8267f924c4dacd862f1e1700fccad0d544c15db48cd4e3134af038d677d3a87bf139e8240e247b8cd7ba8248a9eb6701e676099e9c07700b3ae322790496da5aa4c56c0cf561ac170511d2582a255a2bd9786050b5d1bc31d3df9ddd24e335e40a3f0ed12935100b30be99fd244e9a35fc4bb6d4b922d175a868accfb2620d6ec7957e0c26053b5ec18887601b81e15d6cb238b8e81c6d57b22554c48f5e06511c287e2fb89aa7e3b5cfab0cc5af7c048d3ec5ee7f4e7948ecdbd350ac9e10e7445d506de1651eeb898128d8ca21f3f722e9684dfa3a4ee0fb966f295f1c9cde79cdc5f412dea6ddce2254c26f7a01aebcf5b681107392c5995e7caf76ee7b94a6c3a1aade59895eb2de35cbca1480c773c7f5086ca381543072e5a4d836affbd5d111d0c99296f47b82ed673a7c6855481f3a81d96fc8d1eea5856d41f7b01d544afdec30350473d832723af0372a0769a270c14899ebb2eb2f6835fc21cc77bc72c449d3c6da234fa1d54fdf9756f38f2b9c84a4cbba8c1eca31091d65d7218748f9973a49494768378d1e284c50cd7d657201559d81f7c85edca4334f1c65959a3b0c4dadd1334f5e1da784212b63013fcd740fe7c166144e0bc4e77df3f8ec903a32e10a07eee9fd1f6ad04a2b8f594576048d338ae96920a8d6e5e9154cd324142ee45214b074399a295c2a965b1847701bf482cb7311b5465f117fafbb92ff7810bb01158db80afb2302d7317e08ee595b1b26e4e3e39837b66fec3aa00e9bbc45b1a77b8f6169dc1e3467ae6c0ebfce507cc13664ee8f288efa11bc7d42a94555f5017f56ebd392c644aa37f2fc705106ae28e9b26a522f2de36620db3f2028db3ad117c3c987f16f1902f581a35390820b457f08a4625c7d155b30e773342be69a3395ba2c4fed5c2ff1cb20923da11ec664f4e) (rs := r52) (by decide +kernel)).2)
    (checked hd (n := 18) (u := 0x9bdaef683d0f38af4e3e7498cb21eb2e2472d997b69f7f74b697ab3989c1b21ffc4254c5d1ccb8069e51c9d69ec4ec96de40aa6630a2cd0e678aa9cc89d8ddc6315066e2728b9c81bad89f13c53179fec413c801ad9f494eb475cc2843dd94406ba69d6b6f47978622f444324f4c05ba345d4b074ef75edcf63a7f6e7966af73307f6bc1af89cabc5d8db1e427e27388a0d18d3d8ae7dd6a47a59c28be03ff9075809b14f0ff1d9866a409b1f7db3bf58a397a5965105bd72db66c5a5e0837c08fa1c3b13f4b2cf22e63f83014f3b463edf839352892dc1a3ff0ad9054d0c74d8cfacbeb6b0d092ad38be0ae20c0a26105103469228b1f96829341301d3f48c6ab61027d08fdfc39ac087571df0bdbf11687d38d112d244f797cd30e4dd367633000738e3e56a45434a3a3d5a3c15aa8f3fbe6217d221b2e35c95baed3e55649095b07e5d5dffcb8af023622975e2314d3aa2d4bd6785d257a172d102183dc6bb7585de3b17ac7676b13a545fce10e397174313dd4f9063d1c5dac356f54544a5b7fdf884e36bbc258d33b1b0fcc2442c3af3e3e3272dc2d864e47fea83bdcd06d7814f0236310e392abcd063a8e856a5488860d7caca210396e201028b005ff975992eb5bfad5f906ecb374fe40ffee70e5c9a2c8a565d430a683c59befb67acbbcdb34c81f77261e46e2ae2bce11ff5b386671d7c960df6e796cf81d3b736e633bfbbf2c99467d7879232e3bb1471dd59c879226ab00e1b9a007ccf34c35dc38761084d90a4c52087d56000096ec1b45c8acb1b0ef347748772bdaeb6e835b492c4421703c03fd65d183c755391bd01219d0dba67b786608efc84377141858dcb6c47e31113c04c5914853eb047e6c5acb0b732f2293449f869d71f209da8039b225a716ef9edae271da576d9efa98084f121ddb4669e1c8d40b3cf1a1d81cfc40bec5d081ecaee2618cf303ac892b5761482a9ee40ccb9876951ab04231c98dd6a2bf39dd2a68096e8a8317c71c9ead0db4d0196cdb8cbcaaf9b37499a487b46b78596112d122364e27a4731d4106e623e8e1d2bab2138a8eeb62c91a31d9790ffc24bd9fc5a26dfe13ca1d47aef14b01c35a322a292f2d8b478ff0231d3cbdba454ecb2869620e09fb32ed2835b73e7254b6e04f6ffb826a1a0ef3ef8b9a6351f1e1d2cc1aeb2309c5f1ae2594fb1b545445b850e550e52b0afa986a4378f081040859e5705bc82b47354fd844dddf5422edc78d54e759dc68fadb020ce19a44355577359f7187a03bf17bace0e01f2f33902deb6224ed73a390a7fea913eed4032905c8aea9a9b557531cdec50ee1189135dc7472b318489bef96849a910bf8dd6d3729935cfce3c48fa70438acf833835c73964b55f5ac6a71003848c96703266729443b3a1c92694d6aff0abd0b9e0e155a35a0137d19fa4a26bfd7aa7240ca24e5d03d67f3103a31ee8a1338848367788240dc640b863ad5df4fb601d4c551ab7b576ecb85056c591dc99147975a92dcd1f215ee6b6b8bb0441c48d5ab45000f32dd90d02e5336c26917c2dc6d18d449767ad8522372ad27b6cce0c8a402f0b1b791c94084fa1be27aa8aff0d65518468cd4642854231343753be5baf6a406e4b0898e4f5ef6ab71b512dd9dcd924169d78602df2be3c11e67b2d820af40f8a02f39aa2c628544cd7deac03f9213139712f002c6d4d8b56fc3ab82f9113169e1de543366315ba4eef34960c01a6297e37f37846d591ec0b92de98cde3882d85363685a2c251efd0b96540c98e75967f4516d05005a77996f701e0593ad6841e6de2ecf927ddb035cdbdbea3631849294b6f03e80cc93b6d50b2260c5819586acc40e33bf9ca625464d7f0f65124db1a0006b01365ab908fd91ef966a1e5535217a283f0766d707b72d98d7844d9ad6b0b8efee60f1565015dff47a7bf79d4e1b2ed0d021dccaa0dcd79216cd7216949261bbe1780ef7bce0423fb4dbadc2ee73b27aa2e8a72d488274eb39031f98e717c3af3292bf4576d4c29605ab43d20a9396ca54d01738da960009178ea576468371cdae54361a4a65d8c1423c892ecb25ed366ac035353eb4b8a3de1dc974c2351c1184a76bff89fd71df41b56ef82783fb0f1408d22f47fdbdd710ba3cc348a5ed826a372ac4561152af43b39d386627b137d64d2a73a9f20418d4a3a88036fdb1c84b71e3d4d3c186de8c547fe3cc41040667f1c4e7cacad3a12331c0adce621e93dda345481396aee290b92ca81197d19b6740b2054c4cc7636271b136066f3937a4ca9fb05fcd5a35b3e08f50ffc286fdece06dd2bea0b4fb5f4c309bb7fbf0d7655e837f21a992d166167e53923ed4f240c698e47c7e88427ec67a43ca75e2fa809caa13fff11eeb7a4a7193c1228668fe2a5fb53206636b5af49261617cfdeab2c12ab9ad8a58dba9dc7329906a97fd82658acf02d43183f44feaf49691d51bcb3186ff782064ea0190fd7a4d2a014e815a612ddf8e35dde0899868cdda4c9898e33b06de0c53b092e052df8c554557c6689d22dd8bfb2ddd2bddfbb26c49bf3455a98bb2c837cc6815554046bae880f0b59bf863a44a85c82b2eba94b1bd8dfea8bf136346b2b3248241b37c2aaa7ee6d24967ab1afed4fe50d0508fa6c526d281b6dd38bb6c6e9b867c458eb83e27781607a001312069ba9f177e14efa96673972973f8ce26d4b650cdf00e5abcf8cc8f8579c7973de31877491e11a7c090eff4993b5a6a8d8c7f8595013243433348db13bedbafe5e698f9a67bae5542a180f1499ee590a4ead2474245b75b4c34ee4f029c78c6102cbc617cf3a3824d489a1f6441fa0bc5cad5dc00b53ecf1b40595276b6633cdf1637a1bddb6a934919706f4d1e81d59ce86a0d1b8645dc301f18e026b6cca14c2850a6791fd2698e9c07fbaeef0193f5597cff3eed055c7503eb2db8e01a29ea223b8da00d252c9a307f0e2b527744930969d5bd1b48dcf479373cfffc3b35d6fe40c0ec12d80f4a15ed0d1cf3ee5218f569992ec029505bd1ea71eab163575245b16801f528132068747da0d6f31f07c384b9a8cfe25ceadb67c92dec5fc76c7c714ceaa34650ad92a40c569569d725309cacb6b72c88e91b33de8f3abff703b0b4651138d7362a43654252f5fe5358bad9b9b9899814f331a56aa231cc4599b720461b1c0c4339b54d81995774a3f2c01f06767933cc01763ad56b5d91e2d6255d6c51dd54004c47ab4bb09614015fde70de87a2ade62a18996a5ad35e15eb1d5fdbe4cda96a76ad7895fe70c8643371e600dcdb7d20d4c3710597f07c383b2536ed9af038acb6dfafa2ac33b0fe13af3c30117a42d6c4dafac32bee858eed834c3aa1b217ef1c08b1a7ed5ef762b342320d62553f646b1e773706f090bbf96d04405f4d55670668ae2ef9dac2da5f13f93449c71b1cb3eeac4f5a64ce3c1eea0e998aaaebac1ca9547826807170b91f2332d9c2a658217ae8a560be8f4e87abd86ddaeec318f5949a6fdfd3a447c8d3f080ed434781fb749b0bf1e3c54ee30b04d8a422a3b8ef8fa424ffee3cdaa56dd7f750aed37bfa2324a9f64b7ac61fc3e6e7f11587e4a9b8021432dc74ff06e41cf79c7aa5986b8d208997b84705e2c1900e120b051a7a6393831371a0e831782cf1d04ec91e040c113573c766725e2d407f6eb3d1e217c4ae82c9f1153a01888147c73b0f18fa0e616ab73191413bf3d6146975ac1062a66595e49cd1e93cc2e2cf0881e942bd7c034d41d8dbb79221d53fa760ea110e4561c64663fbd9e352d9443b8d174a3d15d2dac68e929d2a36df2577d6768572b66918399c252e92fde22e306b8068588f8c2844e9b402814aa904ce7bc1908a691a00657763d1df8c483903dc104626848a707024807c53148434797c775e370c66cc8c52543e91906af6828055d3a6ba38eaf2c88ddefd523dcafb68b92b57727841a3addce6a25c3aee23fdfd23c38cc09209b5a375c47218a498b7a681ce137a364ae3d338e6277f7871a7144fe14dc511ec87360eb2e98b11fe614d6ff171c9aa17bf33db83ce9625eae4d38721458cd9cb6662239d95b099945c3c21389494d5062d421499c9b72f0bcd28bdaf43a55561547bb14402f62b8f68b6da40552595d351e2d3abf56b2dea5ad83eb9ce00fa1e7d05c158b8f03c297aa392769b794e594597ae54776c3c94329b6ad7e379676cfc62b22870eb596fba7cbec2c7e9c91f6d82d2b9647e3a03fe1a04f112bf0977da4a2643703c5624e98e01ac82a1a0ea2125e2bf112246e7a059f4b7707d2fad4b550707186154a414aa5f9827ae21380b78c622ad5b8f75110b1cda110b37e87c04f521a677b340daf6029517a7fee) (rs := r53) (by decide +kernel)).2)
    (checked hd (n := 13) (u := 0xe05667943b4c25d4698724977f42cb3528bf83eab5b3ce85dc443dc9b2d51483276a908571557345c9ab2d044242b13906b1be636e9dfb19a33857fa6345f28d328e39d87e74fbc850dfee2182ef1c719d15d3a4dc65f97df5373195fcde378b942fd590c23ff4a1a072dd9e54ce6c82e990b0d8d54d5f56777154c3c02bdc9dfc740609dc62cacd2a44a97e65d9ecf9399a4ab32f722c541f7cf63fb96f79975eadfe81e2336dddc44329467922bf27eeb0dd9e19cf96781900afbc317f42d75ea6a6be98d6f2b6ec1c757d2723ea791e0292ae04e4e0f8d072c692cf946e7cfde2aefa56fb7ba58864bcb544f9a73bd404e5bebae7c2f3b7a7ab653c76f30bbfbebf581b8d88851c576d45090547cdee51603db7b2fb0b6d9427ef3d7785c92970dd9c4361b52fb9dbebaa5392914ff1b4b48daa1665d1fdc0d5b397693f6291ff470b02aafe1f22a879cf640111ca035f82db052d39a919f7c371d1323fd19d263988df8ccf6bfd85f809695be5ab92acaeb8273d9003e21565cf4c698df2672c92a90bc8d280c4932bc9f42758e02843bfc6493786c9be2) (rs := r54) (by decide +kernel)).2)))
    (checked hd (n := 12) (u := 0x7ab097e0536ec991fed7cad74d053b1eb0b56503908c20c78b07f190269c84d2da570cca27ce625fc48338c56e6a07a8e3406161c6eb1ab2464c1b0b5a17e89bc9e51dce0ab37c25995ae035a28e72a3db7cbfa38e826d4d281839f91a441187004f535c8f531f4c0fc1adfe31704659dd09ad3fb5911fad02d26b75ec39c175eb8f8760c14d19bbede860d1233c1be1e6f11cf1d314737fbe6a9643426740ab026cfb08a80d54954009864fe094c3cc35ffa91337987a169305d3b5129bda326cbc210f64a8c13d90d9e77a5654ce96f142331376acb9f56ad79a6c1dd98be0ee8befa959359275aeb4bb7a630004815f2b0feefbe562c599d54cdae2d35fdd2e0db6c5b88828ed99f9d7a5b5fd3adb7e65b21c085af19747e936b9b43277aee2b2e93cefb2d982b0ec209562ea0cf303162e296fd543bf83b32268ef677920bfa1dbcf5188f131f5cd8b67a276cce47438e20a92a7485245050182f6bfc5313e0fbf5a06083443bc07eb8fdef9db7a2d64c250e54cc54f8f10b005ebc6a5cb98bef1e58b0473ad4cb73d81d6f4c7ac9a1cc1407e8667c490faa5bca335bc35104e34850defd4e385470f73efa44a4e81150ee582b7a63c6f21f63cb9904729d95f01854f6fe68e2244ab617c9fadcea0ee8fc0877d324a1f1384f1214b3b10547308a10b347bbad182ec10200f65754d72c65e09c89ba85ebfca60b529b85eec1dec8f3c1f99e1be52cf01e41f8679afd0fb39b802446dc363bd3d88628b6b9c46c237d91962d43208a7358e1d7f28c6a3a81c2318c766853035bb92ae6581b64cadc095c3a99c11efd91ba776a729c092a65b07c29286991ac7559ada5811bd8647fc177c1c3594d81dc55e523ed0ac42b7a744c5bbcef03a23323afb938ad422e5b5c3eedd52df4018cc4c54674153d3369eadd1e5d42f02de4d2f08c4291365c2453dfaf37f753a602046ddeb46dbc7559dee410f7e811c0158aa18dc2280e6f1fc584043091db4eb41e59b504529091f0fc47a92f2f89c75f8962611a2bbeb3ca08907b358e7afe957e463b8c46d34410d7f0c50f9bafef92477ef40a331e17d208250b5b2b052348e186e96bc13d74927f760baf254c8250b33c0939b5aa8bdf0a922c52f0e1fa2f5ceb539744c733b732b349f2c2a038aee4) (rs := r55) (by decide +kernel)).2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p56 : Done [0,1,2,3,4,5] r56 :=
  (checked hd (n := 14) (u := 0x2155d3b35cd91e6241e9d33f7cd7a845a753077b1b07a2befe6a85f82282fb633eef9dcb002d7ce2ca286f1e072b40992a9806f8b03f6ac7c38f1fee49f135b176066e44c75af58d4ee5bbb8d3992f6dcf218167af88ca37f97c3d1ed5980aded9a1a77d1b58145341a0dd76a5a6a09b670c0deab47fd39ed545c45b3e254a51a60e0bcafbfbe8186c0207e5cf9d90398ce87869f8d15055fc8d5ddce513de2462ca973f744d11b9be3f95426a7d086bfd58cbfc9fe1ce9686d80b7eba5e4b8eb96dabf05bfbdf0c8b4f1b57b678a077797d77591ba6db7370dbf7885c6e6e3247595950a7be282b2b1630cece84f80ec8f6250f516ad1afcd981ab9edbdfa36e59e6f9db78e366918bcd0df1dfbf8e621affc1591d1cfc577fc5800f1db458ab688d09e6ce529b0f8886167be7d9a41f8cbe541d2f735bfc8209661171ec407ab887ceda48c19f7e5998a54d55c95d34ce66ad63041bb0778f85a76b05fe4cc10841f4c1f1f2662b10584574893f177edeb833860603f7668da3ffba583af4c39164104e4d7690299bc72200383c4905858f97de317b9550e19f258b7bda93318b5ce375bead97982afe059e622112c7b4b5886fbf0da2ab69a7479f28cbe5222cb661260cf644b747d602ee3634cbd63789ecd28f754b2f25c3cc7d6a8bf17b196b855fefc1c337a973c3b6e5cdf9838f05bb2bc0e77ff5fea68d7b1c32a4f29e8cf4d30c86aebc698df4fb78bcedc67658d5f15eb9387c67c6610b71f0bd6f1e36d4d2f02858e839f0c4d44af17ad792a0dbe57382dc24a641cca9ed8f48447684faf4a5eb7d37ff1a918a76ee7119b1f7e18bbe25ba7affe38fd420e5fe583b4b8c86ea21d271485ffebaafde8dac648466d5d8f0c50298a099264f406ec510296a8b81bd3da0e786bcf3330eacba1598ecb0c1b5da7a1ee10a407a1f0cdf35d5c1548d0c1150db3f9678ca89d3af46b273a45cfe381c2176472a91f06cf0beae5298f3fbca7645a89f0262bf9d0de298cf713662e3e63e0132ca42b0649426f865c3acacf28b3e78d8f4d9460987427f025df54f15b768d201d06887965dbb2bc4d1984a080bd1e8aeaf56a72bfb3912f8f6cf543e79c36c6d44d02bef95b25e3b6756786b90abdac90422ed3ad1466d5a9188fd1f4f52573cb8dc1d1a052ed9479e4b3b332cee25830aef66b2f005e8ffe3895c4f24cf55b02b69e93235afc08b8c9ddce49a2b5d1f7d1f3a9896785c57550c047c8f313fd3091466e69563967a46ec3d7b5bd75e97cd86d133ade3ec58c875fc743621ad1579c416723c9bfd000519b1cfb6959fd209979d8e8cd85b2f252c60a892004b6773a06895f5bed0944fc249815550851a284f3c2c34c108288a509ee7558874df9cf21174fa92a73c86a65fd9b410be7c12861d708066e443d42f769b8310c6c06e8d27ced73e410a7dc8ee1fc87bb9bf3972601ecbcc52c8aa1d85e26f88ae3ae5054022af08affdcd501144559766e6ded3690527ceba903e9a82af1440754c564d56cb76904707e3ac591992a85e9167415c74692874cba3f066bd7d235437b21d0cb1bbf72c85cb8833e1ccfa993628fd822d2fe391270a36a6b251c10de0d0a0bc111feef579eb71481062cf8dedd2eeb185e64e3280f42e37b54d38b6319108f78096dccad22ce59c44715aebfd0d376cd9940ee4d3c78077) (rs := r56) (by decide +kernel)).2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p36 : Done [0,1,2,3,4,5] r36 :=
  (division (rs := r36) (l := [0,1,2,3,4,5]) 5 7 (by decide +kernel) (by decide +kernel) (by decide)
    p37
    p56)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p24 : Done [0,1,2,3,4,5] r24 :=
  (division (rs := r24) (l := [0,1,2,3,4,5]) 0 5 (by decide +kernel) (by decide +kernel) (by decide)
    p25
    p36)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem p0 : Done [0,1,2,3,4,5] r0 :=
  (division (rs := r0) (l := [0,1,2,3,4,5]) 1 3 (by decide +kernel) (by decide +kernel) (by decide)
    p1
    p24)
end Astra.ZCase
namespace Astra
open Classical
noncomputable section

theorem Joint.flip {x a b y} (j : Joint x a b y) : Joint x a y b :=
  ⟨j.left,j.mid,j.right,fun t => by linarith [j.f t]⟩

theorem Joint.align {x a b y} (j : Joint x a b y) (p q : Pt)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hs : p+q = -ray x y) :
    (ray x a = p ∧ ray x b = q) ∨ (ray x a = q ∧ ray x b = p) := by
  have hq' : q = -ray x y - p := by rw [← hs]; abel
  have h := congrArg (fun t : Pt => ‖t‖^2) hq'
  simp only [hq,norm_sub_sq_real,norm_neg,unit j.mid,hp,inner_neg_left] at h
  have e : inner ℝ (-p) (ray x y) = 1/2 := by
    rw [inner_neg_left,real_inner_comm]; linarith
  have H := j.sum.trans hs.symm
  rcases plane _ _ _ (unit j.left) (unit j.mid) (by rw [norm_neg,hp]) j.cos e with g|g
  · right
    rw [inner_neg_right] at g
    have k' : ray x a = q := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [norm_sub_sq_real, unit j.left,hq,hq',inner_sub_right,inner_neg_right,j.cos]
      linarith
    rw [k',add_comm p] at H
    exact ⟨k',add_left_cancel H⟩
  · left
    rw [inner_neg_right] at g
    have k' : ray x a = p := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [norm_sub_sq_real, unit j.left,hp]
      linarith
    rw [k'] at H
    exact ⟨k',add_left_cancel H⟩

theorem Joint.choose {x a b y} (j : Joint x a b y) (p q : Pt)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hs : p+q = -ray x y) :
    ∃ i l, ray x i = p ∧ ray x l = q ∧ ({a,b} : Pts) = {i,l} ∧
      dist x a + dist x b = dist x i + dist x l := by
  rcases j.align p q hp hq hs with ⟨g,k'⟩|⟨g,k'⟩
  · exact ⟨a,b,g,k',rfl,rfl⟩
  · exact ⟨b,a,k',g,Finset.pair_comm ..,add_comm ..⟩

theorem Ax.diff (B : Ax) : ‖B.v - B.u‖ = 1 := by
  have h : ‖B.v - B.u‖^2 = 1 := by
    rw [norm_sub_sq_real,B.hu,B.hv,real_inner_comm,B.huv]; norm_num
  nlinarith [norm_nonneg (B.v - B.u)]

theorem Ax.revDiff (B : Ax) : ‖B.u - B.v‖ = 1 := by rw [norm_sub_rev]; exact B.diff

theorem Joint.chainAxis {y x c z} (j : Joint y x c z) :
    ∃ B : Ax, ray x y = B.u ∧ ray y z = B.v ∧ ray y c = B.u - B.v := by
  have g := j.cos
  rw [flip_ray x y,inner_neg_left] at g
  have h := j.sum
  rw [flip_ray x y] at h
  exact ⟨⟨_,_,unit j.left.symm,unit j.mid,by linarith⟩,rfl,rfl,by
    change ray y c = ray x y - ray y z
    rw [← neg_eq_iff_eq_neg.mpr h]; abel⟩

theorem Joint.starAxis {y x z w} (j : Joint y x z w) :
    ∃ B : Ax, ray y x = B.u ∧ ray y z = B.v - B.u ∧ ray y w = -B.v := by
  refine ⟨⟨ray y x,-ray y w,unit j.left,by rw [norm_neg,unit j.mid],
    by rw [inner_neg_right,j.cos];norm_num⟩,rfl,?_,by simp⟩
  change ray y z = -ray y w - ray y x
  rw [← j.sum]; abel
end
end Astra
namespace Astra
open Classical
noncomputable section
/-- Linear combination of the initial rays. In each case the sorted stem
lengths are written as successive differences so all coefficients are nonnegative. -/
def combine (B : Ax) : List R → List ℝ → D
  | r::rs,t::ts => t • posR B r + combine B rs ts
  | _,_ => 0

theorem realize (B : Ax) (rs : List R) (ts : List ℝ) (ht : ∀ t ∈ ts, 0 ≤ t) :
    Cone B rs (combine B rs ts) := by
  induction rs generalizing ts with
  | nil => simp only [combine]; exact .zero
  | cons a rs ih =>
    cases ts with
    | nil => simp only [combine]; exact .zero
    | cons t ts =>
      rw [combine]
      exact .add (.mul t (ht _ List.mem_cons_self) (.gen a List.mem_cons_self))
        ((ih ts fun t h => ht t (List.mem_cons_of_mem _ h)).mono fun _ h => List.mem_cons_of_mem _ h)

theorem matchStep {x y v : Pt} (h : ray x y = v) : dist x y • v = y - x :=
  h ▸ ray_back x y

end
end Astra
namespace Astra
namespace QCase
def ts : Dict := (.b (.b (.b (.b (.t [(0,3),(0,2),(0,1)]) (.t [(1,3),(2,1),(0,2)])) (.t [(1,3),(1,2),(0,1)])) (.b (.b (.t [(2,3),(0,2),(0,1)]) (.t [(3,1),(2,3),(0,2)])) (.t [(3,2),(1,3),(0,1)]))) (.b (.b (.b (.t [(1,3),(0,2),(0,1)]) (.t [(2,3),(2,1),(0,2)])) (.t [(2,3),(1,2),(0,1)])) (.b (.b (.t [(3,2),(0,3),(0,1)]) (.t [(3,2),(3,1),(0,3)])) (.t [(3,1),(0,3),(0,2)]))))
def r0 : List R := [⟨1,fun i => match i with | 0 => (0,2) | 1 => (1,1) | 2 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,0) | 2 => (1,1) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (2,1) | _ => (2,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,2) | _ => (1,1)⟩,⟨1,fun i => match i with | 0 => (1,1) | 1 => (1,1) | 2 => (1,1) | _ => (2,0)⟩]
theorem hd : valid [0,1,2,3] ts = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem p0 : Done [0,1,2,3] r0 := (checked hd (n := 20) (rs := r0) (u := 0x1a0440d69bce410b236e60e11a65d7388308cf5fbdd5ade233ba942c70f2935278bc16d7da75314b3f96958c7d95855e038a2041daa4899c4324a21133ca03e33310450c8f38719b5ce7d6e0bcacde8827179d342132e69a8b7469dcb685b1dae07b532caffd767927452a8ab2095a5fbd82640ca8af7508b6339a08f70e2b66817d39503b6bfd61632421f9b47c4c865b44f5d36b918cea8edc90fb90f8f36febb3f6fa32b8b6c310fcd808d2195101c0ae1978eeb5bf1a8831827fb5c93cd71be962cd2a6561f5daf140249a38796ea0f88916b1491cbda3cfb613e7b5d4a138bfc0061700a19e3c95198530344d12ea29dba12fe343ac8ffcc83fccf1dbd6bdecc2d60ce3bfe1e91999232d109160abc49c3e52b6747b10410938f81141d518d95e7b0ab509f705f6cd0c342150d76b132cda00a689cab60edfc3059d) (by decide +kernel)).2
end QCase

open Classical
noncomputable section

def cost (x y a b c d : Pt) :=
  dist x a + dist x b + dist y c + dist y d + dist x y

set_option maxHeartbeats 3000000 in
theorem full {x y a b c d} (j : Joint x a b y) (i : Joint y c d x) :
    Covers {a,b,c,d} (cost x y a b c d) := by
  obtain ⟨B,hx,hc,hd⟩ := i.swap.flip.swap.chainAxis
  obtain ⟨a',b',ea,eb,eab,dab⟩ := j.choose (B.v-B.u) (-B.v) B.diff (by rw [norm_neg,B.hv])
    (by rw [hx]; abel)
  let ts := [dist x a',dist x b',dist x y,dist y c,dist y d]
  have ht : ∀ t ∈ ts, 0 ≤ t := by
    simp only [ts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,trivial⟩
  let X := combine B QCase.r0 ts
  have h := QCase.p0 B X (realize B QCase.r0 ts ht) x
  have p0 : x + X.1 0 = a' := by
    calc
      _ = x + dist x a' • (B.v-B.u) := by
        simp [X,ts,QCase.r0,combine,posR]
        module
      _ = _ := by rw [matchStep ea]; abel
  have p1 : x + X.1 1 = b' := by
    calc
      _ = x + dist x b' • (-B.v) := by simp [X,ts,QCase.r0,combine,posR]
      _ = _ := by rw [matchStep eb]; abel
  have p2 : x + X.1 2 = c := by
    calc
      _ = x + dist x y • B.u + dist y c • B.v := by
        simp [X,ts,QCase.r0,combine,posR]
        module
      _ = _ := by rw [matchStep hx, matchStep hc]; abel
  have p3 : x + X.1 3 = d := by
    calc
      _ = x + dist x y • B.u + dist y d • (B.u-B.v) := by
        simp [X,ts,QCase.r0,combine,posR]
        module
      _ = _ := by rw [matchStep hx, matchStep hd]; abel
  have eX : X.2 = cost x y a b c d := by
    simp [X,ts,QCase.r0,combine,posR,cost]
    linarith only [dab]
  have eq : ({a,b,c,d} : Pts) = {a',b',c,d} := by
    simpa only [Finset.insert_union,Finset.singleton_union] using
      congrArg (fun A : Pts => A ∪ {c,d}) eab
  rw [eq]
  rw [eX] at h
  simpa only [ends,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.insert_empty,p0,p1,p2,p3] using h
end
end Astra
namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

theorem minimize4 (a b c d : Pt) :
    ∃ x y, ∀ z w, cost x y a b c d ≤ cost z w a b c d := by
  let f (p : Pt × Pt) := cost p.1 p.2 a b c d
  have bound (p : Pt × Pt) : dist p (a,c) ≤ f p := by
    rw [Prod.dist_eq]
    unfold f cost
    have h1 : 0 ≤ dist p.1 a := dist_nonneg
    have h2 : 0 ≤ dist p.1 b := dist_nonneg
    have h3 : 0 ≤ dist p.2 c := dist_nonneg
    have h4 : 0 ≤ dist p.2 d := dist_nonneg
    have h5 : 0 ≤ dist p.1 p.2 := dist_nonneg
    apply max_le <;> linarith
  obtain ⟨p,hp⟩ := best f (by unfold f cost; fun_prop) (a,c) bound
  exact ⟨p.1,p.2,fun z w => hp (z,w)⟩

theorem at_tip (x y b c d : Pt) : Covers {x,b,c,d} (cost x y x b c d) := by
  have h := (Covers.edge x b).glue (tripod y x c d) x (by simp) (by simp)
  have e : ({x,b} : Pts) ∪ {x,c,d} = {x,b,c,d} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  rw [e] at h
  exact h.mono (by unfold cost; rw [dist_self, dist_comm y x]; linarith)

def Bad (x y a b c d : Pt) := ¬ Covers {a,b,c,d} (cost x y a b c d)

theorem Bad.left {x y a b c d} (h : Bad x y a b c d) : x ≠ a := by
  rintro rfl
  exact h (at_tip _ _ _ _ _)

theorem Bad.swap {x y a b c d} (h : Bad x y a b c d) : Bad x y b a c d := by
  intro h'
  apply h
  rw [Finset.insert_comm]
  exact h'.mono (by unfold cost; linarith)

theorem Bad.rev {x y a b c d} (h : Bad x y a b c d) : Bad y x c d a b := by
  intro h'
  apply h
  have e : ({a,b,c,d} : Pts) = {c,d,a,b} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [e]
  exact h'.mono (by unfold cost; rw [dist_comm y x]; linarith)

theorem Bad.collapse {x y a b c d} (h : Bad x y a b c d)
    (hm : ∀ z w, cost x y a b c d ≤ cost z w a b c d) : x = y := by
  by_contra hxy
  have f : Fermat x a b y := by
    intro z
    have := hm z y
    unfold cost at this
    linarith
  have g : Fermat y c d x := by
    intro w
    have := hm x w
    unfold cost at this
    rw [dist_comm y x, dist_comm w x]
    linarith
  exact h (full ⟨h.left,h.swap.left,hxy,f⟩ ⟨h.rev.left,h.rev.swap.left,Ne.symm hxy,g⟩)

theorem Bad.star {x a b c d} (h : Bad x x a b c d)
    (hm : ∀ z, cost x x a b c d ≤ cost z z a b c d) : Separated x a b := by
  obtain ⟨u,v,hu⟩ := minimize4 a b c d
  have hv : Bad u v a b c d := fun hp => h (hp.mono (hu x x))
  obtain rfl := hv.collapse hu
  intro y
  have H := (hm u).trans (hu y x)
  unfold cost at H
  rw [dist_self, dist_comm y x] at H
  linarith

theorem four (z w a b c d : Pt) : Covers {a,b,c,d} (cost z w a b c d) := by
  obtain ⟨x,y,h⟩ := minimize4 a b c d
  refine Covers.mono ?_ (h z w)
  by_contra hh
  change Bad x y a b c d at hh
  obtain rfl := hh.collapse h
  have S (p q r s : Pt) (e : ({a,b,c,d} : Pts) = {p,q,r,s})
      (f : ∀ t, cost t t a b c d = cost t t p q r s) : Separated x p q := by
    apply Bad.star (c := r) (d := s)
    · unfold Bad
      rw [← e, ← f]
      exact hh
    · intro t
      rw [← f, ← f]
      exact h t t
  apply no_four hh.left hh.swap.left hh.rev.left hh.rev.swap.left
  · exact S a b c d rfl (fun _ => rfl)
  · exact S a c b d (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by intro t; unfold cost; ring)
  · exact S a d b c (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by intro t; unfold cost; ring)
  · exact S b c a d (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by intro t; unfold cost; ring)
  · exact S b d a c (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by intro t; unfold cost; ring)
  · exact S c d a b (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by intro t; unfold cost; ring)

end
end Astra
namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

theorem Branch.single {x A l} (h : Branch x A l) (hc : A.card = 1) :
    ∃ a, A = {a} ∧ l = dist x a := by
  cases h with
  | tip _ a => exact ⟨a,rfl,rfl⟩
  | fork _ ha hb hd =>
    rw [Finset.card_union_of_disjoint hd] at hc
    have := ha.pos
    have := hb.pos
    omega

theorem Branch.split {x A l} (h : Branch x A l) (htwo : 2 ≤ A.card) :
    ∃ y B C u v, Branch y B u ∧ Branch y C v ∧ B.card ≤ C.card ∧
      A.card = B.card + C.card ∧ A = B ∪ C ∧ l = dist x y + u + v := by
  cases h with
  | tip => simp at htwo
  | @fork y B C u v _ hb hc hd =>
    rcases le_total B.card C.card with h | h
    · exact ⟨y,B,C,u,v,hb,hc,h,Finset.card_union_of_disjoint hd,rfl,rfl⟩
    exact ⟨y,C,B,v,u,hc,hb,h, by rw [Finset.card_union_of_disjoint hd,add_comm],
      Finset.union_comm .., by ring⟩

theorem Branch.two {x A l} (h : Branch x A l) (hc : A.card = 2) :
    ∃ y a b, A = {a,b} ∧ l = dist x y + dist y a + dist y b := by
  obtain ⟨y,B,C,u,v,hb,hd,_,hs,rfl,rfl⟩ := h.split (by omega)
  have := hb.pos
  have := hd.pos
  obtain ⟨a,rfl,rfl⟩ := hb.single (by omega)
  obtain ⟨b,rfl,rfl⟩ := hd.single (by omega)
  exact ⟨y,a,b,by rw [Finset.singleton_union],rfl⟩

theorem Branch.three {x A l} (h : Branch x A l) (hc : A.card = 3) :
    ∃ y z a b c, A = {a,b,c} ∧
      l = dist x y + dist y a + (dist y z + dist z b + dist z c) := by
  obtain ⟨y,B,C,u,v,hb,hd,hl,hs,rfl,rfl⟩ := h.split (by omega)
  have := hb.pos
  have := hd.pos
  obtain ⟨a,rfl,rfl⟩ := hb.single (by omega)
  obtain ⟨z,b,c,rfl,rfl⟩ := hd.two (by omega)
  exact ⟨y,z,a,b,c,by rw [Finset.singleton_union],rfl⟩

def Five := ∀ (x y z a b c d e : Pt), Covers {a,b,c,d,e}
  (dist x a + dist x b + dist x y + dist y c + dist y z + dist z d + dist z e)
def Chain := ∀ (x y z w a b c d e f : Pt), Covers {a,b,c,d,e,f}
  (dist x a + dist x b + dist x y + dist y c + dist y z + dist z d + dist z w +
    dist w e + dist w f)
def Snow := ∀ (x y z w a b c d e f : Pt), Covers {a,b,c,d,e,f}
  (dist x a + dist x b + dist y x + dist y z + dist z c + dist z d + dist y w +
    dist w e + dist w f)

end
end Astra

namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

set_option maxHeartbeats 1000000 in
theorem via_branch {r A l} (h : Branch r A l) (hm : A.card ≤ 5)
    (h5 : A.card = 4 → Five) (h6 : A.card = 5 → Chain ∧ Snow) :
    Covers (insert r A) l := by
  have hp := h.pos
  by_cases h1 : A.card = 1
  · obtain ⟨a,rfl,rfl⟩ := h.single h1
    exact Covers.edge _ _
  by_cases h2 : A.card = 2
  · obtain ⟨x,a,b,rfl,rfl⟩ := h.two h2
    rw [dist_comm r x]
    exact tripod x r a b
  by_cases h3 : A.card = 3
  · obtain ⟨x,y,a,b,c,rfl,rfl⟩ := h.three h3
    exact (four x y r a b c).mono (by unfold cost; rw [dist_comm r x]; exact le_of_eq (by ring))
  obtain ⟨x,B,C,u,v,hb,hc,hl,hs,rfl,rfl⟩ := h.split (by omega)
  have := hb.pos
  have := hc.pos
  by_cases h4 : (B ∪ C).card = 4
  · have g := h5 h4
    rcases (by omega : B.card = 1 ∨ B.card = 2) with h1 | h2
    · obtain ⟨a,rfl,rfl⟩ := hb.single h1
      obtain ⟨y,z,b,c,d,rfl,rfl⟩ := hc.three (by omega)
      rw [Finset.singleton_union]
      exact (g x y z r a b c d).mono (by rw [dist_comm r x]; exact le_of_eq (by ring))
    · obtain ⟨y,a,b,rfl,rfl⟩ := hb.two h2
      obtain ⟨z,c,d,rfl,rfl⟩ := hc.two (by omega)
      have e : insert r (({a,b} : Pts) ∪ {c,d}) = {a,b,r,c,d} := by
        rw [Finset.insert_union, Finset.singleton_union, Finset.insert_comm r a, Finset.insert_comm r b]
      rw [e]
      exact (g y x z a b r c d).mono (by rw [dist_comm r x, dist_comm y x]; exact le_of_eq (by ring))
  obtain ⟨g,k'⟩ := h6 (by omega)
  rcases (by omega : B.card = 1 ∨ B.card = 2) with h1 | h2
  · obtain ⟨a,rfl,rfl⟩ := hb.single h1
    obtain ⟨y,D,E,s,t,hd,he,hde,hn,rfl,rfl⟩ := hc.split (by omega)
    rw [Finset.singleton_union]
    have := hd.pos
    have := he.pos
    rcases (by omega : D.card = 1 ∨ D.card = 2) with hd1 | hd2
    · obtain ⟨b,rfl,rfl⟩ := hd.single hd1
      obtain ⟨z,w,c,d,e,rfl,rfl⟩ := he.three (by omega)
      rw [Finset.singleton_union]
      exact (g x y z w r a b c d e).mono (by rw [dist_comm r x]; exact le_of_eq (by ring))
    · obtain ⟨z,b,c,rfl,rfl⟩ := hd.two hd2
      obtain ⟨w,d,e,rfl,rfl⟩ := he.two (by omega)
      rw [Finset.insert_union, Finset.singleton_union]
      exact (k' x y z w r a b c d e).mono (by rw [dist_comm r x, dist_comm y x]; exact le_of_eq (by ring))
  · obtain ⟨y,a,b,rfl,rfl⟩ := hb.two h2
    obtain ⟨z,w,c,d,e,rfl,rfl⟩ := hc.three (by omega)
    have eq : insert r (({a,b} : Pts) ∪ {c,d,e}) = {a,b,r,c,d,e} := by
      rw [Finset.insert_union, Finset.singleton_union, Finset.insert_comm r a, Finset.insert_comm r b]
    rw [eq]
    exact (g y x z w a b r c d e).mono (by rw [dist_comm r x, dist_comm y x]; exact le_of_eq (by ring))

theorem compare (P Q : Pts) (hpq : P ⊆ Q) (hp : 2 ≤ P.card) (hm : P.card ≤ 6)
    (h5 : P.card = 5 → Five) (h6 : P.card = 6 → Chain ∧ Snow) :
    Real.sqrt 3 / 2 * mstLength P ≤ mstLength Q := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨l,hl,h⟩ := branch_of_subset P Q hpq r hr hp
  have := Finset.card_erase_of_mem hr
  have z := via_branch h (by omega) (fun _ => h5 (by omega)) (fun _ => h6 (by omega))
  rw [Finset.insert_erase hr] at z
  exact (z.bound ⟨r,hr⟩).trans hl

theorem through_four (P Q : Pts) (hpq : P ⊆ Q) (hp : 2 ≤ P.card) (hm : P.card ≤ 4) :
    Real.sqrt 3 / 2 * mstLength P ≤ mstLength Q :=
  compare P Q hpq hp (by omega) (by intro; omega) (by intro; omega)

theorem reduction (h5 : Five) (hc : Chain) (hs : Snow) : OMA.R_mo_144081_R1.H1 :=
  fun P Q hpq hp hm _ => compare P Q hpq hp hm (fun _ => h5) (fun _ => ⟨hc,hs⟩)

end
end Astra
namespace Astra
open OMA.S_mo_144081 Classical
noncomputable section

/-- Minimize over a finite set of labelings after minimizing each placement. -/
theorem finite_best {I : Type} (s : Set I) (hf : s.Finite) (hne : s.Nonempty)
    {X : Type} (f : I → X → ℝ) (hm : ∀ i, ∃ x, ∀ y, f i x ≤ f i y) :
    ∃ i ∈ s, ∃ x, ∀ j ∈ s, ∀ y, f i x ≤ f j y := by
  choose g hg using hm
  obtain ⟨i,hi,h⟩ := hf.exists_minimalFor (fun i => f i (g i)) s hne
  exact ⟨i,hi,g i,fun j hj y => (le_of_not_gt fun he => he.not_ge (h hj he.le)).trans (hg j y)⟩

def arm (x y a b : Pt) := dist x a + dist x b + dist x y
def pent (x y z a b c d e : Pt) := arm x y a b + dist y c + arm z y d e

def Min5 (x y z a b c d e : Pt) := ∀ (r s t p q i j l : Pt),
  ({a,b,c,d,e} : Pts) = {p,q,i,j,l} → pent x y z a b c d e ≤ pent r s t p q i j l

def Regular5 := ∀ (x y z a b c d e : Pt),
  Joint x a b y → Joint y x c z → Joint z d e y →
  Covers {a,b,c,d,e} (pent x y z a b c d e)

theorem minimize5 (a b c d e : Pt) :
    ∃ x y z p q i j l, ({a,b,c,d,e} : Pts) = {p,q,i,j,l} ∧ Min5 x y z p q i j l := by
  let P : Pts := {a,b,c,d,e}
  let s : Set (Pt × Pt × Pt × Pt × Pt) := {v | P = {v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2}}
  have hs : s.Finite := by
    have hp := P.finite_toSet
    apply (hp.prod (hp.prod (hp.prod (hp.prod hp)))).subset
    rintro ⟨p,q,i,j,l⟩ h
    change P = {p,q,i,j,l} at h
    simp [Set.mem_prod, h]
  let f (v : Pt × Pt × Pt × Pt × Pt) (u : Pt × Pt × Pt) :=
    pent u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  have hm (v) : ∃ u, ∀ w, f v u ≤ f v w := by
    obtain ⟨p,q,i,j,l⟩ := v
    apply best _ (by unfold f pent arm; fun_prop) (p,i,j)
    rintro ⟨x,y,z⟩
    simp only [f, pent, arm, Prod.dist_eq]
    have h1 : 0 ≤ dist x p := dist_nonneg
    have h2 : 0 ≤ dist x q := dist_nonneg
    have h3 : 0 ≤ dist x y := dist_nonneg
    have h4 : 0 ≤ dist y i := dist_nonneg
    have h5 : 0 ≤ dist z j := dist_nonneg
    have h6 : 0 ≤ dist z l := dist_nonneg
    have h7 : 0 ≤ dist z y := dist_nonneg
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  obtain ⟨⟨p,q,i,j,l⟩,hs',⟨x,y,z⟩,h⟩ := finite_best s hs ⟨(a,b,c,d,e),rfl⟩ f hm
  change P = {p,q,i,j,l} at hs'
  exact ⟨x,y,z,p,q,i,j,l,hs',fun r s t u v w k l' he =>
    h (u,v,w,k,l') (hs'.trans he) (r,s,t)⟩

end
end Astra
namespace Astra
open Classical
noncomputable section

def ccost (x y z w a b c d e f : Pt) :=
  dist x a + dist x b + dist x y + dist y c + dist y z + dist z d + dist z w +
    dist w e + dist w f
def scost (x y z w a b c d e f : Pt) :=
  dist x a + dist x b + dist y x + dist y z + dist z c + dist z d + dist y w +
    dist w e + dist w f

def Low (P : Pts) (L : ℝ) :=
  ∀ (x y z w a b c d e f : Pt), P = {a,b,c,d,e,f} →
    L ≤ ccost x y z w a b c d e f ∧ L ≤ scost x y z w a b c d e f

def Pick6 (P : Pts) (L : ℝ) := ∃ x y z w a b c d e f : Pt, P = {a,b,c,d,e,f} ∧
  (L = ccost x y z w a b c d e f ∨ L = scost x y z w a b c d e f)

set_option maxHeartbeats 2000000 in
theorem minimize6 (a b c d e f : Pt) :
    ∃ L, Pick6 {a,b,c,d,e,f} L ∧ Low {a,b,c,d,e,f} L := by
  let P : Pts := {a,b,c,d,e,f}
  let s : Set (Pt × Pt × Pt × Pt × Pt × Pt) :=
    {v | P = {v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2}}
  have hs : s.Finite := by
    have hp := P.finite_toSet
    apply (hp.prod (hp.prod (hp.prod (hp.prod (hp.prod hp))))).subset
    rintro ⟨p,q,i,j,l,t⟩ h
    change P = {p,q,i,j,l,t} at h
    simp [Set.mem_prod, h]
  let g (v : Pt × Pt × Pt × Pt × Pt × Pt) (u : Pt × Pt × Pt × Pt) :=
    min (ccost u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)
      (scost u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)
  have hm (v) : ∃ u, ∀ w, g v u ≤ g v w := by
    obtain ⟨p,q,i,j,l,t⟩ := v
    apply best _ (by unfold g ccost scost; fun_prop) (p,p,j,l)
    rintro ⟨x,y,z,w⟩
    simp only [g, ccost,scost, Prod.dist_eq]
    have h1 : 0 ≤ dist x p := dist_nonneg
    have h2 : 0 ≤ dist x q := dist_nonneg
    have h3 : 0 ≤ dist x y := dist_nonneg
    have h4 : 0 ≤ dist y i := dist_nonneg
    have h5 : 0 ≤ dist y z := dist_nonneg
    have h6 : 0 ≤ dist z i := dist_nonneg
    have h7 : 0 ≤ dist z j := dist_nonneg
    have h8 : 0 ≤ dist y w := dist_nonneg
    have h9 : 0 ≤ dist z w := dist_nonneg
    have h10 : 0 ≤ dist w l := dist_nonneg
    have h11 : 0 ≤ dist w t := dist_nonneg
    have h := dist_triangle y x p
    rw [dist_comm y x] at h ⊢
    simp only [max_le_iff, le_min_iff]; repeat' first | constructor | linarith
  obtain ⟨⟨p,q,i,j,l,t⟩,hs',⟨x,y,z,w⟩,h⟩ := finite_best s hs ⟨(a,b,c,d,e,f),rfl⟩ g hm
  refine ⟨g (p,q,i,j,l,t) (x,y,z,w),⟨x,y,z,w,p,q,i,j,l,t,hs',min_choice _ _⟩,?_⟩
  intro X Y Z W A B C D E F he
  exact le_min_iff.mp (h (A,B,C,D,E,F) he (X,Y,Z,W))

end
end Astra
namespace Astra
open Classical
noncomputable section
def RegularC := ∀ (x y z w a b c d e f : Pt),
  Joint x a b y → Joint y x c z → Joint z d w y → Joint w e f z →
  Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f)
def RegularS := ∀ (x y z w a b c d e f : Pt),
  Joint x a b y → Joint y x z w → Joint z c d y → Joint w e f y →
  Covers {a,b,c,d,e,f} (scost x y z w a b c d e f)

set_option maxHeartbeats 6000000 in
theorem finishP (reg : Regular5) (x y z a b c d e : Pt)
    (lm : Min5 x y z a b c d e) : Covers {a,b,c,d,e} (pent x y z a b c d e) := by
  by_contra bad
  have ha : x ≠ a := by
    intro he; subst x
    have g := (Covers.edge a b).glue (four y z a c d e) a (by simp) (by simp)
    have E : ({a,b} : Pts) ∪ {a,c,d,e} = {a,b,c,d,e} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [pent,arm,cost,dist_self,dist_comm]; linarith))
  have hb : x ≠ b := by
    intro he; subst x
    have g := (Covers.edge a b).glue (four y z b c d e) b (by simp) (by simp)
    have E : ({a,b} : Pts) ∪ {b,c,d,e} = {a,b,c,d,e} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [pent,arm,cost,dist_self,dist_comm]; linarith))
  have hc : y ≠ c := by
    intro he; subst y
    have g := (tripod x a b c).glue (tripod z c d e) c (by simp) (by simp)
    have E : ({a,b,c} : Pts) ∪ {c,d,e} = {a,b,c,d,e} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [pent,arm,dist_self]; linarith))
  have hd : z ≠ d := by
    intro he; subst z
    have g := (Covers.edge d e).glue (four x y a b c d) d (by simp) (by simp)
    have E : ({d,e} : Pts) ∪ {a,b,c,d} = {a,b,c,d,e} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [pent,arm,cost,dist_self,dist_comm]; linarith))
  have he : z ≠ e := by
    intro he; subst z
    have g := (Covers.edge d e).glue (four x y a b c e) e (by simp) (by simp)
    have E : ({d,e} : Pts) ∪ {a,b,c,e} = {a,b,c,d,e} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [pent,arm,cost,dist_self,dist_comm]; linarith))
  by_cases nxy : x = y
  · by_cases nyz : y = z
    · subst y; subst z
      apply no_four ha hb hc hd
      · intro g
        have h := lm g x x a b c d e rfl
        simp only [pent,arm,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := lm g x x a c b d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
        simp only [pent,arm,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := lm g x x a d b c e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
        simp only [pent,arm,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := lm g x x b c a d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
        simp only [pent,arm,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := lm g x x b d a c e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
        simp only [pent,arm,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := lm g x x c d a b e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
        simp only [pent,arm,dist_self,dist_comm] at h ⊢
        linarith only [h]
    subst y
    apply no_four ha hb hc nyz
    · intro g
      have h := lm g x z a b c d e rfl
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm g x z a c b d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm x g z b c a d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm g x z b c a d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm x g z a c b d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm x g z a b c d e rfl
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
  by_cases nyz : y = z
  · subst z
    apply no_four hc hd he (Ne.symm nxy)
    · intro g
      have h := lm g y x c d e a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm g y x c e d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm x g y a b c d e rfl
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm g y x d e c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm x g y a b d c e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := lm x g y a b e c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)
      simp only [pent,arm,dist_self,dist_comm] at h ⊢
      linarith only [h]
  apply bad
  apply reg
  · refine ⟨ha,hb,nxy,?_⟩
    intro g
    have h := lm g y z a b c d e rfl
    simp only [pent,arm,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨(Ne.symm nxy),hc,nyz,?_⟩
    intro g
    have h := lm x g z a b c d e rfl
    simp only [pent,arm,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨hd,he,(Ne.symm nyz),?_⟩
    intro g
    have h := lm x y g a b c d e rfl
    simp only [pent,arm,dist_comm] at h ⊢
    linarith only [h]

set_option maxHeartbeats 6000000 in
theorem finishC (reg : RegularC) (h5 : Five) (x y z w a b c d e f : Pt)
    (lm : Low {a,b,c,d,e,f} (ccost x y z w a b c d e f)) : Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f) := by
  by_contra bad
  have ha : x ≠ a := by
    intro he; subst x
    have g := (Covers.edge a b).glue (h5 w z y e f d a c) a (by simp) (by simp)
    have E : ({a,b} : Pts) ∪ {e,f,d,a,c} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [ccost,dist_self,dist_comm]; linarith))
  have hb : x ≠ b := by
    intro he; subst x
    have g := (Covers.edge a b).glue (h5 w z y e f d b c) b (by simp) (by simp)
    have E : ({a,b} : Pts) ∪ {e,f,d,b,c} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [ccost,dist_self,dist_comm]; linarith))
  have hc : y ≠ c := by
    intro he; subst y
    have g := (tripod x a b c).glue (four w z e f c d) c (by simp) (by simp)
    have E : ({a,b,c} : Pts) ∪ {e,f,c,d} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [ccost,cost,dist_self,dist_comm]; linarith))
  have hd : z ≠ d := by
    intro he; subst z
    have g := (tripod w d e f).glue (four x y a b c d) d (by simp) (by simp)
    have E : ({d,e,f} : Pts) ∪ {a,b,c,d} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [ccost,cost,dist_self,dist_comm]; linarith))
  have he : w ≠ e := by
    intro he; subst w
    have g := (Covers.edge e f).glue (h5 x y z a b c d e) e (by simp) (by simp)
    have E : ({e,f} : Pts) ∪ {a,b,c,d,e} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [ccost,dist_self]; linarith))
  have hf : w ≠ f := by
    intro he; subst w
    have g := (Covers.edge e f).glue (h5 x y z a b c d f) f (by simp) (by simp)
    have E : ({e,f} : Pts) ∪ {a,b,c,d,f} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [ccost,dist_self,dist_comm]; linarith))
  by_cases nwz : w = z
  · by_cases nyz : y = z
    · subst z; subst y
      apply no_four hc hd he hf
      · intro g
        have h := (lm g w w x c d e f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x c e d f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x c f d e a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x d e c f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x d f c e a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x e f c d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
    subst z
    apply no_four hd he hf (Ne.symm nyz)
    · intro g
      have h := (lm g w y x d e f c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm g w y x d f e c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x y g w a b c d e f rfl).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm g w y x e f d c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x y g w a b c e d f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x y g w a b c f d e (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
  by_cases nxy : x = y
  · by_cases nyz : y = z
    · subst y; subst z
      apply no_four ha hb hc hd
      · intro g
        have h := (lm g x x w a b c d e f rfl).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w a c b d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w a d b c e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w b c a d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w b d a c e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w c d a b e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
    subst y
    apply no_four ha hb hc nyz
    · intro g
      have h := (lm g x z w a b c d e f rfl).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm g x z w a c b d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w z g x e f d a b c (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm g x z w b c a d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w z g x e f d b a c (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w z g x e f d c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
  by_cases nyz : y = z
  · subst z
    apply no_four hc hd (Ne.symm nwz) (Ne.symm nxy)
    · intro g
      have h := (lm g y w x c d e f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [ccost,scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g y x e f c d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w y g x e f d c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g y x e f d c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w y g x e f c d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g x y e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [ccost,scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
  apply bad
  apply reg
  · refine ⟨ha,hb,nxy,?_⟩
    intro g
    have h := (lm g y z w a b c d e f rfl).1
    simp only [ccost,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨(Ne.symm nxy),hc,nyz,?_⟩
    intro g
    have h := (lm x g z w a b c d e f rfl).1
    simp only [ccost,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨hd,(Ne.symm nwz),(Ne.symm nyz),?_⟩
    intro g
    have h := (lm x y g w a b c d e f rfl).1
    simp only [ccost,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨he,hf,nwz,?_⟩
    intro g
    have h := (lm x y z g a b c d e f rfl).1
    simp only [ccost,dist_comm] at h ⊢
    linarith only [h]

set_option maxHeartbeats 6000000 in
theorem finishS (reg : RegularS) (h5 : Five) (x y z w a b c d e f : Pt)
    (lm : Low {a,b,c,d,e,f} (scost x y z w a b c d e f)) : Covers {a,b,c,d,e,f} (scost x y z w a b c d e f) := by
  by_contra bad
  have ha : x ≠ a := by
    intro he; subst x
    have g := (Covers.edge a b).glue (h5 w y z e f a c d) a (by simp) (by simp)
    have E : ({a,b} : Pts) ∪ {e,f,a,c,d} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [scost,dist_self,dist_comm]; linarith))
  have hb : x ≠ b := by
    intro he; subst x
    have g := (Covers.edge a b).glue (h5 w y z e f b c d) b (by simp) (by simp)
    have E : ({a,b} : Pts) ∪ {e,f,b,c,d} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [scost,dist_self,dist_comm]; linarith))
  have hc : z ≠ c := by
    intro he; subst z
    have g := (Covers.edge c d).glue (h5 w y x e f c a b) c (by simp) (by simp)
    have E : ({c,d} : Pts) ∪ {e,f,c,a,b} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [scost,dist_self,dist_comm]; linarith))
  have hd : z ≠ d := by
    intro he; subst z
    have g := (Covers.edge c d).glue (h5 w y x e f d a b) d (by simp) (by simp)
    have E : ({c,d} : Pts) ∪ {e,f,d,a,b} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [scost,dist_self,dist_comm]; linarith))
  have he : w ≠ e := by
    intro he; subst w
    have g := (Covers.edge e f).glue (h5 x y z a b e c d) e (by simp) (by simp)
    have E : ({e,f} : Pts) ∪ {a,b,e,c,d} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [scost,dist_self,dist_comm]; linarith))
  have hf : w ≠ f := by
    intro he; subst w
    have g := (Covers.edge e f).glue (h5 x y z a b f c d) f (by simp) (by simp)
    have E : ({e,f} : Pts) ∪ {a,b,f,c,d} = {a,b,c,d,e,f} := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [E] at g
    exact bad (g.mono (by simp only [scost,dist_self,dist_comm]; linarith))
  by_cases nwy : w = y
  · by_cases nxy : x = y
    · by_cases nyz : y = z
      · subst y; subst x; subst z
        apply no_four ha hb hc hd
        · intro g
          have h := (lm g w w w a b c d e f rfl).1
          simp only [scost,ccost,dist_self,dist_comm] at h ⊢
          linarith only [h]
        · intro g
          have h := (lm g w w w a c b d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
          simp only [scost,ccost,dist_self,dist_comm] at h ⊢
          linarith only [h]
        · intro g
          have h := (lm g w w w a d b c e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
          simp only [scost,ccost,dist_self,dist_comm] at h ⊢
          linarith only [h]
        · intro g
          have h := (lm g w w w b c a d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
          simp only [scost,ccost,dist_self,dist_comm] at h ⊢
          linarith only [h]
        · intro g
          have h := (lm g w w w b d a c e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
          simp only [scost,ccost,dist_self,dist_comm] at h ⊢
          linarith only [h]
        · intro g
          have h := (lm g w w w c d a b e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
          simp only [scost,ccost,dist_self,dist_comm] at h ⊢
          linarith only [h]
      subst y; subst x
      apply no_four ha hb he hf
      · intro g
        have h := (lm g w w z a b e f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w z a e b f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w z a f b e c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w z b e a f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w z b f a e c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w z e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
    by_cases nyz : y = z
    · subst y; subst z
      apply no_four hc hd he hf
      · intro g
        have h := (lm g w w x c d e f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x c e d f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x c f d e a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x d e c f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x d f c e a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g w w x e f c d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
    subst y
    apply no_four he hf (Ne.symm nxy) nyz
    · intro g
      have h := (lm g w x z e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x g w z a b e f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x w g z a b f e c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x g w z a b f e c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x w g z a b e f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm x g w z a b e f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
  by_cases nxy : x = y
  · by_cases nyz : y = z
    · subst y; subst z
      apply no_four ha hb hc hd
      · intro g
        have h := (lm g x x w a b c d e f rfl).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w a c b d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w a d b c e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w b c a d e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w b d a c e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
      · intro g
        have h := (lm g x x w c d a b e f (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
        simp only [scost,ccost,dist_self,dist_comm] at h ⊢
        linarith only [h]
    subst y
    apply no_four ha hb (Ne.symm nwy) nyz
    · intro g
      have h := (lm g x w z a b e f c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g x z e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w x g z e f b a c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g x z e f b a c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w x g z e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g x z e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
  by_cases nyz : y = z
  · subst z
    apply no_four hc hd (Ne.symm nwy) (Ne.symm nxy)
    · intro g
      have h := (lm g y w x c d e f a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g y x e f c d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w y g x e f d c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g y x e f d c a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w y g x e f c d a b (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).1
      simp only [scost,ccost,dist_self,dist_comm] at h ⊢
      linarith only [h]
    · intro g
      have h := (lm w g x y e f a b c d (by ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only)).2
      simp only [scost,dist_self,dist_comm] at h ⊢
      linarith only [h]
  apply bad
  apply reg
  · refine ⟨ha,hb,nxy,?_⟩
    intro g
    have h := (lm g y z w a b c d e f rfl).2
    simp only [scost,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨(Ne.symm nxy),nyz,(Ne.symm nwy),?_⟩
    intro g
    have h := (lm x g z w a b c d e f rfl).2
    simp only [scost,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨hc,hd,(Ne.symm nyz),?_⟩
    intro g
    have h := (lm x y g w a b c d e f rfl).2
    simp only [scost,dist_comm] at h ⊢
    linarith only [h]
  · refine ⟨he,hf,nwy,?_⟩
    intro g
    have h := (lm x y z g a b c d e f rfl).2
    simp only [scost,dist_comm] at h ⊢
    linarith only [h]

end
end Astra
namespace Astra
open Classical
noncomputable section
namespace FCase
set_option maxHeartbeats 4000000 in
theorem onAxes (ok : Done [0,1,2,3,4] r0) (B : Ax) (x y z a b c d e : Pt)
    (h24 : dist x y ≤ dist y z)
    (e0 : ray x a = (B.v - B.u))
    (e1 : ray x b = (-B.v))
    (e2 : ray x y = B.u)
    (e3 : ray y c = (B.u - B.v))
    (e4 : ray y z = B.v)
    (e5 : ray z d = (B.v - B.u))
    (e6 : ray z e = B.u)
    : Covers {a,b,c,d,e} (pent x y z a b c d e) := by
  let ts : List ℝ := [dist x a,dist x b,dist x y,dist y c,dist y z - dist x y,dist z d,dist z e]
  have ht : ∀ t ∈ ts, 0 ≤ t := by
    simp only [ts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,sub_nonneg.mpr h24,dist_nonneg,dist_nonneg, trivial⟩
  let X := combine B r0 ts
  have h := ok B X (realize B r0 ts ht) x
  have p0 : x + X.1 0 = a := by
    calc
      _ = x + dist x a • (B.v - B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e0]; abel
  have p1 : x + X.1 1 = b := by
    calc
      _ = x + dist x b • (-B.v) := by
        simp [X,ts,r0,combine,posR]

      _ = _ := by rw [matchStep e1]; abel
  have p2 : x + X.1 2 = c := by
    calc
      _ = x + dist x y • B.u + dist y c • (B.u - B.v) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e3]; abel
  have p3 : x + X.1 3 = d := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z d • (B.v - B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e5]; abel
  have p4 : x + X.1 4 = e := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z e • B.u := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e6]; abel
  have eX : X.2 = pent x y z a b c d e := by
    simp [X,ts,r0,combine,posR,pent,arm]
    simp only [dist_comm]
    ring
  rw [eX] at h
  simpa only [ends,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.insert_empty,p0,p1,p2,p3,p4] using h
end FCase

namespace SCase
set_option maxHeartbeats 4000000 in
theorem onAxes (ok : Done [0,1,2,3,4,5] r0) (B : Ax) (x y z w a b c d e f : Pt)
    (h03 : dist y x ≤ dist y z)
    (h36 : dist y z ≤ dist y w)
    (e0 : ray y x = B.u)
    (e1 : ray x a = B.v)
    (e2 : ray x b = (B.u - B.v))
    (e3 : ray y z = (B.v - B.u))
    (e4 : ray z c = (-B.u))
    (e5 : ray z d = B.v)
    (e6 : ray y w = (-B.v))
    (e7 : ray w e = (B.u - B.v))
    (e8 : ray w f = (-B.u))
    : Covers {a,b,c,d,e,f} (scost x y z w a b c d e f) := by
  let ts : List ℝ := [dist y x,dist x a,dist x b,dist y z - dist y x,dist z c,dist z d,dist y w - dist y z,dist w e,dist w f]
  have ht : ∀ t ∈ ts, 0 ≤ t := by
    simp only [ts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨dist_nonneg,dist_nonneg,dist_nonneg,sub_nonneg.mpr h03,dist_nonneg,dist_nonneg,sub_nonneg.mpr h36,dist_nonneg,dist_nonneg, trivial⟩
  let X := combine B r0 ts
  have h := ok B X (realize B r0 ts ht) y
  have p0 : y + X.1 0 = a := by
    calc
      _ = y + dist y x • B.u + dist x a • B.v := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e0,matchStep e1]; abel
  have p1 : y + X.1 1 = b := by
    calc
      _ = y + dist y x • B.u + dist x b • (B.u - B.v) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e0,matchStep e2]; abel
  have p2 : y + X.1 2 = c := by
    calc
      _ = y + dist y z • (B.v - B.u) + dist z c • (-B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e3,matchStep e4]; abel
  have p3 : y + X.1 3 = d := by
    calc
      _ = y + dist y z • (B.v - B.u) + dist z d • B.v := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e3,matchStep e5]; abel
  have p4 : y + X.1 4 = e := by
    calc
      _ = y + dist y w • (-B.v) + dist w e • (B.u - B.v) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e6,matchStep e7]; abel
  have p5 : y + X.1 5 = f := by
    calc
      _ = y + dist y w • (-B.v) + dist w f • (-B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e6,matchStep e8]; abel
  have eX : X.2 = scost x y z w a b c d e f := by
    simp [X,ts,r0,combine,posR,scost]
    simp only [dist_comm]
    ring
  rw [eX] at h
  simpa only [ends,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.insert_empty,p0,p1,p2,p3,p4,p5] using h
end SCase

namespace CCase
set_option maxHeartbeats 4000000 in
theorem onAxes (ok : Done [0,1,2,3,4,5] r0) (B : Ax) (x y z w a b c d e f : Pt)
    (h26 : dist x y ≤ dist z w)
    (e0 : ray x a = (B.v - B.u))
    (e1 : ray x b = (-B.v))
    (e2 : ray x y = B.u)
    (e3 : ray y c = (B.u - B.v))
    (e4 : ray y z = B.v)
    (e5 : ray z d = B.u)
    (e6 : ray z w = (B.v - B.u))
    (e7 : ray w e = (-B.u))
    (e8 : ray w f = B.v)
    : Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f) := by
  let ts : List ℝ := [dist x a,dist x b,dist x y,dist y c,dist y z,dist z d,dist z w - dist x y,dist w e,dist w f]
  have ht : ∀ t ∈ ts, 0 ≤ t := by
    simp only [ts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,sub_nonneg.mpr h26,dist_nonneg,dist_nonneg, trivial⟩
  let X := combine B r0 ts
  have h := ok B X (realize B r0 ts ht) x
  have p0 : x + X.1 0 = a := by
    calc
      _ = x + dist x a • (B.v - B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e0]; abel
  have p1 : x + X.1 1 = b := by
    calc
      _ = x + dist x b • (-B.v) := by
        simp [X,ts,r0,combine,posR]

      _ = _ := by rw [matchStep e1]; abel
  have p2 : x + X.1 2 = c := by
    calc
      _ = x + dist x y • B.u + dist y c • (B.u - B.v) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e3]; abel
  have p3 : x + X.1 3 = d := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z d • B.u := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e5]; abel
  have p4 : x + X.1 4 = e := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z w • (B.v - B.u) + dist w e • (-B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e6,matchStep e7]; abel
  have p5 : x + X.1 5 = f := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z w • (B.v - B.u) + dist w f • B.v := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e6,matchStep e8]; abel
  have eX : X.2 = ccost x y z w a b c d e f := by
    simp [X,ts,r0,combine,posR,ccost]

    ring
  rw [eX] at h
  simpa only [ends,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.insert_empty,p0,p1,p2,p3,p4,p5] using h
end CCase

namespace ZCase
set_option maxHeartbeats 4000000 in
theorem onAxes (ok : Done [0,1,2,3,4,5] r0) (B : Ax) (x y z w a b c d e f : Pt)
    (h26 : dist x y ≤ dist z w)
    (e0 : ray x a = (B.v - B.u))
    (e1 : ray x b = (-B.v))
    (e2 : ray x y = B.u)
    (e3 : ray y c = (B.u - B.v))
    (e4 : ray y z = B.v)
    (e5 : ray z d = (B.v - B.u))
    (e6 : ray z w = B.u)
    (e7 : ray w e = B.v)
    (e8 : ray w f = (B.u - B.v))
    : Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f) := by
  let ts : List ℝ := [dist x a,dist x b,dist x y,dist y c,dist y z,dist z d,dist z w - dist x y,dist w e,dist w f]
  have ht : ∀ t ∈ ts, 0 ≤ t := by
    simp only [ts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,dist_nonneg,sub_nonneg.mpr h26,dist_nonneg,dist_nonneg, trivial⟩
  let X := combine B r0 ts
  have h := ok B X (realize B r0 ts ht) x
  have p0 : x + X.1 0 = a := by
    calc
      _ = x + dist x a • (B.v - B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e0]; abel
  have p1 : x + X.1 1 = b := by
    calc
      _ = x + dist x b • (-B.v) := by
        simp [X,ts,r0,combine,posR]

      _ = _ := by rw [matchStep e1]; abel
  have p2 : x + X.1 2 = c := by
    calc
      _ = x + dist x y • B.u + dist y c • (B.u - B.v) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e3]; abel
  have p3 : x + X.1 3 = d := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z d • (B.v - B.u) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e5]; abel
  have p4 : x + X.1 4 = e := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z w • B.u + dist w e • B.v := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e6,matchStep e7]; abel
  have p5 : x + X.1 5 = f := by
    calc
      _ = x + dist x y • B.u + dist y z • B.v + dist z w • B.u + dist w f • (B.u - B.v) := by
        simp [X,ts,r0,combine,posR]
        module
      _ = _ := by rw [matchStep e2,matchStep e4,matchStep e6,matchStep e8]; abel
  have eX : X.2 = ccost x y z w a b c d e f := by
    simp [X,ts,r0,combine,posR,ccost]

    ring
  rw [eX] at h
  simpa only [ends,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.insert_empty,p0,p1,p2,p3,p4,p5] using h
end ZCase
end
end Astra
namespace Astra
open Classical
noncomputable section
theorem sortedP (ok : Done [0,1,2,3,4] FCase.r0) {x y z a b c d e : Pt}
    (i : Joint x a b y) (j : Joint y x c z) (m : Joint z d e y)
    (h : dist x y ≤ dist y z) :
    Covers {a,b,c,d,e} (pent x y z a b c d e) := by
  obtain ⟨B,hx,hz,hc⟩ := j.chainAxis
  obtain ⟨a',b',ea,eb,eab,dab⟩ := i.choose (B.v-B.u) (-B.v) B.diff (by rw [norm_neg,B.hv])
    (by rw [hx]; abel)
  obtain ⟨d',e',ed,ee,ede,dde⟩ := m.choose (B.v-B.u) B.u B.diff B.hu
    (by rw [flip_ray y z,hz]; abel)
  have eq : ({a,b,c,d,e} : Pts) = {a',b',c,d',e'} := by
    simpa only [Finset.insert_union,Finset.singleton_union] using
      congrArg₂ (fun A D : Pts => A ∪ insert c D) eab ede
  rw [eq]
  exact (FCase.onAxes ok B x y z a' b' c d' e' h ea eb hx hc hz ed ee).mono
    (by unfold pent arm; linarith only [dab,dde])

theorem regP (ok : Done [0,1,2,3,4] FCase.r0) : Regular5 := by
  intro x y z a b c d e i j m
  rcases le_total (dist x y) (dist y z) with h|h
  · exact sortedP ok i j m h
  rw [dist_comm x y,dist_comm y z] at h
  have E : ({a,b,c,d,e} : Pts) = {d,e,c,a,b} := by
    ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
  rw [E]
  exact (sortedP ok m j.flip.swap.flip i h).mono (by unfold pent; linarith)

theorem sortedC (oc : Done [0,1,2,3,4,5] CCase.r0) (oz : Done [0,1,2,3,4,5] ZCase.r0) {x y z w a b c d e f : Pt}
    (i : Joint x a b y) (j : Joint y x c z) (m : Joint z d w y) (n : Joint w e f z)
    (h : dist x y ≤ dist z w) :
    Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f) := by
  obtain ⟨B,hx,hz,hc⟩ := j.chainAxis
  obtain ⟨a',b',ea,eb,eab,dab⟩ := i.choose (B.v-B.u) (-B.v) B.diff (by rw [norm_neg,B.hv])
    (by rw [hx]; abel)
  have step (e' f' : Pt) (eef : ({e,f} : Pts) = {e',f'})
      (def' : dist w e + dist w f = dist w e' + dist w f')
      (H : Covers {a',b',c,d,e',f'} (ccost x y z w a' b' c d e' f')) :
      Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f) := by
    have eq : ({a,b,c,d,e,f} : Pts) = {a',b',c,d,e',f'} := by
      simpa only [Finset.insert_union,Finset.singleton_union] using
        congrArg₂ (fun A D : Pts => A ∪ insert c (insert d D)) eab eef
    rw [eq]
    exact H.mono (by unfold ccost; linarith only [dab,def'])
  rcases m.align B.u (B.v-B.u) B.hu B.diff (by rw [flip_ray y z,hz]; abel)
    with ⟨hd,hw⟩ | ⟨hd,hw⟩
  · obtain ⟨e',f',ee,ef,eef,def'⟩ := n.choose (-B.u) B.v (by rw [norm_neg,B.hu]) B.hv
      (by rw [flip_ray z w,hw]; abel)
    exact step _ _ eef def' (CCase.onAxes oc B x y z w a' b' c d e' f' h ea eb hx hc hz hd hw ee ef)
  · obtain ⟨e',f',ee,ef,eef,def'⟩ := n.choose B.v (B.u-B.v) B.hv B.revDiff
      (by rw [flip_ray z w,hw]; abel)
    exact step _ _ eef def' (ZCase.onAxes oz B x y z w a' b' c d e' f' h ea eb hx hc hz hd hw ee ef)

theorem regC (oc : Done [0,1,2,3,4,5] CCase.r0) (oz : Done [0,1,2,3,4,5] ZCase.r0) : RegularC := by
  intro x y z w a b c d e f i j m n
  rcases le_total (dist x y) (dist z w) with h|h
  · exact sortedC oc oz i j m n h
  rw [dist_comm x y,dist_comm z w] at h
  have E : ({a,b,c,d,e,f} : Pts) = {e,f,d,c,a,b} := by
    ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
  rw [E]
  exact (sortedC oc oz n m.swap j.swap i h).mono (by unfold ccost; simp only [dist_comm]; linarith)

theorem sortedS (ok : Done [0,1,2,3,4,5] SCase.r0) {x y z w a b c d e f : Pt}
    (i : Joint x a b y) (j : Joint y x z w) (m : Joint z c d y) (n : Joint w e f y)
    (h : dist y x ≤ dist y z) (g : dist y z ≤ dist y w) :
    Covers {a,b,c,d,e,f} (scost x y z w a b c d e f) := by
  obtain ⟨B,hx,hz,hw⟩ := j.starAxis
  obtain ⟨a',b',ea,eb,eab,dab⟩ := i.choose B.v (B.u-B.v) B.hv B.revDiff
    (by rw [flip_ray y x,hx]; abel)
  obtain ⟨c',d',ec,ed,ecd,dcd⟩ := m.choose (-B.u) B.v (by rw [norm_neg,B.hu]) B.hv
    (by rw [flip_ray y z,hz]; abel)
  obtain ⟨e',f',ee,ef,eef,def'⟩ := n.choose (B.u-B.v) (-B.u) B.revDiff (by rw [norm_neg,B.hu])
    (by rw [flip_ray y w,hw]; abel)
  have eq : ({a,b,c,d,e,f} : Pts) = {a',b',c',d',e',f'} := by
    have r := congrArg₂ (fun A D : Pts => A ∪ (D ∪ {e,f})) eab ecd
    rw [eef] at r
    rw [eef]
    simpa only [Finset.insert_union,Finset.singleton_union] using r
  rw [eq]
  exact (SCase.onAxes ok B x y z w a' b' c' d' e' f' h g hx ea eb hz ec ed hw ee ef).mono
    (by unfold scost; linarith only [dab,dcd,def'])

theorem regS (ok : Done [0,1,2,3,4,5] SCase.r0) : RegularS := by
  intro x y z w a b c d e f i j m n
  rcases le_total (dist y x) (dist y z) with u|u
  · rcases le_total (dist y z) (dist y w) with v|v
    · exact sortedS ok i j m n u v
    rcases le_total (dist y x) (dist y w) with r|r
    · have E : ({a,b,c,d,e,f} : Pts) = {a,b,e,f,c,d} := by
        ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
      rw [E]
      exact (sortedS ok i j.flip n m r v).mono (by unfold scost; linarith)
    · have E : ({a,b,c,d,e,f} : Pts) = {e,f,a,b,c,d} := by
        ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
      rw [E]
      exact (sortedS ok n j.flip.swap i m r u).mono (by unfold scost; linarith)
  rcases le_total (dist y x) (dist y w) with v|v
  · have E : ({a,b,c,d,e,f} : Pts) = {c,d,a,b,e,f} := by
      ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
    rw [E]
    exact (sortedS ok m j.swap i n u v).mono (by unfold scost; linarith)
  rcases le_total (dist y z) (dist y w) with r|r
  · have E : ({a,b,c,d,e,f} : Pts) = {c,d,e,f,a,b} := by
      ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
    rw [E]
    exact (sortedS ok m j.swap.flip n i r v).mono (by unfold scost; linarith)
  · have E : ({a,b,c,d,e,f} : Pts) = {e,f,c,d,a,b} := by
      ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; grind only
    rw [E]
    exact (sortedS ok n j.swap.flip.swap m i r u).mono (by unfold scost; linarith)
end
end Astra
namespace Astra
open Classical
noncomputable section

theorem five (r : Regular5) : Five := by
  intro x y z a b c d e
  obtain ⟨X,Y,Z,A,B,C,D,E,he,hm⟩ := minimize5 a b c d e
  rw [he]
  exact (finishP r X Y Z A B C D E hm).mono
    ((hm x y z a b c d e he.symm).trans (by unfold pent arm; rw [dist_comm z y]; exact le_of_eq (by ring)))

theorem six (r : RegularC) (s : RegularS) (h : Five) : Chain ∧ Snow := by
  have both (x y z w a b c d e f : Pt) :
      Covers {a,b,c,d,e,f} (ccost x y z w a b c d e f) ∧
      Covers {a,b,c,d,e,f} (scost x y z w a b c d e f) := by
    obtain ⟨L,⟨X,Y,Z,W,A,B,C,D,E,F,he,q⟩,hm⟩ := minimize6 a b c d e f
    obtain ⟨hl,hr⟩ := hm x y z w a b c d e f rfl
    have hc : Covers {a,b,c,d,e,f} L := by
      rw [he] at hm ⊢
      rcases q with rfl|rfl
      · exact finishC r h X Y Z W A B C D E F hm
      · exact finishS s h X Y Z W A B C D E F hm
    exact ⟨hc.mono hl,hc.mono hr⟩
  exact ⟨fun x y z w a b c d e f => (both x y z w a b c d e f).1,
    fun x y z w a b c d e f => (both x y z w a b c d e f).2⟩

end
end Astra
open Astra in
theorem OMA.solution : OMA.R_mo_144081_R1.H1 := by
  have h5 := five (regP FCase.p0)
  obtain ⟨hc,hs⟩ := six (regC CCase.p0 ZCase.p0) (regS SCase.p0) h5
  exact reduction h5 hc hs

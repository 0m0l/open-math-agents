import OMAStatements.S_mostar_index_odd_value_infinitely_often

namespace MostarOddProof

open OMA.S_mostar_index_odd_value_infinitely_often

section General

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

-- Mapping a walk cannot increase the infimum of the walk lengths.
lemma map_bound (f : G →g H) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  rw [SimpleGraph.edist_eq_sInf (G := G)]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [← SimpleGraph.Walk.length_map f p]
  exact SimpleGraph.edist_le (p.map f)

lemma iso_dist (e : G ≃g H) (x y : V) :
    H.dist (e x) (e y) = G.dist x y := by
  have h₁ : H.edist (e x) (e y) ≤ G.edist x y := map_bound e.toHom x y
  have h₂ : G.edist (e.symm (e x)) (e.symm (e y)) ≤ H.edist (e x) (e y) :=
    map_bound e.symm.toHom (e x) (e y)
  rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply] at h₂
  exact congrArg ENat.toNat (le_antisymm h₁ h₂)

lemma dist_two {x y z : V} (hne : x ≠ y) (hno : ¬ G.Adj x y)
    (h₁ : G.Adj x z) (h₂ : G.Adj z y) : G.dist x y = 2 := by
  have he : G.edist x y = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨hne, hno, z, h₁, h₂.symm⟩
  rw [SimpleGraph.dist, he, ENat.toNat_ofNat]

lemma dist_three {x y a b : V} (hne : x ≠ y) (hno : ¬ G.Adj x y)
    (hcommon : ∀ z : V, G.Adj x z → G.Adj y z → False)
    (h₁ : G.Adj x a) (h₂ : G.Adj a b) (h₃ : G.Adj b y) :
    G.dist x y = 3 := by
  let p : G.Walk x y := .cons h₁ (.cons h₂ (.cons h₃ .nil))
  have hu : G.dist x y ≤ 3 := SimpleGraph.dist_le p
  have hl := p.reachable.one_lt_dist_of_ne_of_not_adj hne hno
  have hne₂ : G.dist x y ≠ 2 := by
    intro hd
    have he : G.edist x y = 2 := by
      simpa only [hd, Nat.cast_ofNat] using p.reachable.coe_dist_eq_edist.symm
    obtain ⟨z, hz⟩ := (SimpleGraph.edist_eq_two_iff.mp he).2.2
    exact hcommon z hz.1 hz.2
  omega

variable [Fintype V] [Fintype W]

noncomputable def transmission (G : SimpleGraph V) (x : V) : ℕ :=
  ∑ w : V, G.dist w x

lemma count_sum (G : SimpleGraph V) (x y : V) :
    (closerCount G x y : ℤ) =
      ∑ w : V, if G.dist w x < G.dist w y then (1 : ℤ) else 0 := by
  unfold closerCount
  rw [Finset.natCast_card_filter]

-- An edge changes each distance by at most one. Ties cancel on both sides.
lemma imbalance_eq (hc : G.Connected) {x y : V} (h : G.Adj x y) :
    edgeImbalance G x y =
      Int.natAbs ((transmission G y : ℤ) - (transmission G x : ℤ)) := by
  have ht : (transmission G y : ℤ) - (transmission G x : ℤ) =
      (closerCount G x y : ℤ) - (closerCount G y x : ℤ) := by
    unfold transmission
    rw [Nat.cast_sum, Nat.cast_sum, count_sum, count_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro w _
    have h₁ := hc.dist_triangle (u := w) (v := x) (w := y)
    have h₂ := hc.dist_triangle (u := w) (v := y) (w := x)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h₁
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.symm] at h₂
    split_ifs <;> omega
  unfold edgeImbalance
  rw [ht]

noncomputable def cost (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨edgeImbalance G, fun x y => by
    unfold edgeImbalance
    rw [← neg_sub (closerCount G y x : ℤ) (closerCount G x y : ℤ), Int.natAbs_neg]⟩

lemma iso_count (e : G ≃g H) (x y : V) :
    (closerCount G x y : ℤ) = (closerCount H (e x) (e y) : ℤ) := by
  rw [count_sum, count_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ ?_
  intro w
  change (if G.dist w x < G.dist w y then (1 : ℤ) else 0) =
    (if H.dist (e w) (e x) < H.dist (e w) (e y) then (1 : ℤ) else 0)
  rw [iso_dist e, iso_dist e]

lemma iso_cost (e : G ≃g H) (z : Sym2 V) :
    cost G z = cost H (z.map e) := by
  induction z using Sym2.inductionOn with
  | hf x y =>
    change edgeImbalance G x y = edgeImbalance H (e x) (e y)
    unfold edgeImbalance
    rw [iso_count e, iso_count e]

lemma iso_index (e : G ≃g H) : mostarIndex G = mostarIndex H := by
  classical
  change (∑ z ∈ G.edgeSet.toFinset, cost G z) = ∑ z ∈ H.edgeSet.toFinset, cost H z
  rw [← Finset.sum_set_coe, ← Finset.sum_set_coe]
  refine Fintype.sum_equiv (SimpleGraph.Iso.mapEdgeSet e) _ _ ?_
  intro z
  exact iso_cost e z.val

-- It suffices to sum over an injectively listed set of edges containing the support.
lemma index_on {A : Type*} [Fintype A] (G : SimpleGraph V) (f : A → Sym2 V)
    (hinj : Function.Injective f) (he : ∀ a : A, f a ∈ G.edgeSet)
    (hz : ∀ x y : V, G.Adj x y → (∀ a : A, f a ≠ s(x, y)) → edgeImbalance G x y = 0) :
    mostarIndex G = ∑ a : A, cost G (f a) := by
  classical
  let s₀ := Finset.univ.image f
  have hsub : s₀ ⊆ G.edgeFinset := by
    intro z h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact SimpleGraph.mem_edgeFinset.mpr (he a)
  change (∑ z ∈ G.edgeFinset, cost G z) = _
  calc
    _ = ∑ z ∈ s₀, cost G z := by
      symm
      apply Finset.sum_subset hsub
      intro z
      induction z using Sym2.inductionOn with
      | hf x y =>
        intro hm hn
        have ha : G.Adj x y := SimpleGraph.mem_edgeFinset.mp hm
        exact hz x y ha fun a h => hn (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
    _ = _ := Finset.sum_image hinj.injOn

end General

-- Coordinate q,r represents 9q+r. The second coordinate is the residue modulo nine.
def width (m : ℕ) : Bool → ℕ
  | false => m
  | true => m + 1

abbrev Outer (m : ℕ) (b : Bool) := Fin (width m b) × Fin 9
abbrev Block (m : ℕ) (b : Bool) := Fin 9 ⊕ Outer m b
abbrev Vert (m : ℕ) := Σ b : Bool, Block m b

def hub (m : ℕ) (b : Bool) (j : Fin 9) : Vert m := ⟨b, .inl j⟩
def rim (m : ℕ) (b : Bool) (i : Outer m b) : Vert m := ⟨b, .inr i⟩

abbrev hit (j r : Fin 9) : Prop :=
  j - r = 0 ∨ j - r = 1 ∨ j - r = 2 ∨ j - r = 4

lemma hit_self (r : Fin 9) : hit r r := Or.inl (sub_self r)

-- The difference basis property in the form needed to construct common neighbors.
set_option maxHeartbeats 800000 in
lemma overlap : ∀ r s : Fin 9, ∃ j : Fin 9, hit j r ∧ hit j s := by decide

def near {n : ℕ} (R : ℕ) (i k : Fin n) : Prop :=
  i ≠ k ∧ ((i - k).val ≤ R ∨ (k - i).val ≤ R)

def joins (m : ℕ) : Vert m → Vert m → Prop
  | ⟨b, .inl j⟩, ⟨c, .inl k⟩ => (b = c ∧ j ≠ k) ∨ (b ≠ c ∧ j = k)
  | ⟨b, .inl j⟩, ⟨c, .inr i⟩ => b = c ∧ hit j i.2
  | ⟨b, .inr i⟩, ⟨c, .inl j⟩ => b = c ∧ hit j i.2
  | ⟨b, .inr i⟩, ⟨c, .inr k⟩ =>
      ∃ h : b = c, near (4 * m + 7)
        (finProdFinEquiv (cast (congrArg (Outer m) h) i)) (finProdFinEquiv k)

def graph (m : ℕ) : SimpleGraph (Vert m) where
  Adj := joins m
  symm.symm := by
    rintro ⟨b, j | i⟩ ⟨c, k | l⟩ <;> dsimp only [joins]
    · rintro (⟨h, d⟩ | ⟨h, d⟩)
      · exact Or.inl ⟨h.symm, d.symm⟩
      · exact Or.inr ⟨h.symm, d.symm⟩
    · exact fun h => ⟨h.1.symm, h.2⟩
    · exact fun h => ⟨h.1.symm, h.2⟩
    · rintro ⟨h, ha⟩
      subst c
      exact ⟨rfl, ha.1.symm, ha.2.symm⟩
  loopless.irrefl := by
    rintro ⟨b, j | i⟩ <;> dsimp only [joins]
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h rfl
    · rintro ⟨_, h⟩
      exact h.1 rfl

section Structure

variable {m : ℕ} {b c : Bool} {j k : Fin 9}

lemma adj_hh : (graph m).Adj (hub m b j) (hub m c k) ↔
    (b = c ∧ j ≠ k) ∨ (b ≠ c ∧ j = k) := Iff.rfl

lemma adj_hr {i : Outer m c} :
    (graph m).Adj (hub m b j) (rim m c i) ↔ b = c ∧ hit j i.2 := Iff.rfl

lemma adj_rr {i k : Outer m b} :
    (graph m).Adj (rim m b i) (rim m b k) ↔
      near (4 * m + 7) (finProdFinEquiv i) (finProdFinEquiv k) := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · exact fun h => ⟨rfl, h⟩

lemma hub_inj (m : ℕ) (b : Bool) : Function.Injective (hub m b) := by
  intro j k h
  have hs : (Sum.inl j : Block m b) = Sum.inl k :=
    @sigma_mk_injective Bool (Block m) b _ _ h
  exact Sum.inl.inj hs

lemma hub_ne_rim {i : Outer m c} : hub m b j ≠ rim m c i := by
  intro h
  have hb : b = c := congrArg Sigma.fst h
  subst c
  have hs : (Sum.inl j : Block m b) = Sum.inr i :=
    @sigma_mk_injective Bool (Block m) b _ _ h
  cases hs

lemma clique (m : ℕ) (b : Bool) (h : j ≠ k) :
    (graph m).Adj (hub m b j) (hub m b k) :=
  adj_hh.mpr (Or.inl ⟨rfl, h⟩)

lemma bridge (m : ℕ) (h : b ≠ c) (j : Fin 9) :
    (graph m).Adj (hub m b j) (hub m c j) :=
  adj_hh.mpr (Or.inr ⟨h, rfl⟩)

lemma spoke (m : ℕ) (b : Bool) (i : Outer m b) (h : hit j i.2) :
    (graph m).Adj (hub m b j) (rim m b i) := adj_hr.mpr ⟨rfl, h⟩

lemma rim_side {i : Outer m b} {z : Vert m}
    (h : (graph m).Adj (rim m b i) z) : b = z.1 := by
  rcases z with ⟨c, k | l⟩
  · exact (adj_hr.mp h.symm).1.symm
  · obtain ⟨he, _⟩ := h
    exact he

lemma across {z : Vert m} (h : b ≠ c) (hs : c = z.1)
    (ha : (graph m).Adj (hub m b j) z) : z = hub m c j := by
  rcases z with ⟨d, k | i⟩
  · change c = d at hs
    subst d
    have e : j = k := ((adj_hh.mp ha).resolve_left (fun p => h p.1)).2
    subst k
    rfl
  · exact (h ((adj_hr.mp ha).1.trans hs.symm)).elim

lemma connected (m : ℕ) : (graph m).Connected := by
  have reach (b : Bool) (j : Fin 9) : (graph m).Reachable (hub m false 0) (hub m b j) := by
    have hz : (graph m).Reachable (hub m false 0) (hub m b 0) := by
      cases b
      · exact SimpleGraph.Reachable.rfl
      · exact (bridge m (show false ≠ true by decide) 0).reachable
    by_cases h : (0 : Fin 9) = j
    · subst j
      exact hz
    · exact hz.trans (clique m b h).reachable
  refine (SimpleGraph.connected_iff_exists_forall_reachable (graph m)).mpr ⟨hub m false 0, ?_⟩
  rintro ⟨b, j | i⟩
  · exact reach b j
  · exact (reach b i.2).trans (spoke m b i (hit_self i.2)).reachable

end Structure

-- The distance within a rim uses the two oriented differences in the finite group.
def ringDist {n : ℕ} (R : ℕ) (x y : Fin n) : ℕ :=
  if x = y then 0 else if (x - y).val ≤ R ∨ (y - x).val ≤ R then 1 else 2

section Distances

variable (m : ℕ) {b c : Bool}

lemma hh_same (b : Bool) (j k : Fin 9) :
    (graph m).dist (hub m b j) (hub m b k) = if j = k then 0 else 1 := by
  by_cases h : j = k
  · rw [if_pos h, h, SimpleGraph.dist_self]
  · rw [if_neg h]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (clique m b h)

lemma hh_other (h : b ≠ c) (j k : Fin 9) :
    (graph m).dist (hub m b j) (hub m c k) = if j = k then 1 else 2 := by
  by_cases e : j = k
  · rw [if_pos e, e]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (bridge m h k)
  · rw [if_neg e]
    refine dist_two (fun p => h (congrArg Sigma.fst p)) ?_ (clique m b e) (bridge m h k)
    intro ha
    exact (adj_hh.mp ha).elim (fun p => h p.1) (fun p => e p.2)

lemma hr_same (b : Bool) (j : Fin 9) (i : Outer m b) :
    (graph m).dist (hub m b j) (rim m b i) = if hit j i.2 then 1 else 2 := by
  by_cases e : hit j i.2
  · rw [if_pos e]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (spoke m b i e)
  · rw [if_neg e]
    have hn : j ≠ i.2 := fun p => e (Or.inl (sub_eq_zero.mpr p))
    exact dist_two hub_ne_rim (fun ha => e (adj_hr.mp ha).2)
      (clique m b hn) (spoke m b i (hit_self i.2))

lemma hr_other (h : b ≠ c) (j : Fin 9) (i : Outer m c) :
    (graph m).dist (hub m b j) (rim m c i) = if hit j i.2 then 2 else 3 := by
  have hno : ¬ (graph m).Adj (hub m b j) (rim m c i) := fun ha => h (adj_hr.mp ha).1
  by_cases e : hit j i.2
  · rw [if_pos e]
    exact dist_two hub_ne_rim hno (bridge m h j) (spoke m c i e)
  · rw [if_neg e]
    have hn : j ≠ i.2 := fun p => e (Or.inl (sub_eq_zero.mpr p))
    refine dist_three hub_ne_rim hno ?_ (clique m b hn) (bridge m h i.2)
      (spoke m c i (hit_self i.2))
    intro z h₁ h₂
    have hz := across h (rim_side h₂) h₁
    rw [hz] at h₂
    exact e (adj_hr.mp h₂.symm).2

lemma rr_same (b : Bool) (i k : Outer m b) :
    (graph m).dist (rim m b i) (rim m b k) =
      ringDist (4 * m + 7) (finProdFinEquiv i) (finProdFinEquiv k) := by
  unfold ringDist
  by_cases e : finProdFinEquiv i = finProdFinEquiv k
  · have he : i = k := finProdFinEquiv.injective e
    rw [if_pos e, he, SimpleGraph.dist_self]
  rw [if_neg e]
  split
  next h => exact SimpleGraph.dist_eq_one_iff_adj.mpr (adj_rr.mpr ⟨e, h⟩)
  next h =>
    obtain ⟨j, h₁, h₂⟩ := overlap i.2 k.2
    refine dist_two ?_ (fun ha => h (adj_rr.mp ha).2)
      (spoke m b i h₁).symm (spoke m b k h₂)
    intro he
    have hs : (Sum.inr i : Block m b) = Sum.inr k :=
      @sigma_mk_injective Bool (Block m) b _ _ he
    exact e (congrArg finProdFinEquiv (Sum.inr.inj hs))

lemma rr_other (h : b ≠ c) (i : Outer m b) (k : Outer m c) :
    (graph m).dist (rim m b i) (rim m c k) = 3 := by
  obtain ⟨j, h₁, h₂⟩ := overlap i.2 k.2
  refine dist_three (fun p => h (congrArg Sigma.fst p)) (fun ha => h (rim_side ha))
    ?_ (spoke m b i h₁).symm (bridge m h j) (spoke m c k h₂)
  intro z a d
  exact h ((rim_side a).trans (rim_side d).symm)

end Distances

-- Count each directed interval including its zero step.
def arc {n : ℕ} (R : ℕ) (x : Fin n) : ℕ := if x.val ≤ R then 1 else 0

lemma arc_sum {n R : ℕ} (hr : R < n) : (∑ x : Fin n, arc R x) = R + 1 := by
  let a : Fin n := ⟨R, hr⟩
  have hs : (Finset.univ.filter fun x : Fin n => x.val ≤ R) = Finset.Iic a := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  unfold arc
  rw [Finset.sum_boole, Nat.cast_id, hs]
  exact Fin.card_Iic a

lemma ring_point {n R : ℕ} [NeZero n] (hr : 2 * R < n) (x y : Fin n) :
    ringDist R x y + (arc R (x - y) + arc R (y - x)) = 2 := by
  by_cases e : x = y
  · subst y
    simp [ringDist, arc]
  have hdis : ¬ ((x - y).val ≤ R ∧ (y - x).val ≤ R) := by
    rintro ⟨h₁, h₂⟩
    have hl : (x - y).val + (y - x).val < n := by omega
    have he := Fin.val_add_eq_of_add_lt hl
    rw [sub_add_sub_cancel, sub_self, Fin.val_zero] at he
    have hz : x - y = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact e (sub_eq_zero.mp hz)
  unfold ringDist arc
  rw [if_neg e]
  split_ifs <;> omega

lemma ring_sum {n R : ℕ} (hr : 2 * R < n) (x : Fin n) :
    (∑ y : Fin n, ringDist R x y) + ((R + 1) + (R + 1)) = n * 2 := by
  have : NeZero n := ⟨by omega⟩
  have ha : (∑ y : Fin n, arc R y) = R + 1 := arc_sum (by omega)
  have hl : (∑ y : Fin n, arc R (x - y)) = R + 1 :=
    ((Equiv.subLeft x).sum_comp (arc R)).trans ha
  have hu : (∑ y : Fin n, arc R (y - x)) = R + 1 :=
    ((Equiv.subRight x).sum_comp (arc R)).trans ha
  calc
    _ = (∑ y : Fin n, ringDist R x y) +
          ((∑ y : Fin n, arc R (x - y)) + ∑ y : Fin n, arc R (y - x)) := by rw [hl, hu]
    _ = ∑ _y : Fin n, (2 : ℕ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => ring_point hr x y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

lemma rim_sum {m : ℕ} (hm : 15 ≤ m) (b : Bool) (i : Outer m b) :
    (∑ k : Outer m b, (graph m).dist (rim m b i) (rim m b k)) +
      ((4 * m + 7 + 1) + (4 * m + 7 + 1)) = width m b * 9 * 2 := by
  have hr : 2 * (4 * m + 7) < width m b * 9 := by
    cases b <;> simp only [width] <;> omega
  have hs : (∑ k : Outer m b, (graph m).dist (rim m b i) (rim m b k)) =
      ∑ y : Fin (width m b * 9), ringDist (4 * m + 7) (finProdFinEquiv i) y := by
    refine Fintype.sum_equiv finProdFinEquiv _ _ ?_
    intro k
    exact rr_same m b i k
  rw [hs]
  exact ring_sum hr (finProdFinEquiv i)

-- The following finite sums range only over the nine possible residues.
lemma clique_sum : ∀ k : Fin 9,
    (∑ j : Fin 9, if j = k then (0 : ℕ) else 1) = 8 := by decide

lemma opposite_clique_sum : ∀ k : Fin 9,
    (∑ j : Fin 9, if j = k then (1 : ℕ) else 2) = 17 := by decide

lemma residue_sum : ∀ j : Fin 9,
    (∑ r : Fin 9, if hit j r then (1 : ℕ) else 2) = 14 := by decide

lemma opposite_residue_sum : ∀ j : Fin 9,
    (∑ r : Fin 9, if hit j r then (2 : ℕ) else 3) = 23 := by decide

lemma label_sum : ∀ r : Fin 9,
    (∑ j : Fin 9, if hit j r then (1 : ℕ) else 2) = 14 := by decide

lemma opposite_label_sum : ∀ r : Fin 9,
    (∑ j : Fin 9, if hit j r then (2 : ℕ) else 3) = 23 := by decide

-- Each residue occurs once for every value of the first coordinate.
lemma fiber_sum (t : ℕ) (f : Fin 9 → ℕ) :
    (∑ i : Fin t × Fin 9, f i.2) = t * ∑ r : Fin 9, f r := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

lemma blocks (m : ℕ) (b : Bool) (f : Vert m → ℕ) :
    (∑ v : Vert m, f v) =
      ((∑ j : Fin 9, f (hub m b j)) + ∑ i : Outer m b, f (rim m b i)) +
      ((∑ j : Fin 9, f (hub m (!b) j)) + ∑ i : Outer m (!b), f (rim m (!b) i)) := by
  rw [Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases b
  · exact Nat.add_comm _ _
  · rfl

lemma split_transmission (m : ℕ) (b : Bool) (x : Vert m) :
    transmission (graph m) x =
      ((∑ j : Fin 9, (graph m).dist (hub m b j) x) +
        ∑ i : Outer m b, (graph m).dist x (rim m b i)) +
      ((∑ j : Fin 9, (graph m).dist (hub m (!b) j) x) +
        ∑ i : Outer m (!b), (graph m).dist x (rim m (!b) i)) := by
  have h (c : Bool) (i : Outer m c) :
      (graph m).dist (rim m c i) x = (graph m).dist x (rim m c i) := SimpleGraph.dist_comm
  unfold transmission
  rw [blocks m b]
  simp only [h]

def sideValue (m : ℕ) (b : Bool) := 25 + 14 * width m b + 23 * width m (!b)

lemma hub_value (m : ℕ) (b : Bool) (j : Fin 9) :
    transmission (graph m) (hub m b j) = sideValue m b := by
  have h : b ≠ (!b) := by cases b <;> decide
  rw [split_transmission m b]
  simp only [hh_same, hh_other m h.symm, hr_same, hr_other m h,
    clique_sum, opposite_clique_sum]
  rw [fiber_sum (width m b) (fun r => if hit j r then 1 else 2),
    fiber_sum (width m (!b)) (fun r => if hit j r then 2 else 3),
    residue_sum, opposite_residue_sum]
  unfold sideValue
  omega

lemma rim_value {m : ℕ} (hm : 15 ≤ m) (b : Bool) (i : Outer m b) :
    transmission (graph m) (rim m b i) = sideValue m b := by
  have h : b ≠ (!b) := by cases b <;> decide
  have hw : width m b + width m (!b) = 2 * m + 1 := by
    cases b <;> simp [width] <;> omega
  have hs := rim_sum hm b i
  rw [split_transmission m b]
  simp only [hr_same, hr_other m h.symm, rr_other m h, label_sum, opposite_label_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.nsmul_eq_mul]
  unfold sideValue
  omega

lemma vertex_value {m : ℕ} (hm : 15 ≤ m) (x : Vert m) :
    transmission (graph m) x = sideValue m x.1 := by
  rcases x with ⟨b, j | i⟩
  · exact hub_value m b j
  · exact rim_value hm b i

lemma side_zero (m : ℕ) : sideValue m false = 37 * m + 48 := by
  simp [sideValue, width]
  omega

lemma side_one (m : ℕ) : sideValue m true = 37 * m + 39 := by
  simp [sideValue, width]
  omega

def crossEdge (m : ℕ) (j : Fin 9) : Sym2 (Vert m) := s(hub m false j, hub m true j)

lemma cross_injective (m : ℕ) : Function.Injective (crossEdge m) := by
  intro i j h
  unfold crossEdge at h
  rcases Sym2.eq_iff.mp h with h₁ | h₂
  · exact hub_inj m false h₁.1
  · have hbad : false = true := congrArg Sigma.fst h₂.1
    cases hbad

lemma cross_exists {m : ℕ} (x y : Vert m) (ha : (graph m).Adj x y) (h : x.1 ≠ y.1) :
    ∃ j : Fin 9, crossEdge m j = s(x, y) := by
  rcases x with ⟨b, j | i⟩
  · rcases y with ⟨c, k | l⟩
    · change b ≠ c at h
      have he : j = k := ((adj_hh.mp ha).resolve_left (fun p => h p.1)).2
      subst k
      refine ⟨j, ?_⟩
      cases b <;> cases c
      · exact (h rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h rfl).elim
    · exact (h (adj_hr.mp ha).1).elim
  · exact (h (rim_side ha)).elim

lemma cross_cost (m : ℕ) (j : Fin 9) : cost (graph m) (crossEdge m j) = 9 := by
  change edgeImbalance (graph m) (hub m false j) (hub m true j) = 9
  rw [imbalance_eq (connected m) (bridge m (show false ≠ true by decide) j),
    hub_value, hub_value, side_zero, side_one]
  have hd : ((37 * m + 39 : ℕ) : ℤ) - ((37 * m + 48 : ℕ) : ℤ) = -9 := by omega
  exact (congrArg Int.natAbs hd).trans (by decide)

lemma index_eq {m : ℕ} (hm : 15 ≤ m) : mostarIndex (graph m) = 81 := by
  have he (j : Fin 9) : crossEdge m j ∈ (graph m).edgeSet :=
    bridge m (show false ≠ true by decide) j
  have hz (x y : Vert m) (ha : (graph m).Adj x y)
      (hn : ∀ j : Fin 9, crossEdge m j ≠ s(x, y)) : edgeImbalance (graph m) x y = 0 := by
    have hs : x.1 = y.1 := by
      by_contra h
      obtain ⟨j, hj⟩ := cross_exists x y ha h
      exact hn j hj
    rw [imbalance_eq (connected m) ha, vertex_value hm, vertex_value hm, hs,
      sub_self, Int.natAbs_zero]
  rw [index_on (graph m) (crossEdge m) (cross_injective m) he hz]
  calc
    _ = (Finset.univ : Finset (Fin 9)).card * 9 :=
      Finset.sum_const_nat (fun j _ => cross_cost m j)
    _ = 81 := by rw [Finset.card_univ, Fintype.card_fin]

lemma vert_card (m : ℕ) : Fintype.card (Vert m) = 18 * m + 27 := by
  have hcard (b : Bool) : Fintype.card (Block m b) = 9 + width m b * 9 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Fintype.card_sigma]
  simp only [hcard, Fintype.sum_bool, width]
  omega

-- Transport to the specified finite vertex types along the inverse enumeration.
def orderAt (k : ℕ) : ℕ := Fintype.card (Vert (k + 15))

noncomputable def family (k : ℕ) : SimpleGraph (Fin (orderAt k)) :=
  (graph (k + 15)).comap (Fintype.equivFin (Vert (k + 15))).symm

noncomputable def familyIso (k : ℕ) : family k ≃g graph (k + 15) :=
  SimpleGraph.Iso.comap (Fintype.equivFin (Vert (k + 15))).symm (graph (k + 15))

lemma family_connected (k : ℕ) : (family k).Connected :=
  (SimpleGraph.Iso.connected_iff (familyIso k)).mpr (connected (k + 15))

lemma family_index (k : ℕ) : mostarIndex (family k) = 81 :=
  (iso_index (familyIso k)).trans (index_eq (m := k + 15) (by omega))

lemma family_distinct (i j : ℕ) (h : i ≠ j) : IsEmpty (family i ≃g family j) := by
  refine ⟨fun e => ?_⟩
  have hc := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  unfold orderAt at hc
  rw [vert_card, vert_card] at hc
  omega

end MostarOddProof

theorem OMA.solution : type_of% @OMA.S_mostar_index_odd_value_infinitely_often.main := by
  exact ⟨81, ⟨40, by decide⟩, by decide, MostarOddProof.orderAt, MostarOddProof.family,
    MostarOddProof.family_connected, MostarOddProof.family_index, MostarOddProof.family_distinct⟩

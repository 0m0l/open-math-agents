import FormalConjectures.ErdosProblems.«837»

/-!
# Boundary jumps from stabilization of rational packing tables

Fix a positive rational cap p. The row s (s ≥ 3) of the table gives
the largest normalized size of a packing of triples on n points with
at most p binom(s,3) triples in any s points. Entries come from
binomial inclusion-exclusion on the unions of forbidden blocks.

The answer consists of the values α strictly below p at which the
lower cuts of all sufficiently late rows coincide, over all p.
This is a countable description using integer and rational arithmetic
on the table side. In particular, α must be attained as an entire row's
lower cut. A supremum of strictly increasing row limits does not suffice.
-/

open Finset Filter Hypergraph

namespace OMA.Jump837

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

variable {n s t : ℕ} {G : Fam n} {α β p q : ℝ}

noncomputable def den (G : Fam n) (S : Finset (Fin n)) : ℝ :=
  (G.hypergraphInduce S).card / ((S.card.choose 3 : ℕ) : ℝ)

def cap (p : ℝ) (s : ℕ) (G : Fam n) : Prop :=
  ∀ S : Finset (Fin n), #S = s → den G S ≤ p

lemma univ_den (G : Fam n) : den G univ = edgeDensity 3 G := by
  simp [den, edgeDensity, hypergraphInduce]

lemma uniform_iff : G.IsUniform 3 ↔ G ⊆ powersetCard 3 univ := by
  simp [Finset.IsUniform, Finset.subset_iff]

lemma den_nonneg (G : Fam n) (S : Finset (Fin n)) : 0 ≤ den G S := by
  unfold den
  positivity

lemma den_le (hG : G.IsUniform 3) (S : Finset (Fin n)) : den G S ≤ 1 := by
  have hc : G.hypergraphInduce S ⊆ powersetCard 3 S := by
    intro e he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨hs, hG e he⟩
  unfold den
  have h := (card_le_card hc).trans_eq (card_powersetCard _ _)
  by_cases hz : S.card.choose 3 = 0
  · simp [hz]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < S.card.choose 3), one_mul]
  exact_mod_cast h

lemma average (hG : G.IsUniform 3) (S : Finset (Fin n)) (hs : 3 ≤ s) (ht : s ≤ #S) :
    ∃ T ⊆ S, #T = s ∧ den G S ≤ den G T := by
  classical
  obtain ⟨T,hT,hm⟩ := exists_max_image (powersetCard s S)
    (fun T => #(G.hypergraphInduce T)) (powersetCard_nonempty.mpr ht)
  obtain ⟨hts, het⟩ := mem_powersetCard.mp hT
  refine ⟨T, hts, het, ?_⟩
  have h : #(G.hypergraphInduce S) * (#S-3).choose (s-3) ≤
      #(powersetCard s S) * #(G.hypergraphInduce T) := by
    apply card_mul_le_card_mul (fun e X => e ⊆ X)
    · intro e he
      obtain ⟨he, hes⟩ := mem_filter.mp he
      rw [bipartiteAbove, card_filter_powersetCard_subset _ _ _ hes
        ((hG e he).trans_le hs), hG e he]
    · intro X hx
      refine le_trans (card_le_card ?_) (hm X hx)
      intro e he
      obtain ⟨he, hex⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp he).1, hex⟩
  rw [card_powersetCard] at h
  have hx : #(G.hypergraphInduce S) * s.choose 3 ≤ #(G.hypergraphInduce T) * S.card.choose 3 := by
    apply le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : s-3 ≤ #S-3))
    rw [mul_assoc _ ((#S).choose 3), ← Nat.choose_mul hs]
    exact (le_trans (by ring_nf; exact le_rfl)
      (Nat.mul_le_mul_right (s.choose 3) h)).trans_eq (by ring)
  have h₁ := Nat.choose_pos hs
  have h₂ := Nat.choose_pos (hs.trans ht)
  rw [den, den, het, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hx

lemma cap_ge (hG : G.IsUniform 3) (hs : 3 ≤ s) (hc : cap p s G)
    {S : Finset (Fin n)} (ht : s ≤ #S) : den G S ≤ p := by
  obtain ⟨T, _, e, h⟩ := average hG S hs ht
  exact h.trans (hc T e)

def pull {a b : ℕ} (f : Fin a ↪ Fin b) (G : Fam b) : Fam a :=
  univ.filter fun A => A.map f ∈ G

lemma project {a b : ℕ} (f : Fin a ↪ Fin b) (G : Fam b) (S : Finset (Fin a)) :
    den (pull f G) S = den G (S.map f) := by
  classical
  have eq : ((pull f G).hypergraphInduce S).map (mapEmbedding f).toEmbedding =
      G.hypergraphInduce (S.map f) := by
    ext A
    rw [Finset.mem_map, hypergraphInduce, hypergraphInduce, mem_filter]
    constructor
    · rintro ⟨B, hb, rfl⟩
      obtain ⟨hb,hbs⟩ := mem_filter.mp hb
      exact ⟨(mem_filter.mp hb).2, map_subset_map.mpr hbs⟩
    · rintro ⟨ha,hs⟩
      obtain ⟨B,hb,rfl⟩ := subset_map_iff.mp hs
      exact ⟨B, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, hb⟩, rfl⟩
  rw [den, den, ← eq, card_map, card_map]

lemma restrict_graph (hG : G.IsUniform 3) (S : Finset (Fin n)) (ht : #S = t) :
    ∃ H : Fam t, H.IsUniform 3 ∧ edgeDensity 3 H = den G S ∧
      ∀ U : Finset (Fin t), ∃ V : Finset (Fin n), #V = #U ∧ den H U = den G V := by
  let f := (S.orderEmbOfFin ht).toEmbedding
  refine ⟨pull f G, ?_, ?_, fun U => ⟨U.map f, card_map _, project f G U⟩⟩
  · intro e he
    exact (card_map f).symm.trans (hG _ (mem_filter.mp he).2)
  · rw [← univ_den, project, show univ.map f = S from map_orderEmbOfFin_univ S ht]

lemma shrink (hG : G.IsUniform 3) (hc : cap p s G) (ht : 3 ≤ t) (hn : t ≤ n) :
    ∃ H : Fam t, H.IsUniform 3 ∧ cap p s H ∧ edgeDensity 3 G ≤ edgeDensity 3 H := by
  obtain ⟨S, -, e, h⟩ := average hG univ ht (by simpa using hn)
  obtain ⟨H, hH, eh, proj⟩ := restrict_graph hG S e
  refine ⟨H, hH, ?_, by rw [eh, ← univ_den]; exact h⟩
  intro U hu
  obtain ⟨V, hv, h⟩ := proj U
  exact h.trans_le (hc V (hv.trans hu))

section Sequences

variable {v : ℕ → ℕ} {F : ∀ i, Fam (v i)}

lemma limit_lower (hF : ∀ i, (F i).IsUniform 3) (h : ∀ i, α ≤ edgeDensity 3 (F i)) :
    α ≤ atTop.liminf (fun i => edgeDensity 3 (F i)) := by
  apply le_liminf_of_le _ (Eventually.of_forall h)
  exact (isBoundedUnder_of_eventually_le (Eventually.of_forall
    fun i => (univ_den (F i)).symm.trans_le (den_le (hF i) univ))).isCoboundedUnder_ge

lemma limit_rich {S : ∀ i, Finset (Fin (v i))}
    (h : β < atTop.liminf (fun i => den (F i) (S i))) :
    ∀ᶠ i in atTop, β < den (F i) (S i) :=
  eventually_lt_of_lt_liminf h
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => den_nonneg _ _))

lemma extract_large (hF : ∀ i, (F i).IsUniform 3) (hb : β < p)
    (h : ∀ s : ℕ, 3 ≤ s → ∀ᶠ i in atTop, ¬ cap p s (F i)) :
    ∃ S : ∀ i, Finset (Fin (v i)), Tendsto (fun i => #(S i)) atTop atTop ∧
      β < atTop.liminf (fun i => den (F i) (S i)) := by
  classical
  have hm (i : ℕ) : ∃ S : Finset (Fin (v i)), ∀ T : Finset (Fin (v i)),
      p < den (F i) T → #T ≤ #S ∧ p < den (F i) S := by
    let C := (univ : Finset (Finset (Fin (v i)))).filter (fun T => p < den (F i) T)
    by_cases he : C.Nonempty
    · obtain ⟨S, hs, hmax⟩ := exists_max_image _ card he
      exact ⟨S, fun T hT => ⟨hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩), (mem_filter.mp hs).2⟩⟩
    · exact ⟨∅, fun T hT => (he ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩⟩).elim⟩
  choose S hs using hm
  have aux (s : ℕ) : ∀ᶠ i in atTop, s ≤ #(S i) ∧ p < den (F i) (S i) := by
    filter_upwards [h (max s 3) (le_max_right _ _)] with i hi
    unfold cap at hi
    push Not at hi
    obtain ⟨T, ht, hd⟩ := hi
    exact ⟨(le_max_left s 3).trans (ht.ge.trans (hs i T hd).1), (hs i T hd).2⟩
  refine ⟨S, tendsto_atTop.2 (fun s => (aux s).mono fun _ h => h.1), hb.trans_le ?_⟩
  apply le_liminf_of_le _ ((aux 0).mono fun _ h => h.2.le)
  exact (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun i => den_le (hF i) (S i))).isCoboundedUnder_ge

end Sequences

/-- Uniformity in target size comes from interleaving a countable collection
of counterexamples. Each output margin must be tested infinitely often. -/
lemma amplify (J : HasDensityJump 3 α β true) (hq : α < q) :
    ∃ p > β, ∀ s : ℕ, 3 ≤ s → ∃ N : ℕ, ∀ n ≥ N, ∀ G : Fam n,
      G.IsUniform 3 → q ≤ edgeDensity 3 G → ¬ cap p s G := by
  classical
  by_contra! h
  let d (j : ℕ) := β + 1 / ((j : ℝ)+1)
  have c (j : ℕ) := h (d j) (show β < d j by unfold d; simp; positivity)
  choose s hs hbad using c
  have fam (i : ℕ) := hbad i.unpair.1 i
  choose v hv F hF he hc using fam
  obtain ⟨S, ht, hd⟩ := J v (tendsto_atTop_mono hv tendsto_id) F hF
    (by simpa only [if_true] using hq.trans_le (limit_lower hF he))
  change β < atTop.liminf (fun i => den (F i) (S i)) at hd
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hd)
  have hh : d j < atTop.liminf (fun i => den (F i) (S i)) := by unfold d; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((ht.eventually (eventually_ge_atTop (s j))).and (limit_rich hh))
  obtain ⟨hs', hd'⟩ := hN (Nat.pair j N) (Nat.right_le_pair _ _)
  have hcap := hc (Nat.pair j N)
  rw [Nat.unpair_pair] at hcap
  exact hd'.not_ge (cap_ge (hF _) (hs j) hcap hs')

lemma obstruction (J : ¬ HasDensityJump 3 α β false) (hp : β < p) :
    ∃ s : ℕ, 3 ≤ s ∧ ∀ a < α, ∀ N : ℕ, ∃ n ≥ N, ∃ G : Fam n,
      G.IsUniform 3 ∧ a < edgeDensity 3 G ∧ cap p s G := by
  by_contra! bad
  apply J
  intro v hv F hF he
  change α ≤ atTop.liminf (fun i => edgeDensity 3 (F i)) at he
  refine extract_large hF hp ?_
  intro s hs
  obtain ⟨a, ha, N, hN⟩ := bad s hs
  have h₀ : ∀ i, 0 ≤ edgeDensity 3 (F i) :=
    fun i => (den_nonneg (F i) univ).trans_eq (univ_den _)
  filter_upwards [hv.eventually (eventually_ge_atTop N),
    eventually_lt_of_lt_liminf (ha.trans_le he)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall h₀))] with i hi hi'
  exact hN _ hi _ (hF i) hi'

def row (q : ℝ) (s : ℕ) (a : ℝ) : Prop :=
  ∀ n ≥ s, ∃ G : Fam n, G.IsUniform 3 ∧ cap q s G ∧ a ≤ edgeDensity 3 G

lemma row_upper (J : HasDensityJump 3 α β true) (hq : q < β) (hs : 3 ≤ s)
    {a : ℝ} (ha : row q s a) : a ≤ α := by
  by_contra! h
  obtain ⟨p,hp,hf⟩ := amplify J h
  obtain ⟨N,hN⟩ := hf s hs
  obtain ⟨G,hG,hc,he⟩ := ha (max s N) (le_max_left _ _)
  exact hN _ (le_max_right _ _) G hG he (fun S e => (hc S e).trans (hq.trans hp).le)

lemma row_lower (J : HasDensityJump 3 α β true) (K : ¬ HasDensityJump 3 α β false)
    (hq : α < q) :
    ∃ s : ℕ, 3 ≤ s ∧ ∀ t ≥ s, ∀ a < α, row q t a := by
  obtain ⟨p,hp,hf⟩ := amplify J hq
  obtain ⟨u,hu,ho⟩ := obstruction K hp
  obtain ⟨N,hN⟩ := hf u hu
  refine ⟨max N 3, le_max_right _ _, ?_⟩
  intro t ht a ha n hn
  obtain ⟨m,hm,G,hG,he,hc⟩ := ho a ha n
  have hcap : cap q t G := by
    intro S e
    obtain ⟨H,hH,eq,proj⟩ := restrict_graph hG S e
    by_contra! h
    apply hN t (by omega) H hH (h.le.trans_eq eq.symm)
    intro U hu
    obtain ⟨V,hv,h⟩ := proj U
    exact h.trans_le (hc V (hv.trans hu))
  obtain ⟨H,hH,hc',h⟩ := shrink hG hcap (by omega : 3 ≤ n) hm
  exact ⟨H, hH, hc', he.le.trans h⟩

def level (α q : ℝ) : Prop :=
  ∃ s : ℕ, 3 ≤ s ∧ ∀ t ≥ s, ∀ a : ℚ, (a : ℝ) < α ↔
    ∃ b : ℚ, a < b ∧ row q t b

lemma jumps_level (J : HasDensityJump 3 α β true) (K : ¬ HasDensityJump 3 α β false)
    (ha : α < q) (hb : q < β) : level α q := by
  obtain ⟨s, hs, h⟩ := row_lower J K ha
  refine ⟨s, hs, fun t ht a => ⟨fun h' => ?_, ?_⟩⟩
  · obtain ⟨b, hb', hb''⟩ := exists_rat_btwn h'
    exact ⟨b, Rat.cast_lt.mp hb', h t ht b hb''⟩
  · rintro ⟨b, hab, hr⟩
    exact (Rat.cast_lt.mpr hab).trans_le (row_upper J hb (hs.trans ht) hr)

lemma level_strict (h : level α q) (hb : β < q) : HasDensityJump 3 α β true := by
  obtain ⟨s,hs,h⟩ := h
  intro v hv F hF he
  change α < atTop.liminf (fun i => edgeDensity 3 (F i)) at he
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn he
  obtain ⟨b, hab, hb'⟩ := exists_rat_btwn ha'
  have h₀ : ∀ i, 0 ≤ edgeDensity 3 (F i) :=
    fun i => (den_nonneg (F i) univ).trans_eq (univ_den _)
  have hev := eventually_lt_of_lt_liminf hb'
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall h₀))
  refine extract_large hF hb ?_
  intro t ht
  have hr : ¬ row q (max s t) b :=
    fun hr => ha.not_gt ((h _ (le_max_left _ _) a).mpr ⟨b, Rat.cast_lt.mp hab, hr⟩)
  unfold row at hr
  push Not at hr
  obtain ⟨n, hn, hbad⟩ := hr
  filter_upwards [hv.eventually (eventually_ge_atTop n), hev] with i hi hi'
  intro hc
  have hc' : cap q (max s t) (F i) := fun S e => cap_ge (hF i) ht hc (by omega)
  obtain ⟨G,hG,hc'',hd⟩ := shrink (hF i) hc' (by omega : 3 ≤ n) hi
  exact (hbad G hG hc'').not_ge (hi'.le.trans hd)

lemma level_row (h : level α q) :
    ∃ s : ℕ, 3 ≤ s ∧ row q s α := by
  classical
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s,hs,fun n hn => ?_⟩
  let P := (univ : Finset (Fam n)).filter fun G => G.IsUniform 3 ∧ cap q s G
  have h' (a : ℚ) (ha : (a : ℝ) < α) : ∃ G ∈ P, (a : ℝ) < edgeDensity 3 G := by
    obtain ⟨b,hab,hr⟩ := (h s le_rfl a).mp ha
    obtain ⟨G,hG,hc,he⟩ := hr n hn
    exact ⟨G,mem_filter.mpr ⟨mem_univ _, hG, hc⟩,(Rat.cast_lt.mpr hab).trans_le he⟩
  obtain ⟨a, -, ha⟩ := exists_rat_btwn (sub_lt_self α zero_lt_one)
  obtain ⟨G,hG,-⟩ := h' a ha
  obtain ⟨H,hH,hmax⟩ := exists_max_image P (edgeDensity 3) ⟨G,hG⟩
  refine ⟨H,(mem_filter.mp hH).2.1,(mem_filter.mp hH).2.2, ?_⟩
  by_contra! bad
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn bad
  obtain ⟨I,hi,hi'⟩ := h' b hb'
  exact hb.not_ge (hi'.le.trans (hmax I hi))

lemma level_weak (h : level α q) (hb : α < β) :
    ¬ HasDensityJump 3 α β false := by
  intro K
  obtain ⟨s,hs,hr⟩ := level_row h
  have hf (i : ℕ) := hr (s+i) (by omega)
  choose F hF hc he using hf
  obtain ⟨S,ht,hd⟩ := K (fun i => s+i)
    (tendsto_atTop_mono (fun i => Nat.le_add_left i s) tendsto_id)
    F hF (by simpa only [Bool.false_eq_true, if_false] using limit_lower hF he)
  change β < atTop.liminf (fun i => den (F i) (S i)) at hd
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hb
  obtain ⟨b,hab,hb'⟩ := exists_rat_btwn ha'
  have hev := limit_rich (hb'.trans hd)
  obtain ⟨t, -, h⟩ := h
  let u := max t s
  apply ha.not_gt
  refine (h u (le_max_left _ _) a).mpr ⟨b, Rat.cast_lt.mp hab, fun n hn => ?_⟩
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (eventually_ge_atTop n)).and hev).exists
  obtain ⟨H,hH,eq,proj⟩ := restrict_graph (hF i) (S i) rfl
  have hcap : cap q u H := by
    intro V e
    obtain ⟨W,hw,h⟩ := proj V
    exact h.trans_le (cap_ge (hF i) hs (hc i)
      ((le_max_right t s).trans_eq (hw.trans e).symm))
  obtain ⟨G,hG,hc',hg⟩ := shrink hH hcap (hs.trans ((le_max_right _ _).trans hn)) hi
  exact ⟨G,hG,hc',hi'.le.trans (eq.ge.trans hg)⟩

theorem unique_level {a b : ℝ} (ha : level a q) (hb : level b q) : a = b := by
  have le {a b : ℝ} (ha : level a q) (hb : level b q) : a ≤ b := by
    obtain ⟨s,-,hs⟩ := ha
    obtain ⟨t,-,ht⟩ := hb
    by_contra! h
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn h
    exact hp.not_gt ((ht (max s t) (le_max_right _ _) p).mpr
      ((hs (max s t) (le_max_left _ _) p).mp hp'))
  exact le_antisymm (le ha hb) (le hb ha)

/- The table can be generated entirely over the rationals. -/

def blocks (n s : ℕ) (c : ℚ) : Finset (Fam n) :=
  (powersetCard (⌊c * s.choose 3⌋₊ + 1) (powersetCard 3 (univ : Finset (Fin n)))).filter
    fun B => #(B.biUnion id) ≤ s

def cone (z m d : ℕ) : ℕ :=
  if d ≤ m then (z-d).choose (m-d) else 0

def coeff (n s : ℕ) (c : ℚ) (m : ℕ) : ℤ :=
  ∑ J ∈ (blocks n s c).powerset, (-1 : ℤ)^#J *
    cone (n.choose 3) m #(J.biUnion id)

def entry (n s : ℕ) (c : ℚ) : ℚ :=
  ((range (n.choose 3 + 1)).filter (fun m => 0 < coeff n s c m)).card / (n.choose 3 : ℚ) -
    1 / (n.choose 3 : ℚ)

def cut (s : ℕ) (c a : ℚ) : Prop :=
  ∃ b : ℚ, a < b ∧ ∀ n ≥ s, b ≤ entry n s c

variable {c : ℚ}

lemma block_iff (hs : 3 ≤ s) (hn : s ≤ n) (hc : 0 ≤ c) (hG : G.IsUniform 3) :
    cap c s G ↔ ∀ B ∈ blocks n s c, ¬ B ⊆ G := by
  have eq (S : Finset (Fin n)) (he : #S = s) :
      den G S ≤ c ↔ #(G.hypergraphInduce S) ≤ ⌊c * s.choose 3⌋₊ := by
    have hd := Nat.choose_pos hs
    rw [den, he, div_le_iff₀ (by positivity : (0 : ℝ) < s.choose 3),
      Nat.le_floor_iff (by positivity : (0 : ℚ) ≤ c * s.choose 3)]
    norm_cast
  constructor
  · intro h B hb hbg
    obtain ⟨hb,hu⟩ := mem_filter.mp hb
    obtain ⟨-,he⟩ := mem_powersetCard.mp hb
    obtain ⟨S,hS,-,e⟩ := exists_subsuperset_card_eq (subset_univ _) hu (by simpa using hn)
    have hsub : B ⊆ G.hypergraphInduce S := fun A ha => mem_filter.mpr
      ⟨hbg ha, fun x hx => hS (mem_biUnion.mpr ⟨A,ha,hx⟩)⟩
    have := (card_le_card hsub).trans ((eq S e).mp (h S e))
    omega
  · intro h S e
    rw [eq S e]
    by_contra! bad
    obtain ⟨B, hb, he⟩ := exists_subset_card_eq bad
    have hbg : B ⊆ G := hb.trans (filter_subset _ _)
    refine h B (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hbg.trans (uniform_iff.mp hG), he⟩, ?_⟩) hbg
    refine (card_le_card ?_).trans_eq e
    intro x hx
    obtain ⟨A, ha, hxa⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hb ha)).2 hxa

def hit (B : Finset (Fam n)) (F : Fam n) := B.filter (· ⊆ F)

lemma count_cone (m : ℕ) (J : Finset (Fam n)) (hj : J ⊆ blocks n s c) :
    #((powersetCard m (powersetCard 3 (univ : Finset (Fin n)))).filter
      fun F => J ⊆ hit (blocks n s c) F) = cone (n.choose 3) m #(J.biUnion id) := by
  let T := powersetCard 3 (univ : Finset (Fin n))
  have hs : J.biUnion id ⊆ T := by
    intro e he
    obtain ⟨B,hb,he⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp (mem_filter.mp (hj hb)).1).1 he
  have eq : ((powersetCard m T).filter fun F => J ⊆ hit (blocks n s c) F) =
      ((powersetCard m T).filter fun F => J.biUnion id ⊆ F) := by
    ext F
    rw [mem_filter, mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h x hx
      obtain ⟨A, ha, hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (h ha)).2 hx
    · intro h A ha
      exact mem_filter.mpr ⟨hj ha, fun x hx => h (mem_biUnion.mpr ⟨A, ha, hx⟩)⟩
  rw [eq, cone]
  split
  · rw [card_filter_powersetCard_subset _ _ _ hs (by assumption),
      show #T = n.choose 3 by simp [T]]
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro S hS
    obtain ⟨hS, ha⟩ := mem_filter.mp hS
    have := (card_le_card ha).trans_eq (mem_powersetCard.mp hS).2
    contradiction

lemma coeff_count (n s : ℕ) (c : ℚ) (m : ℕ) :
    coeff n s c m = (#((powersetCard m (powersetCard 3 (univ : Finset (Fin n)))).filter
      fun F => hit (blocks n s c) F = ∅) : ℤ) := by
  have e (F : Fam n) :
      (if hit (blocks n s c) F = ∅ then (1 : ℤ) else 0) =
      ∑ J ∈ (blocks n s c).powerset, if J ⊆ hit (blocks n s c) F then (-1 : ℤ)^#J else 0 := by
    rw [← sum_filter, ← sum_powerset_neg_one_pow_card]
    have h : (blocks n s c).powerset.filter (· ⊆ hit (blocks n s c) F) =
        (hit (blocks n s c) F).powerset := by
      ext J
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun hj => ⟨hj.trans (filter_subset _ _), hj⟩⟩
    rw [h]
  rw [← sum_boole]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun J hj => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, count_cone m J (mem_powerset.mp hj), mul_comm]

lemma coeff_pos (hs : 3 ≤ s) (hn : s ≤ n) (hc : 0 ≤ c) (m : ℕ) :
    0 < coeff n s c m ↔ ∃ G : Fam n, G.IsUniform 3 ∧ cap c s G ∧ #G = m := by
  rw [coeff_count, Nat.cast_pos, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_powersetCard, ← uniform_iff]
  apply exists_congr
  intro G
  by_cases hG : G.IsUniform 3
  · simp [hG, block_iff hs hn hc hG, hit, and_comm]
  · simp [hG]

lemma entry_spec (hs : 3 ≤ s) (hn : s ≤ n) (hc : 0 ≤ c) :
    ∃ H : Fam n, H.IsUniform 3 ∧ cap c s H ∧ edgeDensity 3 H = entry n s c ∧
      ∀ G : Fam n, G.IsUniform 3 → cap c s G → edgeDensity 3 G ≤ edgeDensity 3 H := by
  classical
  let P := (univ : Finset (Fam n)).filter fun G => G.IsUniform 3 ∧ cap c s G
  have he : P.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _, by simp [Finset.IsUniform], fun S _ => by
      simpa [den,hypergraphInduce] using (Rat.cast_nonneg.mpr hc : (0 : ℝ) ≤ c)⟩⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image P card he
  obtain ⟨_, hu,hp⟩ := mem_filter.mp hH
  refine ⟨H,hu,hp,?_,?_⟩
  · have eq : (range (n.choose 3 + 1)).filter (fun m => 0 < coeff n s c m) = range (#H+1) := by
      ext m
      rw [mem_filter, mem_range_succ_iff, mem_range_succ_iff, coeff_pos hs hn hc]
      constructor
      · rintro ⟨-,G,hG,hc,rfl⟩
        exact hmax G (mem_filter.mpr ⟨mem_univ _,hG,hc⟩)
      · intro hm
        have hh : #H ≤ n.choose 3 := by
          simpa using card_le_card (uniform_iff.mp hu)
        obtain ⟨G, hG,e⟩ := exists_subset_card_eq hm
        have hg : G.IsUniform 3 := fun A ha => hu A (hG ha)
        refine ⟨hm.trans hh, G, hg, (block_iff hs hn hc hg).mpr ?_, e⟩
        exact fun B hb h => (block_iff hs hn hc hu).mp hp B hb (h.trans hG)
    rw [entry,eq,card_range,edgeDensity]
    push_cast
    ring
  · intro G hG hcap
    have h := hmax G (mem_filter.mpr ⟨mem_univ _, hG,hcap⟩)
    unfold edgeDensity
    gcongr

lemma table_iff (hc : 0 ≤ c) :
    (∃ s : ℕ, 3 ≤ s ∧ ∀ t ≥ s, ∀ a : ℚ, (a : ℝ) < α ↔ cut t c a) ↔ level α c := by
  unfold level
  refine exists_congr fun s => and_congr_right fun hs =>
    forall_congr' fun t => forall_congr' fun ht => forall_congr' fun a =>
      iff_congr Iff.rfl ?_
  unfold cut
  refine exists_congr fun b => and_congr_right fun _ =>
    forall_congr' fun n => forall_congr' fun hn => ?_
  obtain ⟨H,hH,hc,e,hmax⟩ := entry_spec (hs.trans ht) hn hc
  rw [← Rat.cast_le (K := ℝ), ← e]
  exact ⟨fun h => ⟨H,hH,hc,h⟩, by
    rintro ⟨G, hG, hp, h⟩
    exact h.trans (hmax G hG hp)⟩

end OMA.Jump837

open OMA.Jump837

def OMA.answer : Set ℝ :=
  {α ∈ Set.Icc (0 : ℝ) 1 | ∃ c : ℚ, α < c ∧ ∃ s : ℕ, 3 ≤ s ∧
    ∀ t ≥ s, ∀ a : ℚ, (a : ℝ) < α ↔ cut t c a}

namespace OMA.Jump837

theorem answer_iff :
    α ∈ OMA.answer ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ c : ℚ, α < c ∧ level α c := by
  refine and_congr_right fun ha => exists_congr fun c => and_congr_right fun h =>
    table_iff (Rat.cast_nonneg.mp (ha.1.trans h.le))

theorem countability : OMA.answer.Countable := by
  have h (x : OMA.answer) : ∃ c : ℚ, (x : ℝ) < c ∧ level x c :=
    (answer_iff.mp x.property).2
  choose f hf using h
  exact Function.Injective.countable (f := f) fun x y e => Subtype.ext (unique_level
    (hf x).2 (by rw [e]; exact (hf y).2))

theorem isolation (ha : α ∈ OMA.answer) :
    ∃ c : ℚ, α < c ∧ ∀ γ ∈ OMA.answer, α < γ → (c : ℝ) ≤ γ := by
  obtain ⟨c,hc,hl⟩ := (answer_iff.mp ha).2
  refine ⟨c,hc,fun γ hγ h => ?_⟩
  by_contra! h'
  obtain ⟨β, hβ, hβ'⟩ := exists_between h'
  obtain ⟨_, _, hg⟩ := (answer_iff.mp hγ).2
  apply level_weak hg hβ
  intro v hv F hF hd
  change γ ≤ atTop.liminf (fun i => edgeDensity 3 (F i)) at hd
  exact level_strict hl hβ' v hv F hF (h.trans_le hd)

end OMA.Jump837

theorem OMA.solution : Erdos837.erdos_837.answer = OMA.answer →
    type_of% @Erdos837.erdos_837 := by
  intro h
  rw [h]
  ext α
  rw [answer_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨β,hβ,J,K⟩
    obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hβ
    exact ⟨c,hc,jumps_level J K hc hc'⟩
  · rintro ⟨c,hc,hl⟩
    obtain ⟨β,hβ,hβ'⟩ := exists_between hc
    exact ⟨β,hβ,level_strict hl hβ',level_weak hl hβ⟩

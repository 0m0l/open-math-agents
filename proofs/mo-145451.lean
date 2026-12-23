import OMAStatements.S_mo_145451

open SimpleGraph Finset
open scoped BigOperators Classical
namespace OMA.Stab145451

noncomputable abbrev ec {V : Type*} (G : SimpleGraph V) := G.edgeSet.ncard
noncomputable abbrev dc {V : Type*} (G : SimpleGraph V) (x : V) := (G.neighborSet x).ncard
lemma ec_eq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] : ec G = G.edgeFinset.card := by simp [ec, edgeFinset, Set.toFinset_card]
lemma dc_eq {V : Type*} (G : SimpleGraph V) (x : V) [Fintype (G.neighborSet x)] : dc G x = G.degree x := by simp [dc, degree, neighborFinset, Set.toFinset_card]
lemma ec_le {V : Type*} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : ec G ≤ ec H := Set.ncard_le_ncard (edgeSet_mono h)
lemma ec_edge {V : Type*} {a b : V} (h : a ≠ b) : ec (edge a b) = 1 := by
  change (edge a b).edgeSet.ncard = 1
  rw [edgeSet_edge_of_ne h, Set.ncard_singleton]
lemma ec_del_inc {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ec (G.deleteIncidenceSet u) + dc G u = ec G := by
  have h := G.card_edgeFinset_deleteIncidenceSet u
  have h' := G.degree_le_card_edgeFinset u
  simp only [ec_eq, dc_eq]
  omega
lemma ec_diffs {V : Type*} [Finite V] (G H : SimpleGraph V) : ec G + ec (H \ G) = ec H + ec (G \ H) := by
  have aux (a b : Set (Sym2 V)) : (a \ b).ncard + (a ∩ b).ncard = a.ncard := by
    have he : a \ b = a \ (a ∩ b) := by ext; simp
    rw [he]
    exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_left
  have h₁ := aux G.edgeSet H.edgeSet
  have h₂ := aux H.edgeSet G.edgeSet
  rw [Set.inter_comm H.edgeSet G.edgeSet] at h₂
  change G.edgeSet.ncard + (H \ G).edgeSet.ncard = H.edgeSet.ncard + (G \ H).edgeSet.ncard
  rw [edgeSet_sdiff, edgeSet_sdiff]
  omega
lemma ec_compl {V : Type*} [Fintype V] (G : SimpleGraph V) : ec G + ec Gᶜ = ec (⊤ : SimpleGraph V) := by
  change G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (⊤ : SimpleGraph V).edgeSet.ncard
  rw [← (sup_compl_eq_top (x := G)), edgeSet_sup, Set.ncard_union_eq]
  exact disjoint_edgeSet.mpr disjoint_compl_right
lemma tbound {n r : ℕ} {G : SimpleGraph (Fin n)} (h : G.CliqueFree (r+1)) : ec G ≤ ec (turanGraph n r) := by
  simp only [ec_eq, card_edgeFinset_turanGraph]
  simpa only [Fintype.card_fin] using h.card_edgeFinset_le

lemma repl_ec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {s t : V} (h : ¬ G.Adj s t) :
    ec (G.replaceVertex s t) + dc G t = ec G + dc G s := by
  simp only [ec_eq, dc_eq]
  have h' := G.card_edgeFinset_replaceVertex_of_not_adj h
  have ht := G.degree_le_card_edgeFinset t
  omega
lemma dc_split {V : Type*} [Fintype V] (G : SimpleGraph V) (x t : V) :
    dc G x = (G.neighborSet x \ {t}).ncard + (if G.Adj x t then 1 else 0) := by
  by_cases h : G.Adj x t
  · have ht : ({t} : Set V) ⊆ G.neighborSet x := by simpa using h
    rw [if_pos h, Set.ncard_sdiff ht]
    have hh := Set.ncard_le_ncard ht
    simp only [Set.ncard_singleton] at hh ⊢
    change 1 ≤ dc G x at hh
    change dc G x = dc G x - 1 + 1
    omega
  · rw [if_neg h, add_zero]
    apply congrArg Set.ncard
    ext a
    simp [neighborSet]
    aesop
lemma repl_deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {s t x : V} (hx : x ≠ t) :
    dc (G.replaceVertex s t) x + (if G.Adj x t then 1 else 0) =
    dc G x + (if G.Adj x s then 1 else 0) := by
  have he : (G.replaceVertex s t).neighborSet x \ {t} = G.neighborSet x \ {t} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet]
    by_cases hy : y = t <;> simp [hy, replaceVertex, hx]
  rw [dc_split (G.replaceVertex s t) x t, dc_split G x t, he]
  simp [replaceVertex, hx, add_right_comm]
lemma repl_deg_at {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {s t : V}
    (h : ¬ G.Adj s t) : dc (G.replaceVertex s t) t = dc G s := by
  apply congrArg Set.ncard
  ext x
  by_cases hx : x = t <;> simp [replaceVertex, hx, h]
noncomputable def pot {V : Type*} [Fintype V] (G : SimpleGraph V) := ∑ x : V, dc G x ^ 2
lemma repl_pot {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t w : V}
    (h : ¬ G.Adj s t) (he : dc G s = dc G t) (hw : G.Adj s w) (hw' : ¬G.Adj t w) :
    2 * pot G < pot (G.replaceVertex s t) + pot (G.replaceVertex t s) := by
  have hrev : ¬ G.Adj t s := fun a => h a.symm
  have pt : ∀ x : V, 2 * dc G x ^ 2 ≤ dc (G.replaceVertex s t) x ^ 2 + dc (G.replaceVertex t s) x ^ 2 := by
    intro x
    by_cases hs : x = s
    · subst x
      rw [repl_deg_at G hrev, ← he]
      have ht : s ≠ t := by rintro rfl; exact hw' hw
      have hh := repl_deg G (s := s) ht
      simp [h] at hh
      rw [hh]
      omega
    by_cases ht : x = t
    · subst x
      rw [repl_deg_at G h, he]
      have hh := repl_deg G (s := t) hs
      simp [hrev] at hh
      rw [hh]
      omega
    have A := repl_deg G (s := s) ht
    have B := repl_deg G (s := t) hs
    have hab : dc (G.replaceVertex s t) x + dc (G.replaceVertex t s) x = 2 * dc G x := by omega
    have hab' : (dc (G.replaceVertex s t) x : ℤ) + dc (G.replaceVertex t s) x = 2 * dc G x := by exact_mod_cast hab
    zify
    have hB : (dc (G.replaceVertex t s) x : ℤ) = 2 * dc G x - dc (G.replaceVertex s t) x := by omega
    rw [hB]
    nlinarith only [sq_nonneg ((dc (G.replaceVertex s t) x : ℤ) - dc G x)]
  have hws : w ≠ s := hw.ne.symm
  have hwt : w ≠ t := by rintro rfl; exact h hw
  have hs' : G.Adj w s := hw.symm
  have ht' : ¬G.Adj w t := fun a => hw' a.symm
  have A := repl_deg G (s := s) hwt
  have B := repl_deg G (s := t) hws
  simp [hs', ht'] at A B
  have A' : (dc (G.replaceVertex s t) w : ℤ) = dc G w + 1 := by exact_mod_cast A
  have B' : (dc (G.replaceVertex t s) w : ℤ) + 1 = dc G w := by exact_mod_cast B
  have hwlt : 2 * dc G w ^ 2 < dc (G.replaceVertex s t) w ^ 2 + dc (G.replaceVertex t s) w ^ 2 := by
    zify
    have hB : (dc (G.replaceVertex t s) w : ℤ) = dc G w - 1 := by omega
    rw [A', hB]
    nlinarith
  unfold pot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun x _ => pt x) ⟨w, Finset.mem_univ _, hwlt⟩
lemma bound_pair {V I : Type*} [Fintype I] {G : SimpleGraph V} {r : ℕ}
    (h : G.CliqueFree (r+1)) (f : I → V) (hf : Pairwise fun i j => G.Adj (f i) (f j)) : Fintype.card I ≤ r := by
  have hi : Function.Injective f := fun i j h' => by by_contra hne; exact (hf hne).ne h'
  by_contra! hh
  apply h.mono (show r+1 ≤ Fintype.card I by omega) (t := Finset.univ.image f)
  refine ⟨?_, by simp [Finset.card_image_of_injective, hi]⟩
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact hf (ne_of_apply_ne f hab)
lemma color_of_twins {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (h : G.CliqueFree (r+1)) (ht : ∀ s t, ¬G.Adj s t → G.neighborSet s = G.neighborSet t) : G.Colorable r := by
  let I := Set.range G.neighborSet
  let f : I → V := fun i => i.property.choose
  have hf (i : I) : G.neighborSet (f i) = i.val := i.property.choose_spec
  have hc := bound_pair h f (by
    intro i j hij
    by_contra hn
    exact hij (Subtype.ext ((hf i).symm.trans ((ht _ _ hn).trans (hf j)))))
  let e := Fintype.equivFin I
  refine ⟨Coloring.mk (fun x => Fin.castLE hc (e ⟨G.neighborSet x, x, rfl⟩)) ?_⟩
  intro x y hxy he
  have H := congrArg Subtype.val (e.injective (Fin.castLE_injective hc he))
  change G.neighborSet x = G.neighborSet y at H
  have hh : y ∈ G.neighborSet y := H ▸ hxy
  exact G.irrefl hh
abbrev Outside {V I : Type*} (G : SimpleGraph V) (u : V) (c : V → I) :=
  ∀ ⦃x y⦄, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y
abbrev Hits {V I : Type*} (G : SimpleGraph V) (u : V) (c : V → I) := ∀ i, ∃ x, G.Adj u x ∧ c x = i
lemma has_singleton {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree (r+1))
    (hC : ¬G.Colorable r) : ∃ H : SimpleGraph (Fin n), ec G ≤ ec H ∧ H.CliqueFree (r+1) ∧
      ¬H.Colorable r ∧ ∃ u : Fin n, ∃ c : Fin n → Fin r, Outside H u c := by
  let good : Finset (SimpleGraph (Fin n)) := univ.filter fun H => H.CliqueFree (r+1) ∧ ¬ H.Colorable r
  have hmem : G ∈ good := by simp [good, hG, hC]
  obtain ⟨H₀, h₀, hmax⟩ := good.exists_max_image ec ⟨G, hmem⟩
  let best := good.filter (fun H => ec H = ec H₀)
  have hb : H₀ ∈ best := by simp [best, h₀]
  obtain ⟨H, hh, hp⟩ := best.exists_max_image pot ⟨H₀, hb⟩
  have ⟨hh', hn⟩ := mem_filter.mp hh
  have ⟨hF, hNC⟩ := (mem_filter.mp hh').2
  refine ⟨H, hn ▸ hmax _ hmem, hF, hNC, ?_⟩
  change ∃ u, ∃ c : Fin n → Fin r, ∀ x y, x ≠ u → y ≠ u → H.Adj x y → c x ≠ c y
  by_contra! no
  have hbth (s t : Fin n) : H.replaceVertex s t ∈ good := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, hF.replaceVertex s t, ?_⟩
    rintro ⟨c⟩
    obtain ⟨x,y,hx,hy,ha,he⟩ := no t c
    exact c.valid (by simpa [replaceVertex, hx, hy] using ha) he
  apply hNC (color_of_twins hF ?_)
  intro s t hnA
  have hnB : ¬H.Adj t s := fun a => hnA a.symm
  have eA := repl_ec H hnA
  have eB := repl_ec H hnB
  have leA := hmax _ (hbth s t)
  have leB := hmax _ (hbth t s)
  have he : dc H s = dc H t := by omega
  have bA : H.replaceVertex s t ∈ best := mem_filter.mpr ⟨hbth s t, by omega⟩
  have bB : H.replaceVertex t s ∈ best := mem_filter.mpr ⟨hbth t s, by omega⟩
  have hA := hp _ bA
  have hB := hp _ bB
  ext w
  change H.Adj s w ↔ H.Adj t w
  constructor
  · intro h; by_contra h'; have := repl_pot hnA he h h'; omega
  · intro h; by_contra h'; have := repl_pot hnB he.symm h h'; omega

lemma del_add_ec {V : Type*} [Fintype V] (G : SimpleGraph V) {x y z : V}
    (hxy : G.Adj x y) (hyz : ¬ G.Adj y z) (hne : y ≠ z) : ec ((G \ edge x y) ⊔ edge y z) = ec G := by
  simp only [ec_eq]
  have hn : ¬ (G \ edge x y).Adj y z := fun h => hyz h.1
  rw [(G \ edge x y).card_edgeFinset_sup_edge hn hne]
  simp only [← ec_eq]
  change (G \ edge x y).edgeSet.ncard + 1 = G.edgeSet.ncard
  rw [edgeSet_sdiff, edgeSet_edge_of_ne hxy.ne]
  have hs : ({s(x,y)} : Set (Sym2 V)) ⊆ G.edgeSet := by simpa using hxy
  exact Set.ncard_sdiff_singleton_add_one (hs (by simp))
lemma finset_eq_color {V : Type*} {r : ℕ} (c : V → Fin r) {s : Finset V}
    (h : r < s.card) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c x = c y := by
  by_contra! hn
  have hc := Finset.card_image_of_injOn (s := s) (f := c) (fun x hx y hy he => by
    by_contra hne
    exact hn x hx y hy hne he)
  have hh : (s.image c).card ≤ r := by simpa using Finset.card_le_univ (s.image c)
  omega
lemma hits_of_noncolor {V : Type*} {r : ℕ} {G : SimpleGraph V} {u : V} {c : V → Fin r}
    (hc : ¬ G.Colorable r) (hout : Outside G u c) : Hits G u c := by
  intro i
  by_contra! h
  apply hc
  refine ⟨Coloring.mk (fun x => if x = u then i else c x) ?_⟩
  intro x y ha
  by_cases hx : x = u
  · subst x; simpa [ha.ne.symm] using (h _ ha).symm
  by_cases hy : y = u
  · subst y; simpa [hx] using h _ ha.symm
  simpa [hx, hy] using hout hx hy ha
lemma nonadj_transversal {V : Type*} {r : ℕ} {G : SimpleGraph V} {u : V} {c : V → Fin r}
    (hf : G.CliqueFree (r+1)) (hhit : Hits G u c) : ∃ a b, G.Adj u a ∧ G.Adj u b ∧ c a ≠ c b ∧ ¬G.Adj a b := by
  choose f hfa hfc using hhit
  by_contra! hn
  have hinj : Function.Injective f := by intro i j h; rw [← hfc i, ← hfc j, h]
  let s : Finset V := univ.image f
  have hu : u ∉ s := by
    intro hm
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact (hfa i).ne hi.symm
  apply hf (t := insert u s)
  refine ⟨?_, by rw [card_insert_of_notMem hu]; simp [s, card_image_of_injective, hinj]⟩
  intro x hx y hy hxy
  simp only [coe_insert, Set.mem_insert_iff] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hxy rfl).elim
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hy; exact hfa j
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hfa i).symm
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    apply hn _ _ (hfa i) (hfa j)
    simpa [hfc] using ne_of_apply_ne f hxy
lemma switch {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V} {u a b z : V} {c : V → Fin r}
    (hf : G.CliqueFree (r+1)) (hout : Outside G u c) (hhit : Hits G u c)
    (hua : G.Adj u a) (hub : G.Adj u b) (hnab : ¬G.Adj a b) (hcol : c a ≠ c b)
    (huz : G.Adj u z) (hza : z ≠ a) (hzc : c z = c a) :
    ∃ K : SimpleGraph V, ec K = ec G ∧ dc K u < dc G u ∧ K.CliqueFree (r+1) ∧ Outside K u c ∧ Hits K u c := by
  let K := (G \ edge u a) ⊔ edge a b
  have han := hua.ne.symm
  have hbn := hub.ne.symm
  have hab := ne_of_apply_ne c hcol
  have hadj (x y) : K.Adj x y ↔ (G.Adj x y ∧ ¬(edge u a).Adj x y) ∨ (edge a b).Adj x y := Iff.rfl
  have ha' (x y) : (edge u a).Adj x y ↔ (x = u ∧ y = a) ∨ (x = a ∧ y = u) := by rw [edge_adj]; grind
  have hb' (x y) : (edge a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by rw [edge_adj]; grind
  have hKa (x) : K.Adj u x ↔ G.Adj u x ∧ x ≠ a := by simp [hadj, ha', hb', hua.ne, hub.ne]
  have hKO : Outside K u c := by
    intro x y hx hy hxy
    rw [hadj, hb'] at hxy
    grind
  refine ⟨K, del_add_ec G hua hnab hab, ?_, ?_, hKO, ?_⟩
  · have hset : K.neighborSet u = G.neighborSet u \ {a} := by ext x; simp [hKa]
    change (K.neighborSet u).ncard < (G.neighborSet u).ncard
    rw [hset]
    exact Set.ncard_sdiff_singleton_lt_of_mem hua
  · intro s hs
    by_cases hu : u ∈ s
    · have ha : a ∉ s := fun hm => (hKa a).1 (hs.1 hu hm hua.ne) |>.2 rfl
      apply hf (t := s)
      refine ⟨?_, hs.2⟩
      intro x hx y hy hxy
      have h := hs.1 hx hy hxy
      rw [hadj, hb'] at h
      grind
    · obtain ⟨x,hx,y,hy,hne,he⟩ := finset_eq_color c (by rw [hs.2]; omega)
      exact hKO (fun hh => hu (hh ▸ hx)) (fun hh => hu (hh ▸ hy)) (hs.1 hx hy hne) he
  · intro i
    by_cases hi : i = c a
    · exact ⟨z, (hKa z).2 ⟨huz,hza⟩, hzc.trans hi.symm⟩
    · obtain ⟨x,hx,he⟩ := hhit i
      exact ⟨x, (hKa x).2 ⟨hx, fun h => hi (he.symm.trans (congrArg c h))⟩, he⟩
lemma terminal {n r : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} {c : Fin n → Fin r}
    (hf : G.CliqueFree (r+1)) (hout : Outside G u c) (hhit : Hits G u c) :
    ∃ K : SimpleGraph (Fin n), ec G ≤ ec K ∧ Outside K u c ∧
    ∃ a b, K.Adj u a ∧ K.Adj u b ∧ c a ≠ c b ∧ ¬K.Adj a b ∧
      (∀ x, K.Adj u x → c x = c a → x = a) ∧ (∀ x, K.Adj u x → c x = c b → x = b) := by
  let good : Finset (SimpleGraph (Fin n)) := univ.filter fun K => ec G ≤ ec K ∧ K.CliqueFree (r+1) ∧ Outside K u c ∧ Hits K u c
  have hG : G ∈ good := mem_filter.mpr ⟨mem_univ _, le_rfl,hf,hout,hhit⟩
  obtain ⟨K,hK,hmin⟩ := good.exists_min_image (fun K => dc K u) ⟨G,hG⟩
  have ⟨he,hf',ho,hh⟩ := (mem_filter.mp hK).2
  obtain ⟨a,b,ha,hb,hab,hn⟩ := nonadj_transversal hf' hh
  refine ⟨K,he,ho,a,b,ha,hb,hab,hn,?_,?_⟩
  · intro x hx hc
    by_contra hne
    obtain ⟨L,hL,hlt,hLf,hLo,hLh⟩ := switch hf' ho hh ha hb hn hab hx hne hc
    exact (not_lt_of_ge (hmin L (mem_filter.mpr ⟨mem_univ _, hL ▸ he,hLf,hLo,hLh⟩))) hlt
  · intro x hx hc
    by_contra hne
    obtain ⟨L,hL,hlt,hLf,hLo,hLh⟩ := switch hf' ho hh hb ha (fun h => hn h.symm) hab.symm hx hne hc
    exact (not_lt_of_ge (hmin L (mem_filter.mpr ⟨mem_univ _, hL ▸ he,hLf,hLo,hLh⟩))) hlt

def partG {V I : Type*} (c : V → I) : SimpleGraph V := (completeGraph I).comap c
@[simp] lemma partG_adj {V I : Type*} {c : V → I} {x y : V} : (partG c).Adj x y ↔ c x ≠ c y := Iff.rfl
abbrev fiber {V I : Type*} (c : V → I) (i : I) : Set V := {x | c x = i}
lemma part_dc {n r : ℕ} (c : Fin n → Fin r) (x : Fin n) : dc (partG c) x + (fiber c (c x)).ncard = n := by
  have hf : (partG c).neighborSet x = (fiber c (c x))ᶜ := by ext y; simp [fiber, ne_comm]
  change ((partG c).neighborSet x).ncard + _ = _
  rw [hf]
  simpa using Set.ncard_compl_add_ncard (fiber c (c x))
lemma part_sum {n r : ℕ} (c : Fin n → Fin r) : ∑ i : Fin r, (fiber c i).ncard = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin r))) (f := c) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro i hi
  let f := univ.filter fun x => c x = i
  have hs : (f : Set (Fin n)) = fiber c i := by ext; simp [f, fiber]
  rw [← hs, Set.ncard_coe_finset]
lemma part_cliqueFree {n r : ℕ} (c : Fin n → Fin r) : (partG c).CliqueFree (r+1) := Colorable.cliqueFree ⟨Coloring.mk c (by simp)⟩ (by omega)
lemma part_move {n r : ℕ} (c : Fin n → Fin r) {a b : Fin n} (h : c a ≠ c b) :
    ec (partG (Function.update c b (c a))) + (fiber c (c a)).ncard + 1 = ec (partG c) + (fiber c (c b)).ncard := by
  have hh : (partG c).replaceVertex a b = partG (Function.update c b (c a)) := by
    ext x y
    by_cases hx : x = b <;> by_cases hy : y = b <;> simp [replaceVertex, hx, hy, Function.update]
  have ha := part_dc c a
  have hb := part_dc c b
  have hle := (partG c).degree_le_card_edgeFinset b
  rw [← ec_eq, ← dc_eq] at hle
  have H := (partG c).card_edgeFinset_replaceVertex_of_adj (partG_adj.mpr h)
  simp only [← ec_eq, ← dc_eq, hh] at H
  have hp : 0 < dc (partG c) a := (Set.ncard_pos (s := (partG c).neighborSet a)).mpr ⟨b, partG_adj.mpr h⟩
  omega
lemma part_deficit {n r : ℕ} (c : Fin n → Fin r) {b : Fin n} : ec (partG c) + (n / r - (fiber c (c b)).ncard) ≤ ec (turanGraph n r) := by
  let q := n / r
  change ec (partG c) + (q - (fiber c (c b)).ncard) ≤ _
  by_cases h : q ≤ (fiber c (c b)).ncard
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; exact tbound (part_cliqueFree c)
  have hx : ∃ i : Fin r, q < (fiber c i).ncard := by
    by_contra! hn
    have hh := sum_lt_sum (s := (univ : Finset (Fin r))) (f := fun i => (fiber c i).ncard)
      (g := fun _ => q) (fun i _ => hn i) ⟨c b, mem_univ _, by omega⟩
    rw [part_sum] at hh
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
    exact (not_lt_of_ge (Nat.mul_div_le n r)) (by simpa [q, Nat.mul_comm] using hh)
  obtain ⟨i,hi⟩ := hx
  obtain ⟨a,ha⟩ := (Set.ncard_pos (s := fiber c i)).mp (by omega)
  change c a = i at ha
  have hab : c b ≠ c a := by intro he; rw [← ha, ← he] at hi; omega
  have HM := part_move c hab
  have HB := tbound (part_cliqueFree (Function.update c a (c b)))
  rw [← ha] at hi
  omega
lemma terminal_bound {n r : ℕ} {K : SimpleGraph (Fin n)} {u a b : Fin n} (c : Fin n → Fin r)
    (ho : Outside K u c) (ha : K.Adj u a) (hb : K.Adj u b) (hab : c a ≠ c b) (hn : ¬K.Adj a b)
    (huniq : ∀ x, K.Adj u x → c x = c a → x = a) (huniq' : ∀ x, K.Adj u x → c x = c b → x = b) :
    ec K + n/r ≤ ec (turanGraph n r) + 1 := by
  let d := Function.update c u (c a)
  let P := partG d
  let D := P \ K
  have hu : d u = c a := by simp [d]
  have hd (v : Fin n) (hv : v ≠ u) : d v = c v := by simp [d, hv]
  have hble : K \ P ≤ edge u a := by
    intro x y h
    have he : d x = d y := by by_contra hne; exact h.2 (partG_adj.mpr hne)
    by_cases hx : x = u
    · subst x
      have hy := h.1.ne.symm
      rw [hu, hd y hy] at he
      obtain rfl := huniq _ h.1 he.symm
      exact (edge_adj ..).2 ⟨Or.inl ⟨rfl,rfl⟩,ha.ne⟩
    by_cases hy : y = u
    · subst y
      rw [hu, hd x hx] at he
      obtain rfl := huniq _ h.1.symm he
      exact (edge_adj ..).2 ⟨Or.inr ⟨rfl,rfl⟩,ha.ne.symm⟩
    exact (ho hx hy h.1 ((hd x hx).symm.trans (he.trans (hd y hy)))).elim
  have hbd := ec_le hble
  rw [ec_edge ha.ne] at hbd
  have hfs : fiber d (d b) \ {b} ⊆ D.neighborSet u := by
    intro x hx
    have he : d x = d b := hx.1
    have hne : x ≠ u := by intro h; rw [h, hu, hd b hb.ne.symm] at he; exact hab he
    have hnx : ¬ K.Adj u x := by
      intro hh
      have hh' : c x = c b := by rwa [hd x hne, hd b hb.ne.symm] at he
      exact hx.2 (huniq' x hh hh')
    exact ⟨partG_adj.mpr (fun eq => hab (hu.symm.trans (eq.trans (he.trans (hd b hb.ne.symm))))), hnx⟩
  have hde : edge a b ≤ D.deleteIncidenceSet u := by
    apply (edge_le_iff _).2
    right
    rw [deleteIncidenceSet_adj]
    exact ⟨⟨partG_adj.mpr (by simpa [hd a ha.ne.symm, hd b hb.ne.symm] using hab), hn⟩,ha.ne.symm,hb.ne.symm⟩
  have hed := ec_le hde
  rw [ec_edge (ne_of_apply_ne c hab)] at hed
  have hdS := ec_del_inc D u
  have hfs' := Set.ncard_le_ncard hfs
  rw [Set.ncard_sdiff (by simp [fiber]), Set.ncard_singleton] at hfs'
  have hrel := ec_diffs K P
  have hpd := part_deficit d (b := b)
  change ec P + _ ≤ _ at hpd
  change _ ≤ dc D u at hfs'
  change ec K + ec D = _ at hrel
  omega
lemma large_bound {n r : ℕ} {G : SimpleGraph (Fin n)} (hf : G.CliqueFree (r+1)) (hc : ¬G.Colorable r) :
    ec G ≤ ec (turanGraph n r) - n/r + 1 := by
  obtain ⟨H,h₁,h₂,h₃,u,c,h₄⟩ := has_singleton hf hc
  obtain ⟨K,hK,ho,a,b,ha,hb,hab,hn,hua,hub⟩ := terminal h₂ h₄ (hits_of_noncolor h₃ h₄)
  have ht := terminal_bound c ho ha hb hab hn hua hub
  omega

lemma cover_exists {V : Type*} [Fintype V] (B : SimpleGraph V) : ∃ C : Set V, B.IsVertexCover C ∧ C.ncard ≤ ec B := by
  obtain ⟨C,he,hc⟩ := B.vertexCoverNum_exists
  have hh := B.vertexCoverNum_le_encard_edgeSet
  rw [← he, ← Set.coe_ncard_eq_encard, ← Set.coe_ncard_eq_encard] at hh
  exact ⟨C,hc,by exact_mod_cast hh⟩
lemma cover_bound {V : Type*} [Fintype V] {B : SimpleGraph V} {r : ℕ} (hf : Bᶜ.CliqueFree (r+1))
    {C : Set V} (hc : B.IsVertexCover C) : Fintype.card V ≤ r + C.ncard := by
  let s : Finset V := (Cᶜ).toFinset
  have hs : s.card = Cᶜ.ncard := (Set.ncard_eq_toFinset_card' Cᶜ).symm
  have hn : s.card + C.ncard = Fintype.card V := by rw [hs, Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card]
  by_contra! h
  apply hf.mono (show r+1 ≤ s.card by omega) (t := s)
  refine ⟨?_, rfl⟩
  intro x hx y hy hne
  change x ∈ s at hx
  change y ∈ s at hy
  simp only [s, Set.mem_toFinset, Set.mem_compl_iff] at hx hy
  exact ⟨hne, fun ha => (hc ha).elim hx hy⟩
lemma cover_inc {V : Type*} {B : SimpleGraph V} {u : V} {C : Set V}
    (hc : (B.deleteIncidenceSet u).IsVertexCover C) : B.IsVertexCover (insert u C) := by
  intro x y h
  by_cases hx : x = u
  · exact Or.inl (by simp [hx])
  by_cases hy : y = u
  · exact Or.inr (by simp [hy])
  have H := hc (deleteIncidenceSet_adj.mpr ⟨h,hx,hy⟩)
  simpa [hx,hy] using H
lemma few_constraints {V : Type*} [Fintype V] {B : SimpleGraph V} {r : ℕ}
    (hf : Bᶜ.CliqueFree (r+1)) (h : ec B + r ≤ Fintype.card V + 1) :
    (∀ u, dc B u ≤ 2) ∧ (∀ u v, 2 ≤ dc B u → dc (B.deleteIncidenceSet u) v ≤ 1) := by
  constructor
  · intro u
    obtain ⟨C, hc, he⟩ := cover_exists (B.deleteIncidenceSet u)
    have hbc := cover_bound hf (cover_inc hc)
    have hi := Set.ncard_insert_le u C
    have hd := ec_del_inc B u
    omega
  · intro u v hdu
    obtain ⟨C, hc, he⟩ := cover_exists ((B.deleteIncidenceSet u).deleteIncidenceSet v)
    have hbc := cover_bound hf (cover_inc (cover_inc hc))
    have hi := Set.ncard_insert_le u (insert v C)
    have hi' := Set.ncard_insert_le v C
    have hd := ec_del_inc B u
    have hd' := ec_del_inc (B.deleteIncidenceSet u) v
    omega
lemma two_sub {V : Type*} {B : SimpleGraph V} {u a b : V} (ha : B.Adj u a) (hb : B.Adj u b) : ({a,b} : Set V) ⊆ B.neighborSet u := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h <;> subst z <;> assumption
lemma dc_two {V : Type*} [Fintype V] {B : SimpleGraph V} {u a b : V}
    (ha : B.Adj u a) (hb : B.Adj u b) (hne : a ≠ b) : 2 ≤ dc B u := by
  simpa [Set.ncard_pair hne, dc] using Set.ncard_le_ncard (two_sub ha hb)
lemma dc_at_most_two {V : Type*} [Fintype V] {B : SimpleGraph V} {u a b x : V}
    (ha : B.Adj u a) (hb : B.Adj u b) (hne : a ≠ b) (hd : dc B u ≤ 2) (hx : B.Adj u x) : x = a ∨ x = b := by
  have he := Set.eq_of_subset_of_ncard_le (two_sub ha hb) (by simpa [Set.ncard_pair hne] using hd)
  have hx' : x ∈ B.neighborSet u := hx
  rw [← he] at hx'
  simpa using hx'
lemma wedge_leaf {V : Type*} [Fintype V] {B : SimpleGraph V} {u a b : V}
    (ha : B.Adj u a) (hb : B.Adj u b) (hab : a ≠ b) (hn : ¬B.Adj a b)
    (hD : ∀ u v, 2 ≤ dc B u → dc (B.deleteIncidenceSet u) v ≤ 1) :
    (∀ x, B.Adj a x → x = u) ∨ (∀ x, B.Adj b x → x = u) := by
  by_contra! hh
  obtain ⟨⟨x,hax,hxu⟩,⟨y,hby,hyu⟩⟩ := hh
  have hya : y ≠ a := fun he => hn (he ▸ hby).symm
  have hby' : (B.deleteIncidenceSet a).Adj b y := deleteIncidenceSet_adj.mpr ⟨hby,hab.symm,hya⟩
  have hbu' : (B.deleteIncidenceSet a).Adj b u := deleteIncidenceSet_adj.mpr ⟨hb.symm,hab.symm,ha.ne⟩
  have ht := hD a b (dc_two ha.symm hax hxu.symm)
  have hh := dc_two hby' hbu' hyu
  omega
lemma cut_preserves {V : Type*} [Fintype V] {B : SimpleGraph V} {r : ℕ} {u v w : V}
    (h : Bᶜ.CliqueFree (r+1)) (huw : B.Adj u w) (hvw : v ≠ w)
    (hleaf : ∀ x, B.Adj w x → x = u) : (B \ edge u v)ᶜ.CliqueFree (r+1) := by
  intro s hs
  by_cases hu : u ∈ s
  · by_cases hv : v ∈ s
    · have hwn : w ∉ s := by
        intro hm
        have H := hs.1 hu hm huw.ne
        exact H.2 ⟨huw, by rw [edge_adj]; grind [huw.ne]⟩
      have ht : (s.erase u).card + 1 = s.card := by rw [card_erase_of_mem hu]; have := card_pos.mpr ⟨u,hu⟩; omega
      apply h (t := insert w (s.erase u))
      refine ⟨?_,by rw [card_insert_of_notMem (fun hh => hwn (mem_of_mem_erase hh)),ht,hs.2]⟩
      intro x hx y hy hne
      simp only [coe_insert, Set.mem_insert_iff] at hx hy
      refine ⟨hne,?_⟩
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hne rfl).elim
      · exact fun ha => (mem_erase.mp hy).1 (hleaf _ ha)
      · exact fun ha => (mem_erase.mp hx).1 (hleaf _ ha.symm)
      · have hx' := mem_erase.mp hx
        have hy' := mem_erase.mp hy
        intro hxy
        exact (hs.1 hx'.2 hy'.2 hne).2 ⟨hxy,by rw [edge_adj]; grind⟩
    · apply h (t := s)
      refine ⟨?_,hs.2⟩
      intro x hx y hy hne
      refine ⟨hne,fun hab => (hs.1 hx hy hne).2 ⟨hab,?_⟩⟩
      rw [edge_adj]
      grind
  · apply h (t := s)
    refine ⟨?_,hs.2⟩
    intro x hx y hy hne
    refine ⟨hne,fun hab => (hs.1 hx hy hne).2 ⟨hab,?_⟩⟩
    rw [edge_adj]
    grind
lemma cut_matching {V : Type*} [Fintype V] {B : SimpleGraph V} {u v w : V}
    (hv : B.Adj u v) (hw : B.Adj u w) (hvw : v ≠ w) (hU : dc B u ≤ 2)
    (hD : ∀ t, dc (B.deleteIncidenceSet u) t ≤ 1) (hwL : ∀ x, B.Adj w x → x = u) :
    ∀ a b c, (B \ edge u v).Adj a b → (B \ edge u v).Adj a c → b = c := by
  intro a b c hab hac
  by_contra hbc
  by_cases hau : a = u
  · subst a
    have H₁ := dc_at_most_two hv hw hvw hU hab.1
    have H₂ := dc_at_most_two hv hw hvw hU hac.1
    have h₁ : b ≠ v := by intro h; subst b; exact hab.2 ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hv.ne⟩)
    have h₂ : c ≠ v := by intro h; subst c; exact hac.2 ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hv.ne⟩)
    grind
  by_cases hbu : b = u
  · subst b
    have H := dc_at_most_two hv hw hvw hU hab.1.symm
    have ha' : a ≠ v := by intro he; subst a; exact hab.2 ((edge_adj ..).mpr ⟨Or.inr ⟨rfl,rfl⟩,hv.ne.symm⟩)
    exact hbc (hwL c ((H.resolve_left ha') ▸ hac.1)).symm
  by_cases hcu : c = u
  · subst c
    have H := dc_at_most_two hv hw hvw hU hac.1.symm
    have ha' : a ≠ v := by intro he; subst a; exact hac.2 ((edge_adj ..).mpr ⟨Or.inr ⟨rfl,rfl⟩,hv.ne.symm⟩)
    exact hbc (hwL b ((H.resolve_left ha') ▸ hab.1))
  have hb' : (B.deleteIncidenceSet u).Adj a b := deleteIncidenceSet_adj.mpr ⟨hab.1,hau,hbu⟩
  have hc' : (B.deleteIncidenceSet u).Adj a c := deleteIncidenceSet_adj.mpr ⟨hac.1,hau,hcu⟩
  have ht := dc_two hb' hc' hbc
  have := hD a
  omega
lemma cluster_color {V : Type*} [Fintype V] {B : SimpleGraph V} {r : ℕ} (hf : Bᶜ.CliqueFree (r+1))
    (hcl : ∀ u a b, B.Adj u a → B.Adj u b → a ≠ b → B.Adj a b) : Bᶜ.Colorable r := by
  apply color_of_twins hf
  intro s t h
  by_cases hst : s = t
  · rw [hst]
  have hb : B.Adj s t := by by_contra hh; exact h ⟨hst,hh⟩
  ext z
  change Bᶜ.Adj s z ↔ Bᶜ.Adj t z
  rw [compl_adj,compl_adj]
  by_cases hz : z = s
  · subst z; simp [hb.symm]
  by_cases hz' : z = t
  · subst z; simp [hb]
  have hzs : s ≠ z := Ne.symm hz
  have hzt : t ≠ z := Ne.symm hz'
  have H : B.Adj s z ↔ B.Adj t z := ⟨fun he => hcl _ _ _ hb he hzt, fun he => hcl _ _ _ hb.symm he hzs⟩
  simp [H,hzs,hzt]
lemma few_color {V : Type*} [Fintype V] {B : SimpleGraph V} {r : ℕ}
    (hf : Bᶜ.CliqueFree (r+1)) (h : ec B + r ≤ Fintype.card V + 1) : Bᶜ.Colorable r := by
  by_cases hcl : ∀ u a b, B.Adj u a → B.Adj u b → a ≠ b → B.Adj a b
  · exact cluster_color hf hcl
  push Not at hcl
  obtain ⟨u,a,b,ha,hb,hab,hn⟩ := hcl
  obtain ⟨hU,hD⟩ := few_constraints hf h
  have aux (v w : V) (hv : B.Adj u v) (hw : B.Adj u w) (hvW : v ≠ w) (hL : ∀ x, B.Adj w x → x = u) : Bᶜ.Colorable r := by
    have hm := cut_matching hv hw hvW (hU u) (fun t => hD u t (dc_two hv hw hvW)) hL
    have hc := cluster_color (cut_preserves hf hw hvW hL) (fun x y z hxy hxz hn => (hn (hm x y z hxy hxz)).elim)
    exact Colorable.mono_left (compl_le_compl sdiff_le) hc
  rcases wedge_leaf ha hb hab hn hD with hL | hL
  · exact aux b a hb ha hab.symm hL
  · exact aux a b ha hb hab hL
lemma small_turan_nonedge {n r : ℕ} (hr : 0 < r) (hn : n ≤ 2*r) : ec (turanGraph n r)ᶜ = n-r := by
  let f : Fin (n-r) → Sym2 (Fin n) := fun i => s(⟨i.val,by have := i.isLt; omega⟩, ⟨i.val+r,by have := i.isLt; omega⟩)
  have hinj : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · have H := congrArg (Fin.val : Fin n → ℕ) h
      exact Fin.ext H
    · have H := congrArg Fin.val h
      have H' := congrArg Fin.val h'
      dsimp at H H'
      omega
  have hset : (turanGraph n r)ᶜ.edgeSet = Set.range f := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      change (turanGraph n r)ᶜ.Adj x y ↔ _
      rw [compl_adj, turanGraph_adj, not_ne_iff]
      constructor
      · rintro ⟨hne, he⟩
        have hdiv (z : Fin n) : z.val / r ≤ 1 := by
          have Hz : z.val < 2 * r := by have := z.isLt; omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).2 Hz)
        have hx := Nat.mod_add_div x.val r
        have hy := Nat.mod_add_div y.val r
        have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
        have hh : x.val+r = y.val ∨ y.val+r = x.val := by
          have h₁ := hdiv x
          have h₂ := hdiv y
          interval_cases hX : x.val/r <;> interval_cases hY : y.val/r <;> simp [hX,hY] at hx hy <;> omega
        rcases hh with h | h
        · exact ⟨⟨x.val,by have := y.isLt; omega⟩,(Sym2.eq_iff).2 (Or.inl ⟨rfl,Fin.ext h⟩)⟩
        · exact ⟨⟨y.val,by have := x.isLt; omega⟩,(Sym2.eq_iff).2 (Or.inr ⟨rfl,Fin.ext h⟩)⟩
      · rintro ⟨i,hi⟩
        dsimp [f] at hi
        rw [Sym2.eq_iff] at hi
        rcases hi with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> subst x <;> subst y
        all_goals
          refine ⟨?_, by simp⟩
          intro h
          have H := congrArg Fin.val h
          dsimp at H
          omega
  change (turanGraph n r)ᶜ.edgeSet.ncard = _
  rw [hset, Set.ncard_range_of_injective hinj]
  simp
lemma small_bound {n r : ℕ} (hr : 0 < r) (hn : r ≤ n) (hn' : n ≤ 2*r) {G : SimpleGraph (Fin n)}
    (hf : G.CliqueFree (r+1)) (hc : ¬G.Colorable r) : ec G ≤ ec (turanGraph n r) - 2 := by
  have h₁ := ec_compl G
  have h₂ := ec_compl (turanGraph n r)
  rw [small_turan_nonedge hr hn'] at h₂
  by_contra h
  have hx : ec Gᶜ + r ≤ Fintype.card (Fin n) + 1 := by rw [Fintype.card_fin]; omega
  exact hc (by simpa using few_color (B := Gᶜ) (by simpa using hf) hx)

def bad {V I : Type*} (c : V → I) (u a b : V) : Set (Sym2 V) := insert s(a,b) ((fun x => s(u,x)) '' (fiber c (c b) \ {b}))
def witnessG {V I : Type*} (c : V → I) (u a b : V) : SimpleGraph V := ((partG c).deleteEdges (bad c u a b)) ⊔ edge u a
lemma bad_mem {V I : Type*} (c : V → I) (u a b x y : V) : s(x,y) ∈ bad c u a b ↔
    (x = a ∧ y = b ∨ x = b ∧ y = a) ∨ (x = u ∧ c y = c b ∧ y ≠ b ∨ y = u ∧ c x = c b ∧ x ≠ b) := by
  simp only [bad, fiber, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff, Sym2.eq_iff]
  grind
lemma wadj {V I : Type*} (c : V → I) (u a b x y : V) : (witnessG c u a b).Adj x y ↔
    (c x ≠ c y ∧ ¬((x = a ∧ y = b ∨ x = b ∧ y = a) ∨ (x = u ∧ c y = c b ∧ y ≠ b ∨ y = u ∧ c x = c b ∧ x ≠ b))) ∨
       (x = u ∧ y = a ∨ x = a ∧ y = u) ∧ x ≠ y := by
  simp only [witnessG, sup_adj, deleteEdges_adj, partG_adj, bad_mem, edge_adj]
lemma witness_ec {V I : Type*} [Fintype V] (c : V → I) {u a b : V}
    (ha : c a = c u) (hab : c a ≠ c b) (hau : u ≠ a) : ec (witnessG c u a b) + (fiber c (c b)).ncard = ec (partG c) + 1 := by
  have hub : u ≠ b := by grind
  have hbs : bad c u a b ⊆ (partG c).edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => simp only [bad_mem, mem_edgeSet, partG_adj]; grind
  have hbn : s(a,b) ∉ (fun x => s(u,x)) '' (fiber c (c b) \ {b}) := by
    simp only [Set.mem_image, Sym2.eq_iff]
    grind
  have hcount : (bad c u a b).ncard = (fiber c (c b)).ncard := by
    unfold bad
    rw [Set.ncard_insert_of_notMem hbn, Set.ncard_image_of_injective _ (by intro x y hxy; rw [Sym2.eq_iff] at hxy; grind)]
    exact Set.ncard_sdiff_singleton_add_one (by simp [fiber])
  have huan : ¬((partG c).deleteEdges (bad c u a b)).Adj u a := by simp [ha]
  unfold witnessG
  simp only [ec_eq]
  rw [card_edgeFinset_sup_edge _ huan hau]
  simp only [← ec_eq]
  change ((partG c).deleteEdges (bad c u a b)).edgeSet.ncard + 1 + _ = (partG c).edgeSet.ncard + 1
  rw [edgeSet_deleteEdges, Set.ncard_sdiff hbs, hcount]
  have hh := Set.ncard_le_ncard hbs
  rw [hcount] at hh
  omega
lemma witness_free {V : Type*} {r : ℕ} (c : V → Fin r) {u a b : V}
    (ha : c a = c u) (hab : c a ≠ c b) : (witnessG c u a b).CliqueFree (r+1) := by
  intro s hs
  obtain ⟨x,hx,y,hy,hne,he⟩ := finset_eq_color c (by rw [hs.2]; omega)
  have hxy := hs.1 hx hy hne
  have hpair : (x = u ∧ y = a) ∨ (x = a ∧ y = u) := by rw [wadj] at hxy; tauto
  have hu : u ∈ s := by grind
  have ha' : a ∈ s := by grind
  have hsa : Set.InjOn c (↑(s.erase u) : Set V) := by
    intro v hv w hw heq
    change v ∈ s.erase u at hv
    change w ∈ s.erase u at hw
    have hv' := mem_erase.mp hv
    have hw' := mem_erase.mp hw
    by_contra hn
    have hh := hs.1 hv'.2 hw'.2 hn
    rw [wadj] at hh
    grind
  have hcard : ((s.erase u).image c).card = r := by rw [card_image_of_injOn hsa, card_erase_of_mem hu, hs.2]; omega
  have huniv : (s.erase u).image c = univ := Finset.eq_univ_of_card _ (by simpa using hcard)
  obtain ⟨v,hv,hcv⟩ := mem_image.mp (show c b ∈ (s.erase u).image c by simp [huniv])
  have hv' := mem_erase.mp hv
  have huv := hs.1 hu hv'.2 hv'.1.symm
  have hvb : v = b := by rw [wadj] at huv; grind
  subst v
  have H := hs.1 ha' hv'.2 (ne_of_apply_ne c hab)
  rw [wadj] at H
  have hbu : b ≠ u := by grind
  grind
lemma last_equal {r : ℕ} (a : Fin r) (h : Fin.last r = a.castSucc) : False := by
  have H := congrArg Fin.val h
  simp at H
  have := a.isLt
  omega
set_option maxHeartbeats 1000000 in
lemma witness_colors {V : Type*} {r : ℕ} (c : V → Fin r) {u a b x y : V}
    (ha : c a = c u) (hx : c x = c u) (hy : c y = c b) (hab : c a ≠ c b)
    (hau : u ≠ a) (hxu : x ≠ u) (hxa : x ≠ a) (hyb : y ≠ b) (sur : Function.Surjective c) :
    (witnessG c u a b).Colorable (r+1) ∧ ¬(witnessG c u a b).Colorable r := by
  constructor
  · refine ⟨Coloring.mk (fun v => if v = u then Fin.last r else (c v).castSucc) ?_⟩
    intro z w had he
    by_cases hz : z = u <;> by_cases hw : w = u
    · exact had.ne (hz.trans hw.symm)
    · exact last_equal (c w) (by simpa [hz,hw] using he)
    · exact last_equal (c z) (by simpa [hz,hw] using he.symm)
    · simp [hz, hw] at he
      rw [wadj] at had
      grind
  rintro ⟨C⟩
  let i := c u
  let j := c b
  have hij : i ≠ j := by change c u ≠ c b; rwa [← ha]
  let f : Fin r → V := fun k => if k = i then a else if k = j then y else (sur k).choose
  have hfc (k : Fin r) : c (f k) = k := by
    by_cases hi : k = i
    · simp [f,hi,i,ha]
    by_cases hj : k = j
    · rw [show f k = y by simp [f,hj,hij.symm], hj]; exact hy
    simp [f, hi, hj, (sur k).choose_spec]
  have hfi : f i = a := by simp [f]
  have hfj : f j = y := by simp [f, hij.symm]
  have hfnu (k : Fin r) : f k ≠ u := by
    by_cases h : k = i
    · simpa [h, hfi] using hau.symm
    intro he
    exact h ((hfc k).symm.trans (congrArg c he))
  have hfnb (k : Fin r) : f k ≠ b := by
    by_cases h : k = j
    · simpa [h, hfj] using hyb
    intro he
    exact h ((hfc k).symm.trans (congrArg c he))
  have hp : Pairwise fun k l => (witnessG c u a b).Adj (f k) (f l) := by
    intro k l hkl
    have hn : c (f k) ≠ c (f l) := by simpa [hfc] using hkl
    rw [wadj]
    grind [hfnu k, hfnu l, hfnb k, hfnb l]
  have hiC : Function.Injective (C ∘ f) := fun k l h => by by_contra hn; exact C.valid (hp hn) h
  have hsC := (Finite.injective_iff_surjective (f := C ∘ f)).mp hiC
  have htwo (v : V) (hv : c v = i ∨ c v = j) : C v = C a ∨ C v = C y := by
    obtain ⟨k,hk⟩ := hsC (C v)
    by_cases hki : k = i
    · left; simpa [hki, hfi, Function.comp_def] using hk.symm
    by_cases hkj : k = j
    · right; simpa [hkj, hfj, Function.comp_def] using hk.symm
    have hdiff : c v ≠ c (f k) := by rw [hfc]; grind
    have hnua : f k ≠ a := by intro he; exact hki ((hfc k).symm.trans ((congrArg c he).trans ha))
    have hadd : (witnessG c u a b).Adj v (f k) := by
      rw [wadj]
      have hu' := hfnu k
      have hb' := hfnb k
      have hc' := hfc k
      grind
    exact (C.valid hadd hk.symm).elim
  have hu' := htwo u (Or.inl rfl)
  have hx' := htwo x (Or.inl hx)
  have hb' := htwo b (Or.inr rfl)
  have A : (witnessG c u a b).Adj u a := by rw [wadj]; grind
  have D : (witnessG c u a b).Adj y x := by rw [wadj]; grind
  have E : (witnessG c u a b).Adj x b := by rw [wadj]; grind
  have F : (witnessG c u a b).Adj b u := by rw [wadj]; grind
  have hA := C.valid A
  have hD := C.valid D
  have hE := C.valid E
  have hF := C.valid F
  grind
lemma wit {n r : ℕ} (c : Fin n → Fin r) {u a b x y : Fin n}
    (ha : c a = c u) (hx : c x = c u) (hy : c y = c b) (hab : c a ≠ c b)
    (hau : u ≠ a) (hxu : x ≠ u) (hxa : x ≠ a) (hyb : y ≠ b) (hs : Function.Surjective c) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree (r+1) ∧ G.chromaticNumber = ((r+1 : ℕ) : ENat) ∧
      1 ≤ ec G ∧ ec G + (fiber c (c b)).ncard = ec (partG c) + 1 := by
  refine ⟨witnessG c u a b, witness_free c ha hab, chromaticNumber_eq_iff_colorable_not_colorable.mpr (witness_colors c ha hx hy hab hau hxu hxa hyb hs), ?_, witness_ec c ha hab hau⟩
  have h := ec_le (show edge u a ≤ witnessG c u a b from le_sup_right)
  rwa [ec_edge hau] at h

def natColor {n r : ℕ} (hr : 0 < r) (x : Fin n) : Fin r := ⟨x.val % r, Nat.mod_lt _ hr⟩
lemma modColor_eq {n r : ℕ} {hr : 0 < r} {x : Fin n} {i : Fin r} : natColor hr x = i ↔ x.val % r = i.val := Fin.ext_iff
lemma colorGraph {n r : ℕ} (hr : 0 < r) : partG (natColor (n := n) hr) = turanGraph n r := by
  ext x y
  simp [turanGraph_adj, natColor, Fin.ext_iff]
lemma natColor_fiber {n r : ℕ} (hr : 0 < r) (i : Fin r) :
    (fiber (natColor (n := n) hr) i).ncard = n / r + if i.val < n % r then 1 else 0 := by
  let d := n/r + if i.val < n%r then 1 else 0
  have bound (k : ℕ) : i.val + r*k < n ↔ k < d := by
    have h := Nat.mod_add_div n r
    have h' := Nat.mod_lt n hr
    have hi := i.isLt
    constructor
    · intro hlt
      by_contra! hn
      by_cases hc : i.val < n%r
      · have H : n/r + 1 ≤ k := by simpa [d,hc] using hn
        have hmult := Nat.mul_le_mul_left r H
        rw [Nat.mul_add, Nat.mul_one] at hmult
        omega
      · have H : n/r ≤ k := by simpa [d,hc] using hn
        have hmult := Nat.mul_le_mul_left r H
        omega
    · intro hlt
      by_cases hc : i.val < n%r
      · have H : k ≤ n/r := by simpa [d,hc,Nat.lt_succ_iff] using hlt
        have hmult := Nat.mul_le_mul_left r H
        omega
      · have H : k+1 ≤ n/r := by simpa [d,hc,Nat.succ_le_iff] using hlt
        have hmult := Nat.mul_le_mul_left r H
        rw [Nat.mul_add, Nat.mul_one] at hmult
        omega
  let f : Fin d → Fin n := fun k => ⟨i.val + r*k.val, (bound _).2 k.isLt⟩
  have hmod (k : ℕ) : (i.val + r*k) % r = i.val := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hf (k : Fin d) : f k ∈ fiber (natColor hr) i := by apply Fin.ext; exact hmod _
  let g : Fin d → fiber (natColor (n := n) hr) i := fun k => ⟨f k, hf k⟩
  have hi : Function.Injective g := by
    intro a b h
    have H : i.val + r*a.val = i.val + r*b.val := congrArg (fun x => (x.val : Fin n).val) h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel H)
  have hs : Function.Surjective g := by
    intro x
    have hx : x.val.val % r = i.val := congrArg Fin.val x.prop
    have h := Nat.mod_add_div x.val.val r
    rw [hx] at h
    refine ⟨⟨x.val.val/r, (bound _).1 (h.symm ▸ x.val.isLt)⟩, ?_⟩
    exact Subtype.ext (Fin.ext h)
  change Nat.card (fiber (natColor (n := n) hr) i) = d
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩)]
  simp
lemma large_witness {n r : ℕ} (hr : 3 ≤ r) (hn : 2*r+1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree (r+1) ∧ G.chromaticNumber = ((r+1 : ℕ) : ENat) ∧ ec G = ec (turanGraph n r) - n/r + 1 := by
  let c := natColor (n := n) (r := r) (by omega)
  let u : Fin n := ⟨2*r, by omega⟩
  let a : Fin n := ⟨0, by omega⟩
  let x : Fin n := ⟨r, by omega⟩
  let b : Fin n := ⟨r-1, by omega⟩
  let y : Fin n := ⟨(r-1)+r, by omega⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨r-1, by omega⟩
  have hu : c u = i := by simp [c,u,i,modColor_eq]
  have ha : c a = i := by simp [c,a,i,modColor_eq]
  have hx : c x = i := by simp [c,x,i,modColor_eq]
  have hb : c b = j := by simpa [c,b,j,modColor_eq] using Nat.mod_eq_of_lt (show r-1 < r by omega)
  have hy : c y = j := by simpa [c,y,j,modColor_eq] using Nat.mod_eq_of_lt (show r-1 < r by omega)
  have hab : c a ≠ c b := by rw [ha,hb]; intro h; have H := congrArg Fin.val h; dsimp [i,j] at H; omega
  have hneU : u ≠ a := by intro h; have H := congrArg Fin.val h; dsimp [u,a] at H; omega
  have hneX : x ≠ u := by intro h; have H := congrArg Fin.val h; dsimp [x,u] at H; omega
  have hneX' : x ≠ a := by intro h; have H := congrArg Fin.val h; dsimp [x,a] at H; omega
  have hneY : y ≠ b := by intro h; have H := congrArg Fin.val h; dsimp [y,b] at H; omega
  have hs : Function.Surjective c := by
    intro k
    refine ⟨⟨k.val,by have := k.isLt; omega⟩, ?_⟩
    simpa [c,modColor_eq] using Nat.mod_eq_of_lt k.isLt
  obtain ⟨G,hG,hC,hpos,hcount⟩ := wit c (ha.trans hu.symm) (hx.trans hu.symm) (hy.trans hb.symm) hab hneU hneX hneX' hneY hs
  have hc : (fiber c (c b)).ncard = n/r := by
    rw [hb]
    unfold c
    rw [natColor_fiber, if_neg (show ¬ j.val < n%r by have := Nat.mod_lt n (show 0 < r by omega); dsimp [j]; omega),add_zero]
  rw [hc, colorGraph] at hcount
  exact ⟨G,hG,hC,by omega⟩
lemma small_witness {n r : ℕ} (hr : 3 ≤ r) (hn : r+3 ≤ n) (hn' : n ≤ 2*r) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree (r+1) ∧ G.chromaticNumber = ((r+1 : ℕ) : ENat) ∧ ec G = ec (turanGraph n r) - 2 := by
  let c := natColor (n := n) (r := r) (by omega)
  let u : Fin n := ⟨2+r, by omega⟩
  let a : Fin n := ⟨0, by omega⟩
  let x : Fin n := ⟨r, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let y : Fin n := ⟨1+r, by omega⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  let k : Fin r := ⟨2, by omega⟩
  have hu : c u = k := by simpa [c,u,k,modColor_eq] using Nat.mod_eq_of_lt (show 2 < r by omega)
  have ha : c a = i := by simp [c,a,i,modColor_eq]
  have hx : c x = i := by simp [c,x,i,modColor_eq]
  have hb : c b = j := by simpa [c,b,j,modColor_eq] using Nat.mod_eq_of_lt (show 1 < r by omega)
  have hy : c y = j := by simpa [c,y,j,modColor_eq] using Nat.mod_eq_of_lt (show 1 < r by omega)
  have hneU : u ≠ a := by intro h; have H := congrArg Fin.val h; dsimp [u,a] at H; omega
  have hneX : x ≠ u := by intro h; have H := congrArg Fin.val h; dsimp [x,u] at H; omega
  have hneX' : x ≠ a := by intro h; have H := congrArg Fin.val h; dsimp [x,a] at H; omega
  have hneY : y ≠ b := by intro h; have H := congrArg Fin.val h; dsimp [y,b] at H; omega
  have hneB : b ≠ u := by intro h; have H := congrArg Fin.val h; dsimp [b,u] at H; omega
  have hneY' : y ≠ u := by intro h; have H := congrArg Fin.val h; dsimp [y,u] at H; omega
  have hik : i ≠ k := by intro h; have H := congrArg Fin.val h; dsimp [i,k] at H; omega
  have hij : i ≠ j := by intro h; have H := congrArg Fin.val h; dsimp [i,j] at H; omega
  have hkj : k ≠ j := by intro h; have H := congrArg Fin.val h; dsimp [k,j] at H; omega
  have hc (v : Fin r) (hv : v.val ≤ 2) : (fiber c v).ncard = 2 := by
    unfold c
    rw [natColor_fiber]
    by_cases he : n = 2*r
    · simp [he, Nat.mul_comm, Nat.pos_iff_ne_zero.mp (show 0 < r by omega)]
    · have hd : n/r = 1 := by
        have hm₁ := (Nat.le_div_iff_mul_le (show 0 < r by omega)).2 (show 1*r ≤ n by omega)
        have hm₂ := (Nat.div_lt_iff_lt_mul (show 0 < r by omega)).2 (show n < 2*r by omega)
        omega
      have hm := Nat.mod_add_div n r
      rw [hd,Nat.mul_one] at hm
      simp [hd, show v.val < n%r by omega]
  have hpart := part_move c (a := a) (b := u) (by rwa [ha,hu])
  rw [ha,hu,hc i (by change (0 : ℕ) ≤ 2; omega), hc k (by change (2 : ℕ) ≤ 2; omega),colorGraph] at hpart
  let d := Function.update c u i
  have hp : ec (partG d) + 1 = ec (turanGraph n r) := by
    change ec (partG d) + 2 + 1 = ec (turanGraph n r) + 2 at hpart
    omega
  have hd (v : Fin n) (h : v ≠ u) : d v = c v := by simp [d,h]
  have hdu : d u = i := by simp [d]
  have hdb : d b = j := (hd b hneB).trans hb
  have hdY : d y = j := (hd y hneY').trans hy
  have hda : d a = i := (hd a hneU.symm).trans ha
  have hdx : d x = i := (hd x hneX).trans hx
  have hs : Function.Surjective d := by
    intro z
    let v : Fin n := ⟨z.val,by have := z.isLt; omega⟩
    have hv : v ≠ u := by intro h; have H := congrArg Fin.val h; dsimp [v,u] at H; have := z.isLt; omega
    refine ⟨v, (hd v hv).trans ?_⟩
    simpa [c,v,modColor_eq] using Nat.mod_eq_of_lt z.isLt
  obtain ⟨G,hG,hC,hpos,hcount⟩ := wit d (hda.trans hdu.symm) (hdx.trans hdu.symm) (hdY.trans hdb.symm) (by rwa [hda,hdb]) hneU hneX hneX' hneY hs
  have heq : fiber d j = fiber c j := by
    ext z
    change d z = j ↔ c z = j
    by_cases hz : z = u
    · subst z; simp [hdu,hu,hij,hkj]
    · rw [hd z hz]
  rw [hdb,heq,hc j (by change (1 : ℕ) ≤ 2; omega)] at hcount
  exact ⟨G,hG,hC,by omega⟩
end OMA.Stab145451

open OMA.Stab145451 in
theorem OMA.solution : type_of% @OMA.S_mo_145451.main := by
  intro r hr
  refine ⟨r+1, le_rfl, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, large_witness hr hn⟩
    intro G hf hc
    exact large_bound hf (chromaticNumber_eq_iff_colorable_not_colorable.mp hc).2
  · intro n hn hn'
    refine ⟨?_, small_witness hr hn hn'⟩
    intro G hf hc
    exact small_bound (by omega) (by omega) hn' hf (chromaticNumber_eq_iff_colorable_not_colorable.mp hc).2

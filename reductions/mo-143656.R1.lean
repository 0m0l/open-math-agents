import OMAStatements.S_mo_143656

/-!
# Six-cliques in Royle's three-layer coloring problem

In a six-clique, three labels occur four times each, one in each layer. Every vertex
uses two of these labels and one private label. The six private labels come in pairs,
one pair per layer. They are the only labels that can also occur outside the clique.

On deleting the clique, its vertices therefore have lists of at least three available
colors. Hall's theorem reduces extension to three possible obstructions. A color can
be forbidden at all six vertices, two colors at five vertices, or three colors at four
vertices. H2 asks for a recoloring of the remaining vertices that removes all three
obstructions. H1 concerns induced subgraphs with minimum degree six or more that have
no six-clique.

Gordon Royle posed the question at https://mathoverflow.net/questions/143656.
The intersecting triple system is a special case of the home-base structures of
Haxell, Narins and Szabó. See https://arxiv.org/abs/1401.0171.
Aharoni et al. use the degree-four configuration in Section 5 of *Ramsey-nice families
of graphs*. See https://www.math.tau.ac.il/~nogaa/PDFS/nice5.pdf.
The proof below derives the structure from the layer sizes and uses Mathlib's finite
Hall theorem, formalized by Alena Gusakov, Bhavik Mehta and Kyle Miller.
-/

namespace OMA.R_mo_143656_R1

open Finset

private theorem third_unique (a b c d : Fin 3) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  omega

/-- At a fixed vertex of a six-clique, some other vertex agrees in two layers. -/
private theorem double_agreement {k : ℕ} (L : Fin 3 → Fin (4 * k) → Fin k)
    (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (inj : Function.Injective (fun v i => L i v)) (Q : Finset (Fin (4 * k)))
    (six : Q.card = 6) (clique : (Q : Set _).Pairwise (fun x y => ∃ i, L i x = L i y))
    (v : Fin (4 * k)) (hv : v ∈ Q) :
    ∃ w ∈ Q, w ≠ v ∧ ∃ i j : Fin 3, i ≠ j ∧ L i w = L i v ∧ L j w = L j v := by
  classical
  let A := Q.erase v
  have count : Fintype.card A = 5 := by
    rw [Fintype.card_coe, show A = Q.erase v from rfl, card_erase_of_mem hv, six]
  have inQ (x : A) : x.val ∈ Q := mem_of_mem_erase x.property
  have off (x : A) : x.val ≠ v := ne_of_mem_erase x.property
  have varies (i : Fin 3) (a : Fin k) : ¬ ∀ x : A, L i x.val = a := by
    intro constant
    let f (x : A) : {w // L i w = a} := ⟨x.val, constant x⟩
    have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun w : {w // L i w = a} => w.val) h)
    have bound := Fintype.card_le_of_injective f hf
    rw [count, ← Nat.card_eq_fintype_card, size] at bound
    omega
  by_contra noMate
  have touches (x : A) : ∃ i, L i x.val = L i v := clique (inQ x) hv (off x)
  choose side hside using touches
  have only (x : A) (i : Fin 3) (h : L i x.val = L i v) : i = side x := by
    by_contra ne
    exact noMate ⟨x, inQ x, off x, i, side x, ne, h, hside x⟩
  -- Vertices assigned to different layers must agree in the remaining layer.
  have cross (p q : A) (r : Fin 3) (different : side p ≠ side q)
      (rp : r ≠ side p) (rq : r ≠ side q) : L r p.val = L r q.val := by
    have pq : p.val ≠ q.val := fun h => different (congrArg side (Subtype.ext h))
    obtain ⟨s, hs⟩ := clique (inQ p) (inQ q) pq
    have sp : s ≠ side p := by
      intro eq
      subst s
      exact different (only q _ (hs.symm.trans (hside p)))
    have sq : s ≠ side q := by
      intro eq
      subst s
      exact different (only p _ (hs.trans (hside q))).symm
    rwa [third_unique _ _ _ _ different sp sq rp rq] at hs
  obtain ⟨p, q, pq, same⟩ := Fintype.exists_ne_map_eq_of_card_lt side (by simp [count])
  have differs : ¬ ∀ j, L j p.val = L j q.val := fun h => pq (Subtype.ext (inj (funext h)))
  obtain ⟨j, hj⟩ := Classical.not_forall.mp differs
  have jp : j ≠ side p := by
    intro eq
    subst j
    exact hj ((hside p).trans (by simpa [same] using (hside q).symm))
  -- A third occupied side would force p and q to agree at j as well.
  have two (z : A) : side z = side p ∨ side z = j := by
    by_contra! h
    have h₁ := cross p z j (Ne.symm h.1) jp (Ne.symm h.2)
    have h₂ := cross q z j (by simpa [← same] using Ne.symm h.1)
      (by simpa [← same] using jp) (Ne.symm h.2)
    exact hj (h₁.trans h₂.symm)
  have occupied : ∃ z : A, side z ≠ side p := by
    by_contra! h
    exact varies (side p) (L (side p) v) (fun x => by simpa [h x] using hside x)
  obtain ⟨z, hz⟩ := occupied
  have zj := (two z).resolve_left hz
  have spare : ∀ a b : Fin 3, ∃ r : Fin 3, r ≠ a ∧ r ≠ b := by decide
  obtain ⟨r, rp, rj⟩ := spare (side p) j
  have rz : r ≠ side z := by simpa [zj] using rj
  exact varies r (L r p.val) fun x => by
    rcases two x with xs | xj
    · exact (cross x z r (by simpa [xs] using Ne.symm hz) (by simpa [xs] using rp) rz).trans
        (cross z p r hz rz rp)
    · exact cross x p r (by simpa [xj] using jp) (by simpa [xj] using rj) rp

private theorem fiber_count {k : ℕ} (L : Fin 3 → Fin (4 * k) → Fin k)
    (size : ∀ i a, Nat.card {v // L i v = a} = 4) (i : Fin 3) (a : Fin k) :
    (univ.filter (fun w => L i w = a)).card = 4 := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using size i a

/-- The six-clique has a pair of private labels in each layer. Every exterior
contact with a clique vertex passes through its private label. -/
theorem six_clique_boundary {k : ℕ} (L : Fin 3 → Fin (4 * k) → Fin k)
    (size : ∀ i a, Nat.card {v // L i v = a} = 4)
    (inj : Function.Injective (fun v i => L i v)) (Q : Finset (Fin (4 * k)))
    (six : Q.card = 6) (clique : (Q : Set _).Pairwise (fun x y => ∃ i, L i x = L i y)) :
    ∃ p : Q → Fin 3,
      (∀ i, Fintype.card {u : Q // p u = i} = 2) ∧
      (∀ u z : Q, p u = p z → L (p u) u.val = L (p z) z.val → u = z) ∧
      ∀ u : Q, ∀ w ∉ Q, (∃ i, L i u.val = L i w) → L (p u) u.val = L (p u) w := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨u, hu, uv, a, b, ab, ha, hb⟩ := double_agreement L size inj Q six clique v hv
  obtain ⟨r, ra, rb⟩ := (by decide : ∀ a b : Fin 3, ∃ r : Fin 3, r ≠ a ∧ r ≠ b) a b
  have ur : L r u ≠ L r v := by
    intro eq
    apply uv
    apply inj
    funext i
    by_cases ia : i = a
    · simpa [ia] using ha
    by_cases ib : i = b
    · simpa [ib] using hb
    simpa [third_unique a b i r ab ia ib ra rb] using eq
  let F (i : Fin 3) := univ.filter (fun w => L i w = L i v)
  have member (i : Fin 3) (w : Fin (4 * k)) : w ∈ F i ↔ L i w = L i v := by simp [F]
  have cover : Q ⊆ F a ∪ F b := by
    intro w hw
    by_contra h
    have wa : L a w ≠ L a v := fun hwa => h (mem_union_left _ ((member _ _).2 hwa))
    have wb : L b w ≠ L b v := fun hwb => h (mem_union_right _ ((member _ _).2 hwb))
    obtain ⟨i, hi⟩ := clique hw hv (fun e => wa (congrArg (L a) e))
    obtain ⟨j, hj⟩ := clique hw hu (fun e => wa ((congrArg (L a) e).trans ha))
    have ir : i = r := third_unique a b i r ab (fun e => wa (e ▸ hi)) (fun e => wb (e ▸ hi)) ra rb
    have jr : j = r := third_unique a b j r ab (fun e => wa ((e ▸ hj).trans ha))
      (fun e => wb ((e ▸ hj).trans hb)) ra rb
    subst i; subst j
    exact ur (hj.symm.trans hi)
  have intersect : 1 < (F a ∩ F b).card := one_lt_card.mpr
    ⟨u, mem_inter.mpr ⟨(member _ _).2 ha, (member _ _).2 hb⟩,
     v, mem_inter.mpr ⟨(member _ _).2 rfl, (member _ _).2 rfl⟩, uv⟩
  have both := card_union_add_card_inter (F a) (F b)
  have fa : (F a).card = 4 := fiber_count L size a _
  have fb : (F b).card = 4 := fiber_count L size b _
  have saturated : Q = F a ∪ F b := eq_of_subset_of_card_le cover (by omega)
  let X := F a \ F b
  let Y := F b \ F a
  let I := F a ∩ F b
  have unionSix : (F a ∪ F b).card = 6 := saturated ▸ six
  have ic : I.card = 2 := by dsimp [I]; omega
  have xc : X.card = 2 := by
    have h := card_sdiff_add_card (F a) (F b)
    dsimp [X]; omega
  have yc : Y.card = 2 := by
    have h := card_sdiff_add_card (F b) (F a)
    rw [union_comm] at h
    dsimp [Y]; omega
  have xq : X ⊆ Q := fun _ h => saturated ▸ mem_union_left _ (mem_sdiff.mp h).1
  have yq : Y ⊆ Q := fun _ h => saturated ▸ mem_union_right _ (mem_sdiff.mp h).1
  have iq : I ⊆ Q := fun _ h => saturated ▸ mem_union_left _ (mem_inter.mp h).1
  have disj : Disjoint X Y := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : L r x = L r y := by
    obtain ⟨xa, xb⟩ := mem_sdiff.mp hx
    obtain ⟨yb, ya⟩ := mem_sdiff.mp hy
    obtain ⟨i, hi⟩ := clique (xq hx) (yq hy) (fun h => ya (h ▸ xa))
    have ia : i ≠ a := fun e => ya ((member a y).mpr (((e ▸ hi).symm).trans ((member a x).mp xa)))
    have ib : i ≠ b := fun e => xb ((member b x).mpr ((e ▸ hi).trans ((member b y).mp yb)))
    rwa [third_unique a b i r ab ia ib ra rb] at hi
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (show 0 < Y.card by omega)
  let Z := univ.filter (fun w => L r w = L r x₀)
  have xz {x} (hx : x ∈ X) : L r x = L r x₀ := (cross x hx y₀ hy₀).trans (cross x₀ hx₀ y₀ hy₀).symm
  have yz {y} (hy : y ∈ Y) : L r y = L r x₀ := (cross x₀ hx₀ y hy).symm
  have zsat : X ∪ Y = Z := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hw).elim xz yz⟩
    · have zc : Z.card = 4 := fiber_count L size r _
      rw [card_union_of_disjoint disj, xc, yc, zc]
  -- X, Y and I are disjoint pairs. Their private layers are b, a and r respectively.
  let part (w : Fin (4 * k)) := if w ∈ X then b else if w ∈ Y then a else r
  have xp {w} (h : w ∈ X) : part w = b := if_pos h
  have yp {w} (h : w ∈ Y) : part w = a := by
    have nx : w ∉ X := fun hx => Finset.disjoint_left.mp disj hx h
    simp [part, h, nx]
  have ip {w} (h : w ∈ I) : part w = r := by
    have nx : w ∉ X := fun hx => (mem_sdiff.mp hx).2 (mem_inter.mp h).2
    have ny : w ∉ Y := fun hy => (mem_sdiff.mp hy).2 (mem_inter.mp h).1
    simp [part, nx, ny]
  have parts {w} (h : w ∈ Q) : w ∈ X ∨ w ∈ Y ∨ w ∈ I := by
    rcases mem_union.mp (cover h) with wa | wb
    · by_cases wb : w ∈ F b
      · exact Or.inr (Or.inr (mem_inter.mpr ⟨wa, wb⟩))
      · exact Or.inl (mem_sdiff.mpr ⟨wa, wb⟩)
    · by_cases wa : w ∈ F a
      · exact Or.inr (Or.inr (mem_inter.mpr ⟨wa, wb⟩))
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨wb, wa⟩))
  let center (i : Fin 3) := if i = a then L a v else if i = b then L b v else L r x₀
  have ac : center a = L a v := by simp [center]
  have bc : center b = L b v := by simp [center, ab.symm]
  have rc : center r = L r x₀ := by simp [center, ra, rb]
  have cases3 (i : Fin 3) : i = a ∨ i = b ∨ i = r := by
    by_cases ia : i = a; · exact Or.inl ia
    by_cases ib : i = b; · exact Or.inr (Or.inl ib)
    exact Or.inr (Or.inr (third_unique a b i r ab ia ib ra rb))
  have closed {i w} (eq : L i w = center i) : w ∈ Q := by
    rcases cases3 i with rfl | rfl | rfl
    · exact saturated ▸ mem_union_left _ ((member _ _).mpr (eq.trans ac))
    · exact saturated ▸ mem_union_right _ ((member _ _).mpr (eq.trans bc))
    · have wz : w ∈ Z := mem_filter.mpr ⟨mem_univ _, eq.trans rc⟩
      exact (mem_union.mp (zsat.symm ▸ wz)).elim (fun h => xq h) (fun h => yq h)
  have common (w : Q) (i : Fin 3) (ne : i ≠ part w.val) : L i w.val = center i := by
    rcases parts w.property with hx | hy | hi
    · rw [xp hx] at ne
      rcases cases3 i with rfl | rfl | rfl
      · exact ((member _ _).mp (mem_sdiff.mp hx).1).trans ac.symm
      · exact (ne rfl).elim
      · exact (xz hx).trans rc.symm
    · rw [yp hy] at ne
      rcases cases3 i with rfl | rfl | rfl
      · exact (ne rfl).elim
      · exact ((member _ _).mp (mem_sdiff.mp hy).1).trans bc.symm
      · exact (yz hy).trans rc.symm
    · rw [ip hi] at ne
      rcases cases3 i with rfl | rfl | rfl
      · exact ((member _ _).mp (mem_inter.mp hi).1).trans ac.symm
      · exact ((member _ _).mp (mem_inter.mp hi).2).trans bc.symm
      · exact (ne rfl).elim
  refine ⟨fun w => part w.val, ?_, ?_, ?_⟩
  · intro i
    let G := Q.filter (fun w => part w = i)
    let e : {w : Q // part w.val = i} ≃ G := {
      toFun := fun w => ⟨w.val.val, mem_filter.mpr ⟨w.val.property, w.property⟩⟩
      invFun := fun w => ⟨⟨w.val, (mem_filter.mp w.property).1⟩, (mem_filter.mp w.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
    have grouped (D : Finset (Fin (4 * k))) (dq : D ⊆ Q)
        (test : ∀ w ∈ Q, part w = i ↔ w ∈ D) : G = D := by
      ext w
      exact ⟨fun h => (test w (mem_filter.mp h).1).mp (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨dq h, (test w (dq h)).mpr h⟩⟩
    rcases cases3 i with ei | ei | ei
    · have g : G = Y := grouped Y yq (fun w hw => by
        refine ⟨fun h => ?_, fun h => (yp h).trans ei.symm⟩
        rcases parts hw with hX | hY | hI
        · exact (ab ((h.trans ei).symm.trans (xp hX))).elim
        · exact hY
        · exact (ra ((ip hI).symm.trans (h.trans ei))).elim)
      rwa [g]
    · have g : G = X := grouped X xq (fun w hw => by
        refine ⟨fun h => ?_, fun h => (xp h).trans ei.symm⟩
        rcases parts hw with hX | hY | hI
        · exact hX
        · exact (ab ((yp hY).symm.trans (h.trans ei))).elim
        · exact (rb ((ip hI).symm.trans (h.trans ei))).elim)
      rwa [g]
    · have g : G = I := grouped I iq (fun w hw => by
        refine ⟨fun h => ?_, fun h => (ip h).trans ei.symm⟩
        rcases parts hw with hX | hY | hI
        · exact (rb ((h.trans ei).symm.trans (xp hX))).elim
        · exact (ra ((h.trans ei).symm.trans (yp hY))).elim
        · exact hI)
      rwa [g]
  · intro w t same labels
    apply Subtype.ext
    apply inj
    funext i
    by_cases h : i = part w.val
    · simpa [h, same] using labels
    · exact (common w i h).trans (common t i (fun ht => h (ht.trans same.symm))).symm
  · rintro w t ht ⟨i, hi⟩
    by_cases eq : i = part w.val
    · simpa [eq] using hi
    · exact (ht (closed (hi.symm.trans (common w i eq)))).elim

private theorem outside_fiber_count {k : ℕ} (L : Fin 3 → Fin (4 * k) → Fin k)
    (size : ∀ i a, Nat.card {v // L i v = a} = 4) (R : Finset (Fin (4 * k)))
    (i : Fin 3) (v : Fin (4 * k)) (hv : v ∉ R) :
    (R.filter (fun w => L i w = L i v)).card ≤ 3 := by
  classical
  let F := univ.filter (fun w => L i w = L i v)
  have bound : (R.filter (fun w => L i w = L i v)).card ≤ (F.erase v).card := by
    apply card_le_card
    intro w hw
    obtain ⟨hwR, eq⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun h => hv (h ▸ hwR), mem_filter.mpr ⟨mem_univ _, eq⟩⟩
  have vf : v ∈ F := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have fc : F.card = 4 := fiber_count L size _ _
  rwa [card_erase_of_mem vf, fc] at bound

/-- Hall's conditions for sets of one, two or three vertices hold as soon as each list
has at least three colors. The larger conditions are equivalent to missing rectangles. -/
private theorem select_colors {ι : Type*} [Fintype ι] (available : ι → Finset (Fin 6))
    (three : ∀ u, 3 ≤ (available u).card)
    (boundary : ∀ (T : Finset ι) (B : Finset (Fin 6)), 4 ≤ T.card → 7 ≤ T.card + B.card →
      ∃ u ∈ T, ∃ b ∈ B, b ∈ available u) :
    ∃ f : ι → Fin 6, Function.Injective f ∧ ∀ u, f u ∈ available u := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' available).mp
  intro T
  by_cases large : 4 ≤ T.card
  · by_contra! short
    have total := card_add_card_compl (T.biUnion available)
    rw [Fintype.card_fin] at total
    obtain ⟨u, hu, b, hb, allowed⟩ := boundary T (T.biUnion available)ᶜ large (by omega)
    exact (mem_compl.mp hb) (mem_biUnion.mpr ⟨u, hu, allowed⟩)
  · rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · have subset := card_le_card (subset_biUnion_of_mem available hu)
      have atMostThree : T.card ≤ 3 := by omega
      exact atMostThree.trans ((three u).trans subset)

/-- Color the six-clique-free induced subgraphs of minimum degree at least six. -/
def H1 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ S : Finset (Fin (4 * k)),
      (∀ v ∈ S, 6 ≤ (S.filter (fun w => w ≠ v ∧ ∃ i, L i v = L i w)).card) →
      (¬ ∃ Q ⊆ S, Q.card = 6 ∧ (Q : Set _).Pairwise (fun x y => ∃ i, L i x = L i y)) →
      ∃ c : Fin (4 * k) → Fin 6,
        (S : Set _).Pairwise (fun x y => (∃ i, L i x = L i y) → c x ≠ c y)

/-- On an already colorable induced subgraph, mark two distinct labels in each layer,
each used at most three times. Find a coloring such that no four marked fibers all
use the same three colors, no five all use the same two, and no six all use one. -/
def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ (R : Finset (Fin (4 * k))) (mark : Fin 3 → Fin 2 → Fin k),
      (∀ i, Function.Injective (mark i)) →
      (∀ i j, (R.filter (fun w => L i w = mark i j)).card ≤ 3) →
      (∃ c : Fin (4 * k) → Fin 6,
        (R : Set _).Pairwise (fun x y => (∃ i, L i x = L i y) → c x ≠ c y)) →
      ∃ c : Fin (4 * k) → Fin 6,
        (R : Set _).Pairwise (fun x y => (∃ i, L i x = L i y) → c x ≠ c y) ∧
        ∀ (T : Finset (Fin 3 × Fin 2)) (B : Finset (Fin 6)), 4 ≤ T.card → 7 ≤ T.card + B.card →
          ∃ t ∈ T, ∃ b ∈ B, ∀ w ∈ R, L t.1 w = mark t.1 t.2 → c w ≠ b

theorem main : H1 → H2 → type_of% @OMA.S_mo_143656.main := by
  classical
  intro core boundary k L size inj
  let adjacent (x y : Fin (4 * k)) : Prop := ∃ i, L i x = L i y
  have symm {x y} : adjacent x y → adjacent y x := fun ⟨i, h⟩ => ⟨i, h.symm⟩
  let proper (S : Finset (Fin (4 * k))) (c : Fin (4 * k) → Fin 6) :=
    (S : Set _).Pairwise (fun x y => adjacent x y → c x ≠ c y)
  have colorSet (S : Finset (Fin (4 * k))) : ∃ c, proper S c := by
    induction S using Finset.strongInduction with | H S ih =>
    by_cases low : ∃ v ∈ S, (S.filter (fun w => w ≠ v ∧ adjacent v w)).card < 6
    · obtain ⟨v, hv, small⟩ := low
      obtain ⟨c, hc⟩ := ih (S.erase v) (erase_ssubset hv)
      let N := S.filter (fun w => w ≠ v ∧ adjacent v w)
      have used : (N.image c).card < 6 := lt_of_le_of_lt card_image_le small
      have spare : ∃ b : Fin 6, b ∉ N.image c := by
        by_contra! full
        have eq : N.image c = univ := eq_univ_of_forall full
        rw [eq, card_univ, Fintype.card_fin] at used
        omega
      obtain ⟨b, hb⟩ := spare
      have free (w) (hw : w ∈ S) (wv : w ≠ v) (h : adjacent v w) : c w ≠ b :=
        fun eq => hb (mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, wv, h⟩, eq⟩)
      refine ⟨fun w => if w = v then b else c w, ?_⟩
      intro x hx y hy xy near
      by_cases xv : x = v
      · subst x
        simpa [xy.symm] using (free y hy xy.symm near).symm
      by_cases yv : y = v
      · subst y
        simpa [xv] using free x hx xv (symm near)
      simpa [xv, yv] using hc (mem_erase.mpr ⟨xv, hx⟩) (mem_erase.mpr ⟨yv, hy⟩) xy near
    by_cases has : ∃ Q ⊆ S, Q.card = 6 ∧ (Q : Set _).Pairwise adjacent
    · obtain ⟨Q, sub, six, clique⟩ := has
      let R := S \ Q
      have disj : Disjoint Q R := disjoint_left.mpr fun _ hq hr => (mem_sdiff.mp hr).2 hq
      have smaller : R ⊂ S := sdiff_ssubset sub (card_pos.mp (by omega))
      obtain ⟨p, counts, unique, exterior⟩ := six_clique_boundary L size inj Q six clique
      let index (i : Fin 3) := Fintype.equivFinOfCardEq (counts i)
      let vertex (i : Fin 3) (j : Fin 2) : Q := ((index i).symm j).val
      let mark (i : Fin 3) (j : Fin 2) := L i (vertex i j).val
      have layer_vertex (i j) : p (vertex i j) = i := ((index i).symm j).property
      have distinct (i) : Function.Injective (mark i) := by
        intro j l h
        have eq : vertex i j = vertex i l := unique _ _ ((layer_vertex i j).trans (layer_vertex i l).symm)
          (by simpa only [layer_vertex] using h)
        exact (index i).symm.injective (Subtype.ext eq)
      have room (i j) : (R.filter (fun w => L i w = mark i j)).card ≤ 3 :=
        outside_fiber_count L size R i (vertex i j).val (fun hr => disjoint_left.mp disj (vertex i j).property hr)
      obtain ⟨c, hc, good⟩ := boundary k L size inj R mark distinct room (ih R smaller)
      let key (u : Q) : Fin 3 × Fin 2 := (p u, index (p u) ⟨u, rfl⟩)
      have decode (u : Q) : vertex (key u).1 (key u).2 = u := by simp [vertex, key]
      have keyInj : Function.Injective key :=
        Function.LeftInverse.injective (g := fun t : Fin 3 × Fin 2 => vertex t.1 t.2) decode
      let N (u : Q) := R.filter (fun w => L (p u) w = L (p u) u.val)
      let allowed (u : Q) := ((N u).image c)ᶜ
      have allowed_iff (u : Q) (b : Fin 6) : b ∈ allowed u ↔
          ∀ w ∈ R, L (p u) w = L (p u) u.val → c w ≠ b := by simp [allowed, N]
      have choices (u : Q) : 3 ≤ (allowed u).card := by
        have bound : (N u).card ≤ 3 := outside_fiber_count L size R _ _ (fun hr => disjoint_left.mp disj u.property hr)
        have use_le : ((N u).image c).card ≤ (N u).card := card_image_le
        change 3 ≤ ((N u).image c)ᶜ.card
        rw [card_compl, Fintype.card_fin]
        omega
      have rect (T : Finset Q) (B : Finset (Fin 6)) (hT : 4 ≤ T.card) (hB : 7 ≤ T.card + B.card) :
          ∃ u ∈ T, ∃ b ∈ B, b ∈ allowed u := by
        have countKeys := card_image_of_injective T keyInj
        obtain ⟨t, ht, b, hb, usable⟩ := good (T.image key) B (by rwa [countKeys]) (by rwa [countKeys])
        obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
        refine ⟨u, hu, b, hb, (allowed_iff u b).mpr (fun w hw eq => usable w hw ?_)⟩
        change L (p u) w = L (p u) (vertex (key u).1 (key u).2).val
        rwa [decode]
      obtain ⟨f, finj, hf⟩ := select_colors allowed choices rect
      have avoids (u : Q) (w) (hw : w ∈ R) (near : adjacent u.val w) : c w ≠ f u :=
        (allowed_iff u _).mp (hf u) w hw (exterior u w (mem_sdiff.mp hw).2 near).symm
      refine ⟨fun w => if h : w ∈ Q then f ⟨w, h⟩ else c w, ?_⟩
      intro x hx y hy xy near
      by_cases xq : x ∈ Q <;> by_cases yq : y ∈ Q
      · simpa [xq, yq] using fun e : f ⟨x, xq⟩ = f ⟨y, yq⟩ => xy (congrArg Subtype.val (finj e))
      · simpa [xq, yq] using (avoids ⟨x, xq⟩ y (mem_sdiff.mpr ⟨hy, yq⟩) near).symm
      · simpa [xq, yq] using avoids ⟨y, yq⟩ x (mem_sdiff.mpr ⟨hx, xq⟩) (symm near)
      · simpa [xq, yq] using hc (mem_sdiff.mpr ⟨hx, xq⟩) (mem_sdiff.mpr ⟨hy, yq⟩) xy near
    · apply core k L size inj S _ has
      intro v hv
      exact Nat.le_of_not_gt fun small => low ⟨v, hv, small⟩
  obtain ⟨c, hc⟩ := colorSet univ
  exact ⟨c, fun i v w vw eq => hc (mem_univ v) (mem_univ w) vw ⟨i, eq⟩⟩

end OMA.R_mo_143656_R1

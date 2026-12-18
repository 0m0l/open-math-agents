import OMAReductions.R_Erdos617_erdos_617_R2

/-!
# Sparse star extension and the cost of deleting a color into cliques

Removing a vertex from a putative counterexample gives a balanced base on r² vertices.
For each color the incident neighbors must meet every independent r-set of that color.
A strictly undersized neighbor class yields a restricted transversal problem on this base;
if every degree is at least r, all color graphs are r-regular and Brooks's theorem applies.
The regular obstruction also occurs in R. Sneiderman's fixed-case work (r7-r8, Section 2).

There is a further obstruction valid for every color. If deleting E makes its graph a union
of cliques, then choose(|E|,2) ≥ r−1. Each deleted vertex must see a whole clique in that
color, since otherwise representatives from the cliques would extend it to an independent
(r+1)-set. Assign it to such a clique. A pigeonhole argument forces an oversized block,
where all other colors have to appear on pairs of deleted vertices.
-/

namespace OMA.R_Erdos617_erdos_617_R2_H2_R1

namespace ColorCount

open scoped Sym2

theorem pred_num_colors_le_choose_two {V : Type*} [DecidableEq V]
    {r : ℕ} (S T : Finset V) (c : Sym2 V → Fin r) (k : Fin r)
    (hOutside : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y →
      (x ∉ T ∨ y ∉ T) → c s(x, y) = k)
    (hColors : ∀ i, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c s(x, y) = i) :
    r - 1 ≤ T.card.choose 2 := by
  classical
  let diagonal := T.image Sym2.diag
  let edges := T.sym2 \ diagonal
  have hDiagonalSub : diagonal ⊆ T.sym2 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.diag_mem_sym2_iff.mpr hv
  have hDiagonalCard : diagonal.card = T.card :=
    Finset.card_image_of_injective _ Sym2.diag_injective
  have hEdgesCard : edges.card = T.card.choose 2 := by
    change (T.sym2 \ diagonal).card = _
    rw [Finset.card_sdiff_of_subset hDiagonalSub, Finset.card_sym2, hDiagonalCard,
      Nat.choose_succ_succ' T.card 1, Nat.choose_one_right, Nat.add_sub_cancel_left]
  have hImage : (Finset.univ.erase k) ⊆ edges.image c := by
    intro i hi
    have hik := (Finset.mem_erase.mp hi).1
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hColors i
    have hxT : x ∈ T := by
      by_contra hxT
      exact hik (hc.symm.trans (hOutside hx hy hxy (Or.inl hxT)))
    have hyT : y ∈ T := by
      by_contra hyT
      exact hik (hc.symm.trans (hOutside hx hy hxy (Or.inr hyT)))
    refine Finset.mem_image.mpr ⟨s(x, y), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hc⟩
    · exact Finset.mk_mem_sym2_iff.mpr ⟨hxT, hyT⟩
    · intro h
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
      exact hxy (Sym2.mk_isDiag_iff.mp (hv ▸ Sym2.diag_isDiag v))
  have hColorsCard : (Finset.univ.erase k).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  calc
    r - 1 = (Finset.univ.erase k).card := hColorsCard.symm
    _ ≤ (edges.image c).card := Finset.card_le_card hImage
    _ ≤ edges.card := Finset.card_image_le
    _ = T.card.choose 2 := hEdgesCard

end ColorCount

theorem exists_block_all_color_of_no_avoiding_set
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : Sym2 V → Fin r) (k : Fin r) (C : Fin r → Finset V)
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hcross : ∀ ⦃i j⦄, i ≠ j → ∀ u ∈ C i, ∀ w ∈ C j, c s(u, w) ≠ k)
    (v : V) (hv : ∀ j, v ∉ C j)
    (havoid : ¬ ∃ S : Finset V, S.card = r + 1 ∧
      ∀ u ∈ S, ∀ w ∈ S, u ≠ w → c s(u, w) ≠ k) :
    ∃ j, ∀ u ∈ C j, c s(v, u) = k := by
  classical
  by_contra! hnone
  choose f hf hcolor using hnone
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hmem : f i ∈ C j := by
      rw [hij]
      exact hf j
    exact Finset.disjoint_left.mp (hdisjoint hne) (hf i) hmem
  let T : Finset V := Finset.univ.image f
  have hvT : v ∉ T := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hv i (hi ▸ hf i)
  apply havoid
  refine ⟨insert v T, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hvT]
    simp [T, Finset.card_image_of_injective _ hinj]
  · intro u hu w hw huw
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (huw rfl).elim
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
        exact hcolor j
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [Sym2.eq_swap]
        exact hcolor i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
        exact hcross (fun hij => huw (congrArg f hij)) _ (hf i) _ (hf j)

theorem partition_clusters {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset V) {r : ℕ} (hr : 0 < r) (c : Sym2 V → Fin r) (k : Fin r)
    (htrans : ∀ u v w : V, u ∉ E → v ∉ E → w ∉ E →
      (u = v ∨ c s(u, v) = k) → (v = w ∨ c s(v, w) = k) →
      u = w ∨ c s(u, w) = k)
    (hind : ∀ A : Finset V,
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → c s(u, v) ≠ k) → A.card ≤ r) :
    ∃ g : V → Fin r, ∀ u v : V, u ∉ E → v ∉ E → u ≠ v →
      (c s(u, v) = k ↔ g u = g v) := by
  classical
  let W := {u : V // u ∉ E}
  let S : Setoid W :=
    { r := fun u v => u.val = v.val ∨ c s(u.val, v.val) = k
      iseqv := {
        refl := fun _ => Or.inl rfl
        symm := by
          intro u v huv
          change u.val = v.val ∨ c s(u.val, v.val) = k at huv
          rcases huv with huv | huv
          · exact Or.inl huv.symm
          · exact Or.inr (by rwa [Sym2.eq_swap])
        trans := fun {u v w} => htrans u.val v.val w.val u.prop v.prop w.prop } }
  let Q := Quotient S
  let : Fintype Q := Fintype.ofFinite Q
  let rep : Q → W := Quotient.out
  have hrep (q : Q) : Quotient.mk S (rep q) = q := Quotient.out_eq q
  let emb : Q ↪ V :=
    ⟨fun q => (rep q).val, by
      intro a b hab
      calc
        a = Quotient.mk S (rep a) := (hrep a).symm
        _ = Quotient.mk S (rep b) := congrArg (Quotient.mk S) (Subtype.ext hab)
        _ = b := hrep b⟩
  have hcard : Fintype.card Q ≤ r := by
    have hA := hind (Finset.univ.map emb) (by
      intro u hu v hv hne hc
      rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨b, _, rfl⟩
      apply hne
      apply congrArg emb
      have hab : S.r (rep a) (rep b) := Or.inr hc
      exact (hrep a).symm.trans ((Quotient.sound hab).trans (hrep b)))
    simpa using hA
  let label (q : Q) : Fin r := Fin.castLE hcard (Fintype.equivFin Q q)
  have hlabel : Function.Injective label := by
    intro a b hab
    apply (Fintype.equivFin Q).injective
    apply Fin.ext
    exact congrArg (fun x : Fin r => x.val) hab
  refine ⟨fun u => if hu : u ∉ E then label (Quotient.mk S ⟨u, hu⟩) else ⟨0, hr⟩, ?_⟩
  intro u v hu hv hne
  simp only [dif_pos hu, dif_pos hv]
  constructor
  · intro hc
    have huv : S.r ⟨u, hu⟩ ⟨v, hv⟩ := Or.inr hc
    exact congrArg label (Quotient.sound huv)
  · intro hg
    have huv : S.r ⟨u, hu⟩ ⟨v, hv⟩ := Quotient.exact (hlabel hg)
    change u = v ∨ c s(u, v) = k at huv
    exact huv.resolve_left hne

open Finset

/-- In a balanced coloring, deleting a cluster vertex set for one color leaves
enough pairs among the deleted vertices to realize all other colors. -/
theorem deletion_pairs {r : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (hr : 0 < r) (hV : r*r < Fintype.card V) (c : Sym2 V → Fin r)
    (bal : ∀ S : Finset V, S.card = r+1 → ∀ l : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ c s(u,w) = l)
    (k : Fin r) (E : Finset V)
    (htrans : ∀ u v w : V, u ∉ E → v ∉ E → w ∉ E →
      (u = v ∨ c s(u,v) = k) → (v = w ∨ c s(v,w) = k) →
      u = w ∨ c s(u,w) = k) :
    r - 1 ≤ E.card.choose 2 := by
  classical
  have hind (A : Finset V) (ha : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → c s(u,w) ≠ k) :
      A.card ≤ r := by
    by_contra! hh
    obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq (s := A) (show r+1 ≤ A.card by omega)
    obtain ⟨u,hu,w,hw,hne,he⟩ := bal S hc k
    exact ha u (hS hu) w (hS hw) hne he
  obtain ⟨g,hg⟩ := partition_clusters E hr c k htrans hind
  let C (j : Fin r) := univ.filter fun u => u ∉ E ∧ g u = j
  have memC (j : Fin r) (u : V) : u ∈ C j ↔ u ∉ E ∧ g u = j := by simp [C]
  have disj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j h
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact h (((memC _ _).mp hu).2.symm.trans ((memC _ _).mp hv).2)
  have cross : ∀ ⦃i j⦄, i ≠ j → ∀ u ∈ C i, ∀ w ∈ C j, c s(u,w) ≠ k := by
    intro i j hij u hu w hw he
    obtain ⟨hu,hi⟩ := (memC _ _).mp hu
    obtain ⟨hw,hj⟩ := (memC _ _).mp hw
    have hne : u ≠ w := by rintro rfl; exact hij (hi.symm.trans hj)
    exact hij (hi.symm.trans (((hg u w hu hw hne).mp he).trans hj))
  have fex (u : V) (hu : u ∈ E) : ∃ j, ∀ w ∈ C j, c s(u,w) = k := by
    apply exists_block_all_color_of_no_avoiding_set c k C disj cross u
    · intro j h
      exact ((memC _ _).mp h).1 hu
    · rintro ⟨S,hc,ha⟩
      have := hind S ha
      omega
  let f (u : V) : Fin r := if hu : u ∈ E then (fex u hu).choose else g u
  have attach (u : V) (hu : u ∈ E) (w : V) (hw : w ∉ E) (h : f u = g w) :
      c s(u,w) = k := by
    have hf : f u = (fex u hu).choose := dif_pos hu
    exact (fex u hu).choose_spec w ((memC _ _).mpr ⟨hw, h.symm.trans hf⟩)
  obtain ⟨j,hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (by simpa using hV)
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show r+1 ≤ _ from hj)
  have hf (u : V) (hu : u ∈ S) : f u = j := (mem_filter.mp (hS hu)).2
  apply ColorCount.pred_num_colors_le_choose_two S E c k _ (bal S hc)
  intro u w hu hw hne hout
  have eq : f u = f w := (hf _ hu).trans (hf _ hw).symm
  by_cases heu : u ∈ E
  · have hew : w ∉ E := hout.resolve_left (not_not.mpr heu)
    exact attach u heu w hew (eq.trans (dif_neg hew))
  · by_cases hew : w ∈ E
    · rw [Sym2.eq_swap]
      exact attach w hew u heu (eq.symm.trans (dif_neg heu))
    · exact (hg u w heu hew hne).mpr (by simpa [f, heu, hew] using eq)

theorem lift_deletion_set {V : Type} [DecidableEq V]
    {r : ℕ} (c : Sym2 V → Fin r) (v : V) (k : Fin r)
    (E : Finset {x : V // x ≠ v})
    (hE : (∀ a b d, a ∉ E → b ∉ E → d ∉ E →
        (a = b ∨ (c ∘ Sym2.map Subtype.val) s(a,b) = k) → (b = d ∨ (c ∘ Sym2.map Subtype.val) s(b,d) = k) →
        a = d ∨ (c ∘ Sym2.map Subtype.val) s(a,d) = k)) :
    ∃ F : Finset V, F.card = E.card + 1 ∧ (∀ a b d, a ∉ F → b ∉ F → d ∉ F →
        (a = b ∨ c s(a,b) = k) → (b = d ∨ c s(b,d) = k) →
        a = d ∨ c s(a,d) = k) := by
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hv : v ∉ E.map emb := by
    intro hv
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hv
    exact x.property hx
  refine ⟨insert v (E.map emb), by rw [Finset.card_insert_of_notMem hv, Finset.card_map], ?_⟩
  intro a b d ha hb hd hab hbd
  have outside (x : V) (hx : x ∉ insert v (E.map emb)) :
      ∃ hxv : x ≠ v, (⟨x, hxv⟩ : {y : V // y ≠ v}) ∉ E := by
    have hxv : x ≠ v := fun he => hx (Finset.mem_insert.mpr (Or.inl he))
    exact ⟨hxv, fun h => hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨_, h, rfl⟩)))⟩
  obtain ⟨hav, haE⟩ := outside a ha
  obtain ⟨hbv, hbE⟩ := outside b hb
  obtain ⟨hdv, hdE⟩ := outside d hd
  have h := hE ⟨a, hav⟩ ⟨b, hbv⟩ ⟨d, hdv⟩ haE hbE hdE
  simp only [Subtype.mk.injEq, Function.comp_apply, Sym2.map_mk] at h
  exact h hab hbd

open Finset

theorem baseFacts {r : ℕ}
    (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r)
    (v : Fin (r ^ 2 + 1))
    (balanced : ∀ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 →
      ∀ k : Fin r, ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ c s(u, w) = k) :
    let B := {x : Fin (r ^ 2 + 1) // x ≠ v}
    let cb := fun z : Sym2 B => c (Sym2.map Subtype.val z)
    (∀ S : Finset B, S.card = r + 1 →
      ∀ k : Fin r, ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u, w) = k) ∧
    (∀ (k : Fin r) (S : Finset B), S.card = r →
      (∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u, w) ≠ k) →
      ∃ u ∈ S, c s(v, u.val) = k) ∧
    Fintype.card B = r ^ 2 := by
  classical
  dsimp only
  let B := {x : Fin (r ^ 2 + 1) // x ≠ v}
  let e : B ↪ Fin (r ^ 2 + 1) := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨?_, ?_, ?_⟩
  · intro S hS k
    obtain ⟨a, ha, b, hb, hab, hcolor⟩ := balanced (S.map e) (by simpa using hS) k
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
    exact ⟨u, hu, w, hw, fun h => hab (congrArg e h), hcolor⟩
  · intro k S hS havoid
    have hv : v ∉ S.map e := by
      intro hv
      obtain ⟨u, _, hu⟩ := mem_map.mp hv
      exact u.property hu
    obtain ⟨a, ha, b, hb, hab, hcolor⟩ :=
      balanced (insert v (S.map e)) (by rw [card_insert_of_notMem hv, card_map, hS]) k
    rcases mem_insert.mp ha with rfl | ha
    · rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
        exact ⟨w, hw, hcolor⟩
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
      rcases mem_insert.mp hb with rfl | hb
      · rw [Sym2.eq_swap] at hcolor
        exact ⟨u, hu, hcolor⟩
      · obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
        exact (havoid u hu w hw (fun h => hab (congrArg e h)) hcolor).elim
  · simp [Fintype.card_subtype_compl]

open Finset
open scoped BigOperators

theorem star_degree_eq_of_lower_bound {r : ℕ}
    (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r)
    (hlower : ∀ (v : Fin (r ^ 2 + 1)) (k : Fin r),
      r ≤ (univ.filter (fun u => u ≠ v ∧ c s(v, u) = k)).card)
    (v : Fin (r ^ 2 + 1)) (k : Fin r) :
    (univ.filter (fun u => u ≠ v ∧ c s(v, u) = k)).card = r := by
  let d (j : Fin r) := (univ.filter (fun u => u ≠ v ∧ c s(v, u) = j)).card
  change d k = r
  have htotal : ∑ j : Fin r, d j = r ^ 2 := by
    have hfiber (j : Fin r) :
        ((univ.erase v).filter (fun u => c s(v, u) = j)).card = d j := by
      congr 1
      ext u
      simp
    have hsum :=
      card_eq_sum_card_fiberwise (f := fun u => c s(v, u))
        (s := univ.erase v) (t := univ) (fun _ _ => mem_univ _)
    simp only [hfiber] at hsum
    rw [← hsum]
    simp
  apply le_antisymm _ (hlower v k)
  by_contra! hlt
  have hsum : (∑ _j : Fin r, r) < ∑ j : Fin r, d j :=
    sum_lt_sum (fun j _ => hlower v j) ⟨k, mem_univ _, hlt⟩
  rw [htotal] at hsum
  simp [pow_two] at hsum

theorem star_fiber_card {r : ℕ}
    (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r)
    (v : Fin (r ^ 2 + 1)) (k : Fin r) :
    (univ.filter (fun u : {x : Fin (r ^ 2 + 1) // x ≠ v} =>
      c s(v, u.val) = k)).card =
    (univ.filter (fun u => u ≠ v ∧ c s(v, u) = k)).card := by
  let B := {x : Fin (r ^ 2 + 1) // x ≠ v}
  let e : B ↪ Fin (r ^ 2 + 1) := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← card_map e]
  congr 1
  ext u
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.property, hw⟩
  · rintro ⟨hne, hk⟩
    exact ⟨⟨u, hne⟩, hk, rfl⟩

/-- Conversely, a system of disjoint labels hitting all independent r-sets gives a balanced extension. -/
theorem extend_of_hits {B : Type*} {r : ℕ} (k₀ : Fin r)
    (cb : Sym2 B → Fin r) (j : B → Fin r)
    (hB : ∀ S : Finset B, S.card = r + 1 → ∀ k : Fin r,
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ cb s(a, b) = k)
    (hj : ∀ (S : Finset B) (k : Fin r), S.card = r →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → cb s(a, b) ≠ k) →
      ∃ a ∈ S, j a = k) :
    ∃ c : Sym2 (Option B) → Fin r,
      (∀ a b : B, c s(some a, some b) = cb s(a, b)) ∧
      (∀ a : B, c s(none, some a) = j a) ∧
      (∀ T : Finset (Option B), T.card = r + 1 → ∀ k : Fin r,
        ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ c s(a, b) = k) := by
  classical
  let f : Option B → Option B → Fin r
    | some a, some b => cb s(a, b)
    | none, some b => j b
    | some a, none => j a
    | none, none => k₀
  have hf (a b : Option B) : f a b = f b a := by
    cases a <;> cases b <;> first | rfl | exact congrArg cb Sym2.eq_swap
  let c := Sym2.lift ⟨f, hf⟩
  have hcc (a b : B) : c s(some a, some b) = cb s(a, b) :=
    Sym2.lift_mk _ _ _
  have hcj (a : B) : c s(none, some a) = j a :=
    Sym2.lift_mk _ _ _
  refine ⟨c, hcc, hcj, ?_⟩
  intro T hT k
  let emb : B ↪ Option B := ⟨some, Option.some_injective B⟩
  let S := T.preimage some (Option.some_injective B).injOn
  have hS (a : B) : a ∈ S ↔ some a ∈ T := Finset.mem_preimage
  have hmap : S.map emb = T.erase none := by
    ext a
    cases a with
    | none => simp [emb]
    | some a =>
      rw [Finset.mem_erase, ← hS a]
      constructor
      · intro h
        obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp h
        exact ⟨by simp, (Option.some_injective B hba) ▸ hb⟩
      · intro h
        exact Finset.mem_map.mpr ⟨a, h.2, rfl⟩
  have hcard : S.card = (T.erase none).card := (Finset.card_map emb).symm.trans (congrArg Finset.card hmap)
  have liftEdges (h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ cb s(a, b) = k) :
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ c s(a, b) = k := by
    obtain ⟨a, ha, b, hb, hab, hcol⟩ := h
    exact ⟨some a, (hS a).mp ha, some b, (hS b).mp hb,
      fun he => hab (Option.some_injective B he), (hcc a b).trans hcol⟩
  by_cases hn : none ∈ T
  · have hSr : S.card = r := by rw [hcard, Finset.card_erase_of_mem hn, hT]; omega
    by_cases hi : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → cb s(a, b) ≠ k
    · obtain ⟨a, ha, hka⟩ := hj S k hSr hi
      exact ⟨none, hn, some a, (hS a).mp ha, by simp, (hcj a).trans hka⟩
    · push Not at hi
      exact liftEdges hi
  · have hSr : S.card = r + 1 := by rwa [hcard, Finset.erase_eq_of_notMem hn]
    exact liftEdges (hB S hSr k)

open Finset

/-- The regular case of Brooks's theorem: a finite r-regular graph has an
(r+1)-clique or admits a proper r-coloring (here r is at least four). -/
def H1 : Prop :=
  ∀ r : ℕ, Even r → 4 ≤ r → ∀ b : Sym2 (Fin (r^2+1)) → Bool,
    (∀ v, (univ.filter (fun u => u ≠ v ∧ b s(v,u) = true)).card = r) →
    (∃ S : Finset (Fin (r^2+1)), S.card = r+1 ∧
      ∀ u ∈ S, ∀ w ∈ S, u ≠ w → b s(u,w) = true) ∨
    (∃ g : Fin (r^2+1) → Fin r, ∀ u w, u ≠ w → b s(u,w) = true → g u ≠ g w)

/-- On the r²-vertex base, the label classes compete to hit the independent
r-sets of their respective colors. At least one label class is undersized.
Only bases resistant to small cluster deletions need be considered. -/
def H2 : Prop :=
  ∀ r : ℕ, Even r → 4 ≤ r → ∀ (B : Type) [Fintype B] [DecidableEq B],
    Fintype.card B = r^2 → ∀ cb : Sym2 B → Fin r,
    (∀ S : Finset B, S.card = r+1 → ∀ k : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = k) →
    (∀ (k : Fin r) (E : Finset B), (∀ a b d, a ∉ E → b ∉ E → d ∉ E →
        (a = b ∨ cb s(a,b) = k) → (b = d ∨ cb s(b,d) = k) →
        a = d ∨ cb s(a,d) = k) →
      r-1 ≤ (E.card+1).choose 2) →
    ∀ label : B → Fin r, (∃ k, (univ.filter (fun x => label x = k)).card < r) →
    ∃ (S : Finset B) (k : Fin r), S.card = r ∧
      (∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u,w) ≠ k) ∧ ∀ u ∈ S, label u ≠ k

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R2.H2 := by
  intro brooks base r he hr c _
  classical
  by_contra! h
  have bal (S : Finset (Fin (r^2+1))) (hc : S.card = r+1) (k : Fin r) :
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ c s(u,w) = k := by
    simpa using h S k hc
  let V := Fin (r^2+1)
  by_cases hs : ∃ (v : V) (k : Fin r), (univ.filter (fun u => u ≠ v ∧ c s(v,u)=k)).card < r
  · obtain ⟨v,k,hvk⟩ := hs
    let B := {x : V // x ≠ v}
    let cb : Sym2 B → Fin r := c ∘ Sym2.map Subtype.val
    let label (u : B) := c s(v,u.val)
    obtain ⟨hbalB,hhit,hcard⟩ := baseFacts c v bal
    have hdelete (l : Fin r) (E : Finset B) (hE : (∀ a b d, a ∉ E → b ∉ E → d ∉ E →
        (a = b ∨ cb s(a,b) = l) → (b = d ∨ cb s(b,d) = l) →
        a = d ∨ cb s(a,d) = l)) :
        r-1 ≤ (E.card+1).choose 2 := by
      obtain ⟨F,hF,htrans⟩ := lift_deletion_set c v l E hE
      rw [← hF]
      exact deletion_pairs (by omega) (by simp [pow_two]) c bal l F htrans
    have hsmall : ∃ l, (univ.filter (fun u : B => label u = l)).card < r := by
      refine ⟨k, ?_⟩
      exact (star_fiber_card c v k).le.trans_lt hvk
    obtain ⟨S,l,hcardS,havoid,hmiss⟩ := base r he hr B hcard cb hbalB hdelete label hsmall
    obtain ⟨u,hu,heq⟩ := hhit l S hcardS havoid
    exact hmiss u hu heq
  · push Not at hs
    let k : Fin r := ⟨0, by omega⟩
    let b (z : Sym2 V) := decide (c z = k)
    have hreg (v : V) : (univ.filter (fun u => u ≠ v ∧ b s(v,u) = true)).card = r := by
      simpa [b] using star_degree_eq_of_lower_bound c hs v k
    obtain hmono | hproper := brooks r he hr b hreg
    · obtain ⟨S,hS,hm⟩ := hmono
      let l : Fin r := ⟨1, by omega⟩
      obtain ⟨u,hu,w,hw,hne,heq⟩ := bal S hS l
      have hk : c s(u,w) = k := of_decide_eq_true (hm u hu w hw hne)
      have hn := congrArg Fin.val (hk.symm.trans heq)
      norm_num [k,l] at hn
    · obtain ⟨g,hg⟩ := hproper
      obtain ⟨j,hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g (n := r) (by simp [pow_two])
      obtain ⟨S,hsub,hS⟩ := exists_subset_card_eq (show r+1 ≤ _ from hj)
      obtain ⟨u,hu,w,hw,hne,heq⟩ := bal S hS k
      exact hg u w hne (decide_eq_true heq) (((mem_filter.mp (hsub hu)).2).trans ((mem_filter.mp (hsub hw)).2).symm)

end OMA.R_Erdos617_erdos_617_R2_H2_R1

import OMAReductions.R_arxiv_1807_06436_R1_H2_R1_H4_R1

-- Credit: @devallibus

/-!
# Proof of `OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H1` (`n = 8` Base Case)

We prove unconditionally in Lean 4 that every graph `G` on `Fin 8` with `HasSaving G 2` and
`HasSaving Gᶜ 2` satisfies `∃ s t, HasSaving G s ∧ HasSaving Gᶜ t ∧ 8 ≤ s + t + 2`.

More strongly, we establish the exact lift-stable structural theorem `sigma_two_compl_eight`:
for every `G : SimpleGraph (Fin 8)` with `HasSaving G 2` and `¬ HasSaving G 3`, either `Gᶜ` has
a 6-vertex dense block of weight `4` (at most `3` edges of `G` on `6` vertices), or `Gᶜ` has two
disjoint 4-vertex blocks each of weight `2` (either dense with `≤ 1` non-edge, or `C_4`).
-/

namespace OMA.H1Proof

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1

/- ============================================================================
   SECTION 1: Lift-Stable Complement Blocks, Edge-Cover Lemma & Cycle Builders
   ============================================================================ -/

abbrev IsElemN {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
  ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
    ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)

abbrev HasSavingN {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, IsElemN K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

abbrev DenseElem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F

abbrev C4Elem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  w = 2 ∧ ∃ f : Fin (1 + 3) ↪ Fin n, Finset.univ.map f = B ∧
    ∀ i : Fin (1 + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (1 + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)

abbrev LiftableElem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  DenseElem K B w ∨ C4Elem K B w

def ComplLiftable {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, LiftableElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

lemma isElemN_of_liftable {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : LiftableElem K B w) : IsElemN K B w := by
  rcases h with hd | ⟨rfl, f, hB, hadj⟩
  · exact Or.inl hd
  · exact Or.inr ⟨1, f, hB, rfl, hadj⟩

lemma hasSavingN_of_complLiftable {n : ℕ} {K : SimpleGraph (Fin n)} {s : ℕ}
    (h : ComplLiftable K s) : HasSavingN K s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, fun p hp => isElemN_of_liftable (hall p hp), hsum⟩

lemma liftableElem_map_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)
    {B : Finset (Fin m)} {w : ℕ} (h : LiftableElem (K.comap f) B w) :
    LiftableElem K (B.map f) w := by
  classical
  rcases h with ⟨h3, hw, F', hF'c, hF'm⟩ | ⟨rfl, g, rfl, hadj⟩
  · let F : Finset (Sym2 (Fin n)) := F'.image (Sym2.map f)
    have hcard : (B.map f).card = B.card := Finset.card_map f
    have hFle : F.card ≤ F'.card := Finset.card_image_le
    refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hn => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_image.mpr ⟨s(i, j), hF'm i hi j hj (fun h => huv (congrArg f h)) hn, rfl⟩
  · refine Or.inr ⟨rfl, g.trans f, ?_, fun i => hadj i⟩
    rw [Finset.map_map]

lemma complLiftable_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n) {s : ℕ}
    (h : ComplLiftable (K.comap f) s) : ComplLiftable K s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  refine ⟨L.map (fun p => (p.1.map f, p.2)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hd
    exact (Finset.disjoint_map f).mpr hd
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact liftableElem_map_of_comap f (hall q hq)
  · have hm : (L.map (fun p => (p.1.map f, p.2))).map Prod.snd = L.map Prod.snd := by
      rw [List.map_map]; rfl
    rwa [hm]

abbrev edgesOn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

lemma edgesOn_le_of_cover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (E : Finset (Sym2 (Fin n)))
    (hcov : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b → s(a, b) ∈ E) :
    edgesOn G S ≤ E.card := by
  classical
  set P := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hinj : Set.InjOn (fun p : Fin n × Fin n => (s(p.1, p.2) : Sym2 (Fin n))) ↑P := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have hlt₁ := (Finset.mem_filter.mp h₁).2.1
    have hlt₂ := (Finset.mem_filter.mp h₂).2.1
    obtain ⟨rfl, rfl⟩ := sym2_pair_lt_inj hlt₁ hlt₂ heq
    rfl
  have hsub : P.image (fun p => s(p.1, p.2)) ⊆ E := by
    intro z hz
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨habS, hlt, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
    exact hcov a ha b hb (ne_of_lt hlt) hadj
  calc P.card = (P.image (fun p => s(p.1, p.2))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ E.card := Finset.card_le_card hsub

lemma complLiftable_of_two_del {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 8 ≤ n) {u v : Fin n} (huv : u ≠ v)
    (hedges : edgesOn G (((Finset.univ : Finset (Fin n)).erase u).erase v) ≤ n - 5) :
    ComplLiftable Gᶜ (n - 4) := by
  classical
  set B := ((Finset.univ : Finset (Fin n)).erase u).erase v
  have hBcard : B.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  set P := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let F : Finset (Sym2 (Fin n)) := P.image (fun p => s(p.1, p.2))
  have hFle : F.card ≤ P.card := Finset.card_image_le
  have hP_le : P.card ≤ n - 5 := hedges
  refine ⟨[(B, n - 4)], List.pairwise_singleton _ _, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp; subst hp
  dsimp only
  refine Or.inl ⟨by omega, by omega, F, by omega, fun a ha b hb hab hnGc => ?_⟩
  have hadj : G.Adj a b := by
    by_contra hnG
    exact hnGc ((G.compl_adj a b).mpr ⟨hab, hnG⟩)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt, hadj⟩, rfl⟩
  · exact absurd rfl hab
  · rw [Sym2.eq_swap]
    exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt, hadj.symm⟩, rfl⟩

lemma denseElem_compl_4set_of_single_pair {n : ℕ} (G : SimpleGraph (Fin n))
    {Q : Finset (Fin n)} (hQ4 : Q.card = 4) (x₀ y₀ : Fin n)
    (hcov : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v → s(u, v) = s(x₀, y₀)) :
    LiftableElem Gᶜ Q 2 := by
  classical
  refine Or.inl ⟨by omega, by omega, {s(x₀, y₀)}, by simp [hQ4], fun u hu v hv huv hnGc => ?_⟩
  have hadj : G.Adj u v := by
    by_contra hnG
    exact hnGc ((G.compl_adj u v).mpr ⟨huv, hnG⟩)
  rw [Finset.mem_singleton]
  exact hcov u hu v hv huv hadj

lemma card_four_of_disj_pairs {n : ℕ} {a₀ a₁ p₀ p₁ : Fin n}
    (ha : a₀ ≠ a₁) (hp : p₀ ≠ p₁)
    (hd : Disjoint ({a₀, a₁} : Finset (Fin n)) ({p₀, p₁} : Finset (Fin n))) :
    ({a₀, a₁, p₀, p₁} : Finset (Fin n)).card = 4 := by
  have heq : ({a₀, a₁, p₀, p₁} : Finset (Fin n)) = ({a₀, a₁} : Finset (Fin n)) ∪ {p₀, p₁} := by
    ext x; simp; tauto
  rw [heq, Finset.card_union_of_disjoint hd, Finset.card_pair ha, Finset.card_pair hp]

lemma liftableElem_compl_of_zero_cross {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ p₀ p₁ : Fin n} (ha : a₀ ≠ a₁) (hp : p₀ ≠ p₁)
    (hd : Disjoint ({a₀, a₁} : Finset (Fin n)) ({p₀, p₁} : Finset (Fin n)))
    (hcross : ∀ x ∈ ({a₀, a₁} : Finset (Fin n)), ∀ y ∈ ({p₀, p₁} : Finset (Fin n)), ¬ G.Adj x y) :
    LiftableElem Gᶜ ({a₀, a₁, p₀, p₁} : Finset (Fin n)) 2 := by
  classical
  have hcard := card_four_of_disj_pairs ha hp hd
  have ha0p0 : a₀ ≠ p₀ := by
    rintro rfl; exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have ha0p1 : a₀ ≠ p₁ := by
    rintro rfl; exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha1p0 : a₁ ≠ p₀ := by
    rintro rfl; exact Finset.disjoint_left.mp hd
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
  have ha1p1 : a₁ ≠ p₁ := by
    rintro rfl; exact Finset.disjoint_left.mp hd
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases hadj_a : G.Adj a₀ a₁
  · by_cases hadj_p : G.Adj p₀ p₁
    · have hc1 : Gᶜ.Adj a₀ p₀ := (G.compl_adj a₀ p₀).mpr ⟨ha0p0, hcross a₀ (by simp) p₀ (by simp)⟩
      have hc2 : Gᶜ.Adj p₀ a₁ := (G.compl_adj p₀ a₁).mpr ⟨ha1p0.symm, fun h => hcross a₁ (by simp) p₀ (by simp) h.symm⟩
      have hc3 : Gᶜ.Adj a₁ p₁ := (G.compl_adj a₁ p₁).mpr ⟨ha1p1, hcross a₁ (by simp) p₁ (by simp)⟩
      have hc4 : Gᶜ.Adj p₁ a₀ := (G.compl_adj p₁ a₀).mpr ⟨ha0p1.symm, fun h => hcross a₀ (by simp) p₁ (by simp) h.symm⟩
      let f : Fin (1 + 3) ↪ Fin n :=
        ⟨fun i => if i.1 = 0 then a₀ else if i.1 = 1 then p₀ else if i.1 = 2 then a₁ else p₁, by
          intro i j hij
          dsimp at hij
          have := i.2; have := j.2
          split_ifs at hij
          · exact Fin.ext (by omega)
          · exact absurd hij ha0p0
          · exact absurd hij ha
          · exact absurd hij ha0p1
          · exact absurd hij.symm ha0p0
          · exact Fin.ext (by omega)
          · exact absurd hij.symm ha1p0
          · exact absurd hij hp
          · exact absurd hij.symm ha
          · exact absurd hij ha1p0
          · exact Fin.ext (by omega)
          · exact absurd hij ha1p1
          · exact absurd hij.symm ha0p1
          · exact absurd hij.symm hp
          · exact absurd hij.symm ha1p1
          · exact Fin.ext (by omega)⟩
      refine Or.inr ⟨rfl, f, ?_, fun i => ?_⟩
      · ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
          rcases hi with h | h | h | h
          · have : i = 0 := Fin.ext h; subst this; simp [f]
          · have : i = 1 := Fin.ext h; subst this; simp [f]
          · have : i = 2 := Fin.ext h; subst this; simp [f]
          · have : i = 3 := Fin.ext h; subst this; simp [f]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by simp [f]⟩
          · exact ⟨2, by simp [f]⟩
          · exact ⟨1, by simp [f]⟩
          · exact ⟨3, by simp [f]⟩
      · have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
        rcases hi with h | h | h | h
        · have : i = 0 := Fin.ext h; subst this; exact hc1
        · have : i = 1 := Fin.ext h; subst this; exact hc2
        · have : i = 2 := Fin.ext h; subst this; exact hc3
        · have : i = 3 := Fin.ext h; subst this; exact hc4
    · refine denseElem_compl_4set_of_single_pair G hcard a₀ a₁ (fun u hu v hv huv hadj => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact Sym2.eq_swap
      · exact absurd rfl huv
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd rfl huv
      · exact absurd hadj hadj_p
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm hadj_p
      · exact absurd rfl huv
  · refine denseElem_compl_4set_of_single_pair G hcard p₀ p₁ (fun u hu v hv huv hadj => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · exact absurd hadj hadj_a
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm hadj_a
    · exact absurd rfl huv
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact absurd rfl huv
    · rfl
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact Sym2.eq_swap
    · exact absurd rfl huv

lemma liftableElem_compl_of_one_edge {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ z r : Fin n} (ha : a₀ ≠ a₁) (hp : z ≠ r)
    (hd : Disjoint ({a₀, a₁} : Finset (Fin n)) ({z, r} : Finset (Fin n)))
    (hna : ¬ G.Adj a₀ a₁) (hnzr : ¬ G.Adj z r)
    (hza0 : ¬ G.Adj z a₀) (hza1 : ¬ G.Adj z a₁) (hra1 : ¬ G.Adj r a₁) :
    LiftableElem Gᶜ ({a₀, a₁, z, r} : Finset (Fin n)) 2 := by
  have hcard := card_four_of_disj_pairs ha hp hd
  refine denseElem_compl_4set_of_single_pair G hcard r a₀ (fun u hu v hv huv hadj => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · exact absurd hadj hna
  · exact absurd hadj.symm hza0
  · exact Sym2.eq_swap
  · exact absurd hadj.symm hna
  · exact absurd rfl huv
  · exact absurd hadj.symm hza1
  · exact absurd hadj.symm hra1
  · exact absurd hadj hza0
  · exact absurd hadj hza1
  · exact absurd rfl huv
  · exact absurd hadj hnzr
  · rfl
  · exact absurd hadj hra1
  · exact absurd hadj.symm hnzr
  · exact absurd rfl huv

lemma complLiftable_of_two_4sets {n : ℕ} {G : SimpleGraph (Fin n)} {B₁ B₂ : Finset (Fin n)}
    (hd : Disjoint B₁ B₂) (h₁ : LiftableElem Gᶜ B₁ 2) (h₂ : LiftableElem Gᶜ B₂ 2) :
    ComplLiftable Gᶜ 4 := by
  refine ⟨[(B₁, 2), (B₂, 2)], ?_, ?_, by simp⟩
  · rw [List.pairwise_cons]
    exact ⟨fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact hd,
      List.pairwise_singleton _ _⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h₁
    · exact h₂

/- ============================================================================
   SECTION 1B: Fast Cycle & Two-Block Saving Builders + Relabeling Bijections
   ============================================================================ -/

def listGetEmb {k n : ℕ} (L : List (Fin n)) (hlen : L.length = k) (hnd : L.Nodup) :
    Fin k ↪ Fin n :=
  ⟨fun i => L[i.1]'(by omega), fun i j hij => by
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext hidx⟩

lemma mem_map_listGetEmb {k n : ℕ} (L : List (Fin n)) (hlen : L.length = k) (hnd : L.Nodup)
    (x : Fin n) : x ∈ Finset.univ.map (listGetEmb L hlen hnd) ↔ x ∈ L := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, listGetEmb]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _
  · intro hx
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨idx, hlen ▸ hlt⟩, rfl⟩

lemma hasSaving_of_c6 {n : ℕ} (G : SimpleGraph (Fin n)) {v₀ v₁ v₂ v₃ v₄ v₅ : Fin n}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin n)).Nodup)
    (a0 : G.Adj v₀ v₁) (a1 : G.Adj v₁ v₂) (a2 : G.Adj v₂ v₃)
    (a3 : G.Adj v₃ v₄) (a4 : G.Adj v₄ v₅) (a5 : G.Adj v₅ v₀) :
    HasSavingN G 3 := by
  let f := listGetEmb [v₀, v₁, v₂, v₃, v₄, v₅] (k := 3 + 3) rfl hnodup
  refine cycle_saving_single G 3 f (fun i => ?_)
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by have := i.2; omega
  rcases hi with h | h | h | h | h | h
  · have : i = 0 := Fin.ext h; subst this; exact a0
  · have : i = 1 := Fin.ext h; subst this; exact a1
  · have : i = 2 := Fin.ext h; subst this; exact a2
  · have : i = 3 := Fin.ext h; subst this; exact a3
  · have : i = 4 := Fin.ext h; subst this; exact a4
  · have : i = 5 := Fin.ext h; subst this; exact a5

lemma hasSaving_of_c7 {n : ℕ} (G : SimpleGraph (Fin n)) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : Fin n}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆] : List (Fin n)).Nodup)
    (a0 : G.Adj v₀ v₁) (a1 : G.Adj v₁ v₂) (a2 : G.Adj v₂ v₃)
    (a3 : G.Adj v₃ v₄) (a4 : G.Adj v₄ v₅) (a5 : G.Adj v₅ v₆) (a6 : G.Adj v₆ v₀) :
    HasSavingN G 3 := by
  let f := listGetEmb [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (k := 4 + 3) rfl hnodup
  refine cycle_saving_single G 4 f (fun i => ?_)
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 6 := by
    have := i.2; omega
  rcases hi with h | h | h | h | h | h | h
  · have : i = 0 := Fin.ext h; subst this; exact a0
  · have : i = 1 := Fin.ext h; subst this; exact a1
  · have : i = 2 := Fin.ext h; subst this; exact a2
  · have : i = 3 := Fin.ext h; subst this; exact a3
  · have : i = 4 := Fin.ext h; subst this; exact a4
  · have : i = 5 := Fin.ext h; subst this; exact a5
  · have : i = 6 := Fin.ext h; subst this; exact a6

lemma hasSaving_of_c8 {n : ℕ} (G : SimpleGraph (Fin n)) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin n}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List (Fin n)).Nodup)
    (a0 : G.Adj v₀ v₁) (a1 : G.Adj v₁ v₂) (a2 : G.Adj v₂ v₃) (a3 : G.Adj v₃ v₄)
    (a4 : G.Adj v₄ v₅) (a5 : G.Adj v₅ v₆) (a6 : G.Adj v₆ v₇) (a7 : G.Adj v₇ v₀) :
    HasSavingN G 3 := by
  let f := listGetEmb [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] (k := 5 + 3) rfl hnodup
  have hc := cycle_saving_single G 5 f (fun i => by
    have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 7 := by
      have := i.2; omega
    rcases hi with h | h | h | h | h | h | h | h
    · have : i = 0 := Fin.ext h; subst this; exact a0
    · have : i = 1 := Fin.ext h; subst this; exact a1
    · have : i = 2 := Fin.ext h; subst this; exact a2
    · have : i = 3 := Fin.ext h; subst this; exact a3
    · have : i = 4 := Fin.ext h; subst this; exact a4
    · have : i = 5 := Fin.ext h; subst this; exact a5
    · have : i = 6 := Fin.ext h; subst this; exact a6
    · have : i = 7 := Fin.ext h; subst this; exact a7)
  exact hasSaving_le_of_le (by omega : 3 ≤ (5 + 3) / 2) hc

lemma hasSaving_of_k3_c4 {n : ℕ} (G : SimpleGraph (Fin n)) {x₀ x₁ x₂ y₀ y₁ y₂ y₃ : Fin n}
    (tx0 : G.Adj x₀ x₁) (tx1 : G.Adj x₁ x₂) (tx2 : G.Adj x₂ x₀)
    (cy0 : G.Adj y₀ y₁) (cy1 : G.Adj y₁ y₂) (cy2 : G.Adj y₂ y₃) (cy3 : G.Adj y₃ y₀)
    (hnd2 : ([y₀, y₁, y₂, y₃] : List (Fin n)).Nodup)
    (hdisj : Disjoint ({x₀, x₁, x₂} : Finset (Fin n)) ({y₀, y₁, y₂, y₃} : Finset (Fin n))) :
    HasSavingN G 3 := by
  obtain ⟨f1, hm1, _, hadj1⟩ := exists_tri_emb G tx0 tx1 tx2
  let f2 := listGetEmb [y₀, y₁, y₂, y₃] (k := 1 + 3) rfl hnd2
  have hm2 : Finset.univ.map f2 = {y₀, y₁, y₂, y₃} := by
    ext z
    rw [mem_map_listGetEmb]
    simp
  refine ⟨[(Finset.univ.map f1, 1), (Finset.univ.map f2, 2)], ?_, ?_, by simp⟩
  · rw [List.pairwise_cons]
    exact ⟨fun p hp => by rw [List.mem_singleton] at hp; subst hp; dsimp; rwa [hm1, hm2],
      List.pairwise_singleton _ _⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨0, f1, rfl, rfl, hadj1⟩
    · refine Or.inr ⟨1, f2, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
      rcases hi with h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cy0
      · have : i = 1 := Fin.ext h; subst this; exact cy1
      · have : i = 2 := Fin.ext h; subst this; exact cy2
      · have : i = 3 := Fin.ext h; subst this; exact cy3

lemma hasSaving_of_k3_c5 {n : ℕ} (G : SimpleGraph (Fin n)) {x₀ x₁ x₂ y₀ y₁ y₂ y₃ y₄ : Fin n}
    (tx0 : G.Adj x₀ x₁) (tx1 : G.Adj x₁ x₂) (tx2 : G.Adj x₂ x₀)
    (cy0 : G.Adj y₀ y₁) (cy1 : G.Adj y₁ y₂) (cy2 : G.Adj y₂ y₃)
    (cy3 : G.Adj y₃ y₄) (cy4 : G.Adj y₄ y₀)
    (hnd2 : ([y₀, y₁, y₂, y₃, y₄] : List (Fin n)).Nodup)
    (hdisj : Disjoint ({x₀, x₁, x₂} : Finset (Fin n)) ({y₀, y₁, y₂, y₃, y₄} : Finset (Fin n))) :
    HasSavingN G 3 := by
  obtain ⟨f1, hm1, _, hadj1⟩ := exists_tri_emb G tx0 tx1 tx2
  let f2 := listGetEmb [y₀, y₁, y₂, y₃, y₄] (k := 2 + 3) rfl hnd2
  have hm2 : Finset.univ.map f2 = {y₀, y₁, y₂, y₃, y₄} := by
    ext z
    rw [mem_map_listGetEmb]
    simp
  refine ⟨[(Finset.univ.map f1, 1), (Finset.univ.map f2, 2)], ?_, ?_, by simp⟩
  · rw [List.pairwise_cons]
    exact ⟨fun p hp => by rw [List.mem_singleton] at hp; subst hp; dsimp; rwa [hm1, hm2],
      List.pairwise_singleton _ _⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨0, f1, rfl, rfl, hadj1⟩
    · refine Or.inr ⟨2, f2, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by have := i.2; omega
      rcases hi with h | h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cy0
      · have : i = 1 := Fin.ext h; subst this; exact cy1
      · have : i = 2 := Fin.ext h; subst this; exact cy2
      · have : i = 3 := Fin.ext h; subst this; exact cy3
      · have : i = 4 := Fin.ext h; subst this; exact cy4

lemma hasSaving_of_d5 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B : Finset (Fin n)} (hB5 : B.card = 5) (hedges : 8 ≤ edgesOn G B) :
    HasSavingN G 3 := by
  classical
  have hsum := two_mul_edges_add_compl_eq G B
  have hsum5 := hsum
  rw [hB5] at hsum5
  dsimp only [edgesOn] at hedges
  have hc_le : ((B ×ˢ B).filter (fun p => p.1 < p.2 ∧ Gᶜ.Adj p.1 p.2)).card + 3 ≤ B.card := by
    omega
  have helem := isElem_compl_of_edgesOn_le Gᶜ (by omega : 3 ≤ B.card) hc_le
  rw [compl_compl] at helem
  have hw3 : B.card - 2 = 3 := by omega
  rw [hw3] at helem
  exact ⟨[(B, 3)], List.pairwise_singleton _ _, fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact helem, by simp⟩

lemma extend_emb_to_bij8 {k : ℕ} (hk : k ≤ 8) (f : Fin k ↪ Fin 8) :
    ∃ e : Fin 8 ↪ Fin 8, Finset.univ.map e = Finset.univ ∧
      ∀ i : Fin k, e ⟨i.1, by omega⟩ = f i := by
  classical
  let M := Finset.univ.map f
  let R := (Finset.univ : Finset (Fin 8)) \ M
  have hMcard : M.card = k := by dsimp [M]; rw [Finset.card_map, Finset.card_fin]
  have hRcard : R.card = 8 - k := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 8)) M
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_fin, hMcard] at h1
    change R.card + k = 8 at h1
    omega
  let eqR : Fin (8 - k) ≃ {x : Fin 8 // x ∈ R} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
  let g : Fin 8 → Fin 8 := fun i =>
    if hi : i.1 < k then f ⟨i.1, hi⟩ else (eqR ⟨i.1 - k, by omega⟩).1
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (f.injective hij))
    · exfalso
      have hmemR := (eqR ⟨j.1 - k, by omega⟩).2
      have hmemM : f ⟨i.1, hi⟩ ∈ M := Finset.mem_map_of_mem f (Finset.mem_univ _)
      exact (Finset.mem_sdiff.mp hmemR).2 (hij ▸ hmemM)
    · exfalso
      have hmemR := (eqR ⟨i.1 - k, by omega⟩).2
      have hmemM : f ⟨j.1, hj⟩ ∈ M := Finset.mem_map_of_mem f (Finset.mem_univ _)
      exact (Finset.mem_sdiff.mp hmemR).2 (hij.symm ▸ hmemM)
    · have hsub := eqR.injective (Subtype.ext hij)
      have := Fin.mk.inj hsub
      exact Fin.ext (by omega)
  let e : Fin 8 ↪ Fin 8 := ⟨g, hginj⟩
  have hmap : Finset.univ.map e = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]
  exact ⟨e, hmap, fun i => dif_pos i.2⟩

lemma edgesOn_erase2_comap_ge {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (e : Fin 8 ↪ Fin 8) (hmap : Finset.univ.map e = Finset.univ)
    [DecidableRel (G.comap e).Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v)) :
    ∀ i j : Fin 8, i ≠ j →
      4 ≤ edgesOn (G.comap e) (((Finset.univ : Finset (Fin 8)).erase i).erase j) := by
  intro i j hij
  let S₀ := ((Finset.univ : Finset (Fin 8)).erase i).erase j
  let S := ((Finset.univ : Finset (Fin 8)).erase (e i)).erase (e j)
  have heij : e i ≠ e j := fun h => hij (e.injective h)
  have hS_eq : S₀.map e = S := by
    ext x
    simp only [S₀, S, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ⟨haj, hai⟩, rfl⟩
      exact ⟨fun h => haj (e.injective h), fun h => hai (e.injective h)⟩
    · rintro ⟨hxej, hxei⟩
      have hxuniv : x ∈ Finset.univ.map e := by rw [hmap]; exact Finset.mem_univ x
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxuniv
      exact ⟨a, ⟨fun h => hxej (congrArg e h), fun h => hxei (congrArg e h)⟩, rfl⟩
  let P₀ := (S₀ ×ˢ S₀).filter (fun p => p.1 < p.2 ∧ (G.comap e).Adj p.1 p.2)
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hcard_eq : P₀.card = P.card := by
    refine Finset.card_bij (fun p _ => if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1))
      (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_) (fun q hp => ?_)
    · rcases p with ⟨a, b⟩
      obtain ⟨habS, hlt, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
      have haS : e a ∈ S := by rw [← hS_eq]; exact Finset.mem_map_of_mem e ha
      have hbS : e b ∈ S := by rw [← hS_eq]; exact Finset.mem_map_of_mem e hb
      have hne : e a ≠ e b := fun h => (ne_of_lt hlt) (e.injective h)
      dsimp only
      by_cases h1 : e a < e b
      · rw [if_pos h1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hbS⟩, h1, hadj⟩
      · rw [if_neg h1]
        have hgt : e b < e a := lt_of_le_of_ne (not_lt.mp h1) hne.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbS, haS⟩, hgt, hadj.symm⟩
    · rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      obtain ⟨_, hlt₁, _⟩ := Finset.mem_filter.mp h₁
      obtain ⟨_, hlt₂, _⟩ := Finset.mem_filter.mp h₂
      dsimp only at heq
      split_ifs at heq with c1 c2 c2
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        exact Prod.ext (e.injective r1) (e.injective r2)
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        have h1' := e.injective r1; subst h1'
        have h2' := e.injective r2; subst h2'
        exact absurd hlt₁ (lt_asymm hlt₂)
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        have h1' := e.injective r1; subst h1'
        have h2' := e.injective r2; subst h2'
        exact absurd hlt₁ (lt_asymm hlt₂)
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        exact Prod.ext (e.injective r2) (e.injective r1)
    · rcases q with ⟨x, y⟩
      obtain ⟨hxyS, hlt, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyS
      rw [← hS_eq] at hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun h => (ne_of_lt hlt) (congrArg e h)
      rcases lt_trichotomy a b with h1 | rfl | h1
      · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h1, hadj⟩, ?_⟩
        dsimp only; rw [if_pos hlt]
      · exact absurd rfl hab
      · have hn : ¬ e b < e a := not_lt.mpr (le_of_lt hlt)
        refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h1, hadj.symm⟩, ?_⟩
        dsimp only; rw [if_neg hn]
  change 4 ≤ P₀.card
  rw [hcard_eq]
  exact hno2del (e i) (e j) heij

lemma edgesOn_erase2_le_three_contra {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    {u v : Fin 8} (huv : u ≠ v) (e₁ e₂ e₃ : Sym2 (Fin 8))
    (hcov : ∀ a ∈ ((Finset.univ : Finset (Fin 8)).erase u).erase v,
            ∀ b ∈ ((Finset.univ : Finset (Fin 8)).erase u).erase v,
            a ≠ b → G.Adj a b → s(a, b) = e₁ ∨ s(a, b) = e₂ ∨ s(a, b) = e₃) : False := by
  let E : Finset (Sym2 (Fin 8)) := {e₁, e₂, e₃}
  have hE3 : E.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hle := edgesOn_le_of_cover G (((Finset.univ : Finset (Fin 8)).erase u).erase v) E
    (fun a ha b hb hab hadj => by
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      exact hcov a ha b hb hab hadj)
  have hge := hno2del u v huv
  omega

/- ============================================================================
   SECTION 2: The `C_4`-Free Branch (`¬ ∃ C_4 → False`)
   ============================================================================ -/

lemma no_dense_ge_two_of_no_c4 {G : SimpleGraph (Fin 8)}
    (hnG3 : ¬ HasSavingN G 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G.Adj a₀ a₁ → G.Adj a₁ a₂ → G.Adj a₂ a₃ → G.Adj a₃ a₀ → False)
    {B : Finset (Fin 8)} {w : ℕ} (hd : DenseElem G B w) (hw2 : 2 ≤ w) : False := by
  classical
  have hw_eq : w = 2 := by
    by_contra hne
    exact hnG3 ⟨[(B, w)], List.pairwise_singleton _ _, fun p hp => by
      rw [List.mem_singleton] at hp; subst hp; exact Or.inl hd, by simp; omega⟩
  subst hw_eq
  obtain ⟨_, hBcard_eq, F, hFcard, hFmem⟩ := hd
  have hB4 : B.card = 4 := by omega
  have hF1 : F.card ≤ 1 := by omega
  let eqB : Fin 4 ≃ {x : Fin 8 // x ∈ B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB4])).symm
  let x₀ := (eqB 0).1; let x₁ := (eqB 1).1; let x₂ := (eqB 2).1; let x₃ := (eqB 3).1
  have hx0 : x₀ ∈ B := (eqB 0).2; have hx1 : x₁ ∈ B := (eqB 1).2
  have hx2 : x₂ ∈ B := (eqB 2).2; have hx3 : x₃ ∈ B := (eqB 3).2
  have hn01 : x₀ ≠ x₁ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn02 : x₀ ≠ x₂ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn03 : x₀ ≠ x₃ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn12 : x₁ ≠ x₂ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn13 : x₁ ≠ x₃ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn23 : x₂ ≠ x₃ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hat_most_one_nonedge : ∀ {a b c d : Fin 8}, a ∈ B → b ∈ B → c ∈ B → d ∈ B →
      a ≠ b → c ≠ d → (s(a, b) : Sym2 (Fin 8)) ≠ s(c, d) → ¬ G.Adj a b → G.Adj c d := by
    intro a b c d ha hb hc hd hab hcd hne hnab
    by_contra hncd
    have hsub : ({s(a, b), s(c, d)} : Finset (Sym2 (Fin 8))) ⊆ F := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hFmem a ha b hb hab hnab
      · exact hFmem c hc d hd hcd hncd
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  by_cases ha01 : G.Adj x₀ x₁
  · by_cases ha23 : G.Adj x₂ x₃
    · by_cases ha12 : G.Adj x₁ x₂
      · by_cases ha30 : G.Adj x₃ x₀
        · exact hnoc4 x₀ x₁ x₂ x₃ (by simp [hn01, hn02, hn03, hn12, hn13, hn23]) ha01 ha12 ha23 ha30
        · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx3 hx0 hx0 hx2 hn03.symm hn02
            (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn03 h1.symm; exact hn23 h1.symm) ha30
          have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx3 hx0 hx1 hx3 hn03.symm hn13
            (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn13 h1.symm; exact hn01 h2) ha30
          exact hnoc4 x₀ x₁ x₃ x₂ (by simp [hn01, hn03, hn02, hn13, hn12, hn23.symm]) ha01 ha13 ha23.symm ha02.symm
      · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx1 hx2 hx0 hx2 hn12 hn02
          (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn01 h1.symm; exact hn12 h1) ha12
        have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx1 hx2 hx1 hx3 hn12 hn13
          (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hn23 h2; exact hn13 h1) ha12
        exact hnoc4 x₀ x₁ x₃ x₂ (by simp [hn01, hn03, hn02, hn13, hn12, hn23.symm]) ha01 ha13 ha23.symm ha02.symm
    · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx2 hx3 hx0 hx2 hn23 hn02
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hn02 h1.symm; exact hn03 h2.symm) ha23
      have ha21 : G.Adj x₂ x₁ := hat_most_one_nonedge hx2 hx3 hx2 hx1 hn23 hn12.symm
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hn13 h2.symm; exact hn12 h1.symm) ha23
      have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx2 hx3 hx1 hx3 hn23 hn13
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hn12 h1.symm; exact hn23 h1) ha23
      have ha30 : G.Adj x₃ x₀ := hat_most_one_nonedge hx2 hx3 hx3 hx0 hn23 hn03.symm
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hn23 h1; exact hn02 h1.symm) ha23
      exact hnoc4 x₀ x₂ x₁ x₃ (by simp [hn02, hn01, hn03, hn12.symm, hn23, hn13]) ha02 ha21 ha13 ha30
  · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx0 hx1 hx0 hx2 hn01 hn02
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hn12 h2; exact hn02 h1) ha01
    have ha21 : G.Adj x₂ x₁ := hat_most_one_nonedge hx0 hx1 hx2 hx1 hn01 hn12.symm
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn02 h1; exact hn12 h2) ha01
    have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx0 hx1 hx1 hx3 hn01 hn13
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn01 h1; exact hn03 h1) ha01
    have ha30 : G.Adj x₃ x₀ := hat_most_one_nonedge hx0 hx1 hx3 hx0 hn01 hn03.symm
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn03 h1; exact hn13 h2) ha01
    exact hnoc4 x₀ x₂ x₁ x₃ (by simp [hn02, hn01, hn03, hn12.symm, hn23, hn13]) ha02 ha21 ha13 ha30

lemma exists_tri_of_isElem_one {G : SimpleGraph (Fin 8)} {B : Finset (Fin 8)}
    (h : IsElemN G B 1) :
    ∃ a b c : Fin 8, ({a, b, c} : Finset (Fin 8)) = B ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  rcases h with ⟨_, hB3_eq, F, hFc, hFm⟩ | ⟨k, f, rfl, hk, hadj⟩
  · have hB3 : B.card = 3 := by omega
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    let eqB : Fin 3 ≃ {x : Fin 8 // x ∈ B} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB3])).symm
    let a := (eqB 0).1; let b := (eqB 1).1; let c := (eqB 2).1
    have hab : a ≠ b := fun h => by have := eqB.injective (Subtype.ext h); omega
    have hbc : b ≠ c := fun h => by have := eqB.injective (Subtype.ext h); omega
    have hca : c ≠ a := fun h => by have := eqB.injective (Subtype.ext h); omega
    have hclq : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hn
      have hm := hFm x hx y hy hxy hn
      rw [hF0] at hm
      exact Finset.notMem_empty _ hm
    refine ⟨a, b, c, ?_, hclq a (eqB 0).2 b (eqB 1).2 hab,
      hclq b (eqB 1).2 c (eqB 2).2 hbc, hclq c (eqB 2).2 a (eqB 0).2 hca⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (eqB 0).2
      · exact (eqB 1).2
      · exact (eqB 2).2
    · have hc3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hbc]
      omega
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨f 0, f 1, f 2, ?_, by simpa using hadj 0, by simpa using hadj 1, by simpa using hadj 2⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp

lemma classify_packing_of_no_c4 {G : SimpleGraph (Fin 8)}
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G.Adj a₀ a₁ → G.Adj a₁ a₂ → G.Adj a₂ a₃ → G.Adj a₃ a₀ → False) :
    (∃ f : Fin 5 ↪ Fin 8,
      ∀ i : Fin 5, G.Adj (f i) (f ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
    (∃ f : Fin 6 ↪ Fin 8,
      G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 2) (f 0) ∧
      G.Adj (f 3) (f 4) ∧ G.Adj (f 4) (f 5) ∧ G.Adj (f 5) (f 3)) := by
  obtain ⟨L, hpw, hall, hsum⟩ := hG2
  have hsum2 : (L.map Prod.snd).sum = 2 := by
    by_contra hne
    exact hnG3 ⟨L, hpw, hall, by omega⟩
  rcases L with _ | ⟨p₁, L'⟩
  · simp at hsum2
  · have hp1_pos := isElem_pos (hall p₁ List.mem_cons_self)
    rcases L' with _ | ⟨p₂, L''⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum2
      have helem1 := hall p₁ List.mem_cons_self
      rw [hsum2] at helem1
      rcases helem1 with hd | ⟨k, f, _, hk, hadj⟩
      · exact False.elim (no_dense_ge_two_of_no_c4 hnG3 hnoc4 hd (le_refl 2))
      · have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · exfalso
          refine hnoc4 (f 0) (f 1) (f 2) (f 3) ?_
            (by simpa using hadj 0) (by simpa using hadj 1)
            (by simpa using hadj 2) (by simpa using hadj 3)
          simp [f.injective.ne]
        · exact Or.inl ⟨f, hadj⟩
    · have hp2_pos := isElem_pos (hall p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      rcases L'' with _ | ⟨p₃, _⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum2
        have hw1 : p₁.2 = 1 := by omega
        have hw2 : p₂.2 = 1 := by omega
        have he1 := hall p₁ List.mem_cons_self
        have he2 := hall p₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hw1] at he1; rw [hw2] at he2
        obtain ⟨a₀, a₁, a₂, hB1, ha01, ha12, ha20⟩ := exists_tri_of_isElem_one he1
        obtain ⟨b₀, b₁, b₂, hB2, hb01, hb12, hb20⟩ := exists_tri_of_isElem_one he2
        rw [List.pairwise_cons] at hpw
        have hdisj : Disjoint ({a₀, a₁, a₂} : Finset (Fin 8)) ({b₀, b₁, b₂} : Finset (Fin 8)) := by
          rw [hB1, hB2]
          exact hpw.1 p₂ List.mem_cons_self
        have hnd : ([a₀, a₁, a₂, b₀, b₁, b₂] : List (Fin 8)).Nodup := by
          have ha01n := G.ne_of_adj ha01; have ha12n := G.ne_of_adj ha12; have ha20n := G.ne_of_adj ha20
          have hb01n := G.ne_of_adj hb01; have hb12n := G.ne_of_adj hb12; have hb20n := G.ne_of_adj hb20
          have hd_ne : ∀ x ∈ ({a₀, a₁, a₂} : Finset (Fin 8)),
              ∀ y ∈ ({b₀, b₁, b₂} : Finset (Fin 8)), x ≠ y :=
            fun x hx y hy h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
          simp [ha01n, ha12n, ha20n.symm, hb01n, hb12n, hb20n.symm,
            hd_ne a₀ (by simp) b₀ (by simp), hd_ne a₀ (by simp) b₁ (by simp), hd_ne a₀ (by simp) b₂ (by simp),
            hd_ne a₁ (by simp) b₀ (by simp), hd_ne a₁ (by simp) b₁ (by simp), hd_ne a₁ (by simp) b₂ (by simp),
            hd_ne a₂ (by simp) b₀ (by simp), hd_ne a₂ (by simp) b₁ (by simp), hd_ne a₂ (by simp) b₂ (by simp)]
        let f := listGetEmb [a₀, a₁, a₂, b₀, b₁, b₂] (k := 6) rfl hnd
        exact Or.inr ⟨f, ha01, ha12, ha20, hb01, hb12, hb20⟩
      · have hp3_pos := isElem_pos
          (hall p₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        simp only [List.map_cons, List.sum_cons] at hsum2
        omega

def t1RemEdge (u : Fin 8) : Sym2 (Fin 8) :=
  if u = 0 then s(1, 2) else if u = 1 then s(0, 2) else s(0, 1)

def t2RemEdge (v : Fin 8) : Sym2 (Fin 8) :=
  if v = 3 then s(4, 5) else if v = 4 then s(3, 5) else s(3, 4)

lemma sym2_eq_t1RemEdge {u x y : Fin 8} (hu : u ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hx : x ∈ ({0, 1, 2} : Finset (Fin 8))) (hy : y ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x ≠ y) : s(x, y) = t1RemEdge u := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hx hy
  rcases hu with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxu | exact absurd rfl hyu | exact absurd rfl hxy |
      rfl | exact Sym2.eq_swap

lemma sym2_eq_t2RemEdge {v x y : Fin 8} (hv : v ∈ ({3, 4, 5} : Finset (Fin 8)))
    (hx : x ∈ ({3, 4, 5} : Finset (Fin 8))) (hy : y ∈ ({3, 4, 5} : Finset (Fin 8)))
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) : s(x, y) = t2RemEdge v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hx hy
  rcases hv with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxv | exact absurd rfl hyv | exact absurd rfl hxy |
      rfl | exact Sym2.eq_swap

lemma t1_third {x y : Fin 8} (hx : x ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hy : y ∈ ({0, 1, 2} : Finset (Fin 8))) (hxy : x ≠ y) :
    ∃ z ∈ ({0, 1, 2} : Finset (Fin 8)), z ≠ x ∧ z ≠ y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨2, by simp, by decide, by decide⟩
  · exact ⟨1, by simp, by decide, by decide⟩
  · exact ⟨2, by simp, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨0, by simp, by decide, by decide⟩
  · exact ⟨1, by simp, by decide, by decide⟩
  · exact ⟨0, by simp, by decide, by decide⟩
  · exact absurd rfl hxy

lemma t2_third {x y : Fin 8} (hx : x ∈ ({3, 4, 5} : Finset (Fin 8)))
    (hy : y ∈ ({3, 4, 5} : Finset (Fin 8))) (hxy : x ≠ y) :
    ∃ z ∈ ({3, 4, 5} : Finset (Fin 8)), z ≠ x ∧ z ≠ y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨5, by simp, by decide, by decide⟩
  · exact ⟨4, by simp, by decide, by decide⟩
  · exact ⟨5, by simp, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨3, by simp, by decide, by decide⟩
  · exact ⟨4, by simp, by decide, by decide⟩
  · exact ⟨3, by simp, by decide, by decide⟩
  · exact absurd rfl hxy

lemma fin8_part_tri (x : Fin 8) :
    x ∈ ({0, 1, 2} : Finset (Fin 8)) ∨ x ∈ ({3, 4, 5} : Finset (Fin 8)) ∨ (x = 6 ∨ x = 7) := by
  fin_cases x <;> simp

lemma twok3_del_contra {G₀ : SimpleGraph (Fin 8)} [DecidableRel G₀.Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G₀ (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    {u v : Fin 8} (hu : u ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hv : v ∈ ({3, 4, 5} : Finset (Fin 8))) (e_extra : Sym2 (Fin 8))
    (hrest : ∀ x y : Fin 8, x ≠ u → x ≠ v → y ≠ u → y ≠ v → x ≠ y → G₀.Adj x y →
      ¬ (x ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 8))) →
      ¬ (x ∈ ({3, 4, 5} : Finset (Fin 8)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 8))) →
      s(x, y) = e_extra) : False := by
  have huv : u ≠ v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  refine edgesOn_erase2_le_three_contra hno2del huv (t1RemEdge u) (t2RemEdge v) e_extra
    (fun x hx y hy hxy hadj => ?_)
  obtain ⟨hxv, hxu_er⟩ := Finset.mem_erase.mp hx
  obtain ⟨hxu, _⟩ := Finset.mem_erase.mp hxu_er
  obtain ⟨hyv, hyu_er⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyu, _⟩ := Finset.mem_erase.mp hyu_er
  by_cases ht1 : x ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 8))
  · exact Or.inl (sym2_eq_t1RemEdge hu ht1.1 ht1.2 hxu hyu hxy)
  · by_cases ht2 : x ∈ ({3, 4, 5} : Finset (Fin 8)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 8))
    · exact Or.inr (Or.inl (sym2_eq_t2RemEdge hv ht2.1 ht2.2 hxv hyv hxy))
    · exact Or.inr (Or.inr (hrest x y hxu hxv hyu hyv hxy hadj ht1 ht2))

lemma nodup4_of_mem_parts {a b c d : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([a, b, c, d] : List (Fin 8)).Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

lemma nodup6_explicit {v₀ v₁ v₂ v₃ v₄ v₅ : Fin 8}
    (n01 : v₀ ≠ v₁) (n02 : v₀ ≠ v₂) (n03 : v₀ ≠ v₃) (n04 : v₀ ≠ v₄) (n05 : v₀ ≠ v₅)
    (n12 : v₁ ≠ v₂) (n13 : v₁ ≠ v₃) (n14 : v₁ ≠ v₄) (n15 : v₁ ≠ v₅)
    (n23 : v₂ ≠ v₃) (n24 : v₂ ≠ v₄) (n25 : v₂ ≠ v₅)
    (n34 : v₃ ≠ v₄) (n35 : v₃ ≠ v₅) (n45 : v₄ ≠ v₅) :
    ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin 8)).Nodup := by
  simp [n01, n02, n03, n04, n05, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45]

lemma ne_of_t1_t2 {a b : Fin 8} (ha : a ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hb : b ∈ ({3, 4, 5} : Finset (Fin 8))) : a ≠ b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

lemma ne_of_t1_r {a r : Fin 8} (ha : a ∈ ({0, 1, 2} : Finset (Fin 8))) (hr : r = 6 ∨ r = 7) :
    a ≠ r := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide

lemma ne_of_t2_r {b r : Fin 8} (hb : b ∈ ({3, 4, 5} : Finset (Fin 8))) (hr : r = 6 ∨ r = 7) :
    b ≠ r := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide

lemma twok3_std_false {G₀ : SimpleGraph (Fin 8)} [DecidableRel G₀.Adj]
    (hnG3 : ¬ HasSavingN G₀ 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G₀.Adj a₀ a₁ → G₀.Adj a₁ a₂ → G₀.Adj a₂ a₃ → G₀.Adj a₃ a₀ → False)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G₀ (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (ht01 : G₀.Adj 0 1) (ht12 : G₀.Adj 1 2) (ht20 : G₀.Adj 2 0)
    (ht34 : G₀.Adj 3 4) (ht45 : G₀.Adj 4 5) (ht53 : G₀.Adj 5 3) : False := by
  classical
  have hclq1 : ∀ {x y : Fin 8}, x ∈ ({0, 1, 2} : Finset (Fin 8)) →
      y ∈ ({0, 1, 2} : Finset (Fin 8)) → x ≠ y → G₀.Adj x y :=
    fun hx hy hxy => adj_of_both_mem_tri G₀ ht01 ht12 ht20 hx hy hxy
  have hclq2 : ∀ {x y : Fin 8}, x ∈ ({3, 4, 5} : Finset (Fin 8)) →
      y ∈ ({3, 4, 5} : Finset (Fin 8)) → x ≠ y → G₀.Adj x y :=
    fun hx hy hxy => adj_of_both_mem_tri G₀ ht34 ht45 ht53 hx hy hxy
  have hcross_uniq : ∀ {a₁ a₂ b₁ b₂ : Fin 8},
      a₁ ∈ ({0, 1, 2} : Finset (Fin 8)) → a₂ ∈ ({0, 1, 2} : Finset (Fin 8)) →
      b₁ ∈ ({3, 4, 5} : Finset (Fin 8)) → b₂ ∈ ({3, 4, 5} : Finset (Fin 8)) →
      G₀.Adj a₁ b₁ → G₀.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hadj1 hadj2
    by_cases ha : a₁ = a₂
    · subst ha
      refine ⟨rfl, ?_⟩
      by_contra hb
      obtain ⟨b₃, hb3, hb31, hb32⟩ := t2_third hb1 hb2 hb
      exact hnoc4 a₁ b₁ b₃ b₂
        (nodup4_of_mem_parts (ne_of_t1_t2 ha1 hb1) (ne_of_t1_t2 ha1 hb3) (ne_of_t1_t2 ha1 hb2)
          hb31.symm hb hb32)
        hadj1 (hclq2 hb1 hb3 hb31.symm) (hclq2 hb3 hb2 hb32) hadj2.symm
    · by_cases hb : b₁ = b₂
      · subst hb
        exfalso
        obtain ⟨a₃, ha3, ha31, ha32⟩ := t1_third ha1 ha2 ha
        exact hnoc4 b₁ a₁ a₃ a₂
          (nodup4_of_mem_parts (ne_of_t1_t2 ha1 hb1).symm (ne_of_t1_t2 ha3 hb1).symm
            (ne_of_t1_t2 ha2 hb1).symm ha31.symm ha ha32)
          hadj1.symm (hclq1 ha1 ha3 ha31.symm) (hclq1 ha3 ha2 ha32) hadj2
      · exfalso
        exact hnoc4 a₁ b₁ b₂ a₂
          (nodup4_of_mem_parts (ne_of_t1_t2 ha1 hb1) (ne_of_t1_t2 ha1 hb2) ha
            hb (ne_of_t1_t2 ha2 hb1).symm (ne_of_t1_t2 ha2 hb2).symm)
          hadj1 (hclq2 hb1 hb2 hb) hadj2.symm (hclq1 ha2 ha1 (Ne.symm ha))
  have hr_t1_uniq : ∀ {r a₁ a₂ : Fin 8}, (r = 6 ∨ r = 7) →
      a₁ ∈ ({0, 1, 2} : Finset (Fin 8)) → a₂ ∈ ({0, 1, 2} : Finset (Fin 8)) →
      G₀.Adj r a₁ → G₀.Adj r a₂ → a₁ = a₂ := by
    intro r a₁ a₂ hr ha1 ha2 h1 h2
    by_contra hne
    obtain ⟨a₃, ha3, ha31, ha32⟩ := t1_third ha1 ha2 hne
    exact hnoc4 r a₁ a₃ a₂
      (nodup4_of_mem_parts (ne_of_t1_r ha1 hr).symm (ne_of_t1_r ha3 hr).symm
        (ne_of_t1_r ha2 hr).symm ha31.symm hne ha32)
      h1 (hclq1 ha1 ha3 ha31.symm) (hclq1 ha3 ha2 ha32) h2.symm
  have hr_t2_uniq : ∀ {r b₁ b₂ : Fin 8}, (r = 6 ∨ r = 7) →
      b₁ ∈ ({3, 4, 5} : Finset (Fin 8)) → b₂ ∈ ({3, 4, 5} : Finset (Fin 8)) →
      G₀.Adj r b₁ → G₀.Adj r b₂ → b₁ = b₂ := by
    intro r b₁ b₂ hr hb1 hb2 h1 h2
    by_contra hne
    obtain ⟨b₃, hb3, hb31, hb32⟩ := t2_third hb1 hb2 hne
    exact hnoc4 r b₁ b₃ b₂
      (nodup4_of_mem_parts (ne_of_t2_r hb1 hr).symm (ne_of_t2_r hb3 hr).symm
        (ne_of_t2_r hb2 hr).symm hb31.symm hne hb32)
      h1 (hclq2 hb1 hb3 hb31.symm) (hclq2 hb3 hb2 hb32) h2.symm
  have h_no_r_both_and_disj_bridge : ∀ {r a b a' b' : Fin 8}, (r = 6 ∨ r = 7) →
      a ∈ ({0, 1, 2} : Finset (Fin 8)) → a' ∈ ({0, 1, 2} : Finset (Fin 8)) →
      b ∈ ({3, 4, 5} : Finset (Fin 8)) → b' ∈ ({3, 4, 5} : Finset (Fin 8)) →
      a ≠ a' → b ≠ b' → G₀.Adj r a → G₀.Adj r b → G₀.Adj a' b' → False := by
    intro r a b a' b' hr ha ha' hb hb' haa' hbb' hra hrb hab'
    obtain ⟨a₃, ha3, ha3a, ha3a'⟩ := t1_third ha ha' haa'
    refine hnG3 (hasSaving_of_c6 G₀ ?_ hra (hclq1 ha ha3 ha3a.symm) (hclq1 ha3 ha' ha3a')
      hab' (hclq2 hb' hb hbb'.symm) hrb.symm)
    exact nodup6_explicit
      (ne_of_t1_r ha hr).symm (ne_of_t1_r ha3 hr).symm (ne_of_t1_r ha' hr).symm
      (ne_of_t2_r hb' hr).symm (ne_of_t2_r hb hr).symm
      ha3a.symm haa' (ne_of_t1_t2 ha hb') (ne_of_t1_t2 ha hb)
      ha3a' (ne_of_t1_t2 ha3 hb') (ne_of_t1_t2 ha3 hb)
      (ne_of_t1_t2 ha' hb') (ne_of_t1_t2 ha' hb) hbb'.symm
  -- Representative selectors for the ≤1 bridge and ≤1 neighbor of 6, 7 in T₁, T₂
  have hex_br : ∃ a_br ∈ ({0, 1, 2} : Finset (Fin 8)), ∃ b_br ∈ ({3, 4, 5} : Finset (Fin 8)),
      ∀ a ∈ ({0, 1, 2} : Finset (Fin 8)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 8)),
        G₀.Adj a b → a = a_br ∧ b = b_br := by
    by_cases h : ∃ a ∈ ({0, 1, 2} : Finset (Fin 8)), ∃ b ∈ ({3, 4, 5} : Finset (Fin 8)), G₀.Adj a b
    · obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := h
      exact ⟨a₀, ha₀, b₀, hb₀, fun a ha b hb hab => hcross_uniq ha ha₀ hb hb₀ hab hab₀⟩
    · push Not at h
      exact ⟨0, by simp, 3, by simp, fun a ha b hb hab => False.elim (h a ha b hb hab)⟩
  obtain ⟨a_br, ha_br, b_br, hb_br, hbr⟩ := hex_br
  have hex_r_nb : ∀ r : Fin 8, r = 6 ∨ r = 7 →
      (∃ a_r ∈ ({0, 1, 2} : Finset (Fin 8)), ∀ a ∈ ({0, 1, 2} : Finset (Fin 8)), G₀.Adj r a → a = a_r) ∧
      (∃ b_r ∈ ({3, 4, 5} : Finset (Fin 8)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 8)), G₀.Adj r b → b = b_r) := by
    intro r hr
    constructor
    · by_cases h : ∃ a ∈ ({0, 1, 2} : Finset (Fin 8)), G₀.Adj r a
      · obtain ⟨a₀, ha₀, hra₀⟩ := h
        exact ⟨a₀, ha₀, fun a ha hra => hr_t1_uniq hr ha ha₀ hra hra₀⟩
      · push Not at h
        exact ⟨a_br, ha_br, fun a ha hra => False.elim (h a ha hra)⟩
    · by_cases h : ∃ b ∈ ({3, 4, 5} : Finset (Fin 8)), G₀.Adj r b
      · obtain ⟨b₀, hb₀, hrb₀⟩ := h
        exact ⟨b₀, hb₀, fun b hb hrb => hr_t2_uniq hr hb hb₀ hrb hrb₀⟩
      · push Not at h
        exact ⟨b_br, hb_br, fun b hb hrb => False.elim (h b hb hrb)⟩
  obtain ⟨⟨a₆, ha₆, h6a⟩, ⟨b₆, hb₆, h6b⟩⟩ := hex_r_nb 6 (Or.inl rfl)
  obtain ⟨⟨a₇, ha₇, h7a⟩, ⟨b₇, hb₇, h7b⟩⟩ := hex_r_nb 7 (Or.inr rfl)
  -- Helper classifying any non-internal edge `(x, y)` in `(univ.erase u).erase v`
  have hnon_int_cases : ∀ {x y : Fin 8}, G₀.Adj x y →
      ¬ (x ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 8))) →
      ¬ (x ∈ ({3, 4, 5} : Finset (Fin 8)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 8))) →
      (s(x, y) = s(a_br, b_br) ∧ G₀.Adj a_br b_br) ∨
      (s(x, y) = s(6, a₆) ∧ G₀.Adj 6 a₆) ∨ (s(x, y) = s(6, b₆) ∧ G₀.Adj 6 b₆) ∨
      (s(x, y) = s(7, a₇) ∧ G₀.Adj 7 a₇) ∨ (s(x, y) = s(7, b₇) ∧ G₀.Adj 7 b₇) ∨
      (s(x, y) = s(6, 7) ∧ G₀.Adj 6 7) := by
    intro x y hxy hnt1 hnt2
    have hneq := G₀.ne_of_adj hxy
    rcases fin8_part_tri x with hx1 | hx2 | hxr <;> rcases fin8_part_tri y with hy1 | hy2 | hyr
    · exact absurd ⟨hx1, hy1⟩ hnt1
    · obtain ⟨rfl, rfl⟩ := hbr x hx1 y hy2 hxy
      exact Or.inl ⟨rfl, hxy⟩
    · rcases hyr with rfl | rfl
      · have rfl_x := h6a x hx1 hxy.symm; subst rfl_x
        exact Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩)
      · have rfl_x := h7a x hx1 hxy.symm; subst rfl_x
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩)))
    · obtain ⟨rfl, rfl⟩ := hbr y hy1 x hx2 hxy.symm
      exact Or.inl ⟨Sym2.eq_swap, hxy.symm⟩
    · exact absurd ⟨hx2, hy2⟩ hnt2
    · rcases hyr with rfl | rfl
      · have rfl_x := h6b x hx2 hxy.symm; subst rfl_x
        exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩))
      · have rfl_x := h7b x hx2 hxy.symm; subst rfl_x
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩))))
    · rcases hxr with rfl | rfl
      · have rfl_y := h6a y hy1 hxy; subst rfl_y
        exact Or.inr (Or.inl ⟨rfl, hxy⟩)
      · have rfl_y := h7a y hy1 hxy; subst rfl_y
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩)))
    · rcases hxr with rfl | rfl
      · have rfl_y := h6b y hy2 hxy; subst rfl_y
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩))
      · have rfl_y := h7b y hy2 hxy; subst rfl_y
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩))))
    · rcases hxr with rfl | rfl <;> rcases hyr with rfl | rfl
      · exact absurd rfl hneq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hxy⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, hxy.symm⟩))))
      · exact absurd rfl hneq
  by_cases h67 : G₀.Adj 6 7
  · -- When 6 ~ 7: 6 and 7 cannot touch distinct vertices in T₁ or in T₂
    have ha67_eq : G₀.Adj 6 a₆ → G₀.Adj 7 a₇ → a₆ = a₇ := by
      intro h1 h2
      by_contra hne
      exact hnoc4 6 a₆ a₇ 7
        (nodup4_of_mem_parts (ne_of_t1_r ha₆ (Or.inl rfl)).symm
          (ne_of_t1_r ha₇ (Or.inl rfl)).symm (by decide) hne
          (ne_of_t1_r ha₆ (Or.inr rfl)) (ne_of_t1_r ha₇ (Or.inr rfl)))
        h1 (hclq1 ha₆ ha₇ hne) h2.symm h67.symm
    have hb67_eq : G₀.Adj 6 b₆ → G₀.Adj 7 b₇ → b₆ = b₇ := by
      intro h1 h2
      by_contra hne
      exact hnoc4 6 b₆ b₇ 7
        (nodup4_of_mem_parts (ne_of_t2_r hb₆ (Or.inl rfl)).symm
          (ne_of_t2_r hb₇ (Or.inl rfl)).symm (by decide) hne
          (ne_of_t2_r hb₆ (Or.inr rfl)) (ne_of_t2_r hb₇ (Or.inr rfl)))
        h1 (hclq2 hb₆ hb₇ hne) h2.symm h67.symm
    -- Also cannot have 6 ~ a, 7 ~ b (or 7 ~ a, 6 ~ b) AND bridge a_br ~ b_br!
    have hno_67_bridge : ∀ {r₁ r₂ a b : Fin 8},
        ((r₁ = 6 ∧ r₂ = 7) ∨ (r₁ = 7 ∧ r₂ = 6)) →
        a ∈ ({0, 1, 2} : Finset (Fin 8)) → b ∈ ({3, 4, 5} : Finset (Fin 8)) →
        G₀.Adj r₁ a → G₀.Adj r₂ b → G₀.Adj a_br b_br → False := by
      intro r₁ r₂ a b hr ha hb hra hrb habr
      have hr1 : r₁ = 6 ∨ r₁ = 7 := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hr2 : r₂ = 6 ∨ r₂ = 7 := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hrne : r₁ ≠ r₂ := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hadjr : G₀.Adj r₁ r₂ := by
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h67
        · exact h67.symm
      by_cases ha_eq : a = a_br
      · subst ha_eq
        by_cases hb_eq : b = b_br
        · subst hb_eq
          exact hnoc4 r₁ a b r₂
            (nodup4_of_mem_parts (ne_of_t1_r ha hr1).symm (ne_of_t2_r hb hr1).symm hrne
              (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2) (ne_of_t2_r hb hr2))
            hra habr hrb.symm hadjr.symm
        · obtain ⟨b₃, hb3, hb3_br, hb3_b⟩ := t2_third hb_br hb (Ne.symm hb_eq)
          refine hnG3 (hasSaving_of_c6 G₀ ?_ hra habr (hclq2 hb_br hb3 hb3_br.symm)
            (hclq2 hb3 hb hb3_b) hrb.symm hadjr.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha hr1).symm (ne_of_t2_r hb_br hr1).symm (ne_of_t2_r hb3 hr1).symm
            (ne_of_t2_r hb hr1).symm hrne
            (ne_of_t1_t2 ha hb_br) (ne_of_t1_t2 ha hb3) (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2)
            hb3_br.symm (Ne.symm hb_eq) (ne_of_t2_r hb_br hr2)
            hb3_b (ne_of_t2_r hb3 hr2) (ne_of_t2_r hb hr2)
      · by_cases hb_eq : b = b_br
        · subst hb_eq
          obtain ⟨a₃, ha3, ha3_a, ha3_br⟩ := t1_third ha ha_br ha_eq
          refine hnG3 (hasSaving_of_c6 G₀ ?_ hra (hclq1 ha ha3 ha3_a.symm) (hclq1 ha3 ha_br ha3_br)
            habr hrb.symm hadjr.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha hr1).symm (ne_of_t1_r ha3 hr1).symm (ne_of_t1_r ha_br hr1).symm
            (ne_of_t2_r hb hr1).symm hrne
            ha3_a.symm ha_eq (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2)
            ha3_br (ne_of_t1_t2 ha3 hb) (ne_of_t1_r ha3 hr2)
            (ne_of_t1_t2 ha_br hb) (ne_of_t1_r ha_br hr2) (ne_of_t2_r hb hr2)
        · refine hnG3 (hasSaving_of_c6 G₀ ?_ hra (hclq1 ha ha_br ha_eq) habr
            (hclq2 hb_br hb (Ne.symm hb_eq)) hrb.symm hadjr.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha hr1).symm (ne_of_t1_r ha_br hr1).symm (ne_of_t2_r hb_br hr1).symm
            (ne_of_t2_r hb hr1).symm hrne
            ha_eq (ne_of_t1_t2 ha hb_br) (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2)
            (ne_of_t1_t2 ha_br hb_br) (ne_of_t1_t2 ha_br hb) (ne_of_t1_r ha_br hr2)
            (Ne.symm hb_eq) (ne_of_t2_r hb_br hr2) (ne_of_t2_r hb hr2)
    let u := if G₀.Adj 6 a₆ then a₆ else if G₀.Adj 7 a₇ then a₇ else a_br
    let v := if G₀.Adj 6 b₆ then b₆ else if G₀.Adj 7 b₇ then b₇ else b_br
    have hu : u ∈ ({0, 1, 2} : Finset (Fin 8)) := by dsimp [u]; split_ifs <;> assumption
    have hv : v ∈ ({3, 4, 5} : Finset (Fin 8)) := by dsimp [v]; split_ifs <;> assumption
    refine twok3_del_contra hno2del hu hv s(6, 7) (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
    have hit_pair : ∀ {p q : Fin 8}, s(x, y) = s(p, q) → (p = u ∨ p = v ∨ q = u ∨ q = v) → False := by
      intro p q heq hpq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq with h | h | h | h
      · exact hxu h
      · exact hxv h
      · exact hyu h
      · exact hyv h
      · exact hyu h
      · exact hyv h
      · exact hxu h
      · exact hxv h
    rcases hnon_int_cases hadj hnt1 hnt2 with
      ⟨he, hbr_adj⟩ | ⟨he, h6a_adj⟩ | ⟨he, h6b_adj⟩ | ⟨he, h7a_adj⟩ | ⟨he, h7b_adj⟩ | ⟨he, _⟩
    · exfalso
      by_cases h1 : G₀.Adj 6 a₆ ∨ G₀.Adj 7 a₇
      · by_cases h2 : G₀.Adj 6 b₆ ∨ G₀.Adj 7 b₇
        · by_cases hu_br : a_br = u
          · exact hit_pair he (Or.inl hu_br)
          · by_cases hv_br : b_br = v
            · exact hit_pair he (Or.inr (Or.inr (Or.inr hv_br)))
            · rcases h1 with h6a' | h7a' <;> rcases h2 with h6b' | h7b'
              · have hu_eq : u = a₆ := if_pos h6a'
                have hv_eq : v = b₆ := if_pos h6b'
                exact h_no_r_both_and_disj_bridge (Or.inl rfl) ha₆ ha_br hb₆ hb_br
                  (by omega) (by omega) h6a' h6b' hbr_adj
              · exact hno_67_bridge (Or.inl ⟨rfl, rfl⟩) ha₆ hb₇ h6a' h7b' hbr_adj
              · exact hno_67_bridge (Or.inr ⟨rfl, rfl⟩) ha₇ hb₆ h7a' h6b' hbr_adj
              · have hn6a : ¬ G₀.Adj 6 a₆ := fun h => by
                  have := ha67_eq h h7a'
                  exact hno_67_bridge (Or.inl ⟨rfl, rfl⟩) ha₆ hb₇ h h7b' hbr_adj
                have hn6b : ¬ G₀.Adj 6 b₆ := fun h =>
                  hno_67_bridge (Or.inr ⟨rfl, rfl⟩) ha₇ hb₆ h7a' h hbr_adj
                have hu_eq : u = a₇ := (if_neg hn6a).trans (if_pos h7a')
                have hv_eq : v = b₇ := (if_neg hn6b).trans (if_pos h7b')
                exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₇ ha_br hb₇ hb_br
                  (by omega) (by omega) h7a' h7b' hbr_adj
        · push Not at h2
          have hv_eq : v = b_br := by dsimp [v]; rw [if_neg h2.1, if_neg h2.2]
          exact hit_pair he (Or.inr (Or.inr (Or.inr hv_eq.symm)))
      · push Not at h1
        have hu_eq : u = a_br := by dsimp [u]; rw [if_neg h1.1, if_neg h1.2]
        exact hit_pair he (Or.inl hu_eq.symm)
    · exfalso; exact hit_pair he (Or.inr (Or.inr (Or.inl (if_pos h6a_adj).symm)))
    · exfalso; exact hit_pair he (Or.inr (Or.inr (Or.inr (if_pos h6b_adj).symm)))
    · exfalso
      have ha_eq : a₇ = u := by
        dsimp [u]; split_ifs with h
        · exact (ha67_eq h h7a_adj).symm
        · rfl
      exact hit_pair he (Or.inr (Or.inr (Or.inl ha_eq)))
    · exfalso
      have hb_eq : b₇ = v := by
        dsimp [v]; split_ifs with h
        · exact (hb67_eq h h7b_adj).symm
        · rfl
      exact hit_pair he (Or.inr (Or.inr (Or.inr hb_eq)))
    · exact he
  · -- When ¬ (6 ~ 7): 0 edges in {6, 7}, so we may leave 1 cross edge as `e_extra`!
    have hit_pair_uv : ∀ {u v x y p q : Fin 8}, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
        s(x, y) = s(p, q) → (p = u ∨ p = v ∨ q = u ∨ q = v) → False := by
      intro u v x y p q hxu hxv hyu hyv heq hpq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq with h | h | h | h
      · exact hxu h
      · exact hxv h
      · exact hyu h
      · exact hyv h
      · exact hyu h
      · exact hyv h
      · exact hxu h
      · exact hxv h
    by_cases h6_both : G₀.Adj 6 a₆ ∧ G₀.Adj 6 b₆
    · by_cases h7_both : G₀.Adj 7 a₇ ∧ G₀.Adj 7 b₇
      · -- Both 6 and 7 touch both T₁ and T₂: cannot have a₆ ≠ a₇ ∧ b₆ ≠ b₇ (C₆), nor both = (C₄)
        have hor_eq : a₆ = a₇ ∨ b₆ = b₇ := by
          by_contra hne
          push Not at hne
          refine hnG3 (hasSaving_of_c6 G₀ ?_ h6_both.1 (hclq1 ha₆ ha₇ hne.1) h7_both.1.symm
            h7_both.2 (hclq2 hb₇ hb₆ hne.2.symm) h6_both.2.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha₆ (Or.inl rfl)).symm (ne_of_t1_r ha₇ (Or.inl rfl)).symm (by decide)
            (ne_of_t2_r hb₇ (Or.inl rfl)).symm (ne_of_t2_r hb₆ (Or.inl rfl)).symm
            hne.1 (ne_of_t1_r ha₆ (Or.inr rfl)) (ne_of_t1_t2 ha₆ hb₇) (ne_of_t1_t2 ha₆ hb₆)
            (ne_of_t1_r ha₇ (Or.inr rfl)) (ne_of_t1_t2 ha₇ hb₇) (ne_of_t1_t2 ha₇ hb₆)
            (ne_of_t2_r hb₇ (Or.inr rfl)).symm (ne_of_t2_r hb₆ (Or.inr rfl)).symm hne.2.symm
        rcases hor_eq with ha_eq | hb_eq
        · subst ha_eq
          have hb_ne : b₆ ≠ b₇ := fun h => by
            subst h
            exact hnoc4 6 a₆ 7 b₆
              (nodup4_of_mem_parts (ne_of_t1_r ha₆ (Or.inl rfl)).symm (by decide)
                (ne_of_t2_r hb₆ (Or.inl rfl)).symm (ne_of_t1_r ha₆ (Or.inr rfl))
                (ne_of_t1_t2 ha₆ hb₆) (ne_of_t2_r hb₆ (Or.inr rfl)).symm)
              h6_both.1 h7_both.1.symm h7_both.2 h6_both.2.symm
          by_cases hbr_b7 : G₀.Adj a_br b_br ∧ a_br ≠ a₆ ∧ b_br = b₇
          · refine twok3_del_contra hno2del ha₆ hb₇ s(6, b₆)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hbr_b7.2.2)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exact he
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd h67' h67
          · refine twok3_del_contra hno2del ha₆ hb₆ s(7, b₇)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, hbr_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso
              by_cases ha_br6 : a_br = a₆
              · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br6)
              · by_cases hb_br6 : b_br = b₆
                · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br6)))
                · by_cases hb_br7 : b_br = b₇
                  · exact hbr_b7 ⟨hbr_adj, ha_br6, hb_br7⟩
                  · exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₆ ha_br hb₇ hb_br
                      (Ne.symm ha_br6) (Ne.symm hb_br7) h7_both.1 h7_both.2 hbr_adj
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exact he
            · exact absurd h67' h67
        · subst hb_eq
          have ha_ne : a₆ ≠ a₇ := fun h => by
            subst h
            exact hnoc4 6 a₆ 7 b₆
              (nodup4_of_mem_parts (ne_of_t1_r ha₆ (Or.inl rfl)).symm (by decide)
                (ne_of_t2_r hb₆ (Or.inl rfl)).symm (ne_of_t1_r ha₆ (Or.inr rfl))
                (ne_of_t1_t2 ha₆ hb₆) (ne_of_t2_r hb₆ (Or.inr rfl)).symm)
              h6_both.1 h7_both.1.symm h7_both.2 h6_both.2.symm
          by_cases hbr_a7 : G₀.Adj a_br b_br ∧ b_br ≠ b₆ ∧ a_br = a₇
          · refine twok3_del_contra hno2del ha₇ hb₆ s(6, a₆)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inl hbr_a7.2.2)
            · exact he
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd h67' h67
          · refine twok3_del_contra hno2del ha₆ hb₆ s(7, a₇)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, hbr_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso
              by_cases hb_br6 : b_br = b₆
              · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br6)))
              · by_cases ha_br6 : a_br = a₆
                · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br6)
                · by_cases ha_br7 : a_br = a₇
                  · exact hbr_a7 ⟨hbr_adj, hb_br6, ha_br7⟩
                  · exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₇ ha_br hb₆ hb_br
                      (Ne.symm ha_br7) (Ne.symm hb_br6) h7_both.1 h7_both.2 hbr_adj
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact he
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd h67' h67
      · -- 6 touches both, 7 misses at least one of T₁, T₂: delete (a₆, b₆), leaving at most 7's ≤1 edge!
        let e7 : Sym2 (Fin 8) := if G₀.Adj 7 a₇ then s(7, a₇) else s(7, b₇)
        refine twok3_del_contra hno2del ha₆ hb₆ e7 (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
        rcases hnon_int_cases hadj hnt1 hnt2 with
          ⟨he, hbr_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, h7a_adj⟩ | ⟨he, h7b_adj⟩ | ⟨_, h67'⟩
        · exfalso
          by_cases ha_br6 : a_br = a₆
          · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br6)
          · by_cases hb_br6 : b_br = b₆
            · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br6)))
            · exact h_no_r_both_and_disj_bridge (Or.inl rfl) ha₆ ha_br hb₆ hb_br
                (Ne.symm ha_br6) (Ne.symm hb_br6) h6_both.1 h6_both.2 hbr_adj
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
        · dsimp [e7]; rw [if_pos h7a_adj]; exact he
        · have hn7a : ¬ G₀.Adj 7 a₇ := fun h => h7_both ⟨h, h7b_adj⟩
          dsimp [e7]; rw [if_neg hn7a]; exact he
        · exact absurd h67' h67
    · -- 6 misses at least one of T₁, T₂!
      let e6 : Sym2 (Fin 8) := if G₀.Adj 6 a₆ then s(6, a₆) else s(6, b₆)
      by_cases h7_both : G₀.Adj 7 a₇ ∧ G₀.Adj 7 b₇
      · refine twok3_del_contra hno2del ha₇ hb₇ e6 (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
        rcases hnon_int_cases hadj hnt1 hnt2 with
          ⟨he, hbr_adj⟩ | ⟨he, h6a_adj⟩ | ⟨he, h6b_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
        · exfalso
          by_cases ha_br7 : a_br = a₇
          · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br7)
          · by_cases hb_br7 : b_br = b₇
            · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br7)))
            · exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₇ ha_br hb₇ hb_br
                (Ne.symm ha_br7) (Ne.symm hb_br7) h7_both.1 h7_both.2 hbr_adj
        · dsimp [e6]; rw [if_pos h6a_adj]; exact he
        · have hn6a : ¬ G₀.Adj 6 a₆ := fun h => h6_both ⟨h, h6b_adj⟩
          dsimp [e6]; rw [if_neg hn6a]; exact he
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd h67' h67
      · -- Both 6 and 7 have ≤1 cross edge! Delete (a_br, b7_or_6) to kill bridge + 7's edge, leaving e6!
        let u := if G₀.Adj 7 a₇ then a₇ else a_br
        let v := if G₀.Adj 7 a₇ then b_br else b₇
        have hu : u ∈ ({0, 1, 2} : Finset (Fin 8)) := by dsimp [u]; split_ifs <;> assumption
        have hv : v ∈ ({3, 4, 5} : Finset (Fin 8)) := by dsimp [v]; split_ifs <;> assumption
        refine twok3_del_contra hno2del hu hv e6 (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
        rcases hnon_int_cases hadj hnt1 hnt2 with
          ⟨he, _⟩ | ⟨he, h6a_adj⟩ | ⟨he, h6b_adj⟩ | ⟨he, h7a_adj⟩ | ⟨he, h7b_adj⟩ | ⟨_, h67'⟩
        · exfalso
          by_cases h7a' : G₀.Adj 7 a₇
          · have hv_eq : b_br = v := (if_pos h7a').symm
            exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hv_eq)))
          · have hu_eq : a_br = u := (if_neg h7a').symm
            exact hit_pair_uv hxu hxv hyu hyv he (Or.inl hu_eq)
        · dsimp [e6]; rw [if_pos h6a_adj]; exact he
        · have hn6a : ¬ G₀.Adj 6 a₆ := fun h => h6_both ⟨h, h6b_adj⟩
          dsimp [e6]; rw [if_neg hn6a]; exact he
        · exfalso
          have hu_eq : a₇ = u := (if_pos h7a_adj).symm
          exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl hu_eq)))
        · exfalso
          have hn7a : ¬ G₀.Adj 7 a₇ := fun h => h7_both ⟨h, h7b_adj⟩
          have hv_eq : b₇ = v := (if_neg hn7a).symm
          exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hv_eq)))
        · exact absurd h67' h67

def c5RemThree (m₀ : Fin 8) : Sym2 (Fin 8) × Sym2 (Fin 8) × Sym2 (Fin 8) :=
  if m₀ = 0 then (s(1, 2), s(2, 3), s(3, 4))
  else if m₀ = 1 then (s(2, 3), s(3, 4), s(4, 0))
  else if m₀ = 2 then (s(3, 4), s(4, 0), s(0, 1))
  else if m₀ = 3 then (s(4, 0), s(0, 1), s(1, 2))
  else (s(0, 1), s(1, 2), s(2, 3))

def c5RemTwo (m₀ m₁ : Fin 8) : Sym2 (Fin 8) × Sym2 (Fin 8) :=
  let ok (x y : Fin 8) : Prop := x ≠ m₀ ∧ x ≠ m₁ ∧ y ≠ m₀ ∧ y ≠ m₁
  if ok 0 1 then
    (s(0, 1),
      if ok 1 2 then s(1, 2)
      else if ok 2 3 then s(2, 3)
      else if ok 3 4 then s(3, 4)
      else s(4, 0))
  else if ok 1 2 then
    (s(1, 2),
      if ok 2 3 then s(2, 3)
      else if ok 3 4 then s(3, 4)
      else s(4, 0))
  else if ok 2 3 then
    (s(2, 3), if ok 3 4 then s(3, 4) else s(4, 0))
  else (s(3, 4), s(4, 0))

lemma c5_edge_mem_remThree {m₀ x y : Fin 8}
    (hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)))
    (hxm : x ≠ m₀) (hym : y ≠ m₀)
    (he : s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
          s(x, y) = s(3, 4) ∨ s(x, y) = s(4, 0)) :
    s(x, y) = (c5RemThree m₀).1 ∨ s(x, y) = (c5RemThree m₀).2.1 ∨
      s(x, y) = (c5RemThree m₀).2.2 := by
  have hnot_inc : ∀ {a b : Fin 8}, s(x, y) = s(a, b) → (m₀ = a ∨ m₀ = b) → False := by
    intro a b heq hm
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm with h | h
    · exact hxm h.symm
    · exact hym h.symm
    · exact hym h.symm
    · exact hxm h.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₀
  rcases hm₀ with rfl | rfl | rfl | rfl | rfl <;> rcases he with h | h | h | h | h
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))

lemma c5_edge_mem_remTwo_idx : ∀ (i j e : Fin 5), i ≠ j →
    let m₀ : Fin 8 := ⟨i.1, by omega⟩
    let m₁ : Fin 8 := ⟨j.1, by omega⟩
    let a : Fin 8 := ⟨e.1, by omega⟩
    let b : Fin 8 := ⟨(e.1 + 1) % 5, by omega⟩
    a ≠ m₀ → a ≠ m₁ → b ≠ m₀ → b ≠ m₁ →
    s(a, b) = (c5RemTwo m₀ m₁).1 ∨ s(a, b) = (c5RemTwo m₀ m₁).2 := by
  decide

lemma c5_edge_mem_remTwo {m₀ m₁ x y : Fin 8}
    (hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)))
    (hm₁ : m₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))) (hm01 : m₀ ≠ m₁)
    (hx0 : x ≠ m₀) (hx1 : x ≠ m₁) (hy0 : y ≠ m₀) (hy1 : y ≠ m₁)
    (he : s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
          s(x, y) = s(3, 4) ∨ s(x, y) = s(4, 0)) :
    s(x, y) = (c5RemTwo m₀ m₁).1 ∨ s(x, y) = (c5RemTwo m₀ m₁).2 := by
  have hm0_lt : m₀.1 < 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₀
    rcases hm₀ with rfl | rfl | rfl | rfl | rfl <;> decide
  have hm1_lt : m₁.1 < 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁
    rcases hm₁ with rfl | rfl | rfl | rfl | rfl <;> decide
  let i : Fin 5 := ⟨m₀.1, hm0_lt⟩
  let j : Fin 5 := ⟨m₁.1, hm1_lt⟩
  have hij : i ≠ j := fun h => hm01 (Fin.ext (Fin.mk.inj h))
  have hnot_inc : ∀ {a b : Fin 8}, s(x, y) = s(a, b) → a ≠ m₀ ∧ a ≠ m₁ ∧ b ≠ m₀ ∧ b ≠ m₁ := by
    intro a b heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx0, hx1, hy0, hy1⟩
    · exact ⟨hy0, hy1, hx0, hx1⟩
  rcases he with h | h | h | h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 0 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 1 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 2 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 3 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 4 hij h1 h2 h3 h4

lemma fin8_part_c5 (x : Fin 8) :
    x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∨ x ∈ ({5, 6, 7} : Finset (Fin 8)) := by
  fin_cases x <;> simp

lemma ne_of_m5_r3 {m r : Fin 8} (hm : m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)))
    (hr : r ∈ ({5, 6, 7} : Finset (Fin 8))) : m ≠ r := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm hr
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> decide

lemma c5_std_false {G₀ : SimpleGraph (Fin 8)} [DecidableRel G₀.Adj]
    (hnG3 : ¬ HasSavingN G₀ 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G₀.Adj a₀ a₁ → G₀.Adj a₁ a₂ → G₀.Adj a₂ a₃ → G₀.Adj a₃ a₀ → False)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G₀ (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hc01 : G₀.Adj 0 1) (hc12 : G₀.Adj 1 2) (hc23 : G₀.Adj 2 3)
    (hc34 : G₀.Adj 3 4) (hc40 : G₀.Adj 4 0) : False := by
  classical
  -- 1. All 5 chords on {0, 1, 2, 3, 4} are absent
  have hn02 : ¬ G₀.Adj 0 2 := fun h => hnoc4 0 2 3 4 (by decide) h hc23 hc34 hc40
  have hn13 : ¬ G₀.Adj 1 3 := fun h => hnoc4 1 3 4 0 (by decide) h hc34 hc40 hc01
  have hn24 : ¬ G₀.Adj 2 4 := fun h => hnoc4 2 4 0 1 (by decide) h hc40 hc01 hc12
  have hn30 : ¬ G₀.Adj 3 0 := fun h => hnoc4 3 0 1 2 (by decide) h hc01 hc12 hc23
  have hn41 : ¬ G₀.Adj 4 1 := fun h => hnoc4 4 1 2 3 (by decide) h hc12 hc23 hc34
  have hc5_only : ∀ {x y : Fin 8}, x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      y ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → G₀.Adj x y →
      s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
        s(x, y) = s(3, 4) ∨ s(x, y) = s(4, 0) := by
    intro x y hx hy hxy
    have hneq := G₀.ne_of_adj hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hneq
    · exact Or.inl rfl
    · exact absurd hxy hn02
    · exact absurd hxy.symm hn30
    · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hneq
    · exact Or.inr (Or.inl rfl)
    · exact absurd hxy hn13
    · exact absurd hxy.symm hn41
    · exact absurd hxy.symm hn02
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hneq
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hxy hn24
    · exact absurd hxy hn30
    · exact absurd hxy.symm hn13
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact absurd rfl hneq
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hxy hn41
    · exact absurd hxy.symm hn24
    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    · exact absurd rfl hneq
  -- 2. Every r ∈ {5, 6, 7} has at most 1 neighbor in {0, 1, 2, 3, 4}
  have hr_m_uniq : ∀ {r a b : Fin 8}, r ∈ ({5, 6, 7} : Finset (Fin 8)) →
      a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      G₀.Adj r a → G₀.Adj r b → a = b := by
    intro r a b hr ha hb hra hrb
    by_contra hne
    have hnd6 : ∀ (x₀ x₁ x₂ x₃ x₄ : Fin 8), ([x₀, x₁, x₂, x₃, x₄] : List (Fin 8)).Nodup →
        x₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → x₃ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        x₄ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        ([r, x₀, x₁, x₂, x₃, x₄] : List (Fin 8)).Nodup := by
      intro x₀ x₁ x₂ x₃ x₄ hnd hx0 hx1 hx2 hx3 hx4
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      simp [(ne_of_m5_r3 hx0 hr).symm, (ne_of_m5_r3 hx1 hr).symm, (ne_of_m5_r3 hx2 hr).symm,
        (ne_of_m5_r3 hx3 hr).symm, (ne_of_m5_r3 hx4 hr).symm]
    have hnd4 : ∀ (x₀ x₁ x₂ : Fin 8), ([x₀, x₁, x₂] : List (Fin 8)).Nodup →
        x₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        ([r, x₀, x₁, x₂] : List (Fin 8)).Nodup := by
      intro x₀ x₁ x₂ hnd hx0 hx1 hx2
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      simp [(ne_of_m5_r3 hx0 hr).symm, (ne_of_m5_r3 hx1 hr).symm, (ne_of_m5_r3 hx2 hr).symm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 1 2 3 4 0 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc12 hc23 hc34 hc40 hra.symm)
    · exact hnoc4 r 0 1 2 (hnd4 0 1 2 (by decide) (by simp) (by simp) (by simp)) hra hc01 hc12 hrb.symm
    · exact hnoc4 r 3 4 0 (hnd4 3 4 0 (by decide) (by simp) (by simp) (by simp)) hrb hc34 hc40 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 0 1 2 3 4 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc01 hc12 hc23 hc34 hrb.symm)
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 1 2 3 4 0 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc12 hc23 hc34 hc40 hrb.symm)
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 2 3 4 0 1 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc23 hc34 hc40 hc01 hra.symm)
    · exact hnoc4 r 1 2 3 (hnd4 1 2 3 (by decide) (by simp) (by simp) (by simp)) hra hc12 hc23 hrb.symm
    · exact hnoc4 r 4 0 1 (hnd4 4 0 1 (by decide) (by simp) (by simp) (by simp)) hrb hc40 hc01 hra.symm
    · exact hnoc4 r 0 1 2 (hnd4 0 1 2 (by decide) (by simp) (by simp) (by simp)) hrb hc01 hc12 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 2 3 4 0 1 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc23 hc34 hc40 hc01 hrb.symm)
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 3 4 0 1 2 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc34 hc40 hc01 hc12 hra.symm)
    · exact hnoc4 r 2 3 4 (hnd4 2 3 4 (by decide) (by simp) (by simp) (by simp)) hra hc23 hc34 hrb.symm
    · exact hnoc4 r 3 4 0 (hnd4 3 4 0 (by decide) (by simp) (by simp) (by simp)) hra hc34 hc40 hrb.symm
    · exact hnoc4 r 1 2 3 (hnd4 1 2 3 (by decide) (by simp) (by simp) (by simp)) hrb hc12 hc23 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 3 4 0 1 2 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc34 hc40 hc01 hc12 hrb.symm)
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 4 0 1 2 3 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc40 hc01 hc12 hc23 hra.symm)
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 0 1 2 3 4 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc01 hc12 hc23 hc34 hra.symm)
    · exact hnoc4 r 4 0 1 (hnd4 4 0 1 (by decide) (by simp) (by simp) (by simp)) hra hc40 hc01 hrb.symm
    · exact hnoc4 r 2 3 4 (hnd4 2 3 4 (by decide) (by simp) (by simp) (by simp)) hrb hc23 hc34 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 4 0 1 2 3 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc40 hc01 hc12 hc23 hrb.symm)
    · exact hne rfl
  -- 3. Any two distinct vertices a ≠ b in {0..4} have a 4-vertex or 5-vertex path in {0..4}!
  have hex_long_arc : ∀ {a b : Fin 8}, a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → a ≠ b →
      (∃ x₁ x₂ : Fin 8, x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧ ([a, x₁, x₂, b] : List (Fin 8)).Nodup ∧
        G₀.Adj a x₁ ∧ G₀.Adj x₁ x₂ ∧ G₀.Adj x₂ b) ∨
      (∃ x₁ x₂ x₃ : Fin 8, x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧ x₃ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧
        ([a, x₁, x₂, x₃, b] : List (Fin 8)).Nodup ∧
        G₀.Adj a x₁ ∧ G₀.Adj x₁ x₂ ∧ G₀.Adj x₂ x₃ ∧ G₀.Adj x₃ b) := by
    intro a b ha hb hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inr ⟨4, 3, 2, by simp, by simp, by simp, by decide, hc40.symm, hc34.symm, hc23.symm, hc12.symm⟩
    · exact Or.inl ⟨4, 3, by simp, by simp, by decide, hc40.symm, hc34.symm, hc23.symm⟩
    · exact Or.inl ⟨1, 2, by simp, by simp, by decide, hc01, hc12, hc23⟩
    · exact Or.inr ⟨1, 2, 3, by simp, by simp, by simp, by decide, hc01, hc12, hc23, hc34⟩
    · exact Or.inr ⟨2, 3, 4, by simp, by simp, by simp, by decide, hc12, hc23, hc34, hc40⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨0, 4, 3, by simp, by simp, by simp, by decide, hc01.symm, hc40.symm, hc34.symm, hc23.symm⟩
    · exact Or.inl ⟨0, 4, by simp, by simp, by decide, hc01.symm, hc40.symm, hc34.symm⟩
    · exact Or.inl ⟨2, 3, by simp, by simp, by decide, hc12, hc23, hc34⟩
    · exact Or.inl ⟨3, 4, by simp, by simp, by decide, hc23, hc34, hc40⟩
    · exact Or.inr ⟨3, 4, 0, by simp, by simp, by simp, by decide, hc23, hc34, hc40, hc01⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨1, 0, 4, by simp, by simp, by simp, by decide, hc12.symm, hc01.symm, hc40.symm, hc34.symm⟩
    · exact Or.inl ⟨1, 0, by simp, by simp, by decide, hc12.symm, hc01.symm, hc40.symm⟩
    · exact Or.inl ⟨2, 1, by simp, by simp, by decide, hc23.symm, hc12.symm, hc01.symm⟩
    · exact Or.inl ⟨4, 0, by simp, by simp, by decide, hc34, hc40, hc01⟩
    · exact Or.inr ⟨4, 0, 1, by simp, by simp, by simp, by decide, hc34, hc40, hc01, hc12⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨2, 1, 0, by simp, by simp, by simp, by decide, hc23.symm, hc12.symm, hc01.symm, hc40.symm⟩
    · exact Or.inr ⟨3, 2, 1, by simp, by simp, by simp, by decide, hc34.symm, hc23.symm, hc12.symm, hc01.symm⟩
    · exact Or.inl ⟨3, 2, by simp, by simp, by decide, hc34.symm, hc23.symm, hc12.symm⟩
    · exact Or.inl ⟨0, 1, by simp, by simp, by decide, hc40, hc01, hc12⟩
    · exact Or.inr ⟨0, 1, 2, by simp, by simp, by simp, by decide, hc40, hc01, hc12, hc23⟩
    · exact absurd rfl hne
  -- 4. Edge in {5,6,7} forces equal M-neighbors; P₃ in {5,6,7} forbids both ends touching M!
  have hr_edge_eq : ∀ {r₁ r₂ a b : Fin 8},
      r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) → r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) →
      a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      G₀.Adj r₁ r₂ → G₀.Adj r₁ a → G₀.Adj r₂ b → a = b := by
    intro r₁ r₂ a b hr1 hr2 ha hb hr12 hra hrb
    have hrne := G₀.ne_of_adj hr12
    by_contra hne
    rcases hex_long_arc ha hb hne with ⟨x₁, x₂, hx1, hx2, hnd, p1, p2, p3⟩ |
      ⟨x₁, x₂, x₃, hx1, hx2, hx3, hnd, p1, p2, p3, p4⟩
    · refine hnG3 (hasSaving_of_c6 G₀ ?_ hra p1 p2 p3 hrb.symm hr12.symm)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
      exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm,
          (ne_of_m5_r3 hx2 hr1).symm, (ne_of_m5_r3 hb hr1).symm, hrne⟩,
        ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, ne_of_m5_r3 ha hr2⟩,
        ⟨hnd.2.1.1, hnd.2.1.2, ne_of_m5_r3 hx1 hr2⟩,
        ⟨hnd.2.2.1, ne_of_m5_r3 hx2 hr2⟩,
        ne_of_m5_r3 hb hr2, ⟨not_false, List.nodup_nil⟩⟩
    · refine hnG3 (hasSaving_of_c7 G₀ ?_ hra p1 p2 p3 p4 hrb.symm hr12.symm)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
      exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm, (ne_of_m5_r3 hx2 hr1).symm,
          (ne_of_m5_r3 hx3 hr1).symm, (ne_of_m5_r3 hb hr1).symm, hrne⟩,
        ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2, ne_of_m5_r3 ha hr2⟩,
        ⟨hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, ne_of_m5_r3 hx1 hr2⟩,
        ⟨hnd.2.2.1.1, hnd.2.2.1.2, ne_of_m5_r3 hx2 hr2⟩,
        ⟨hnd.2.2.2.1, ne_of_m5_r3 hx3 hr2⟩,
        ne_of_m5_r3 hb hr2, ⟨not_false, List.nodup_nil⟩⟩
  have hr_p3_false : ∀ {r₁ rm r₂ a b : Fin 8},
      r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) → rm ∈ ({5, 6, 7} : Finset (Fin 8)) →
      r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) → r₁ ≠ r₂ →
      a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      G₀.Adj r₁ rm → G₀.Adj rm r₂ → G₀.Adj r₁ a → G₀.Adj r₂ b → False := by
    intro r₁ rm r₂ a b hr1 hrm hr2 hr12 ha hb h1m hm2 hra hrb
    have h1m_ne := G₀.ne_of_adj h1m
    have hm2_ne := G₀.ne_of_adj hm2
    by_cases hab : a = b
    · subst hab
      exact hnoc4 a r₁ rm r₂
        (nodup4_of_mem_parts (ne_of_m5_r3 ha hr1) (ne_of_m5_r3 ha hrm) (ne_of_m5_r3 ha hr2)
          h1m_ne hr12 hm2_ne)
        hra.symm h1m hm2 hrb
    · rcases hex_long_arc ha hb hab with ⟨x₁, x₂, hx1, hx2, hnd, p1, p2, p3⟩ |
        ⟨x₁, x₂, x₃, hx1, hx2, hx3, hnd, p1, p2, p3, p4⟩
      · refine hnG3 (hasSaving_of_c7 G₀ ?_ hra p1 p2 p3 hrb.symm hm2.symm h1m.symm)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm, (ne_of_m5_r3 hx2 hr1).symm,
            (ne_of_m5_r3 hb hr1).symm, hr12, h1m_ne⟩,
          ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, ne_of_m5_r3 ha hr2, ne_of_m5_r3 ha hrm⟩,
          ⟨hnd.2.1.1, hnd.2.1.2, ne_of_m5_r3 hx1 hr2, ne_of_m5_r3 hx1 hrm⟩,
          ⟨hnd.2.2.1, ne_of_m5_r3 hx2 hr2, ne_of_m5_r3 hx2 hrm⟩,
          ⟨ne_of_m5_r3 hb hr2, ne_of_m5_r3 hb hrm⟩,
          hm2_ne.symm, ⟨not_false, List.nodup_nil⟩⟩
      · refine hnG3 (hasSaving_of_c8 G₀ ?_ hra p1 p2 p3 p4 hrb.symm hm2.symm h1m.symm)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm, (ne_of_m5_r3 hx2 hr1).symm,
            (ne_of_m5_r3 hx3 hr1).symm, (ne_of_m5_r3 hb hr1).symm, hr12, h1m_ne⟩,
          ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2, ne_of_m5_r3 ha hr2, ne_of_m5_r3 ha hrm⟩,
          ⟨hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, ne_of_m5_r3 hx1 hr2, ne_of_m5_r3 hx1 hrm⟩,
          ⟨hnd.2.2.1.1, hnd.2.2.1.2, ne_of_m5_r3 hx2 hr2, ne_of_m5_r3 hx2 hrm⟩,
          ⟨hnd.2.2.2.1, ne_of_m5_r3 hx3 hr2, ne_of_m5_r3 hx3 hrm⟩,
          ⟨ne_of_m5_r3 hb hr2, ne_of_m5_r3 hb hrm⟩,
          hm2_ne.symm, ⟨not_false, List.nodup_nil⟩⟩
  -- 5. No triangle on {5, 6, 7}
  have hno_tri_r : ¬ (G₀.Adj 5 6 ∧ G₀.Adj 6 7 ∧ G₀.Adj 7 5) := by
    rintro ⟨h56, h67, h75⟩
    exact hnG3 (hasSaving_of_k3_c5 G₀ h56 h67 h75 hc01 hc12 hc23 hc34 hc40 (by decide) (by decide))
  -- Representative M-neighbor for each r ∈ {5, 6, 7}
  have hex_mr : ∀ r ∈ ({5, 6, 7} : Finset (Fin 8)),
      ∃ m_r ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
        ∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r m → m = m_r := by
    intro r hr
    by_cases h : ∃ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r m
    · obtain ⟨m₀, hm₀, hrm₀⟩ := h
      exact ⟨m₀, hm₀, fun m hm hrm => hr_m_uniq hr hm hm₀ hrm hrm₀⟩
    · push Not at h
      exact ⟨0, by simp, fun m hm hrm => False.elim (h m hm hrm)⟩
  obtain ⟨m₅, hm₅, h5m⟩ := hex_mr 5 (by simp)
  obtain ⟨m₆, hm₆, h6m⟩ := hex_mr 6 (by simp)
  obtain ⟨m₇, hm₇, h7m⟩ := hex_mr 7 (by simp)
  -- Helper for 2-edge path `r₁ - rm - r₂` in {5, 6, 7}
  have hp3_case_contra : ∀ {r₁ rm r₂ mr₁ mrm mr₂ : Fin 8},
      ({r₁, rm, r₂} : Finset (Fin 8)) = {5, 6, 7} →
      r₁ ≠ rm → rm ≠ r₂ → r₁ ≠ r₂ →
      mr₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mrm ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mr₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₁ m → m = mr₁) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj rm m → m = mrm) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₂ m → m = mr₂) →
      G₀.Adj r₁ rm → G₀.Adj rm r₂ → ¬ G₀.Adj r₁ r₂ → False := by
    intro r₁ rm r₂ mr₁ mrm mr₂ hset h1m hm2 h12 hmr1 hmrm hmr2 u1 um u2 a1m am2 hn12
    have hr1_in : r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    have hrm_in : rm ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    have hr2_in : r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    let m₀ := if G₀.Adj rm mrm then mrm else if G₀.Adj r₁ mr₁ then mr₁ else mr₂
    have hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by dsimp [m₀]; split_ifs <;> assumption
    have hmr_ne : m₀ ≠ rm := ne_of_m5_r3 hm₀ hrm_in
    refine edgesOn_erase2_le_three_contra hno2del hmr_ne
      (c5RemThree m₀).1 (c5RemThree m₀).2.1 (c5RemThree m₀).2.2 (fun x hx y hy hxy hadj => ?_)
    obtain ⟨hx_rm, hx_er⟩ := Finset.mem_erase.mp hx
    obtain ⟨hx_m0, _⟩ := Finset.mem_erase.mp hx_er
    obtain ⟨hy_rm, hy_er⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy_m0, _⟩ := Finset.mem_erase.mp hy_er
    have hkill_cross : ∀ {r z : Fin 8}, r ∈ ({5, 6, 7} : Finset (Fin 8)) → r ≠ rm →
        z ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → z ≠ m₀ → ¬ G₀.Adj r z := by
      intro r z hr hr_ne hz hz_ne hrz
      have hr_cases : r = r₁ ∨ r = r₂ := by
        have hr' : r ∈ ({r₁, rm, r₂} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
        rcases hr' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hr_ne
        · exact Or.inr rfl
      rcases hr_cases with rfl | rfl
      · have hz_eq := u1 z hz hrz; subst hz_eq
        dsimp [m₀] at hz_ne
        split_ifs at hz_ne with h_rm
        · exact hz_ne (hr_edge_eq hr1_in hrm_in hmr1 hmrm a1m hrz h_rm)
        · exact hz_ne rfl
      · have hz_eq := u2 z hz hrz; subst hz_eq
        dsimp [m₀] at hz_ne
        split_ifs at hz_ne with h_rm h_r1
        · exact hz_ne (hr_edge_eq hr2_in hrm_in hmr2 hmrm am2.symm hrz h_rm)
        · exact hr_p3_false hr1_in hrm_in hr2_in h12 hmr1 hmr2 a1m am2 h_r1 hrz
        · exact hz_ne rfl
    rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
    · exact c5_edge_mem_remThree hm₀ hx_m0 hy_m0 (hc5_only hxm hym hadj)
    · exfalso; exact hkill_cross hyr hy_rm hxm hx_m0 hadj.symm
    · exfalso; exact hkill_cross hxr hx_rm hym hy_m0 hadj
    · exfalso
      have hx' : x ∈ ({r₁, rm, r₂} : Finset (Fin 8)) := by rwa [hset]
      have hy' : y ∈ ({r₁, rm, r₂} : Finset (Fin 8)) := by rwa [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact hxy rfl
      · exact hy_rm rfl
      · exact hn12 hadj
      · exact hx_rm rfl
      · exact hx_rm rfl
      · exact hx_rm rfl
      · exact hn12 hadj.symm
      · exact hy_rm rfl
      · exact hxy rfl
  -- Helper for 1-edge in {5, 6, 7}: `r₁ ~ r₂`, isolated `r₃`
  have h1edge_case_contra : ∀ {r₁ r₂ r₃ mr₁ mr₂ mr₃ : Fin 8},
      ({r₁, r₂, r₃} : Finset (Fin 8)) = {5, 6, 7} →
      r₁ ≠ r₂ → r₂ ≠ r₃ → r₁ ≠ r₃ →
      mr₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mr₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mr₃ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₁ m → m = mr₁) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₂ m → m = mr₂) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₃ m → m = mr₃) →
      G₀.Adj r₁ r₂ → ¬ G₀.Adj r₁ r₃ → ¬ G₀.Adj r₂ r₃ → False := by
    intro r₁ r₂ r₃ mr₁ mr₂ mr₃ hset h12 h23 h13 hmr1 hmr2 hmr3 u1 u2 u3 a12 hn13 hn23
    have hr1_in : r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    have hr2_in : r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    let m₀ := if G₀.Adj r₁ mr₁ then mr₁ else mr₂
    have hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by dsimp [m₀]; split_ifs <;> assumption
    have h12_cross : ∀ {r z : Fin 8}, (r = r₁ ∨ r = r₂) →
        z ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → z ≠ m₀ → ¬ G₀.Adj r z := by
      intro r z hr hz hz_ne hrz
      rcases hr with rfl | rfl
      · have hz_eq := u1 z hz hrz; subst hz_eq
        exact hz_ne (if_pos hrz).symm
      · have hz_eq := u2 z hz hrz; subst hz_eq
        dsimp [m₀] at hz_ne
        split_ifs at hz_ne with h1
        · exact hz_ne (hr_edge_eq hr2_in hr1_in hmr2 hmr1 a12.symm hrz h1)
        · exact hz_ne rfl
    by_cases h3_diff : G₀.Adj r₃ mr₃ ∧ mr₃ ≠ m₀
    · refine edgesOn_erase2_le_three_contra hno2del h3_diff.2.symm
        (c5RemTwo m₀ mr₃).1 (c5RemTwo m₀ mr₃).2 s(r₁, r₂) (fun x hx y hy hxy hadj => ?_)
      obtain ⟨hx_m3, hx_er⟩ := Finset.mem_erase.mp hx
      obtain ⟨hx_m0, _⟩ := Finset.mem_erase.mp hx_er
      obtain ⟨hy_m3, hy_er⟩ := Finset.mem_erase.mp hy
      obtain ⟨hy_m0, _⟩ := Finset.mem_erase.mp hy_er
      rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
      · rcases c5_edge_mem_remTwo hm₀ hmr3 h3_diff.2.symm hx_m0 hx_m3 hy_m0 hy_m3
          (hc5_only hxm hym hadj) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exfalso
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with rfl | rfl | rfl
        · exact h12_cross (Or.inl rfl) hxm hx_m0 hadj.symm
        · exact h12_cross (Or.inr rfl) hxm hx_m0 hadj.symm
        · exact hx_m3 (u3 x hxm hadj.symm)
      · exfalso
        have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact h12_cross (Or.inl rfl) hym hy_m0 hadj
        · exact h12_cross (Or.inr rfl) hym hy_m0 hadj
        · exact hy_m3 (u3 y hym hadj)
      · have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj hn13
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact absurd rfl hxy
        · exact absurd hadj hn23
        · exact absurd hadj.symm hn13
        · exact absurd hadj.symm hn23
        · exact absurd rfl hxy
    · -- All cross edges hit m₀: delete (m₀, r₁)
      have hmr_ne : m₀ ≠ r₁ := ne_of_m5_r3 hm₀ hr1_in
      refine edgesOn_erase2_le_three_contra hno2del hmr_ne
        (c5RemThree m₀).1 (c5RemThree m₀).2.1 (c5RemThree m₀).2.2 (fun x hx y hy hxy hadj => ?_)
      obtain ⟨hx_r1, hx_er⟩ := Finset.mem_erase.mp hx
      obtain ⟨hx_m0, _⟩ := Finset.mem_erase.mp hx_er
      obtain ⟨hy_r1, hy_er⟩ := Finset.mem_erase.mp hy
      obtain ⟨hy_m0, _⟩ := Finset.mem_erase.mp hy_er
      rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
      · exact c5_edge_mem_remThree hm₀ hx_m0 hy_m0 (hc5_only hxm hym hadj)
      · exfalso
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with rfl | rfl | rfl
        · exact hy_r1 rfl
        · exact h12_cross (Or.inr rfl) hxm hx_m0 hadj.symm
        · have hxeq := u3 x hxm hadj.symm; subst hxeq
          exact h3_diff ⟨hadj.symm, hx_m0⟩
      · exfalso
        have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact hx_r1 rfl
        · exact h12_cross (Or.inr rfl) hym hy_m0 hadj
        · have hyeq := u3 y hym hadj; subst hyeq
          exact h3_diff ⟨hadj, hy_m0⟩
      · exfalso
        have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
        · exact hxy rfl
        · exact hx_r1 rfl
        · exact hx_r1 rfl
        · exact hy_r1 rfl
        · exact hxy rfl
        · exact hn23 hadj
        · exact hy_r1 rfl
        · exact hn23 hadj.symm
        · exact hxy rfl
  -- Now dispatch on the 8 boolean combinations of Adj(5,6), Adj(6,7), Adj(5,7)
  by_cases a56 : G₀.Adj 5 6 <;> by_cases a67 : G₀.Adj 6 7 <;> by_cases a57 : G₀.Adj 5 7
  · exact hno_tri_r ⟨a56, a67, a57.symm⟩
  · exact hp3_case_contra rfl (by decide) (by decide) (by decide)
      hm₅ hm₆ hm₇ h5m h6m h7m a56 a67 a57
  · exact hp3_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₆ hm₅ hm₇ h6m h5m h7m a56.symm a57 a67
  · exact h1edge_case_contra rfl (by decide) (by decide) (by decide)
      hm₅ hm₆ hm₇ h5m h6m h7m a56 a57 a67
  · exact hp3_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₅ hm₇ hm₆ h5m h7m h6m a57 a67.symm a56
  · exact h1edge_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₆ hm₇ hm₅ h6m h7m h5m a67 (fun h => a56 h.symm) (fun h => a57 h.symm)
  · exact h1edge_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₅ hm₇ hm₆ h5m h7m h6m a57 a56 (fun h => a67 h.symm)
  · -- 0 edges in {5, 6, 7}: pick m₀ = m₅, m₁ = (m₆ if m₆ ≠ m₅ else any other ∈ {0..4}), e_extra = s(7, m₇)
    let m₁ : Fin 8 := if m₆ = m₅ then (if m₅ = 0 then 1 else 0) else m₆
    have hm₁ : m₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by
      dsimp [m₁]; split_ifs
      · simp
      · simp
      · exact hm₆
    have hm51 : m₅ ≠ m₁ := by
      dsimp [m₁]; split_ifs with h1 h2
      · subst h2; decide
      · exact h2
      · exact Ne.symm h1
    have hm6_in : m₆ = m₅ ∨ m₆ = m₁ := by
      by_cases h1 : m₆ = m₅
      · exact Or.inl h1
      · refine Or.inr ?_
        dsimp [m₁]; rw [if_neg h1]
    refine edgesOn_erase2_le_three_contra hno2del hm51
      (c5RemTwo m₅ m₁).1 (c5RemTwo m₅ m₁).2 s(7, m₇) (fun x hx y hy hxy hadj => ?_)
    obtain ⟨hx_m1, hx_er⟩ := Finset.mem_erase.mp hx
    obtain ⟨hx_m5, _⟩ := Finset.mem_erase.mp hx_er
    obtain ⟨hy_m1, hy_er⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy_m5, _⟩ := Finset.mem_erase.mp hy_er
    rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
    · rcases c5_edge_mem_remTwo hm₅ hm₁ hm51 hx_m5 hx_m1 hy_m5 hy_m1 (hc5_only hxm hym hadj) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyr
      rcases hyr with rfl | rfl | rfl
      · exfalso; exact hx_m5 (h5m x hxm hadj.symm)
      · exfalso
        have hxeq := h6m x hxm hadj.symm; subst hxeq
        rcases hm6_in with h | h
        · exact hx_m5 h
        · exact hx_m1 h
      · have hxeq := h7m x hxm hadj.symm; subst hxeq
        exact Or.inr (Or.inr Sym2.eq_swap)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxr
      rcases hxr with rfl | rfl | rfl
      · exfalso; exact hy_m5 (h5m y hym hadj)
      · exfalso
        have hyeq := h6m y hym hadj; subst hyeq
        rcases hm6_in with h | h
        · exact hy_m5 h
        · exact hy_m1 h
      · have hyeq := h7m y hym hadj; subst hyeq
        exact Or.inr (Or.inr rfl)
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxr hyr
      rcases hxr with rfl | rfl | rfl <;> rcases hyr with rfl | rfl | rfl
      · exact hxy rfl
      · exact a56 hadj
      · exact a57 hadj
      · exact a56 hadj.symm
      · exact hxy rfl
      · exact a67 hadj
      · exact a57 hadj.symm
      · exact a67 hadj.symm
      · exact hxy rfl

lemma no_c4_false {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G.Adj a₀ a₁ → G.Adj a₁ a₂ → G.Adj a₂ a₃ → G.Adj a₃ a₀ → False) : False := by
  classical
  have hcomap_s3 : ∀ (e : Fin 8 ↪ Fin 8), ¬ HasSavingN (G.comap e) 3 := by
    intro e hs3
    exact hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hs3))
  have hcomap_noc4 : ∀ (e : Fin 8 ↪ Fin 8),
      ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
        (G.comap e).Adj a₀ a₁ → (G.comap e).Adj a₁ a₂ →
        (G.comap e).Adj a₂ a₃ → (G.comap e).Adj a₃ a₀ → False := by
    intro e a₀ a₁ a₂ a₃ hnd h01 h12 h23 h30
    have hnd_e : ([e a₀, e a₁, e a₂, e a₃] : List (Fin 8)).Nodup := by
      have hm : ([e a₀, e a₁, e a₂, e a₃] : List (Fin 8)) = [a₀, a₁, a₂, a₃].map e := rfl
      rw [hm]
      exact hnd.map e.injective
    exact hnoc4 (e a₀) (e a₁) (e a₂) (e a₃) hnd_e h01 h12 h23 h30
  rcases classify_packing_of_no_c4 hG2 hnG3 hnoc4 with ⟨f, hf⟩ | ⟨f, h01, h12, h20, h34, h45, h53⟩
  · obtain ⟨e, hmap, he⟩ := extend_emb_to_bij8 (by omega : 5 ≤ 8) f
    have hno2_0 := edgesOn_erase2_comap_ge e hmap hno2del
    have he0 : e 0 = f 0 := he 0; have he1 : e 1 = f 1 := he 1
    have he2 : e 2 = f 2 := he 2; have he3 : e 3 = f 3 := he 3; have he4 : e 4 = f 4 := he 4
    have hc01 : (G.comap e).Adj 0 1 := by change G.Adj (e 0) (e 1); rw [he0, he1]; simpa using hf 0
    have hc12 : (G.comap e).Adj 1 2 := by change G.Adj (e 1) (e 2); rw [he1, he2]; simpa using hf 1
    have hc23 : (G.comap e).Adj 2 3 := by change G.Adj (e 2) (e 3); rw [he2, he3]; simpa using hf 2
    have hc34 : (G.comap e).Adj 3 4 := by change G.Adj (e 3) (e 4); rw [he3, he4]; simpa using hf 3
    have hc40 : (G.comap e).Adj 4 0 := by change G.Adj (e 4) (e 0); rw [he4, he0]; simpa using hf 4
    exact c5_std_false (hcomap_s3 e) (hcomap_noc4 e) hno2_0 hc01 hc12 hc23 hc34 hc40
  · obtain ⟨e, hmap, he⟩ := extend_emb_to_bij8 (by omega : 6 ≤ 8) f
    have hno2_0 := edgesOn_erase2_comap_ge e hmap hno2del
    have he0 : e 0 = f 0 := he 0; have he1 : e 1 = f 1 := he 1; have he2 : e 2 = f 2 := he 2
    have he3 : e 3 = f 3 := he 3; have he4 : e 4 = f 4 := he 4; have he5 : e 5 = f 5 := he 5
    have ht01 : (G.comap e).Adj 0 1 := by change G.Adj (e 0) (e 1); rw [he0, he1]; exact h01
    have ht12 : (G.comap e).Adj 1 2 := by change G.Adj (e 1) (e 2); rw [he1, he2]; exact h12
    have ht20 : (G.comap e).Adj 2 0 := by change G.Adj (e 2) (e 0); rw [he2, he0]; exact h20
    have ht34 : (G.comap e).Adj 3 4 := by change G.Adj (e 3) (e 4); rw [he3, he4]; exact h34
    have ht45 : (G.comap e).Adj 4 5 := by change G.Adj (e 4) (e 5); rw [he4, he5]; exact h45
    have ht53 : (G.comap e).Adj 5 3 := by change G.Adj (e 5) (e 3); rw [he5, he3]; exact h53
    exact twok3_std_false (hcomap_s3 e) (hcomap_noc4 e) hno2_0 ht01 ht12 ht20 ht34 ht45 ht53


/- ============================================================================
   SECTION 3: The `C_4` Branch via Kernel-Checked Witness Decision Trees
   ============================================================================ -/

lemma complLiftable_compl_of_comap {m n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n) {s : ℕ}
    (h : ComplLiftable (G.comap f)ᶜ s) : ComplLiftable Gᶜ s := by
  have heq : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext x y
    simp [SimpleGraph.compl_adj, f.injective.eq_iff]
  rw [heq] at h
  exact complLiftable_of_comap f h

lemma map_univ_eq_univ8 (e : Fin 8 ↪ Fin 8) : Finset.univ.map e = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]

lemma disj_finset_of_nodup_append {n : ℕ} {L₁ L₂ : List (Fin n)} (hnd : (L₁ ++ L₂).Nodup) :
    L₁.Nodup ∧ L₂.Nodup ∧ Disjoint L₁.toFinset L₂.toFinset := by
  classical
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp hnd
  refine ⟨h1, h2, Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)⟩
  exact h3 x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl

lemma hasSaving_of_c4_c4 {n : ℕ} (G : SimpleGraph (Fin n))
    {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Fin n}
    (hnd : ([x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃] : List (Fin n)).Nodup)
    (cx0 : G.Adj x₀ x₁) (cx1 : G.Adj x₁ x₂) (cx2 : G.Adj x₂ x₃) (cx3 : G.Adj x₃ x₀)
    (cy0 : G.Adj y₀ y₁) (cy1 : G.Adj y₁ y₂) (cy2 : G.Adj y₂ y₃) (cy3 : G.Adj y₃ y₀) :
    HasSavingN G 3 := by
  classical
  have hsplit : ([x₀, x₁, x₂, x₃] ++ [y₀, y₁, y₂, y₃] : List (Fin n)).Nodup := hnd
  obtain ⟨hnd1, hnd2, hdisjL⟩ := disj_finset_of_nodup_append hsplit
  let f1 := listGetEmb [x₀, x₁, x₂, x₃] (k := 1 + 3) rfl hnd1
  let f2 := listGetEmb [y₀, y₁, y₂, y₃] (k := 1 + 3) rfl hnd2
  have hm1 : Finset.univ.map f1 = ([x₀, x₁, x₂, x₃] : List (Fin n)).toFinset := by
    ext z; rw [mem_map_listGetEmb, List.mem_toFinset]
  have hm2 : Finset.univ.map f2 = ([y₀, y₁, y₂, y₃] : List (Fin n)).toFinset := by
    ext z; rw [mem_map_listGetEmb, List.mem_toFinset]
  refine ⟨[(Finset.univ.map f1, 2), (Finset.univ.map f2, 2)], ?_, ?_, by simp⟩
  · rw [List.pairwise_cons]
    exact ⟨fun p hp => by rw [List.mem_singleton] at hp; subst hp; dsimp; rwa [hm1, hm2],
      List.pairwise_singleton _ _⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine Or.inr ⟨1, f1, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
      rcases hi with h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cx0
      · have : i = 1 := Fin.ext h; subst this; exact cx1
      · have : i = 2 := Fin.ext h; subst this; exact cx2
      · have : i = 3 := Fin.ext h; subst this; exact cx3
    · refine Or.inr ⟨1, f2, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
      rcases hi with h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cy0
      · have : i = 1 := Fin.ext h; subst this; exact cy1
      · have : i = 2 := Fin.ext h; subst this; exact cy2
      · have : i = 3 := Fin.ext h; subst this; exact cy3

lemma compl2_of_nodup8 {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ p₀ p₁ b₀ b₁ q₀ q₁ : Fin n}
    (hnd : ([a₀, a₁, p₀, p₁, b₀, b₁, q₀, q₁] : List (Fin n)).Nodup)
    (na0p0 : ¬ G.Adj a₀ p₀) (na0p1 : ¬ G.Adj a₀ p₁)
    (na1p0 : ¬ G.Adj a₁ p₀) (na1p1 : ¬ G.Adj a₁ p₁)
    (nb0q0 : ¬ G.Adj b₀ q₀) (nb0q1 : ¬ G.Adj b₀ q₁)
    (nb1q0 : ¬ G.Adj b₁ q₀) (nb1q1 : ¬ G.Adj b₁ q₁) :
    ComplLiftable Gᶜ 4 := by
  classical
  have hsplit : ([a₀, a₁, p₀, p₁] ++ [b₀, b₁, q₀, q₁] : List (Fin n)).Nodup := hnd
  obtain ⟨hndA, hndB, hdisjAB⟩ := disj_finset_of_nodup_append hsplit
  have hsplitA : ([a₀, a₁] ++ [p₀, p₁] : List (Fin n)).Nodup := hndA
  obtain ⟨hnda, hndp, hdisjA⟩ := disj_finset_of_nodup_append hsplitA
  have hsplitB : ([b₀, b₁] ++ [q₀, q₁] : List (Fin n)).Nodup := hndB
  obtain ⟨hndb, hndq, hdisjB⟩ := disj_finset_of_nodup_append hsplitB
  have ha : a₀ ≠ a₁ := by simpa using hnda
  have hp : p₀ ≠ p₁ := by simpa using hndp
  have hb : b₀ ≠ b₁ := by simpa using hndb
  have hq : q₀ ≠ q₁ := by simpa using hndq
  have hdA : Disjoint ({a₀, a₁} : Finset (Fin n)) {p₀, p₁} := by
    convert hdisjA <;> (ext z; simp)
  have hdB : Disjoint ({b₀, b₁} : Finset (Fin n)) {q₀, q₁} := by
    convert hdisjB <;> (ext z; simp)
  have hd4 : Disjoint ({a₀, a₁, p₀, p₁} : Finset (Fin n)) {b₀, b₁, q₀, q₁} := by
    convert hdisjAB <;> (ext z; simp)
  have hB1 := liftableElem_compl_of_zero_cross G ha hp hdA (fun x hx y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact na0p0
    · exact na0p1
    · exact na1p0
    · exact na1p1)
  have hB2 := liftableElem_compl_of_zero_cross G hb hq hdB (fun x hx y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact nb0q0
    · exact nb0q1
    · exact nb1q0
    · exact nb1q1)
  exact complLiftable_of_two_4sets hd4 hB1 hB2

lemma compl10_of_nodup8 {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ z r b₀ b₁ q₀ q₁ : Fin n}
    (hnd : ([a₀, a₁, z, r, b₀, b₁, q₀, q₁] : List (Fin n)).Nodup)
    (hna : ¬ G.Adj a₀ a₁) (hnzr : ¬ G.Adj z r)
    (hza0 : ¬ G.Adj z a₀) (hza1 : ¬ G.Adj z a₁) (hra1 : ¬ G.Adj r a₁)
    (nb0q0 : ¬ G.Adj b₀ q₀) (nb0q1 : ¬ G.Adj b₀ q₁)
    (nb1q0 : ¬ G.Adj b₁ q₀) (nb1q1 : ¬ G.Adj b₁ q₁) :
    ComplLiftable Gᶜ 4 := by
  classical
  have hsplit : ([a₀, a₁, z, r] ++ [b₀, b₁, q₀, q₁] : List (Fin n)).Nodup := hnd
  obtain ⟨hndA, hndB, hdisjAB⟩ := disj_finset_of_nodup_append hsplit
  have hsplitA : ([a₀, a₁] ++ [z, r] : List (Fin n)).Nodup := hndA
  obtain ⟨hnda, hndp, hdisjA⟩ := disj_finset_of_nodup_append hsplitA
  have hsplitB : ([b₀, b₁] ++ [q₀, q₁] : List (Fin n)).Nodup := hndB
  obtain ⟨hndb, hndq, hdisjB⟩ := disj_finset_of_nodup_append hsplitB
  have ha : a₀ ≠ a₁ := by simpa using hnda
  have hp : z ≠ r := by simpa using hndp
  have hb : b₀ ≠ b₁ := by simpa using hndb
  have hq : q₀ ≠ q₁ := by simpa using hndq
  have hdA : Disjoint ({a₀, a₁} : Finset (Fin n)) {z, r} := by
    convert hdisjA <;> (ext w; simp)
  have hdB : Disjoint ({b₀, b₁} : Finset (Fin n)) {q₀, q₁} := by
    convert hdisjB <;> (ext w; simp)
  have hd4 : Disjoint ({a₀, a₁, z, r} : Finset (Fin n)) {b₀, b₁, q₀, q₁} := by
    convert hdisjAB <;> (ext w; simp)
  have hB1 := liftableElem_compl_of_one_edge G ha hp hdA hna hnzr hza0 hza1 hra1
  have hB2 := liftableElem_compl_of_zero_cross G hb hq hdB (fun x hx y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact nb0q0
    · exact nb0q1
    · exact nb1q0
    · exact nb1q1)
  exact complLiftable_of_two_4sets hd4 hB1 hB2

inductive DTree where
  | br (u v : Nat) (lo hi : DTree)
  | del2 (u v : Nat)
  | c6 (a b c d e f : Nat)
  | c7 (a b c d e f g : Nat)
  | k3c4 (x y z a b c d : Nat)
  | c4c4 (a b c d : Nat)
  | d5 (a b c d e : Nat)
  | compl2 (a0 a1 p0 p1 b0 b1 q0 q1 : Nat)
  | compl10 (a0 a1 z r b0 b1 q0 q1 : Nat)

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Nat.beq x y) && nodupNat xs

def allLt8 (L : List Nat) : Bool := L.all (fun x => Nat.ble (x + 1) 8)

def memSym (u v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: xs => (Nat.beq u a && Nat.beq v b) || (Nat.beq u b && Nat.beq v a) || memSym u v xs

def pairs8Nat : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
   (1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),
   (3,4),(3,5),(3,6),(3,7),
   (4,5),(4,6),(4,7),
   (5,6),(5,7),
   (6,7)]

def countMaxEdges (u v : Nat) (neg : List (Nat × Nat)) : Nat :=
  (pairs8Nat.filter fun (a, b) =>
    !Nat.beq a u && !Nat.beq a v && !Nat.beq b u && !Nat.beq b v && !memSym a b neg).length

def countPosIn5 (vs : List Nat) (pos : List (Nat × Nat)) : Nat :=
  (pairs8Nat.filter fun (a, b) =>
    vs.any (Nat.beq a) && vs.any (Nat.beq b) && memSym a b pos).length

def verifyDTree (pos neg : List (Nat × Nat)) : DTree → Bool
  | .br u v lo hi =>
      Nat.ble (u + 1) 8 && Nat.ble (v + 1) 8 &&
      verifyDTree pos ((u, v) :: neg) lo && verifyDTree ((u, v) :: pos) neg hi
  | .del2 u v =>
      Nat.ble (u + 1) 8 && Nat.ble (v + 1) 8 && !Nat.beq u v &&
      Nat.ble (countMaxEdges u v neg) 3
  | .c6 a b c d e f =>
      allLt8 [a,b,c,d,e,f] && nodupNat [a,b,c,d,e,f] &&
      memSym a b pos && memSym b c pos && memSym c d pos &&
      memSym d e pos && memSym e f pos && memSym f a pos
  | .c7 a b c d e f g =>
      allLt8 [a,b,c,d,e,f,g] && nodupNat [a,b,c,d,e,f,g] &&
      memSym a b pos && memSym b c pos && memSym c d pos &&
      memSym d e pos && memSym e f pos && memSym f g pos && memSym g a pos
  | .k3c4 x y z a b c d =>
      allLt8 [x,y,z,a,b,c,d] && nodupNat [x,y,z,a,b,c,d] &&
      memSym x y pos && memSym y z pos && memSym z x pos &&
      memSym a b pos && memSym b c pos && memSym c d pos && memSym d a pos
  | .c4c4 a b c d =>
      allLt8 [a,b,c,d] && nodupNat [0,1,2,3,a,b,c,d] &&
      memSym 0 1 pos && memSym 1 2 pos && memSym 2 3 pos && memSym 3 0 pos &&
      memSym a b pos && memSym b c pos && memSym c d pos && memSym d a pos
  | .d5 a b c d e =>
      allLt8 [a,b,c,d,e] && nodupNat [a,b,c,d,e] &&
      Nat.ble 8 (countPosIn5 [a,b,c,d,e] pos)
  | .compl2 a0 a1 p0 p1 b0 b1 q0 q1 =>
      allLt8 [a0,a1,p0,p1,b0,b1,q0,q1] && nodupNat [a0,a1,p0,p1,b0,b1,q0,q1] &&
      memSym a0 p0 neg && memSym a0 p1 neg && memSym a1 p0 neg && memSym a1 p1 neg &&
      memSym b0 q0 neg && memSym b0 q1 neg && memSym b1 q0 neg && memSym b1 q1 neg
  | .compl10 a0 a1 z r b0 b1 q0 q1 =>
      allLt8 [a0,a1,z,r,b0,b1,q0,q1] && nodupNat [a0,a1,z,r,b0,b1,q0,q1] &&
      memSym a0 a1 neg && memSym z r neg && memSym z a0 neg && memSym z a1 neg && memSym r a1 neg &&
      memSym b0 q0 neg && memSym b0 q1 neg && memSym b1 q0 neg && memSym b1 q1 neg

def toFin8 (k : Nat) : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by omega)⟩

lemma toFin8_val {k : Nat} (hk : k < 8) : (toFin8 k).1 = k := Nat.mod_eq_of_lt hk

lemma toFin8_eq_self (x : Fin 8) : toFin8 x.1 = x := Fin.ext (toFin8_val x.2)

lemma toFin8_inj {a b : Nat} (ha : a < 8) (hb : b < 8) (h : toFin8 a = toFin8 b) : a = b := by
  have hv := congrArg Fin.val h
  rwa [toFin8_val ha, toFin8_val hb] at hv

lemma lt8_of_ble {x : Nat} (h : Nat.ble (x + 1) 8 = true) : x < 8 := by
  have := Nat.le_of_ble_eq_true h
  omega

lemma nodup_of_nodupNat {L : List Nat} (hnd : nodupNat L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    dsimp only [nodupNat] at hnd
    rw [Bool.and_eq_true] at hnd
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, ih hnd.2⟩
    have h1 := List.all_eq_true.mp hnd.1 x hx
    simp at h1

lemma nodup_map_toFin8 {L : List Nat} (hlt : allLt8 L = true) (hnd : nodupNat L = true) :
    (L.map toFin8).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    dsimp only [allLt8] at hlt
    rw [List.all_cons, Bool.and_eq_true] at hlt
    dsimp only [nodupNat] at hnd
    rw [Bool.and_eq_true] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hlt.2 hnd.2⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have hx8 := lt8_of_ble hlt.1
    have hy8 := lt8_of_ble (List.all_eq_true.mp hlt.2 y hy)
    have hxy := toFin8_inj hx8 hy8 heq.symm
    subst hxy
    have hneq := List.all_eq_true.mp hnd.1 x hy
    simp at hneq

lemma adj_of_memSym_pos {G : SimpleGraph (Fin 8)} {pos : List (Nat × Nat)}
    (hpos : ∀ p ∈ pos, p.1 < 8 ∧ p.2 < 8 ∧ G.Adj (toFin8 p.1) (toFin8 p.2))
    {u v : Nat} (hm : memSym u v pos = true) : G.Adj (toFin8 u) (toFin8 v) := by
  induction pos with
  | nil => simp [memSym] at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    dsimp only [memSym] at hm
    rw [Bool.or_eq_true, Bool.or_eq_true] at hm
    rcases hm with (h1 | h2) | h3
    · rw [Bool.and_eq_true] at h1
      rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2]
      exact (hpos (a, b) List.mem_cons_self).2.2
    · rw [Bool.and_eq_true] at h2
      rw [Nat.eq_of_beq_eq_true h2.1, Nat.eq_of_beq_eq_true h2.2]
      exact (hpos (a, b) List.mem_cons_self).2.2.symm
    · exact ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp)) h3

lemma not_adj_of_memSym_neg {G : SimpleGraph (Fin 8)} {neg : List (Nat × Nat)}
    (hneg : ∀ p ∈ neg, p.1 < 8 → p.2 < 8 → ¬ G.Adj (toFin8 p.1) (toFin8 p.2))
    {u v : Nat} (hu : u < 8) (hv : v < 8) (hm : memSym u v neg = true) :
    ¬ G.Adj (toFin8 u) (toFin8 v) := by
  induction neg with
  | nil => simp [memSym] at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    dsimp only [memSym] at hm
    rw [Bool.or_eq_true, Bool.or_eq_true] at hm
    rcases hm with (h1 | h2) | h3
    · rw [Bool.and_eq_true] at h1
      have ha := Nat.eq_of_beq_eq_true h1.1; subst ha
      have hb := Nat.eq_of_beq_eq_true h1.2; subst hb
      exact hneg (u, v) List.mem_cons_self hu hv
    · rw [Bool.and_eq_true] at h2
      have hb := Nat.eq_of_beq_eq_true h2.1; subst hb
      have ha := Nat.eq_of_beq_eq_true h2.2; subst ha
      intro hadj
      exact hneg (v, u) List.mem_cons_self hv hu hadj.symm
    · exact ih (fun p hp => hneg p (List.mem_cons_of_mem _ hp)) h3

lemma check_mem_pairs8Nat :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun i =>
      ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun j =>
        !Nat.ble (i + 1) j || pairs8Nat.any (fun p => Nat.beq p.1 i && Nat.beq p.2 j))) = true := by
  decide

lemma mem_pairs8Nat_of_lt (a b : Fin 8) (hlt : a < b) : (a.1, b.1) ∈ pairs8Nat := by
  have ha : a.1 ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat) := by
    have := a.2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hb : b.1 ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat) := by
    have := b.2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp check_mem_pairs8Nat a.1 ha) b.1 hb
  have hble : Nat.ble (a.1 + 1) b.1 = true := Nat.ble_eq.mpr hlt
  have h1' : pairs8Nat.any (fun p => Nat.beq p.1 a.1 && Nat.beq p.2 b.1) = true := by
    rw [hble] at h1; exact h1
  obtain ⟨⟨x, y⟩, hmem, hxy⟩ := List.any_eq_true.mp h1'
  rw [Bool.and_eq_true] at hxy
  rw [← Nat.eq_of_beq_eq_true hxy.1, ← Nat.eq_of_beq_eq_true hxy.2]
  exact hmem

lemma not_beq_of_ne {a b : Nat} (h : a ≠ b) : (!Nat.beq a b) = true := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

lemma pairs8Nat_props :
    nodupNat (pairs8Nat.map (fun p => p.1 * 8 + p.2)) = true ∧
    pairs8Nat.all (fun p => Nat.ble (p.1 + 1) p.2 && Nat.ble (p.2 + 1) 8) = true := by
  decide

lemma dtree_del2_false {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    {neg : List (Nat × Nat)}
    (hneg : ∀ p ∈ neg, p.1 < 8 → p.2 < 8 → ¬ G.Adj (toFin8 p.1) (toFin8 p.2))
    {u v : Nat} (hu : u < 8) (hv : v < 8) (hne : (!Nat.beq u v) = true)
    (hcnt : Nat.ble (countMaxEdges u v neg) 3 = true) : False := by
  classical
  have huv_nat : u ≠ v := by rintro rfl; simp at hne
  have huv : toFin8 u ≠ toFin8 v := fun h => huv_nat (toFin8_inj hu hv h)
  let S := ((Finset.univ : Finset (Fin 8)).erase (toFin8 u)).erase (toFin8 v)
  let P := (S ×ˢ S).filter (fun q => q.1 < q.2 ∧ G.Adj q.1 q.2)
  let L := pairs8Nat.filter fun (a, b) =>
    !Nat.beq a u && !Nat.beq a v && !Nat.beq b u && !Nat.beq b v && !memSym a b neg
  have hinj : Function.Injective (fun q : Fin 8 × Fin 8 => (q.1.1, q.2.1)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsub : P.image (fun q => (q.1.1, q.2.1)) ⊆ L.toFinset := by
    intro z hz
    obtain ⟨⟨x, y⟩, hxyP, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxyS, hlt, hadj⟩ := Finset.mem_filter.mp hxyP
    obtain ⟨hxS, hyS⟩ := Finset.mem_product.mp hxyS
    have hxv : x ≠ toFin8 v := (Finset.mem_erase.mp hxS).1
    have hxu : x ≠ toFin8 u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS).2).1
    have hyv : y ≠ toFin8 v := (Finset.mem_erase.mp hyS).1
    have hyu : y ≠ toFin8 u := (Finset.mem_erase.mp (Finset.mem_erase.mp hyS).2).1
    have hx_ne_u : (!Nat.beq x.1 u) = true :=
      not_beq_of_ne (fun h => hxu (by rw [← toFin8_eq_self x, h]))
    have hx_ne_v : (!Nat.beq x.1 v) = true :=
      not_beq_of_ne (fun h => hxv (by rw [← toFin8_eq_self x, h]))
    have hy_ne_u : (!Nat.beq y.1 u) = true :=
      not_beq_of_ne (fun h => hyu (by rw [← toFin8_eq_self y, h]))
    have hy_ne_v : (!Nat.beq y.1 v) = true :=
      not_beq_of_ne (fun h => hyv (by rw [← toFin8_eq_self y, h]))
    have hnmem : (!memSym x.1 y.1 neg) = true := by
      rw [Bool.not_eq_true']
      by_contra htr
      have htr' : memSym x.1 y.1 neg = true := Bool.eq_true_of_not_eq_false htr
      have hnG := not_adj_of_memSym_neg hneg x.2 y.2 htr'
      rw [toFin8_eq_self x, toFin8_eq_self y] at hnG
      exact hnG hadj
    rw [List.mem_toFinset]
    refine List.mem_filter.mpr ⟨mem_pairs8Nat_of_lt x y hlt, ?_⟩
    simp [hx_ne_u, hx_ne_v, hy_ne_u, hy_ne_v, hnmem]
  have h1 : P.card = (P.image (fun q => (q.1.1, q.2.1))).card :=
    (Finset.card_image_of_injective P hinj).symm
  have h2 : (P.image (fun q => (q.1.1, q.2.1))).card ≤ L.toFinset.card := Finset.card_le_card hsub
  have h3 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have h4 : L.length ≤ 3 := Nat.le_of_ble_eq_true hcnt
  have h5 : 4 ≤ P.card := hno2del (toFin8 u) (toFin8 v) huv
  omega

lemma dtree_d5_false {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    {pos : List (Nat × Nat)}
    (hpos : ∀ p ∈ pos, p.1 < 8 ∧ p.2 < 8 ∧ G.Adj (toFin8 p.1) (toFin8 p.2))
    {a b c d e : Nat}
    (hlt : allLt8 [a, b, c, d, e] = true) (hnd : nodupNat [a, b, c, d, e] = true)
    (hcnt : Nat.ble 8 (countPosIn5 [a, b, c, d, e] pos) = true) : False := by
  classical
  let vs : List Nat := [a, b, c, d, e]
  let vsF : List (Fin 8) := vs.map toFin8
  have hndF : vsF.Nodup := nodup_map_toFin8 hlt hnd
  let B : Finset (Fin 8) := vsF.toFinset
  have hB5 : B.card = 5 := by
    rw [List.toFinset_card_of_nodup hndF]
    rfl
  have hpairs_nd : pairs8Nat.Nodup :=
    List.Nodup.of_map (fun p : Nat × Nat => p.1 * 8 + p.2) (nodup_of_nodupNat pairs8Nat_props.1)
  let L := pairs8Nat.filter fun (x, y) =>
    vs.any (Nat.beq x) && vs.any (Nat.beq y) && memSym x y pos
  have hL_nd : L.Nodup := hpairs_nd.filter _
  let toPair8 : Nat × Nat → Fin 8 × Fin 8 := fun p => (toFin8 p.1, toFin8 p.2)
  have hL_lt : ∀ p ∈ L, p.1 < p.2 ∧ p.2 < 8 := by
    intro p hp
    have hm := (List.mem_filter.mp hp).1
    have hb := List.all_eq_true.mp pairs8Nat_props.2 p hm
    rw [Bool.and_eq_true] at hb
    exact ⟨Nat.le_of_ble_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩
  have hLP_nd : (L.map toPair8).Nodup := by
    refine (List.nodup_map_iff_inj_on hL_nd).mpr (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    obtain ⟨h1_lt, h1_8⟩ := hL_lt p₁ hp₁
    obtain ⟨h2_lt, h2_8⟩ := hL_lt p₂ hp₂
    obtain ⟨r1, r2⟩ := Prod.mk.inj heq
    exact Prod.ext (toFin8_inj (by omega) (by omega) r1) (toFin8_inj h1_8 h2_8 r2)
  have hsub : (L.map toPair8).toFinset ⊆ (B ×ˢ B).filter (fun q => q.1 < q.2 ∧ G.Adj q.1 q.2) := by
    intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨⟨x, y⟩, hxyL, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hxy_lt, hy_8⟩ := hL_lt (x, y) hxyL
    have hx_8 : x < 8 := by omega
    have hflt := (List.mem_filter.mp hxyL).2
    dsimp only at hflt
    rw [Bool.and_eq_true, Bool.and_eq_true] at hflt
    obtain ⟨⟨hx_vs, hy_vs⟩, hmem_pos⟩ := hflt
    obtain ⟨zx, hzx, hxeq⟩ := List.any_eq_true.mp hx_vs
    obtain ⟨zy, hzy, hyeq⟩ := List.any_eq_true.mp hy_vs
    have hxB : toFin8 x ∈ B := by
      rw [Nat.eq_of_beq_eq_true hxeq]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hzx)
    have hyB : toFin8 y ∈ B := by
      rw [Nat.eq_of_beq_eq_true hyeq]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hzy)
    have hltF : toFin8 x < toFin8 y := by
      change (toFin8 x).1 < (toFin8 y).1
      rw [toFin8_val hx_8, toFin8_val hy_8]
      exact hxy_lt
    have hadj := adj_of_memSym_pos hpos hmem_pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyB⟩, hltF, hadj⟩
  have hlen8 : 8 ≤ L.length := Nat.le_of_ble_eq_true hcnt
  have hcard_ge : 8 ≤ edgesOn G B := by
    have hc1 := List.toFinset_card_of_nodup hLP_nd
    rw [List.length_map] at hc1
    have hc2 := Finset.card_le_card hsub
    dsimp only [edgesOn]
    omega
  exact hnG3 (hasSaving_of_d5 G hB5 hcard_ge)

lemma allLt8_cons {x : Nat} {xs : List Nat} (h : allLt8 (x :: xs) = true) :
    x < 8 ∧ allLt8 xs = true := by
  dsimp only [allLt8] at h
  rw [List.all_cons, Bool.and_eq_true] at h
  exact ⟨lt8_of_ble h.1, h.2⟩

lemma dtree_sound {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (t : DTree) :
    ∀ (pos neg : List (Nat × Nat)),
      (∀ p ∈ pos, p.1 < 8 ∧ p.2 < 8 ∧ G.Adj (toFin8 p.1) (toFin8 p.2)) →
      (∀ p ∈ neg, p.1 < 8 → p.2 < 8 → ¬ G.Adj (toFin8 p.1) (toFin8 p.2)) →
      verifyDTree pos neg t = true →
      ComplLiftable Gᶜ 4 := by
  induction t with
  | br u v lo hi ih_lo ih_hi =>
    intro pos neg hpos hneg hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨hu_b, hv_b⟩, hlo⟩, hhi⟩ := hver
    have hu := lt8_of_ble hu_b
    have hv := lt8_of_ble hv_b
    by_cases hadj : G.Adj (toFin8 u) (toFin8 v)
    · refine ih_hi ((u, v) :: pos) neg (fun p hp => ?_) hneg hhi
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hu, hv, hadj⟩
      · exact hpos p hp'
    · refine ih_lo pos ((u, v) :: neg) hpos (fun p hp hp1 hp2 => ?_) hlo
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hadj
      · exact hneg p hp' hp1 hp2
  | del2 u v =>
    intro pos neg _ hneg hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨hu_b, hv_b⟩, hne⟩, hcnt⟩ := hver
    exact False.elim (dtree_del2_false hno2del hneg (lt8_of_ble hu_b) (lt8_of_ble hv_b) hne hcnt)
  | c6 a b c d e f =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    exact False.elim (hnG3 (hasSaving_of_c6 G hndF
      (adj_of_memSym_pos hpos m0) (adj_of_memSym_pos hpos m1) (adj_of_memSym_pos hpos m2)
      (adj_of_memSym_pos hpos m3) (adj_of_memSym_pos hpos m4) (adj_of_memSym_pos hpos m5)))
  | c7 a b c d e f g =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    exact False.elim (hnG3 (hasSaving_of_c7 G hndF
      (adj_of_memSym_pos hpos m0) (adj_of_memSym_pos hpos m1) (adj_of_memSym_pos hpos m2)
      (adj_of_memSym_pos hpos m3) (adj_of_memSym_pos hpos m4) (adj_of_memSym_pos hpos m5)
      (adj_of_memSym_pos hpos m6)))
  | k3c4 x y z a b c d =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, t0⟩, t1⟩, t2⟩, c0⟩, c1⟩, c2⟩, c3⟩ := hver
    have hndF : ([toFin8 x, toFin8 y, toFin8 z] ++ [toFin8 a, toFin8 b, toFin8 c, toFin8 d]).Nodup :=
      nodup_map_toFin8 hlt hnd
    obtain ⟨_, hnd2, hdisjL⟩ := disj_finset_of_nodup_append hndF
    have hdisj : Disjoint ({toFin8 x, toFin8 y, toFin8 z} : Finset (Fin 8))
        {toFin8 a, toFin8 b, toFin8 c, toFin8 d} := by
      convert hdisjL <;> (ext w; simp)
    exact False.elim (hnG3 (hasSaving_of_k3_c4 G
      (adj_of_memSym_pos hpos t0) (adj_of_memSym_pos hpos t1) (adj_of_memSym_pos hpos t2)
      (adj_of_memSym_pos hpos c0) (adj_of_memSym_pos hpos c1) (adj_of_memSym_pos hpos c2)
      (adj_of_memSym_pos hpos c3) hnd2 hdisj))
  | c4c4 a b c d =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt4, hnd8⟩, x0⟩, x1⟩, x2⟩, x3⟩, y0⟩, y1⟩, y2⟩, y3⟩ := hver
    have hlt8 : allLt8 [0, 1, 2, 3, a, b, c, d] = true := by
      dsimp only [allLt8] at hlt4 ⊢
      simpa using hlt4
    have hndF := nodup_map_toFin8 hlt8 hnd8
    exact False.elim (hnG3 (hasSaving_of_c4_c4 G hndF
      (adj_of_memSym_pos hpos x0) (adj_of_memSym_pos hpos x1)
      (adj_of_memSym_pos hpos x2) (adj_of_memSym_pos hpos x3)
      (adj_of_memSym_pos hpos y0) (adj_of_memSym_pos hpos y1)
      (adj_of_memSym_pos hpos y2) (adj_of_memSym_pos hpos y3)))
  | d5 a b c d e =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨hlt, hnd⟩, hcnt⟩ := hver
    exact False.elim (dtree_d5_false hnG3 hpos hlt hnd hcnt)
  | compl2 a0 a1 p0 p1 b0 b1 q0 q1 =>
    intro pos neg _ hneg hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    obtain ⟨ha0, hlt⟩ := allLt8_cons hlt; obtain ⟨ha1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hp0, hlt⟩ := allLt8_cons hlt; obtain ⟨hp1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hb0, hlt⟩ := allLt8_cons hlt; obtain ⟨hb1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hq0, hlt⟩ := allLt8_cons hlt; obtain ⟨hq1, _⟩ := allLt8_cons hlt
    exact compl2_of_nodup8 G hndF
      (not_adj_of_memSym_neg hneg ha0 hp0 n1) (not_adj_of_memSym_neg hneg ha0 hp1 n2)
      (not_adj_of_memSym_neg hneg ha1 hp0 n3) (not_adj_of_memSym_neg hneg ha1 hp1 n4)
      (not_adj_of_memSym_neg hneg hb0 hq0 n5) (not_adj_of_memSym_neg hneg hb0 hq1 n6)
      (not_adj_of_memSym_neg hneg hb1 hq0 n7) (not_adj_of_memSym_neg hneg hb1 hq1 n8)
  | compl10 a0 a1 z r b0 b1 q0 q1 =>
    intro pos neg _ hneg hver
    dsimp only [verifyDTree] at hver
    simp only [Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    obtain ⟨ha0, hlt⟩ := allLt8_cons hlt; obtain ⟨ha1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hz, hlt⟩ := allLt8_cons hlt; obtain ⟨hr, hlt⟩ := allLt8_cons hlt
    obtain ⟨hb0, hlt⟩ := allLt8_cons hlt; obtain ⟨hb1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hq0, hlt⟩ := allLt8_cons hlt; obtain ⟨hq1, _⟩ := allLt8_cons hlt
    exact compl10_of_nodup8 G hndF
      (not_adj_of_memSym_neg hneg ha0 ha1 n1) (not_adj_of_memSym_neg hneg hz hr n2)
      (not_adj_of_memSym_neg hneg hz ha0 n3) (not_adj_of_memSym_neg hneg hz ha1 n4)
      (not_adj_of_memSym_neg hneg hr ha1 n5)
      (not_adj_of_memSym_neg hneg hb0 hq0 n6) (not_adj_of_memSym_neg hneg hb0 hq1 n7)
      (not_adj_of_memSym_neg hneg hb1 hq0 n8) (not_adj_of_memSym_neg hneg hb1 hq1 n9)

def treeA : DTree := (.br 3 7 (.br 1 7 (.br 6 7 (.br 4 5 (.br 5 7 (.br 4 6 (.del2 0 2) (.br 5 6 (.del2 0 2) (.br 1 3 
  (.del2 0 2) (.br 4 7 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 1 2 3 0 4 6 5)) (.c6 0 1 2 4 6 5))) (.br 0 4 
  (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 6 5)) (.c6 0 1 2 5 6 4))) (.br 2 6 (.br 2 5 
  (.br 2 4 (.br 0 6 (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 1 2 3 0 4 6 5))) 
  (.k3c4 1 2 3 0 6 4 7)) (.c6 0 1 3 2 4 7)) (.c7 0 3 2 5 6 4 7)) (.c6 0 1 2 6 4 7))) (.br 0 6 (.br 0 5 
  (.br 2 6 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 6 5)) 
  (.c6 0 1 2 5 6 4))) (.k3c4 0 1 3 2 6 4 7)) (.c7 0 3 2 7 4 6 5)) (.c7 0 1 3 2 7 4 6))))))) (.br 5 6 
  (.br 4 7 (.del2 0 2) (.br 1 3 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 5 (.br 0 5 
  (.compl2 1 3 4 7 0 2 5 6) (.br 2 4 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 1 2 3 0 4 7 5)) (.c7 0 1 3 2 4 7 5))) 
  (.br 0 4 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 7 5)) (.c6 0 1 2 5 7 4))) (.br 2 7 
  (.br 2 5 (.br 2 4 (.br 0 7 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 1 2 3 0 4 7 5))) (.k3c4 1 2 3 0 6 4 7)) (.c6 0 1 3 2 4 6)) (.c7 0 3 2 5 7 4 6)) (.c7 0 1 3 2 7 4 6))) 
  (.br 0 7 (.br 0 5 (.br 2 7 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 0 1 3 2 4 7 5)) (.c6 0 1 2 5 7 4))) (.k3c4 0 1 3 2 6 4 7)) (.c7 0 3 2 6 4 7 5)) (.c6 0 1 2 6 4 7)))))) 
  (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 1 2 3 0 4 6 5)) (.c6 0 1 2 5 6 4))) (.br 0 5 
  (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 6 5)) (.c6 0 1 2 4 6 5))) (.br 2 6 (.br 2 4 
  (.br 2 5 (.br 0 6 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 6 5))) 
  (.k3c4 1 2 3 0 6 5 7)) (.c6 0 1 3 2 5 7)) (.c7 0 3 2 4 6 5 7)) (.c6 0 1 2 6 5 7))) (.br 0 6 (.br 0 4 
  (.br 2 6 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 0 1 3 2 4 6 5)) 
  (.c6 0 1 2 4 6 5))) (.k3c4 0 1 3 2 6 5 7)) (.c7 0 3 2 7 5 6 4)) (.c7 0 1 3 2 7 5 6))))) (.br 4 6 
  (.br 1 3 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 4 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 2 5 (.br 0 5 
  (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 7 5)) (.c6 0 1 2 5 7 4))) (.br 0 5 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) 
  (.k3c4 0 1 3 2 4 7 5)) (.c7 0 1 3 2 4 7 5))) (.br 2 7 (.br 2 4 (.br 2 5 (.br 0 7 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 1 2 3 0 4 7 5))) (.k3c4 1 2 3 0 6 5 7)) (.c6 0 1 3 2 5 6)) 
  (.c7 0 3 2 4 7 5 6)) (.c7 0 1 3 2 7 5 6))) (.br 0 7 (.br 0 4 (.br 2 7 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 7 5)) (.c7 0 1 3 2 4 7 5))) (.k3c4 0 1 3 2 6 5 7)) 
  (.c7 0 3 2 6 5 7 4)) (.c6 0 1 2 6 5 7)))) (.c4c4 4 6 5 7))))) (.br 5 7 (.br 5 6 (.br 4 7 (.del2 0 2) 
  (.br 1 3 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 2 5 (.del2 0 4) (.c7 0 1 3 2 5 4 6))) (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 5 4 6)) 
  (.c7 0 1 3 2 6 4 5))) (.br 2 6 (.br 2 5 (.del2 0 4) (.c6 0 1 2 5 4 7)) (.c6 0 1 2 6 4 7))) (.br 0 6 
  (.br 0 5 (.br 2 6 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 0 1 3 2 5 4 7)) (.k3c4 0 1 3 2 6 4 7)) 
  (.c6 0 1 2 7 4 5)) (.c7 0 1 3 2 7 4 6)))))) (.br 4 6 (.br 1 3 (.del2 0 2) (.br 4 7 (.del2 0 2) 
  (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 1 2 3 0 4 5 6)) (.c6 0 1 2 4 5 6))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 5 6)) 
  (.c7 0 1 3 2 6 5 4))) (.br 2 5 (.br 2 6 (.br 2 4 (.br 0 5 (.br 0 6 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 1 2 3 0 4 5 6))) (.k3c4 1 2 3 0 5 4 7)) (.c6 0 1 3 2 4 7)) (.c7 0 3 2 6 5 4 7)) 
  (.c6 0 1 2 5 4 7))) (.br 0 5 (.br 0 6 (.br 2 5 (.br 2 6 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 (.br 2 4 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 4 5 6)) (.c6 0 1 3 2 7 4))) (.k3c4 0 1 3 2 5 4 7)) (.c7 0 3 2 7 4 5 6)) 
  (.c6 0 1 2 7 4 5))))) (.k3c4 4 5 6 0 1 2 3))) (.br 4 7 (.br 5 6 (.br 1 3 (.del2 0 2) (.br 4 6 
  (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.k3c4 1 2 3 0 5 4 6)) (.c7 0 1 3 2 5 4 6))) (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 5 4 6)) 
  (.c7 0 1 3 2 6 4 5))) (.br 2 4 (.br 2 6 (.br 2 5 (.br 0 4 (.br 0 6 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 1 2 3 0 5 4 6))) (.k3c4 1 2 3 0 4 5 7)) (.c6 0 1 3 2 5 7)) (.c7 0 3 2 6 4 5 7)) 
  (.c7 0 1 3 2 4 5 7))) (.br 0 4 (.br 0 6 (.br 2 4 (.br 2 6 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 (.br 2 5 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 5 4 6)) (.c6 0 1 3 2 7 5))) (.k3c4 0 1 3 2 4 5 7)) (.c7 0 3 2 7 5 4 6)) 
  (.c7 0 1 3 2 7 5 4))))) (.br 4 6 (.br 1 3 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 2 4 (.del2 0 5) (.c6 0 1 2 4 5 6))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 5 6)) 
  (.c7 0 1 3 2 6 5 4))) (.br 2 6 (.br 2 4 (.del2 0 5) (.c7 0 1 3 2 4 5 7)) (.c6 0 1 2 6 5 7))) (.br 0 6 
  (.br 0 4 (.br 2 6 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 5 7)) (.k3c4 0 1 3 2 6 5 7)) 
  (.c7 0 1 3 2 7 5 4)) (.c7 0 1 3 2 7 5 6)))) (.k3c4 4 5 6 0 1 2 3))) (.k3c4 4 5 7 0 1 2 3)))) (.br 5 7 
  (.br 4 7 (.br 5 6 (.br 4 6 (.del2 0 2) (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 7 (.br 0 7 
  (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 5 4 6)) 
  (.c7 0 1 3 2 6 4 5))) (.br 0 6 (.br 2 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 5 4 6)) (.c7 0 1 3 2 5 4 6))) 
  (.br 2 4 (.br 2 5 (.br 2 6 (.br 0 4 (.br 0 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.compl2 1 3 5 7 0 2 4 6) 
  (.k3c4 1 2 3 0 5 4 6))) (.k3c4 1 2 3 0 4 6 7)) (.c6 0 1 3 2 6 7)) (.c7 0 3 2 5 4 6 7)) (.c6 0 1 2 4 6 7))) 
  (.br 0 4 (.br 0 5 (.br 2 4 (.br 2 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.br 2 6 (.compl2 1 3 5 7 0 2 4 6) 
  (.k3c4 0 1 3 2 5 4 6)) (.c7 0 1 3 2 5 4 6))) (.k3c4 0 1 3 2 4 6 7)) (.c7 0 3 2 7 6 4 5)) (.c7 0 1 3 2 7 6 4)))))) 
  (.br 4 6 (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 4 5 6)) (.c7 0 1 3 2 6 5 4))) (.br 0 6 
  (.br 2 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 5 6)) (.c6 0 1 2 4 5 6))) (.br 2 5 (.br 2 4 
  (.br 2 6 (.br 0 5 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 5 6))) 
  (.k3c4 1 2 3 0 5 6 7)) (.c6 0 1 3 2 6 7)) (.c7 0 3 2 4 5 6 7)) (.c7 0 1 3 2 5 6 7))) (.br 0 5 
  (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.br 2 6 (.compl2 1 3 4 7 0 2 5 6) 
  (.k3c4 0 1 3 2 4 5 6)) (.c6 0 1 2 4 5 6))) (.k3c4 0 1 3 2 5 6 7)) (.c7 0 3 2 7 6 5 4)) (.c6 0 1 2 7 6 5))))) 
  (.br 4 5 (.br 1 3 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 4 
  (.del2 0 6) (.c6 0 1 2 4 6 5))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 6 5)) 
  (.c6 0 1 2 5 6 4))) (.br 2 5 (.br 2 4 (.del2 0 6) (.c6 0 1 2 4 6 7)) (.c7 0 1 3 2 5 6 7))) (.br 0 5 
  (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 4 6 7)) (.k3c4 0 1 3 2 5 6 7)) 
  (.c7 0 1 3 2 7 6 4)) (.c6 0 1 2 7 6 5)))) (.k3c4 4 5 6 0 1 2 3)))) (.br 4 6 (.br 5 6 (.br 1 3 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 5 (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 5 4 7)) (.c6 0 1 2 7 4 5))) (.br 0 7 
  (.br 2 7 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 5 4 7)) (.c6 0 1 2 5 4 7))) (.br 2 4 (.br 2 5 
  (.br 2 7 (.br 0 4 (.br 0 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 1 2 3 0 5 4 7))) 
  (.k3c4 1 2 3 0 4 7 6)) (.c6 0 1 3 2 7 6)) (.c7 0 3 2 5 4 7 6)) (.c7 0 1 3 2 4 7 6))) (.br 0 4 
  (.br 0 5 (.br 2 4 (.br 2 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 (.br 2 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 0 1 3 2 5 4 7)) (.c6 0 1 2 5 4 7))) (.k3c4 0 1 3 2 4 7 6)) (.c7 0 3 2 6 7 4 5)) (.c6 0 1 2 6 7 4))))) 
  (.br 4 5 (.br 1 3 (.del2 0 2) (.br 2 5 (.br 0 5 (.br 2 4 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 2 6 
  (.br 0 6 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 7 6)) (.c6 0 1 2 6 7 4))) (.br 0 6 (.br 2 6 
  (.compl2 1 3 4 7 0 2 5 6) (.k3c4 0 1 3 2 4 7 6)) (.c7 0 1 3 2 4 7 6))) (.br 2 7 (.br 2 4 (.br 2 6 
  (.br 0 7 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 4 7 6))) 
  (.k3c4 1 2 3 0 5 6 7)) (.c6 0 1 3 2 6 5)) (.c7 0 3 2 4 7 6 5)) (.c6 0 1 2 7 6 5))) (.br 0 7 (.br 0 4 
  (.br 2 7 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.br 0 6 (.br 2 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 7 6)) 
  (.c6 0 1 3 2 5 6))) (.k3c4 0 1 3 2 5 6 7)) (.c7 0 3 2 5 6 7 4)) (.c7 0 1 3 2 5 6 7)))) (.c4c4 4 5 6 7))) 
  (.k3c4 4 6 7 0 1 2 3))) (.br 5 6 (.br 4 6 (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 6 
  (.br 0 6 (.br 2 4 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) 
  (.k3c4 1 2 3 0 4 5 7)) (.c7 0 1 3 2 7 5 4))) (.br 0 7 (.br 2 7 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 5 7)) 
  (.c7 0 1 3 2 4 5 7))) (.br 2 5 (.br 2 4 (.br 2 7 (.br 0 5 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.k3c4 1 2 3 0 4 5 7))) (.k3c4 1 2 3 0 5 7 6)) (.c6 0 1 3 2 7 6)) (.c7 0 3 2 4 5 7 6)) 
  (.c6 0 1 2 5 7 6))) (.br 0 5 (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 (.br 2 7 
  (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 5 7)) (.c6 0 1 3 2 6 7))) (.k3c4 0 1 3 2 5 7 6)) (.c7 0 3 2 6 7 5 4)) 
  (.c7 0 1 3 2 6 7 5))))) (.br 4 5 (.br 1 3 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 5 (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) 
  (.br 2 4 (.del2 0 7) (.c7 0 1 3 2 4 7 5))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 7 5)) 
  (.c6 0 1 2 5 7 4))) (.br 2 5 (.br 2 4 (.del2 0 7) (.c7 0 1 3 2 4 7 6)) (.c6 0 1 2 5 7 6))) (.br 0 5 
  (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 4 7 6)) (.k3c4 0 1 3 2 5 7 6)) 
  (.c6 0 1 2 6 7 4)) (.c7 0 1 3 2 6 7 5)))) (.k3c4 4 5 7 0 1 2 3))) (.br 4 5 (.br 4 7 (.br 1 3 (.del2 0 2) 
  (.br 2 5 (.br 0 5 (.br 2 4 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.k3c4 1 2 3 0 4 6 7)) (.c7 0 1 3 2 7 6 4))) (.br 0 7 (.br 2 7 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 6 7)) 
  (.c6 0 1 2 4 6 7))) (.br 2 6 (.br 2 4 (.br 2 7 (.br 0 6 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 7 
  (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 4 6 7))) (.k3c4 1 2 3 0 5 7 6)) (.c6 0 1 3 2 7 5)) (.c7 0 3 2 4 6 7 5)) 
  (.c7 0 1 3 2 6 7 5))) (.br 0 6 (.br 0 4 (.br 2 6 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 7 (.br 2 7 
  (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 6 7)) (.c6 0 1 2 4 6 7))) (.k3c4 0 1 3 2 5 7 6)) (.c7 0 3 2 5 7 6 4)) 
  (.c6 0 1 2 5 7 6)))) (.k3c4 4 6 7 0 1 2 3)) (.c4c4 4 5 7 6))) (.k3c4 5 6 7 0 1 2 3)))) (.br 6 7 
  (.br 5 7 (.br 4 7 (.br 1 3 (.br 5 6 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.k3c4 4 5 6 0 1 2 3)))) 
  (.br 2 7 (.br 0 7 (.br 0 2 (.br 2 6 (.compl10 0 2 7 6 1 3 4 5) (.br 0 5 (.compl10 2 0 7 5 1 3 4 6) 
  (.br 2 4 (.compl10 0 2 7 4 1 3 5 6) (.br 5 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 4 5)) (.c6 0 1 3 2 6 5))))) 
  (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 4 
  (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 (.del2 0 1) (.br 4 6 (.del2 0 1) (.k3c4 1 2 3 0 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 1) (.c6 0 1 3 2 4 5)) (.c6 0 1 3 2 4 6)))) (.br 5 6 (.br 0 5 (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) (.d5 0 1 2 3 5)) (.c6 0 1 3 2 5 6)))) (.br 0 6 
  (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 
  (.del2 1 2) (.br 4 6 (.del2 1 2) (.k3c4 0 1 3 2 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 5 4)) 
  (.c6 0 1 3 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 6 4 5))) 
  (.d5 0 1 2 3 5)) (.c6 0 1 3 2 6 5))) (.d5 0 1 2 3 6)))) (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 2 4 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 5 6 
  (.del2 0 1) (.br 4 6 (.del2 0 1) (.k3c4 1 2 3 0 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7)) 
  (.c6 0 1 3 2 4 6)))) (.br 5 6 (.br 0 5 (.br 4 5 (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) 
  (.c6 0 5 2 3 1 7)) (.c6 0 1 3 2 5 6)))) (.br 0 6 (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 4 5 (.del2 0 2) (.k3c4 0 1 7 2 5 4 6)) (.c6 0 4 6 2 1 7))) 
  (.k3c4 2 5 6 0 3 1 7))) (.br 5 6 (.br 2 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 5 4 6 2 1 7))) 
  (.c6 0 5 2 3 1 7)) (.c6 0 5 6 2 1 7))) (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.br 0 4 
  (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.br 5 6 (.del2 1 2) (.br 4 6 (.del2 1 2) (.k3c4 0 1 3 2 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 7 2 5 4)) (.c6 0 1 7 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 5 
  (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 1 7 2 6 4 5))) (.c6 0 3 1 7 2 5)) (.c6 0 1 7 2 6 5)))) 
  (.br 2 6 (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 4 5 
  (.del2 0 1) (.k3c4 1 2 7 0 5 4 6)) (.c6 0 1 3 2 4 6))) (.k3c4 0 5 6 1 3 2 7))) (.br 5 6 (.br 0 5 
  (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) (.c6 0 3 1 7 2 5)) (.c6 0 1 3 2 5 6))) 
  (.c6 0 3 1 7 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 4 5 (.br 1 3 
  (.del2 0 2) (.br 5 6 (.del2 0 2) (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 (.br 2 6 
  (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 1) (.c6 0 1 3 2 5 6))) (.br 0 5 (.br 2 5 
  (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 3 1 7)) (.c6 0 5 6 2 1 7))) (.d5 0 1 2 3 7))) (.br 0 7 
  (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) (.br 0 5 (.del2 1 2) (.c6 0 1 7 2 6 5))) 
  (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.k3c4 0 5 6 1 3 2 7)) (.c6 0 1 3 2 5 6))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))))) (.br 2 5 (.br 0 5 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.compl10 2 0 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c7 0 3 2 1 7 4 5)) (.c7 0 1 7 4 5 2 3))) (.br 2 6 (.br 0 6 
  (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 4 5 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 
  (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 5 6 (.br 2 7 (.br 0 7 (.del2 1 4) (.br 0 2 (.del2 1 4) 
  (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.del2 1 4) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) 
  (.c7 0 3 2 1 7 4 5)) (.c7 0 1 7 4 5 2 3)))) (.c7 0 3 2 1 7 4 6)) (.c7 0 1 7 4 6 2 3))) (.c6 0 3 2 1 7 4)) 
  (.c6 0 1 7 4 2 3))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 6 
  (.del2 0 2) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 2 4 (.del2 0 1) (.c6 0 1 3 2 4 6))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 6 0 3 1 7)) 
  (.c6 0 4 6 2 1 7))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 4 (.del2 1 2) (.c6 0 1 7 2 6 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 6 1 3 2 7)) 
  (.c6 0 1 3 2 4 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) 
  (.br 4 6 (.br 2 6 (.del2 0 7) (.br 0 6 (.del2 2 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.c6 0 6 2 3 1 7)) (.c6 0 3 1 7 2 6)))) (.br 2 6 (.br 0 6 (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 6)) (.c6 1 3 2 6 4 7)))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3))) (.br 2 6 (.br 0 6 (.br 4 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 4 6 (.br 2 4 
  (.br 0 4 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3)) (.c4c4 4 6 5 7))) (.c7 0 3 2 1 7 5 6)) 
  (.c7 0 1 7 5 6 2 3))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 5 6 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 (.br 0 6 
  (.br 4 6 (.br 2 7 (.br 0 7 (.del2 1 5) (.br 0 2 (.del2 1 5) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.del2 1 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 1 7 5 6)) (.c6 1 3 2 6 5 7)))) 
  (.k3c4 4 5 7 0 1 2 3)) (.c7 0 3 2 1 7 5 4)) (.c7 0 1 7 5 4 2 3))) (.c6 0 3 2 1 7 5)) (.c6 0 1 7 5 2 3))) 
  (.br 2 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 5 7 (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) (.br 0 2 (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.del2 0 1) (.c6 0 5 4 2 1 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 5 0 3 1 7)) 
  (.c6 0 1 3 2 5 4))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) 
  (.br 0 4 (.del2 1 2) (.c6 0 1 7 2 5 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 5 1 3 2 7)) 
  (.c7 0 3 1 7 2 4 5))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 4 5 (.br 2 5 (.del2 0 7) (.br 0 5 (.del2 2 7) (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.c6 0 5 2 3 1 7)) (.c6 0 3 1 7 2 5)))) (.br 2 5 (.br 0 5 (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 5)) (.c7 0 1 7 4 5 2 3)))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 1 3 (.del2 0 7) (.br 2 4 
  (.del2 0 7) (.br 4 7 (.br 0 4 (.del2 2 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.c6 0 4 2 3 1 7)) 
  (.c6 0 3 1 7 2 4))) (.c6 0 1 7 4 2 3)))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 1 3 (.del2 0 7) (.br 0 2 
  (.del2 1 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 7 0 1 2 3)) 
  (.c7 0 3 2 1 7 5 4)) (.c7 0 1 7 5 4 2 3))) (.c6 0 3 2 1 7 5)) (.c6 0 1 7 5 2 3))) (.br 2 4 (.br 0 4 
  (.br 4 7 (.br 5 7 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 4 5 (.br 2 5 (.br 0 5 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c6 0 3 2 1 7 5)) 
  (.c6 0 1 7 5 2 3)) (.c4c4 4 5 7 6))) (.k3c4 4 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 4)) (.c7 0 1 7 6 4 2 3))) 
  (.br 2 5 (.br 0 5 (.br 5 7 (.br 4 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 4 6 (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 5 (.br 2 7 
  (.br 0 7 (.del2 1 6) (.br 0 2 (.del2 1 6) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.del2 1 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 1 7 6 4)) (.c7 0 1 7 6 4 2 3)))) (.br 4 5 (.br 4 6 
  (.br 2 4 (.br 0 4 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3)) (.k3c4 4 6 7 0 1 2 3)) 
  (.c4c4 4 5 6 7))) (.k3c4 5 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 5)) (.c7 0 1 7 6 5 2 3))) (.c6 0 3 2 1 7 6)) 
  (.c6 0 1 7 6 2 3)))) (.br 6 7 (.br 5 7 (.br 4 7 (.br 1 7 (.br 1 3 (.br 5 6 (.del2 0 2) (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.k3c4 4 5 6 0 1 2 3)))) (.br 2 7 (.br 0 7 (.br 0 2 (.br 2 6 
  (.compl10 0 2 7 6 1 3 4 5) (.br 0 5 (.compl10 2 0 7 5 1 3 4 6) (.br 2 4 (.compl10 0 2 7 4 1 3 5 6) 
  (.br 5 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 4 5)) (.c6 0 1 3 2 6 5))))) (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 
  (.del2 0 3) (.br 4 6 (.del2 0 3) (.k3c4 1 2 3 0 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 4 5)) 
  (.c6 0 1 3 2 4 6)))) (.br 5 6 (.br 0 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) 
  (.d5 0 1 2 3 5)) (.c6 0 1 3 2 5 6)))) (.br 0 6 (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 
  (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 (.del2 2 3) (.br 4 6 (.del2 2 3) (.k3c4 0 1 3 2 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 5 4)) (.c6 0 1 3 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 6 4 5))) (.d5 0 1 2 3 5)) (.c6 0 1 3 2 6 5))) (.d5 0 1 2 3 6)))) 
  (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 5 6 (.del2 0 3) (.br 4 6 (.del2 0 3) (.k3c4 1 2 3 0 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 5 4 2 3 7)) (.c7 0 6 4 2 1 3 7)))) (.br 5 6 (.br 0 5 (.br 4 5 
  (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) (.c6 0 5 2 1 3 7)) (.c6 0 1 3 2 5 6)))) 
  (.br 0 6 (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 4 5 
  (.del2 0 2) (.k3c4 0 1 3 2 5 4 6)) (.c7 0 4 6 2 1 3 7))) (.k3c4 2 5 6 0 1 3 7))) (.br 5 6 (.br 2 5 
  (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 5 4 6 2 3 7))) (.c6 0 5 2 1 3 7)) (.c7 0 5 6 2 1 3 7))) 
  (.c6 0 6 2 1 3 7))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.br 0 4 (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.br 5 6 
  (.del2 2 3) (.br 4 6 (.del2 2 3) (.k3c4 0 1 3 2 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 5 4)) 
  (.c6 0 3 7 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 5 (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 3 7 2 6 4 5))) 
  (.c6 0 1 3 7 2 5)) (.c6 0 3 7 2 6 5)))) (.br 2 6 (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) 
  (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 4 5 (.del2 0 2) (.k3c4 2 3 7 0 5 4 6)) (.c6 0 3 7 2 4 6))) 
  (.k3c4 0 5 6 1 2 7 3))) (.br 5 6 (.br 0 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) 
  (.c6 0 1 3 7 2 5)) (.c6 0 1 3 2 5 6))) (.c6 0 1 3 7 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) 
  (.br 2 7 (.br 0 7 (.br 0 2 (.br 2 6 (.compl10 0 2 7 6 1 3 4 5) (.br 0 6 (.compl10 2 0 7 6 1 3 4 5) 
  (.c6 0 1 7 3 2 6))) (.br 1 3 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 5 6 (.br 2 4 (.br 0 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 1) (.k3c4 0 4 6 1 2 3 7))) 
  (.br 4 6 (.del2 0 2) (.c7 0 1 7 3 2 4 6))) (.k3c4 0 5 6 1 2 3 7))) (.br 5 6 (.br 0 5 (.br 2 4 
  (.br 0 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 2) (.k3c4 0 4 6 1 2 3 7))) (.br 4 6 (.del2 0 2) 
  (.c7 0 1 7 3 2 4 6))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 5 6)))) (.br 0 6 (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 5 6 (.br 0 4 (.br 2 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 2) (.k3c4 2 4 6 0 1 7 3))) 
  (.br 4 6 (.del2 0 2) (.c7 0 1 7 3 2 6 4))) (.k3c4 2 5 6 0 1 7 3))) (.br 5 6 (.br 2 5 (.br 2 4 
  (.br 0 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 2) (.c7 0 1 7 3 2 6 4))) (.br 4 6 (.del2 0 2) 
  (.k3c4 2 4 6 0 1 7 3))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 6 5))) (.c6 0 1 7 3 2 6))) (.d5 0 1 2 3 7))) 
  (.br 1 3 (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 0 4 6 1 2 3 7)) 
  (.c7 0 1 7 3 2 4 6))) (.k3c4 0 5 6 1 2 3 7))) (.br 5 6 (.br 0 5 (.br 4 6 (.del2 0 2) (.br 4 5 
  (.del2 0 2) (.c7 0 6 4 5 2 3 7))) (.c6 0 1 7 3 2 5)) (.c6 0 6 5 2 3 7)))) (.br 0 6 (.br 0 5 (.br 2 5 
  (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 4 5 (.del2 0 2) (.k3c4 0 1 7 2 5 4 6)) 
  (.c7 0 1 7 3 2 6 4))) (.k3c4 2 5 6 0 1 7 3))) (.br 5 6 (.br 2 5 (.br 4 6 (.del2 0 2) (.br 4 5 
  (.del2 0 2) (.c7 0 5 4 6 2 1 7))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 6 5))) (.c6 0 1 7 3 2 6))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) 
  (.k3c4 2 4 6 0 1 7 3)) (.c7 0 1 7 3 2 6 4))) (.k3c4 2 5 6 0 1 7 3))) (.br 5 6 (.br 2 5 (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 7 2 6 4 5))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 6 5)))) 
  (.br 2 6 (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 4 5 
  (.del2 0 2) (.k3c4 2 3 7 0 5 4 6)) (.c6 0 3 7 2 4 6))) (.k3c4 0 5 6 1 2 3 7))) (.br 5 6 (.br 0 5 
  (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 3 7 2 5 4 6))) (.c6 0 1 7 3 2 5)) (.c6 0 1 7 2 5 6))) 
  (.c6 0 1 7 3 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 6 
  (.br 4 5 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 1 7 (.br 1 3 (.del2 0 2) (.br 0 2 (.br 5 6 
  (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 3) (.c6 0 1 3 2 5 6))) 
  (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 1 3 7)) (.c7 0 5 6 2 1 3 7)))) (.d5 0 1 2 3 7))) 
  (.br 1 3 (.br 0 2 (.br 5 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 7) 
  (.c6 0 6 5 2 3 7))) (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 1 7 3)) (.c7 0 1 7 3 2 6 5)))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.del2 0 2) (.br 0 7 (.br 0 2 (.br 5 6 (.del2 0 2) 
  (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) (.br 0 5 (.del2 2 3) (.c6 0 3 7 2 6 5))) (.br 2 5 
  (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.k3c4 0 5 6 1 2 7 3)) (.c6 0 1 3 2 5 6)))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 5 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 2 5 (.del2 0 7) (.c6 0 1 7 2 5 6))) (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.k3c4 2 5 6 0 1 7 3)) 
  (.c7 0 1 7 3 2 6 5)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 5 (.br 0 5 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 7 (.br 1 3 
  (.compl10 3 1 6 7 0 2 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 6 7 0 2 4 5) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c7 0 1 2 3 7 4 5)) (.c7 0 1 2 5 4 7 3))) 
  (.br 2 6 (.br 0 6 (.br 5 6 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 1 3 (.br 1 7 (.compl10 3 1 5 7 0 2 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 3 (.br 1 7 
  (.compl10 3 1 5 7 0 2 4 6) (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 5 (.br 0 5 
  (.br 4 5 (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 7 
  (.br 1 3 (.compl10 3 1 5 7 0 2 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 5 7 0 2 4 6) 
  (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 7 4 6 5)) 
  (.c6 2 3 7 4 6 5))) (.c7 0 1 2 3 7 4 6)) (.c7 0 1 2 6 4 7 3))) (.c6 0 1 2 3 7 4)) (.c6 0 1 2 4 7 3))) 
  (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 4 7 (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 1 7 
  (.br 1 3 (.del2 0 2) (.br 0 2 (.br 4 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 2 4 (.del2 0 3) (.c7 0 6 4 2 1 3 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 6 0 1 3 7)) 
  (.c7 0 4 6 2 1 3 7)))) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 2 (.br 4 6 (.del2 0 2) (.br 2 6 (.br 0 6 
  (.compl10 0 2 6 7 1 3 4 5) (.br 2 4 (.del2 0 7) (.c7 0 1 7 3 2 4 6))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.k3c4 2 4 6 0 1 7 3)) (.c7 0 1 7 3 2 6 4)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 
  (.del2 0 2) (.br 0 7 (.br 0 2 (.br 4 6 (.del2 0 2) (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 4 (.del2 2 3) (.c6 0 3 7 2 6 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 6 1 2 7 3)) 
  (.c6 0 3 7 2 4 6)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 4 6 (.del2 0 2) 
  (.br 2 6 (.br 0 6 (.compl10 2 0 6 7 1 3 4 5) (.br 2 4 (.del2 0 7) (.c6 0 3 7 2 4 6))) (.br 0 4 
  (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 2 4 6 0 1 7 3)) (.c7 0 1 7 3 2 6 4)))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.br 1 7 (.br 2 6 (.del2 0 3) (.br 0 6 (.del2 1 7) (.c6 0 6 2 1 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.br 1 7 (.br 0 6 (.del2 1 7) (.br 2 6 (.del2 0 7) 
  (.c6 0 1 3 7 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 6 (.br 0 6 (.br 0 2 
  (.del2 1 7) (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)))) (.c7 0 1 2 3 7 4 6)) (.c7 0 1 2 6 4 7 3))) (.c6 0 1 2 3 7 4)) (.c6 0 1 2 4 7 3))) 
  (.br 2 6 (.br 0 6 (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 1 3 (.br 1 7 (.br 4 7 (.compl10 3 1 4 7 0 2 5 6) (.br 4 6 (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3)) 
  (.k3c4 0 1 2 4 6 5 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 4 6 (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 1 3 (.br 1 7 (.br 4 7 (.del2 0 2) (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 1 3 (.br 1 7 (.br 4 7 (.del2 0 2) (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 4 (.br 2 4 (.br 4 7 (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) 
  (.br 0 7 (.br 0 2 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c4c4 4 6 5 7)) (.c6 2 3 7 5 6 4)) 
  (.c6 0 3 7 5 6 4)))) (.c7 0 1 2 3 7 5 6)) (.c7 0 1 2 6 5 7 3))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 4 6 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.br 1 3 (.br 1 7 
  (.compl10 3 1 6 7 0 2 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 3 (.br 1 7 (.compl10 3 1 6 7 0 2 4 5) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 
  (.compl10 2 0 4 7 1 3 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 6 (.br 0 6 (.br 5 6 (.br 2 7 
  (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) (.br 0 7 (.br 0 2 
  (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.compl10 2 0 6 7 1 3 4 5) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 7 5 4 6)) (.c6 2 3 7 5 4 6))) 
  (.k3c4 4 5 7 0 1 2 3)) (.c7 0 1 2 3 7 5 4)) (.c7 0 1 2 4 5 7 3))) (.c6 0 1 2 3 7 5)) (.c6 0 1 2 5 7 3))) 
  (.br 2 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 5 7 (.br 4 7 (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 1 7 (.br 1 3 (.del2 0 2) (.br 0 2 (.br 4 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.del2 0 3) (.c6 0 5 4 2 3 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 5 0 1 3 7)) 
  (.c6 0 1 3 2 5 4)))) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 2 (.br 4 5 (.del2 0 2) (.br 2 5 (.br 0 5 
  (.compl10 0 2 5 7 1 3 4 6) (.br 2 4 (.del2 0 7) (.c6 0 5 4 2 1 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.k3c4 2 4 5 0 1 7 3)) (.c7 0 1 7 3 2 5 4)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 
  (.del2 0 2) (.br 0 7 (.br 0 2 (.br 4 5 (.del2 0 2) (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) 
  (.br 0 4 (.del2 2 3) (.c6 0 1 3 2 5 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 5 1 2 7 3)) 
  (.c7 0 1 3 7 2 4 5)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 4 5 
  (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.br 2 4 (.del2 0 7) (.c7 0 1 7 3 2 4 5))) 
  (.br 0 4 (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 2 4 5 0 1 7 3)) (.c7 0 1 7 3 2 5 4)))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 5 (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 (.br 1 7 (.br 2 5 (.del2 0 3) (.br 0 5 (.del2 1 7) (.c6 0 5 2 1 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.br 1 7 (.br 0 5 (.del2 1 7) (.br 2 5 (.del2 0 7) 
  (.c6 0 1 3 7 2 5))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 5 (.br 0 5 (.br 0 2 
  (.del2 1 7) (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)))) (.c7 0 1 2 3 7 4 5)) (.c7 0 1 2 5 4 7 3))) (.c6 0 1 2 3 7 4)) (.c6 0 1 2 4 7 3))) 
  (.br 2 5 (.br 0 5 (.br 4 5 (.br 1 3 (.del2 0 7) (.br 2 4 (.del2 0 7) (.br 4 7 (.br 0 4 (.del2 2 7) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.c6 0 4 2 1 3 7)) (.c6 0 1 3 7 2 4))) (.c6 0 1 2 4 7 3)))) 
  (.br 2 4 (.br 0 4 (.br 4 7 (.br 0 2 (.del2 1 7) (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 7 0 1 2 3)) (.c7 0 1 2 3 7 5 4)) (.c7 0 1 2 4 5 7 3))) 
  (.c6 0 1 2 3 7 5)) (.c6 0 1 2 5 7 3))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.br 1 3 (.br 1 7 (.br 5 7 (.compl10 3 1 5 7 0 2 4 6) (.br 4 5 
  (.br 2 5 (.del2 0 7) (.c6 0 1 2 5 7 3)) (.c4c4 4 5 7 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) 
  (.br 4 5 (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) (.br 1 3 (.br 1 7 (.br 5 7 (.del2 0 2) (.br 2 5 
  (.del2 0 7) (.c6 0 1 2 5 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 1 7 (.br 5 7 
  (.del2 0 2) (.br 2 5 (.del2 0 7) (.c6 0 1 2 5 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 5 
  (.br 2 5 (.br 5 7 (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c4c4 4 5 7 6)) (.c6 2 3 7 6 4 5)) (.c7 0 3 2 7 6 4 5)))) (.k3c4 4 6 7 0 1 2 3)) 
  (.c7 0 1 2 3 7 6 4)) (.c7 0 1 2 4 6 7 3))) (.br 2 5 (.br 0 5 (.br 5 7 (.br 4 5 (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 3 (.br 1 7 (.br 4 7 (.compl10 3 1 4 7 0 2 5 6) 
  (.br 4 6 (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3)) (.k3c4 4 6 7 0 1 2 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) 
  (.br 4 6 (.br 0 2 (.br 0 7 (.compl10 2 0 5 7 1 3 4 6) (.br 1 3 (.br 1 7 (.br 4 7 (.del2 0 2) (.br 2 4 
  (.del2 0 7) (.c6 0 1 2 4 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 1 7 (.br 4 7 
  (.del2 0 2) (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 4 
  (.br 2 4 (.br 4 7 (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) (.br 0 7 (.br 0 2 (.del2 3 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.k3c4 4 6 7 0 1 2 3)) (.c7 0 1 2 4 6 7 3)) (.c6 0 1 2 7 6 4)))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 4 6 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 7 (.br 1 3 
  (.compl10 3 1 4 7 0 2 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) 
  (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 6 0 1 2 3)) (.c4c4 4 5 6 7)) 
  (.c6 0 3 7 6 5 4)) (.c6 2 3 7 6 5 4))) (.k3c4 5 6 7 0 1 2 3)) (.c7 0 1 2 3 7 6 5)) (.c7 0 1 2 5 6 7 3))) 
  (.c6 0 1 2 3 7 6)) (.c6 0 1 2 6 7 3))))

def treeB : DTree := (.br 6 7 (.br 5 7 (.br 4 7 (.br 3 7 (.br 3 6 (.br 3 5 (.br 3 4 (.br 2 7 (.br 2 6 (.br 2 5 (.br 2 4 
  (.br 5 6 (.del2 0 1) (.br 4 6 (.del2 0 1) (.br 4 5 (.del2 0 1) (.k3c4 4 5 6 0 1 2 3)))) (.br 1 4 
  (.br 4 6 (.br 4 5 (.del2 0 1) (.br 1 5 (.br 0 5 (.br 5 6 (.del2 0 1) (.br 0 6 (.br 1 6 (.br 0 2 
  (.compl10 0 2 5 7 1 3 4 6) (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.c7 0 1 6 5 4 2 3)) (.c6 0 1 2 4 5 6))) 
  (.c6 0 5 4 2 1 7)) (.c6 0 1 5 4 2 3))) (.br 1 6 (.br 0 6 (.br 0 5 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.d5 0 1 2 3 7))) (.br 5 6 (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7)) 
  (.c6 0 1 2 4 6 5))) (.c6 0 6 4 2 1 7)) (.c6 0 1 6 4 2 3))) (.c6 0 3 2 4 1 7))) (.br 1 5 (.br 4 5 
  (.br 5 6 (.br 2 4 (.del2 0 1) (.br 1 4 (.br 4 6 (.del2 0 1) (.br 1 6 (.del2 0 2) (.c6 0 1 6 4 2 3))) 
  (.c6 0 3 2 4 1 7))) (.br 1 6 (.br 0 6 (.br 4 6 (.br 1 3 (.del2 0 2) (.br 0 2 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7))) (.br 0 4 (.br 1 4 (.br 2 4 (.br 0 2 
  (.compl10 0 2 6 7 1 3 4 5) (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 0 1 7 2 4 6 5)) (.c7 0 1 4 6 5 2 3)) 
  (.c6 0 1 2 5 6 4))) (.c6 0 6 5 2 1 7)) (.c6 0 1 6 5 2 3))) (.br 1 4 (.br 0 4 (.br 4 6 (.br 5 6 
  (.br 1 3 (.del2 0 2) (.br 2 4 (.del2 0 1) (.k3c4 2 4 5 0 3 1 7))) (.br 1 6 (.br 0 6 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.c6 0 6 5 2 1 7)) (.c6 0 1 6 5 2 3))) (.br 0 6 (.br 1 6 
  (.br 5 6 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) 
  (.c7 0 1 6 4 5 2 3)) (.c7 0 6 4 5 2 1 7))) (.c6 0 4 5 2 1 7)) (.c6 0 1 4 5 2 3))) (.c6 0 3 2 5 1 7))) 
  (.br 1 6 (.br 5 6 (.br 4 6 (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 4 5 (.del2 0 1) (.br 2 4 
  (.del2 0 1) (.c6 0 1 5 4 2 3))) (.c6 0 3 2 5 1 7))) (.br 0 6 (.br 0 2 (.br 2 5 (.br 2 4 (.del2 0 1) 
  (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7))) (.c6 0 3 2 4 1 7))) 
  (.br 0 5 (.br 1 5 (.br 4 5 (.del2 0 2) (.br 0 4 (.del2 1 2) (.c6 0 1 3 2 5 4))) (.c6 0 3 2 5 1 7)) 
  (.c6 0 5 2 3 1 7))) (.d5 0 1 2 3 7)) (.c6 0 6 2 3 1 7))) (.br 1 4 (.br 0 4 (.br 4 5 (.br 1 3 (.del2 0 2) 
  (.br 0 6 (.br 2 4 (.br 0 2 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) 
  (.k3c4 2 4 6 0 3 1 7)) (.c6 0 6 2 3 1 7))) (.br 0 5 (.br 1 5 (.br 2 5 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 0 1 7 2 5 4 6)) (.c7 0 1 5 4 6 2 3)) (.c7 0 5 4 6 2 1 7))) 
  (.c6 0 4 6 2 1 7)) (.c7 0 3 2 6 4 1 7))) (.br 1 5 (.br 0 5 (.br 4 5 (.br 4 6 (.br 1 3 (.del2 0 2) 
  (.br 0 6 (.br 2 5 (.br 0 2 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7)) 
  (.k3c4 2 5 6 0 3 1 7)) (.c6 0 6 2 3 1 7))) (.br 1 4 (.br 0 4 (.br 1 3 (.del2 0 2) (.br 0 6 (.br 2 5 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.k3c4 2 5 6 0 3 1 7)) (.c6 0 6 2 3 1 7))) 
  (.c6 0 4 6 2 1 7)) (.c7 0 3 2 6 4 1 7))) (.br 0 4 (.br 1 4 (.br 2 4 (.br 4 6 (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) 
  (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.k3c4 0 1 7 2 4 5 6)) (.c7 0 1 4 5 6 2 3)) 
  (.c7 0 4 5 6 2 1 7))) (.c6 0 5 6 2 1 7)) (.c7 0 3 2 6 5 1 7))) (.c6 0 3 2 6 1 7))) (.br 1 3 (.br 0 2 
  (.br 1 6 (.br 1 5 (.br 1 4 (.br 5 6 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.k3c4 4 5 6 0 1 2 3)))) 
  (.br 2 4 (.br 0 4 (.br 4 6 (.br 4 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 6 7 0 2 4 5) (.c7 0 3 2 7 1 4 5)) 
  (.c6 0 1 4 5 2 3))) (.br 2 6 (.br 0 6 (.compl10 1 3 5 7 0 2 4 6) (.c6 0 3 2 1 4 6)) (.c7 0 3 2 6 4 1 7))) 
  (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 6 (.br 0 6 
  (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.c6 0 3 2 1 5 6)) (.c7 0 3 2 6 5 1 7))) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) 
  (.c7 0 3 2 7 1 5 4)) (.c6 0 1 5 4 2 7))) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 6 (.br 0 6 
  (.br 5 6 (.br 4 6 (.br 1 5 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.br 2 5 (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 4 5 (.del2 0 1) 
  (.k3c4 1 4 5 0 3 2 7))) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 4 (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 2 5 (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.k3c4 1 4 6 0 3 2 7)) (.c6 0 3 2 7 1 5)) 
  (.c6 0 3 2 5 1 7))) (.c6 0 4 6 1 2 7)) (.c6 0 1 6 4 2 3))) (.br 2 5 (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 4 6 (.br 2 4 (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.k3c4 1 5 6 0 3 2 7)) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7)) (.k3c4 1 4 6 0 3 2 7))) (.c6 0 3 2 1 6 5)) (.c6 0 1 6 5 2 3))) (.c6 0 3 2 7 1 6)) 
  (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 4 5 (.br 2 7 
  (.br 0 2 (.br 1 6 (.br 1 5 (.compl10 0 2 4 7 1 3 5 6) (.br 2 5 (.br 5 6 (.del2 0 1) (.br 2 6 (.del2 0 1) 
  (.c7 0 3 2 6 5 1 7))) (.c6 0 3 2 5 1 7))) (.br 2 6 (.br 2 5 (.del2 0 1) (.br 5 6 (.del2 0 1) (.c6 0 1 6 5 2 3))) 
  (.c6 0 3 2 6 1 7))) (.br 1 4 (.br 1 3 (.br 1 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 6 7 0 2 4 5) 
  (.br 5 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 5 1 7)))) (.c6 0 3 2 5 1 7))) (.br 2 6 
  (.br 5 6 (.del2 0 1) (.br 2 5 (.del2 0 1) (.c6 0 2 5 6 1 7))) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) 
  (.c6 0 2 3 4 1 7))) (.br 0 2 (.br 1 4 (.br 1 3 (.br 1 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 
  (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 6 (.br 0 6 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 5 6 (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7)) (.k3c4 1 5 6 0 3 2 7))) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7))) 
  (.d5 0 1 2 3 7)) (.c6 0 1 4 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 1 5 (.br 5 6 (.br 2 7 
  (.br 2 6 (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) 
  (.d5 0 1 2 3 7))) (.c6 0 3 2 6 1 7))) (.br 0 2 (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 2 6 
  (.br 0 6 (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 1 6 (.br 0 6 (.br 2 6 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c7 0 1 2 6 5 4 3)) (.c7 0 1 2 3 4 5 6)) (.c6 0 1 6 5 4 3))) (.c6 0 3 4 5 1 7)) 
  (.c7 0 5 4 3 2 1 7)) (.k3c4 0 1 7 2 3 4 5))) (.br 2 6 (.br 0 6 (.br 1 6 (.br 4 5 (.br 5 6 (.br 2 7 
  (.br 2 5 (.del2 0 1) (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) 
  (.d5 0 1 2 3 7))) (.c6 0 3 2 5 1 7))) (.br 0 2 (.br 1 3 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 2 5 
  (.br 0 5 (.del2 1 3) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 1 5 (.br 0 5 (.br 2 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c7 0 1 2 5 6 4 3)) (.c7 0 1 2 3 4 6 5)) (.c6 0 1 5 6 4 3))) (.br 2 5 (.br 0 5 
  (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 5 6 (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.k3c4 4 5 6 0 3 1 7))) (.c6 0 3 4 5 1 7)) (.c7 0 5 4 3 2 1 7)) (.k3c4 0 1 7 2 3 4 5))) 
  (.c6 0 3 4 6 1 7)) (.c7 0 6 4 3 2 1 7)) (.c6 0 1 2 6 4 3))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) 
  (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 2 7 (.br 3 4 (.br 0 2 (.br 1 6 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.br 4 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 4 1 7))) (.c6 0 3 2 4 1 7))) (.br 2 6 
  (.br 2 4 (.del2 0 1) (.br 4 6 (.del2 0 1) (.c6 0 1 6 4 2 3))) (.c6 0 3 2 6 1 7))) (.br 1 5 (.br 1 3 
  (.br 1 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.br 4 6 (.del2 0 1) 
  (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 4 1 7)))) (.c6 0 3 2 4 1 7))) (.br 2 6 (.br 4 6 (.del2 0 1) 
  (.br 2 4 (.del2 0 1) (.c6 0 2 4 6 1 7))) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 5 1 7))) 
  (.br 2 4 (.br 0 4 (.br 4 6 (.br 2 6 (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 6 
  (.del2 1 3) (.c6 0 6 2 3 1 7))) (.c6 0 3 2 6 1 7))) (.br 2 6 (.br 0 6 (.del2 1 3) (.c7 0 6 4 3 2 1 7)) 
  (.c6 0 1 2 6 4 3))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 1 5 (.br 1 3 (.br 3 4 
  (.br 1 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.br 2 6 (.br 0 6 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 4 6 (.br 2 4 (.del2 0 1) 
  (.c6 0 3 2 4 1 7)) (.k3c4 1 4 6 0 3 2 7))) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7))) (.br 2 4 (.br 0 4 
  (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 4 6 (.br 2 6 (.del2 1 3) (.c6 0 3 2 6 1 7)) (.c6 1 6 4 3 2 7))) 
  (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 6 
  (.br 0 6 (.br 1 6 (.br 4 6 (.br 2 7 (.br 2 4 (.br 0 2 (.del2 1 3) (.br 1 3 (.br 0 4 (.del2 1 3) 
  (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7))) (.d5 0 1 2 3 7))) (.br 3 4 (.br 1 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 
  (.br 1 5 (.br 1 3 (.br 3 4 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) 
  (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 1 4 (.br 0 4 (.br 2 4 (.br 3 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 0 1 7 3 4 6 5)) (.c7 0 1 2 4 6 5 3)) 
  (.c7 0 1 2 3 5 6 4)) (.c7 0 3 5 6 4 1 7))) (.c6 0 3 5 6 1 7)) (.c7 0 6 5 3 2 1 7)) (.c6 0 1 2 6 5 3))) 
  (.br 2 4 (.br 0 4 (.br 1 4 (.br 5 6 (.br 4 6 (.br 2 7 (.br 0 2 (.br 2 6 (.del2 1 3) (.br 1 6 (.br 3 4 
  (.compl10 0 2 5 7 1 3 4 6) (.br 0 6 (.del2 1 3) (.k3c4 3 4 5 0 1 2 6))) (.c6 0 3 2 6 1 7))) (.br 1 5 
  (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 3 4 (.br 2 6 (.del2 0 1) (.c6 0 3 2 6 1 7)) 
  (.k3c4 3 4 5 0 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 5 1 7))) (.br 0 2 (.br 1 5 (.br 1 3 (.br 1 6 
  (.compl10 1 3 6 7 0 2 4 5) (.br 3 4 (.br 2 6 (.br 0 6 (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7)) 
  (.k3c4 3 4 5 0 1 2 7))) (.d5 0 1 2 3 7)) (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 1 6 (.br 0 6 
  (.br 2 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c7 0 1 2 6 4 5 3)) (.c7 0 1 2 3 5 4 6)) (.c6 0 1 6 4 5 3))) (.br 2 6 (.br 0 6 (.br 1 6 (.br 4 6 
  (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 5 6 1 7)) (.c7 0 6 5 3 2 1 7)) (.c6 0 1 2 6 5 3))) (.c6 0 3 5 4 1 7)) 
  (.c6 0 1 2 3 5 4)) (.c6 0 1 2 4 5 3))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.br 2 6 (.br 0 6 
  (.br 5 6 (.br 4 6 (.br 2 7 (.br 2 5 (.br 2 4 (.br 0 2 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 4 5 (.del2 0 1) 
  (.br 3 4 (.del2 0 1) (.c7 0 5 4 3 2 1 7))) (.c6 0 5 3 2 1 7))) (.br 1 6 (.br 1 3 (.br 3 5 (.br 3 4 
  (.del2 0 1) (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 4 5 (.del2 0 1) (.c6 0 1 5 4 3 2))) 
  (.c6 0 4 3 2 1 7))) (.br 1 5 (.br 0 5 (.br 4 5 (.del2 0 3) (.br 1 4 (.del2 0 3) (.c6 0 3 5 4 1 7))) 
  (.c6 0 5 3 2 1 7)) (.c6 0 2 3 5 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) (.br 3 4 (.br 1 4 
  (.br 4 5 (.br 3 5 (.del2 0 1) (.br 0 5 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 4 (.del2 1 3) 
  (.c6 0 4 2 3 1 7))) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) (.c6 0 5 4 2 1 7)) (.c6 0 1 5 4 2 3)) (.c6 0 1 2 4 5 3))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 3 5 (.br 1 5 (.br 4 5 (.br 1 6 (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 0 5 (.del2 1 3) (.c6 0 5 2 3 1 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 5 (.br 0 2 
  (.br 2 4 (.del2 1 3) (.br 0 4 (.del2 1 3) (.c6 0 1 6 3 2 4))) (.c6 0 2 3 6 1 7)) (.c6 0 1 6 3 2 5))) 
  (.br 3 4 (.br 1 4 (.br 0 4 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.br 1 3 (.br 1 6 (.del2 0 2) (.c6 0 2 3 6 1 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 4 5 2 1 7)) (.c6 0 1 4 5 2 3)) (.k3c4 0 1 7 2 3 4 5))) (.c6 0 3 2 5 1 7)) 
  (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 5 (.br 3 4 (.br 1 5 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 5 (.br 0 5 
  (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 4 5 (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7)) (.k3c4 1 4 5 0 3 2 7))) 
  (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 4 (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 4 5 
  (.br 2 5 (.del2 1 3) (.c6 0 3 2 5 1 7)) (.c6 1 5 4 3 2 7))) (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) 
  (.br 2 5 (.br 0 5 (.br 1 5 (.br 4 5 (.br 2 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) 
  (.c6 0 3 4 2 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 4 5 3 2 7)) (.c6 0 1 2 4 5 3))) (.c6 0 1 5 3 2 7)) 
  (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 
  (.br 0 4 (.br 1 4 (.br 4 5 (.br 2 7 (.br 0 2 (.br 2 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.br 3 4 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 0 5 (.del2 1 3) (.k3c4 3 4 6 0 1 2 5))) (.c6 0 3 2 5 1 7)) (.c6 0 3 5 2 1 7))) (.br 1 6 (.br 1 3 
  (.br 3 4 (.br 3 5 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 
  (.del2 1 3) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.k3c4 3 4 6 0 2 1 7)) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 4 (.br 3 5 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.del2 1 3) 
  (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 (.del2 1 3) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) 
  (.k3c4 3 4 6 0 1 2 7)) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 1 5 (.br 0 5 
  (.br 2 5 (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.k3c4 0 1 7 3 5 4 6)) (.c7 0 1 2 5 4 6 3)) (.c7 0 1 2 3 6 4 5)) (.c7 0 3 6 4 5 1 7))) 
  (.c6 0 3 6 4 1 7)) (.c6 0 1 2 3 6 4)) (.c6 0 1 2 4 6 3))) (.br 2 5 (.br 0 5 (.br 1 5 (.br 4 5 
  (.br 4 6 (.br 2 7 (.br 0 2 (.br 2 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.br 3 5 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 0 4 (.del2 1 3) (.k3c4 3 5 6 0 1 2 4))) (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 1 6 (.br 1 3 
  (.br 3 5 (.br 3 4 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 
  (.del2 1 3) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.k3c4 3 5 6 0 2 1 7)) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 5 (.br 3 4 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.del2 1 3) 
  (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) 
  (.k3c4 3 5 6 0 1 2 7)) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 
  (.br 1 4 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.d5 0 1 2 3 7)) 
  (.k3c4 3 5 6 0 1 2 7))) (.br 2 7 (.br 1 6 (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.d5 0 1 2 3 7)) 
  (.k3c4 3 5 6 0 2 1 7)) (.c6 0 2 3 6 1 7)) (.d5 0 1 2 3 7))) (.c6 0 3 6 4 1 7)) (.c6 0 1 2 3 6 4)) 
  (.c6 0 1 2 4 6 3))) (.br 1 4 (.br 0 4 (.br 2 4 (.br 3 4 (.br 4 6 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.k3c4 0 1 7 3 4 5 6)) 
  (.c7 0 1 2 4 5 6 3)) (.c7 0 1 2 3 6 5 4)) (.c7 0 3 6 5 4 1 7))) (.c6 0 3 6 5 1 7)) (.c7 0 5 6 3 2 1 7)) 
  (.k3c4 0 1 7 2 3 6 5))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 6 
  (.br 2 5 (.br 2 4 (.br 0 6 (.br 0 5 (.br 0 4 (.br 5 6 (.del2 1 3) (.br 4 6 (.del2 1 3) (.br 4 5 
  (.del2 1 3) (.k3c4 4 5 6 0 1 2 3)))) (.br 3 4 (.br 1 4 (.br 4 6 (.br 4 5 (.del2 1 3) (.br 3 5 
  (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 3 7 1 5 4)) (.c6 0 1 7 3 5 4))) (.br 3 6 (.br 1 6 (.compl10 0 2 5 7 1 3 4 6) 
  (.c7 0 4 6 1 2 3 7)) (.c6 0 1 2 3 6 4))) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 
  (.br 4 5 (.br 5 6 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.c7 0 5 6 1 2 3 7)) (.c6 0 1 7 3 6 5))) (.br 3 4 (.br 1 4 
  (.compl10 0 2 6 7 1 3 4 5) (.c6 0 3 7 1 4 5)) (.c7 0 5 4 3 2 1 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) 
  (.br 3 6 (.br 1 6 (.br 5 6 (.br 4 6 (.br 0 5 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 5 
  (.del2 0 1) (.k3c4 0 4 5 1 2 3 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 4 (.br 1 4 (.br 0 5 
  (.compl10 0 2 5 7 1 3 4 6) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 0 4 6 1 2 3 7)) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.c6 0 3 2 1 4 6)) (.c7 0 6 4 3 2 1 7))) (.br 3 5 (.br 1 5 
  (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 6 (.br 3 4 (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.k3c4 0 5 6 1 2 3 7)) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 6 1 2 3 7))) (.c7 0 6 5 1 2 3 7)) 
  (.c7 0 6 5 3 2 1 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) (.br 3 4 (.br 1 4 (.br 0 4 (.br 4 6 
  (.br 4 5 (.br 0 6 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 5 1 2 3 7)) 
  (.c6 0 5 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 (.br 3 5 (.del2 0 1) 
  (.c6 0 5 3 2 1 7)) (.k3c4 0 5 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) (.br 3 5 (.br 1 5 
  (.br 0 5 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.br 3 6 (.br 1 6 (.del2 0 2) (.c6 0 6 1 2 3 7)) 
  (.c6 0 6 3 2 1 7)) (.c6 0 1 2 4 5 6))) (.c6 0 5 4 2 1 7)) (.c6 0 1 5 4 2 3)) (.c6 0 1 2 4 5 3))) 
  (.br 3 6 (.br 1 6 (.br 0 6 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.br 5 6 (.br 3 5 (.br 1 5 
  (.del2 0 2) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7)) (.c7 0 5 6 4 2 3 7)) (.c6 0 5 4 2 1 7))) (.c7 0 1 7 3 2 4 6)) 
  (.k3c4 0 3 7 1 2 4 6)) (.c6 1 2 4 6 3 7))) (.c6 0 1 7 3 2 4)) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) 
  (.br 3 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 2 4 (.br 0 6 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 
  (.compl10 0 2 6 7 1 3 4 5) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.br 4 6 (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 4 6 (.br 3 6 (.del2 0 2) (.c6 0 6 3 2 1 7)) 
  (.c7 0 1 7 3 2 4 6))) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 4 6 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.k3c4 0 3 7 2 4 6 5)) (.c6 0 1 2 5 6 4))) (.c6 0 6 5 2 3 7)) (.c6 0 1 6 5 2 3)) (.k3c4 0 1 7 2 3 6 5))) 
  (.br 3 4 (.br 1 4 (.br 0 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.br 4 6 (.br 2 4 (.br 3 6 
  (.br 1 6 (.del2 0 2) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7)) (.k3c4 2 4 5 0 1 7 3)) (.c7 0 6 4 5 2 3 7)) 
  (.c6 0 6 5 2 3 7))) (.c7 0 1 7 3 2 5 4)) (.k3c4 0 3 7 1 2 5 4)) (.c6 1 2 5 4 3 7))) (.c6 0 1 7 3 2 5)) 
  (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 2 5 (.br 2 4 
  (.br 0 5 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 5 (.br 3 4 (.del2 0 1) 
  (.c6 0 4 3 2 1 7)) (.k3c4 0 4 5 1 2 3 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 4 (.br 1 4 
  (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.br 3 5 (.del2 0 2) (.c6 0 5 3 2 1 7)) (.c6 0 5 4 2 1 7))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 3 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 4 3 2 1 7)) (.c6 0 1 2 4 3 7))) (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.k3c4 0 3 7 1 2 5 4)) (.c6 1 2 5 4 3 7))) (.c6 0 1 7 3 2 5)) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) 
  (.br 3 4 (.br 1 4 (.br 0 4 (.br 2 4 (.br 4 5 (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.del2 0 2) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.del2 0 2) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) 
  (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 0 1 7 2 5 4 6)) (.c7 0 5 4 6 2 1 7))) (.k3c4 2 4 6 0 1 7 3)) 
  (.c7 0 1 7 3 2 6 4)) (.c6 1 4 6 2 3 7)) (.c7 0 1 2 6 4 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 2 5 
  (.br 4 6 (.br 4 5 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 0 4 
  (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 0 3 7 2 4 5 6)) (.c7 0 4 5 6 2 1 7))) (.br 3 4 (.br 1 4 
  (.compl10 0 2 5 7 1 3 4 6) (.c6 1 4 6 2 3 7)) (.c7 0 1 2 6 4 3 7))) (.k3c4 2 5 6 0 1 7 3)) (.c7 0 1 7 3 2 6 5)) 
  (.c6 1 5 6 2 3 7)) (.c6 0 1 2 6 5 3))) (.c6 0 1 7 3 2 6)) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 6 
  (.br 4 5 (.br 3 7 (.br 3 6 (.br 3 5 (.br 1 3 (.br 1 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 6 7 0 2 4 5) 
  (.br 2 7 (.br 5 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 5 1 7))) (.c6 0 3 2 7 1 5))) (.c6 0 3 2 5 1 7))) 
  (.br 2 6 (.br 5 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 
  (.br 2 7 (.del2 0 1) (.br 0 6 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.k3c4 1 5 6 0 3 2 7)) (.c6 0 3 2 7 1 6))) 
  (.c6 0 3 2 1 6 5)) (.c6 0 1 6 5 2 3))) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 2 6 (.br 2 5 
  (.del2 0 1) (.br 1 5 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.del2 0 1) (.c6 0 1 3 2 5 6))) 
  (.c6 0 3 2 5 1 7))) (.br 0 6 (.br 1 6 (.br 5 6 (.br 2 5 (.del2 0 1) (.br 1 5 (.del2 0 2) (.c6 0 3 2 5 1 7))) 
  (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 3 1 7)) (.c6 0 5 6 2 1 7))) (.c6 0 3 2 6 1 7)) 
  (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 5 6 (.br 2 7 (.br 2 6 
  (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 6 1 7))) (.br 0 2 (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 1 5 (.br 2 6 (.br 0 6 
  (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7)) (.c6 0 1 5 3 2 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 2 6 (.br 0 6 (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 3 5 6 1 7)) (.c7 0 6 5 3 2 1 7)) (.c6 0 1 2 6 5 3))) (.c6 0 5 3 2 1 7)) 
  (.c6 0 3 5 2 1 7))) (.br 2 6 (.br 0 6 (.br 5 6 (.br 2 7 (.br 2 5 (.br 0 2 (.del2 1 3) (.br 1 6 
  (.br 1 3 (.br 3 5 (.del2 0 1) (.br 1 5 (.del2 0 3) (.c6 0 2 3 5 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 3 5 (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 5 1 7)) (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 5 (.br 1 5 (.del2 0 2) 
  (.br 2 5 (.br 0 5 (.del2 1 3) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 (.del2 1 3) 
  (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 5 
  (.br 0 5 (.br 1 5 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 1 6 (.del2 3 7) (.c6 0 1 6 3 2 7))) (.br 2 7 
  (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.d5 0 1 2 3 7)) (.k3c4 3 5 6 0 2 1 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 3 6 5 1 7)) (.c7 0 5 6 3 2 1 7)) (.k3c4 0 1 7 2 3 6 5))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 6 (.br 2 5 (.br 0 6 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 
  (.br 3 5 (.del2 0 1) (.c6 0 5 3 2 1 7)) (.k3c4 0 5 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) 
  (.br 3 5 (.br 1 5 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.br 0 5 (.br 3 6 (.br 1 6 (.del2 0 2) 
  (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7)) (.c6 0 1 7 3 2 5)) (.c6 0 6 5 2 3 7))) (.c6 0 1 5 2 3 7)) 
  (.c6 0 1 2 5 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 5 6 (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 
  (.br 1 5 (.del2 0 2) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.del2 0 2) (.c6 0 1 5 2 3 7)) 
  (.c6 0 1 2 5 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.del2 2 7) (.c7 0 1 7 3 2 6 5)) (.c6 1 5 6 2 3 7)) 
  (.c6 0 1 2 6 5 3))) (.c6 0 1 7 3 2 6)) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 5 6 (.br 3 7 (.br 3 6 
  (.br 1 3 (.br 1 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.del2 0 1) 
  (.c6 0 3 2 7 1 6))) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 1 6 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 6 (.del2 0 1) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 (.br 0 6 
  (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 6 (.br 0 6 (.del2 1 3) 
  (.br 3 6 (.br 1 6 (.del2 0 7) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) (.br 3 6 (.br 1 6 (.compl10 0 2 5 7 1 3 4 6) 
  (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 6 
  (.br 2 6 (.br 1 6 (.br 0 6 (.br 3 7 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 1 7 4 5 6)) (.c6 0 1 6 5 4 7)) (.c7 0 3 2 6 5 4 7)) (.c6 0 3 6 5 4 7))) 
  (.c7 0 3 2 1 7 4 5)) (.c7 0 3 2 1 5 4 7)) (.c6 0 1 2 5 4 7)) (.c6 0 1 7 4 5 3))) (.br 3 6 (.br 2 6 
  (.br 1 6 (.br 0 6 (.br 4 5 (.br 5 6 (.br 3 7 (.br 3 5 (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 
  (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 5))) (.c6 0 3 2 5 1 7))) (.br 2 7 
  (.br 0 2 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 
  (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.del2 0 7) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) 
  (.br 3 5 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 3 7 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 
  (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 1 7 4 6 5)) (.c6 0 1 5 6 4 7)) 
  (.c6 1 2 5 6 4 7)) (.c6 0 3 5 6 4 7))) (.br 3 5 (.br 2 5 (.br 5 6 (.br 1 5 (.br 0 5 (.br 3 7 (.br 1 3 
  (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 2 (.del2 1 4) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 5)) (.c7 0 3 2 1 5 4 7)) 
  (.k3c4 4 5 6 0 1 2 3)) (.c6 0 1 2 5 4 7)) (.c6 0 1 7 4 5 3))) (.c7 0 3 2 1 7 4 6)) (.c7 0 3 2 1 6 4 7)) 
  (.c7 0 1 7 4 6 2 3)) (.c6 0 1 7 4 6 3))) (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) 
  (.c6 0 1 2 3 4 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 4 7 (.br 3 7 (.br 3 6 
  (.br 3 4 (.br 1 3 (.br 1 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 
  (.br 4 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 4 1 7))) (.c6 0 3 2 7 1 4))) (.c6 0 3 2 4 1 7))) 
  (.br 2 6 (.br 4 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 
  (.br 2 7 (.del2 0 1) (.br 0 6 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.k3c4 1 4 6 0 3 2 7)) (.c6 0 3 2 7 1 6))) 
  (.c6 0 3 2 1 6 4)) (.c6 0 1 6 4 2 3))) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 2 6 (.br 2 4 
  (.del2 0 1) (.br 1 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 4 6 (.del2 0 1) (.c6 0 1 3 2 4 6))) 
  (.c6 0 3 2 4 1 7))) (.br 0 6 (.br 1 6 (.br 4 6 (.br 2 4 (.del2 0 1) (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7))) 
  (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 6 0 3 1 7)) (.c6 0 4 6 2 1 7))) (.c6 0 3 2 6 1 7)) 
  (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 2 7 (.br 2 6 
  (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 6 1 7))) (.br 0 2 (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 1 4 (.br 2 6 (.br 0 6 
  (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7)) (.c6 0 1 4 3 2 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 2 6 (.br 0 6 (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 3 4 6 1 7)) (.c7 0 6 4 3 2 1 7)) (.c6 0 1 2 6 4 3))) (.c6 0 4 3 2 1 7)) 
  (.c6 0 3 4 2 1 7))) (.br 2 6 (.br 0 6 (.br 4 6 (.br 2 7 (.br 2 4 (.br 0 2 (.del2 1 3) (.br 1 6 
  (.br 1 3 (.br 3 4 (.del2 0 1) (.br 1 4 (.del2 0 3) (.c6 0 2 3 4 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 3 4 (.br 1 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) 
  (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 
  (.br 0 4 (.br 1 4 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 1 6 (.del2 3 7) (.c6 0 1 6 3 2 7))) (.br 2 7 
  (.br 3 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.d5 0 1 2 3 7)) (.k3c4 3 4 6 0 2 1 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 3 6 4 1 7)) (.c6 0 1 2 3 6 4)) (.c6 0 1 2 4 6 3))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 6 (.br 2 4 (.br 0 6 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 6 
  (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 4 6 (.br 0 4 (.br 3 6 (.br 1 6 (.del2 0 2) 
  (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7)) (.c6 0 1 7 3 2 4)) (.c7 0 1 7 3 2 4 6))) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 4 6 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 
  (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 4 (.br 1 4 (.br 0 4 (.del2 2 7) (.c7 0 1 7 3 2 6 4)) (.c6 1 4 6 2 3 7)) 
  (.c7 0 1 2 6 4 3 7))) (.c6 0 1 7 3 2 6)) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 6 (.br 3 7 (.br 3 6 
  (.br 1 3 (.br 1 6 (.del2 0 2) (.br 2 6 (.del2 0 7) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 2 6 
  (.del2 0 1) (.br 0 6 (.del2 1 7) (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 
  (.br 0 6 (.br 0 2 (.del2 1 7) (.br 1 6 (.del2 3 7) (.c6 0 2 3 6 1 7))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 6 (.br 0 6 (.del2 1 3) (.br 3 6 (.del2 0 7) (.c6 0 6 3 2 1 7))) 
  (.br 3 6 (.br 1 6 (.del2 0 7) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 3 6 (.br 2 6 (.br 1 6 (.br 0 6 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) 
  (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 6)) (.c7 0 3 2 1 6 4 7)) (.c7 0 1 7 4 6 2 3)) (.c6 0 1 7 4 6 3))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) (.br 3 6 (.br 2 6 
  (.br 1 6 (.br 0 6 (.br 4 6 (.br 4 7 (.br 3 7 (.br 3 4 (.br 1 3 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 
  (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 4))) (.c6 0 3 2 4 1 7))) (.br 2 7 
  (.br 0 2 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 7) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 1 3 (.del2 0 7) (.br 0 2 
  (.del2 1 7) (.d5 0 1 2 3 7))) (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) 
  (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 7 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 
  (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c4c4 4 6 5 7)) (.c6 0 1 7 5 6 4)) (.c6 0 1 4 6 5 7)) (.c6 1 2 4 6 5 7)) 
  (.c7 1 2 3 4 6 5 7))) (.c7 0 3 2 1 7 5 6)) (.c7 0 3 2 1 6 5 7)) (.c6 0 1 2 6 5 7)) (.c6 0 1 7 5 6 3))) 
  (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 7 (.br 5 6 (.br 4 6 (.br 3 7 (.br 3 6 (.br 1 3 (.br 1 6 
  (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 6))) 
  (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 1 6 (.compl10 0 2 4 7 1 3 5 6) (.br 2 6 (.del2 0 1) 
  (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 (.br 0 6 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 6 (.br 0 6 (.del2 1 3) (.br 3 6 (.br 1 6 (.del2 0 7) (.c6 0 6 1 2 3 7)) 
  (.c6 0 6 3 2 1 7))) (.br 3 6 (.br 1 6 (.compl10 0 2 4 7 1 3 5 6) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 6 (.br 2 6 (.br 1 6 (.br 0 6 (.br 3 7 
  (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 1 7 5 4 6)) (.c6 0 1 6 4 5 7)) (.c6 1 2 6 4 5 7)) (.c6 0 3 6 4 5 7))) (.br 3 6 (.br 2 6 
  (.br 4 6 (.br 1 6 (.br 0 6 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.del2 1 5) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 5 6)) (.c7 0 3 2 1 6 5 7)) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 1 2 6 5 7)) 
  (.c6 0 1 7 5 6 3))) (.k3c4 4 5 7 0 1 2 3)) (.c7 0 3 2 1 7 5 4)) (.c7 0 3 2 1 4 5 7)) (.c7 0 1 7 5 4 2 3)) 
  (.c7 0 1 2 3 4 5 7))) (.c6 0 3 2 1 7 5)) (.c6 0 3 2 1 5 7)) (.c6 0 1 7 5 2 3)) (.c6 0 1 2 3 5 7))) 
  (.br 3 6 (.br 2 6 (.br 1 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 5 7 (.br 4 7 (.br 3 7 (.br 3 5 (.br 3 4 
  (.br 1 3 (.br 1 5 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 4 5 
  (.del2 0 1) (.br 2 5 (.del2 0 1) (.c6 0 1 4 5 2 3))) (.c6 0 3 2 7 1 4))) (.c6 0 3 2 4 1 7))) (.br 2 5 
  (.br 4 5 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.br 2 7 
  (.del2 0 1) (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.k3c4 1 4 5 0 3 2 7)) (.c6 0 3 2 7 1 5))) 
  (.c6 0 3 2 1 5 4)) (.c6 0 1 5 4 2 3))) (.c6 0 3 2 5 1 7))) (.br 2 7 (.br 0 2 (.br 2 5 (.br 2 4 
  (.del2 0 1) (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7))) 
  (.c6 0 3 2 4 1 7))) (.br 0 5 (.br 1 5 (.br 4 5 (.br 2 4 (.del2 0 1) (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7))) 
  (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 5 0 3 1 7)) (.c6 0 1 3 2 5 4))) (.c6 0 3 2 5 1 7)) 
  (.c6 0 5 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 5 (.br 2 7 (.br 2 5 
  (.del2 0 1) (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 5 1 7))) (.br 0 2 (.br 1 3 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 1 4 (.br 2 5 (.br 0 5 
  (.del2 1 3) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7)) (.c6 0 1 4 3 2 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 2 5 (.br 0 5 (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 3 4 5 1 7)) (.c7 0 5 4 3 2 1 7)) (.k3c4 0 1 7 2 3 4 5))) (.c6 0 4 3 2 1 7)) 
  (.c6 0 3 4 2 1 7))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 2 7 (.br 2 4 (.br 0 2 (.del2 1 3) (.br 1 5 
  (.br 1 3 (.br 3 4 (.del2 0 1) (.br 1 4 (.del2 0 3) (.c6 0 2 3 4 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 5 1 7))) 
  (.br 3 4 (.br 1 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 1 5 (.br 1 3 (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) 
  (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 
  (.br 0 4 (.br 1 4 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 1 5 (.del2 3 7) (.c6 0 1 5 3 2 7))) (.br 2 7 
  (.br 3 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.d5 0 1 2 3 7)) (.k3c4 3 4 5 0 2 1 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 3 5 4 1 7)) (.c6 0 1 2 3 5 4)) (.c6 0 1 2 4 5 3))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) 
  (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 5 (.br 2 4 (.br 0 5 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 5 
  (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 5 1 2 3 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.br 0 4 (.br 3 5 (.br 1 5 (.del2 0 2) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7)) (.c6 0 1 7 3 2 4)) (.c6 0 5 4 2 1 7))) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 
  (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 4 (.br 1 4 (.br 0 4 (.del2 2 7) (.c7 0 1 7 3 2 5 4)) (.k3c4 0 3 7 1 2 5 4)) 
  (.c6 1 2 5 4 3 7))) (.c6 0 1 7 3 2 5)) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 5 (.br 3 7 (.br 3 5 
  (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 7) (.c6 0 3 2 5 1 7))) (.br 2 7 (.br 0 2 (.br 2 5 
  (.del2 0 1) (.br 0 5 (.del2 1 7) (.c6 0 5 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 5 
  (.br 0 5 (.br 0 2 (.del2 1 7) (.br 1 5 (.del2 3 7) (.c6 0 2 3 5 1 7))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 (.del2 0 7) (.c6 0 5 3 2 1 7))) 
  (.br 3 5 (.br 1 5 (.del2 0 7) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) 
  (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 5)) (.c7 0 3 2 1 5 4 7)) (.c6 0 1 2 5 4 7)) (.c6 0 1 7 4 5 3))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) (.br 3 5 (.br 2 5 
  (.br 1 5 (.br 0 5 (.br 4 5 (.br 4 7 (.br 3 7 (.br 3 4 (.br 1 3 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 7) 
  (.c6 0 3 2 4 1 7))) (.br 2 7 (.br 0 2 (.br 2 4 (.del2 0 1) (.br 0 4 (.del2 1 7) (.c6 0 4 2 3 1 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 0 2 (.del2 1 7) (.br 1 4 (.del2 3 7) 
  (.c6 0 2 3 4 1 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 4 
  (.br 0 4 (.del2 1 3) (.br 3 4 (.del2 0 7) (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 7) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 
  (.del2 0 7) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) (.br 3 4 (.br 2 4 (.br 1 4 
  (.br 0 4 (.br 4 7 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.d5 0 1 2 3 7))) (.k3c4 4 5 7 0 1 2 3)) 
  (.c7 0 3 2 1 7 5 4)) (.c7 0 3 2 1 4 5 7)) (.c7 0 1 7 5 4 2 3)) (.c7 0 1 2 3 4 5 7))) (.c6 0 3 2 1 7 5)) 
  (.c6 0 3 2 1 5 7)) (.c6 0 1 7 5 2 3)) (.c6 0 1 2 3 5 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 
  (.br 4 7 (.br 4 5 (.br 5 7 (.br 3 7 (.br 3 5 (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 5))) (.c6 0 3 2 5 1 7))) (.br 2 7 (.br 0 2 (.br 1 5 (.compl10 0 2 4 7 1 3 5 6) 
  (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 
  (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 5 (.br 0 5 (.del2 1 3) 
  (.br 3 5 (.br 1 5 (.del2 0 7) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.compl10 0 2 4 7 1 3 5 6) 
  (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 5 
  (.br 2 5 (.br 1 5 (.br 0 5 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.d5 0 1 2 3 7))) (.c6 0 3 2 1 7 5)) 
  (.c6 0 3 2 1 5 7)) (.c6 0 1 7 5 2 3)) (.c6 0 1 2 3 5 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 
  (.br 5 7 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c4c4 4 5 7 6)) (.c6 0 1 7 6 4 5)) (.c6 0 1 5 4 6 7)) (.c6 1 2 5 4 6 7)) (.c6 0 3 5 4 6 7))) 
  (.k3c4 4 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 4)) (.c7 0 3 2 1 4 6 7)) (.c6 0 1 2 4 6 7)) (.c7 0 1 2 3 4 6 7))) 
  (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 5 7 (.br 4 5 (.br 4 6 (.br 4 7 (.br 3 7 (.br 3 4 (.br 1 3 
  (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 4))) 
  (.c6 0 3 2 4 1 7))) (.br 2 7 (.br 0 2 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) (.br 2 4 (.del2 0 1) 
  (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 7) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 1 3 
  (.del2 0 7) (.br 0 2 (.del2 1 7) (.d5 0 1 2 3 7))) (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) 
  (.c6 0 1 2 3 4 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 7 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.br 0 2 (.del2 1 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 4)) (.c7 0 3 2 1 4 6 7)) 
  (.c6 0 1 2 4 6 7)) (.c7 0 1 2 3 4 6 7))) (.br 3 4 (.br 2 4 (.br 4 6 (.br 1 4 (.br 0 4 (.br 4 7 
  (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c4c4 4 5 6 7)) (.c6 0 1 7 6 5 4)) (.c6 0 1 4 5 6 7)) (.k3c4 4 5 6 0 1 2 3)) (.c7 0 3 2 4 5 6 7)) 
  (.c7 1 2 3 4 5 6 7))) (.k3c4 5 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 5)) (.c7 0 3 2 1 5 6 7)) (.c7 0 1 7 6 5 2 3)) 
  (.c7 0 1 2 3 5 6 7))) (.c6 0 3 2 1 7 6)) (.c6 0 3 2 1 6 7)) (.c6 0 1 7 6 2 3)) (.c6 0 1 2 3 6 7)))

theorem treeA_ok :
    verifyDTree [(0,1),(1,2),(2,3),(0,3)] [(4,1),(4,3),(5,1),(5,3),(6,1),(6,3)] treeA = true := by
  decide

theorem treeB_ok :
    verifyDTree [(0,1),(1,2),(2,3),(0,3),(0,7),(1,7)] [] treeB = true := by
  decide

def permEmb8 (L : List (Fin 8)) (hlen : L.length = 8)
    (hnd : nodupNat (L.map Fin.val) = true) : Fin 8 ↪ Fin 8 :=
  listGetEmb L hlen (List.Nodup.of_map Fin.val (nodup_of_nodupNat hnd))

lemma relabel8 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (e : Fin 8 ↪ Fin 8) [DecidableRel (G.comap e).Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hbody : ¬ HasSavingN (G.comap e) 3 →
      (∀ u v : Fin 8, u ≠ v →
        4 ≤ edgesOn (G.comap e) (((Finset.univ : Finset (Fin 8)).erase u).erase v)) →
      ComplLiftable (G.comap e)ᶜ 4) :
    ComplLiftable Gᶜ 4 := by
  have hnG3' : ¬ HasSavingN (G.comap e) 3 := fun hs3 =>
    hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hs3))
  have hno2' := edgesOn_erase2_comap_ge e (map_univ_eq_univ8 e) hno2del
  exact complLiftable_compl_of_comap e (hbody hnG3' hno2')

lemma c4_caseB_70_71 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (h07 : G.Adj 0 7) (h17 : G.Adj 1 7) : ComplLiftable Gᶜ 4 := by
  refine dtree_sound hnG3 hno2del treeB [(0,1),(1,2),(2,3),(0,3),(0,7),(1,7)] [] ?_ ?_ treeB_ok
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, hc01⟩
    · exact ⟨by omega, by omega, hc12⟩
    · exact ⟨by omega, by omega, hc23⟩
    · exact ⟨by omega, by omega, hc30.symm⟩
    · exact ⟨by omega, by omega, h07⟩
    · exact ⟨by omega, by omega, h17⟩
  · intro p hp; simp at hp

lemma c4_caseB_7 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (he : G.Adj 7 0 ∨ G.Adj 7 2) (ho : G.Adj 7 1 ∨ G.Adj 7 3) : ComplLiftable Gᶜ 4 := by
  classical
  rcases he with h70 | h72 <;> rcases ho with h71 | h73
  · exact c4_caseB_70_71 hnG3 hno2del hc01 hc12 hc23 hc30 h70.symm h71.symm
  · refine relabel8 (permEmb8 [3, 0, 1, 2, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_70_71 h1 h2 hc30 hc01 hc12 hc23 h73.symm h70.symm
  · refine relabel8 (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_70_71 h1 h2 hc12 hc23 hc30 hc01 h71.symm h72.symm
  · refine relabel8 (permEmb8 [2, 3, 0, 1, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_70_71 h1 h2 hc23 hc30 hc01 hc12 h72.symm h73.symm

lemma c4_caseA_456 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (n41 : ¬ G.Adj 4 1) (n43 : ¬ G.Adj 4 3)
    (n51 : ¬ G.Adj 5 1) (n53 : ¬ G.Adj 5 3)
    (n61 : ¬ G.Adj 6 1) (n63 : ¬ G.Adj 6 3) : ComplLiftable Gᶜ 4 := by
  refine dtree_sound hnG3 hno2del treeA [(0,1),(1,2),(2,3),(0,3)]
    [(4,1),(4,3),(5,1),(5,3),(6,1),(6,3)] ?_ ?_ treeA_ok
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, hc01⟩
    · exact ⟨by omega, by omega, hc12⟩
    · exact ⟨by omega, by omega, hc23⟩
    · exact ⟨by omega, by omega, hc30.symm⟩
  · intro p hp _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n41
    · exact n43
    · exact n51
    · exact n53
    · exact n61
    · exact n63

abbrev NoOdd (G : SimpleGraph (Fin 8)) (r : Fin 8) : Prop := ¬ G.Adj r 1 ∧ ¬ G.Adj r 3
abbrev NoEven (G : SimpleGraph (Fin 8)) (r : Fin 8) : Prop := ¬ G.Adj r 0 ∧ ¬ G.Adj r 2

lemma c4_caseA_noOdd3 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (h3 : (NoOdd G 4 ∧ NoOdd G 5 ∧ NoOdd G 6) ∨
          (NoOdd G 4 ∧ NoOdd G 5 ∧ NoOdd G 7) ∨
          (NoOdd G 4 ∧ NoOdd G 6 ∧ NoOdd G 7) ∨
          (NoOdd G 5 ∧ NoOdd G 6 ∧ NoOdd G 7)) : ComplLiftable Gᶜ 4 := by
  classical
  rcases h3 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact c4_caseA_456 hnG3 hno2del hc01 hc12 hc23 hc30 a.1 a.2 b.1 b.2 c.1 c.2
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 5, 7, 6] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseA_456 h1 h2 hc01 hc12 hc23 hc30 a.1 a.2 b.1 b.2 c.1 c.2
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 7, 6, 5] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseA_456 h1 h2 hc01 hc12 hc23 hc30 a.1 a.2 c.1 c.2 b.1 b.2
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 7, 5, 6, 4] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseA_456 h1 h2 hc01 hc12 hc23 hc30 c.1 c.2 a.1 a.2 b.1 b.2

lemma compl2_split {G : SimpleGraph (Fin 8)} {p₀ p₁ q₀ q₁ : Fin 8}
    (hnd : nodupNat ([1, 3, p₀, p₁, 0, 2, q₀, q₁].map Fin.val) = true)
    (hp0 : NoOdd G p₀) (hp1 : NoOdd G p₁) (hq0 : NoEven G q₀) (hq1 : NoEven G q₁) :
    ComplLiftable Gᶜ 4 :=
  compl2_of_nodup8 G (List.Nodup.of_map Fin.val (nodup_of_nodupNat hnd))
    (fun h => hp0.1 h.symm) (fun h => hp1.1 h.symm)
    (fun h => hp0.2 h.symm) (fun h => hp1.2 h.symm)
    (fun h => hq0.1 h.symm) (fun h => hq1.1 h.symm)
    (fun h => hq0.2 h.symm) (fun h => hq1.2 h.symm)

lemma noOdd_or_noEven_of_not {G : SimpleGraph (Fin 8)} {r : Fin 8}
    (h : ¬ ((G.Adj r 0 ∨ G.Adj r 2) ∧ (G.Adj r 1 ∨ G.Adj r 3))) :
    NoOdd G r ∨ NoEven G r := by
  by_cases h1 : G.Adj r 1
  · right
    exact ⟨fun h0 => h ⟨Or.inl h0, Or.inl h1⟩, fun h2 => h ⟨Or.inr h2, Or.inl h1⟩⟩
  · by_cases h3 : G.Adj r 3
    · right
      exact ⟨fun h0 => h ⟨Or.inl h0, Or.inr h3⟩, fun h2 => h ⟨Or.inr h2, Or.inr h3⟩⟩
    · exact Or.inl ⟨h1, h3⟩

lemma eight_split_or {A4 A5 A6 A7 B4 B5 B6 B7 : Prop}
    (h4 : A4 ∨ B4) (h5 : A5 ∨ B5) (h6 : A6 ∨ B6) (h7 : A7 ∨ B7)
    (s1 : ¬ (A4 ∧ A5 ∧ B6 ∧ B7)) (s2 : ¬ (A4 ∧ A6 ∧ B5 ∧ B7))
    (s3 : ¬ (A4 ∧ A7 ∧ B5 ∧ B6)) (s4 : ¬ (A6 ∧ A7 ∧ B4 ∧ B5))
    (s5 : ¬ (A5 ∧ A7 ∧ B4 ∧ B6)) (s6 : ¬ (A5 ∧ A6 ∧ B4 ∧ B7)) :
    ((A4 ∧ A5 ∧ A6) ∨ (A4 ∧ A5 ∧ A7) ∨ (A4 ∧ A6 ∧ A7) ∨ (A5 ∧ A6 ∧ A7)) ∨
    ((B4 ∧ B5 ∧ B6) ∨ (B4 ∧ B5 ∧ B7) ∨ (B4 ∧ B6 ∧ B7) ∨ (B5 ∧ B6 ∧ B7)) := by
  rcases h4 with a4 | b4 <;> rcases h5 with a5 | b5 <;>
    rcases h6 with a6 | b6 <;> rcases h7 with a7 | b7
  · exact Or.inl (Or.inl ⟨a4, a5, a6⟩)
  · exact Or.inl (Or.inl ⟨a4, a5, a6⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨a4, a5, a7⟩))
  · exact False.elim (s1 ⟨a4, a5, b6, b7⟩)
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨a4, a6, a7⟩)))
  · exact False.elim (s2 ⟨a4, a6, b5, b7⟩)
  · exact False.elim (s3 ⟨a4, a7, b5, b6⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b5, b6, b7⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨a5, a6, a7⟩)))
  · exact False.elim (s6 ⟨a5, a6, b4, b7⟩)
  · exact False.elim (s5 ⟨a5, a7, b4, b6⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b4, b6, b7⟩)))
  · exact False.elim (s4 ⟨a6, a7, b4, b5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b4, b5, b7⟩))
  · exact Or.inr (Or.inl ⟨b4, b5, b6⟩)
  · exact Or.inr (Or.inl ⟨b4, b5, b6⟩)

lemma c4_std_complLiftable {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0) :
    ComplLiftable Gᶜ 4 := by
  classical
  by_cases hb4 : (G.Adj 4 0 ∨ G.Adj 4 2) ∧ (G.Adj 4 1 ∨ G.Adj 4 3)
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 7, 5, 6, 4] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_7 h1 h2 hc01 hc12 hc23 hc30 hb4.1 hb4.2
  by_cases hb5 : (G.Adj 5 0 ∨ G.Adj 5 2) ∧ (G.Adj 5 1 ∨ G.Adj 5 3)
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 7, 6, 5] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_7 h1 h2 hc01 hc12 hc23 hc30 hb5.1 hb5.2
  by_cases hb6 : (G.Adj 6 0 ∨ G.Adj 6 2) ∧ (G.Adj 6 1 ∨ G.Adj 6 3)
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 5, 7, 6] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_7 h1 h2 hc01 hc12 hc23 hc30 hb6.1 hb6.2
  by_cases hb7 : (G.Adj 7 0 ∨ G.Adj 7 2) ∧ (G.Adj 7 1 ∨ G.Adj 7 3)
  · exact c4_caseB_7 hnG3 hno2del hc01 hc12 hc23 hc30 hb7.1 hb7.2
  have ha4 := noOdd_or_noEven_of_not hb4
  have ha5 := noOdd_or_noEven_of_not hb5
  have ha6 := noOdd_or_noEven_of_not hb6
  have ha7 := noOdd_or_noEven_of_not hb7
  by_cases s1 : NoOdd G 4 ∧ NoOdd G 5 ∧ NoEven G 6 ∧ NoEven G 7
  · exact compl2_split (by decide) s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  by_cases s2 : NoOdd G 4 ∧ NoOdd G 6 ∧ NoEven G 5 ∧ NoEven G 7
  · exact compl2_split (by decide) s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
  by_cases s3 : NoOdd G 4 ∧ NoOdd G 7 ∧ NoEven G 5 ∧ NoEven G 6
  · exact compl2_split (by decide) s3.1 s3.2.1 s3.2.2.1 s3.2.2.2
  by_cases s4 : NoOdd G 6 ∧ NoOdd G 7 ∧ NoEven G 4 ∧ NoEven G 5
  · exact compl2_split (by decide) s4.1 s4.2.1 s4.2.2.1 s4.2.2.2
  by_cases s5 : NoOdd G 5 ∧ NoOdd G 7 ∧ NoEven G 4 ∧ NoEven G 6
  · exact compl2_split (by decide) s5.1 s5.2.1 s5.2.2.1 s5.2.2.2
  by_cases s6 : NoOdd G 5 ∧ NoOdd G 6 ∧ NoEven G 4 ∧ NoEven G 7
  · exact compl2_split (by decide) s6.1 s6.2.1 s6.2.2.1 s6.2.2.2
  rcases eight_split_or ha4 ha5 ha6 ha7 s1 s2 s3 s4 s5 s6 with hodd | heven
  · exact c4_caseA_noOdd3 hnG3 hno2del hc01 hc12 hc23 hc30 hodd
  · refine relabel8 (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    have hodd' :
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 4 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 5 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 6) ∨
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 4 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 5 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 7) ∨
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 4 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 6 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 7) ∨
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 5 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 6 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 7) := by
      rcases heven with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact Or.inl ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩
      · exact Or.inr (Or.inl ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩))
    exact c4_caseA_noOdd3 h1 h2 hc12 hc23 hc30 hc01 hodd'

/- ============================================================================
   SECTION 4: Main `n = 8` Lift-Stable Theorem & `OMA.solution` for `H1`
   ============================================================================ -/

theorem sigma_two_compl_eight (G : SimpleGraph (Fin 8))
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3) : ComplLiftable Gᶜ 4 := by
  classical
  by_cases h2del : ∃ u v : Fin 8, u ≠ v ∧
      edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v) ≤ 3
  · obtain ⟨u, v, huv, hle⟩ := h2del
    exact complLiftable_of_two_del G (by omega : 8 ≤ 8) huv hle
  · have hno2del : ∀ u v : Fin 8, u ≠ v →
        4 ≤ edgesOn G (((Finset.univ : Finset (Fin 8)).erase u).erase v) := by
      intro u v huv
      by_contra hlt
      exact h2del ⟨u, v, huv, by omega⟩
    by_cases hc4 : ∃ a₀ a₁ a₂ a₃ : Fin 8,
        ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup ∧
        G.Adj a₀ a₁ ∧ G.Adj a₁ a₂ ∧ G.Adj a₂ a₃ ∧ G.Adj a₃ a₀
    · obtain ⟨a₀, a₁, a₂, a₃, hnd, h01, h12, h23, h30⟩ := hc4
      let f := listGetEmb [a₀, a₁, a₂, a₃] (k := 4) rfl hnd
      obtain ⟨e, hmap, he⟩ := extend_emb_to_bij8 (by omega : 4 ≤ 8) f
      have hnG3' : ¬ HasSavingN (G.comap e) 3 := fun hs3 =>
        hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => Finset.mem_univ _) hs3))
      have hno2' := edgesOn_erase2_comap_ge e hmap hno2del
      have he0 : e 0 = a₀ := he 0; have he1 : e 1 = a₁ := he 1
      have he2 : e 2 = a₂ := he 2; have he3 : e 3 = a₃ := he 3
      have hc01' : (G.comap e).Adj 0 1 := by change G.Adj (e 0) (e 1); rwa [he0, he1]
      have hc12' : (G.comap e).Adj 1 2 := by change G.Adj (e 1) (e 2); rwa [he1, he2]
      have hc23' : (G.comap e).Adj 2 3 := by change G.Adj (e 2) (e 3); rwa [he2, he3]
      have hc30' : (G.comap e).Adj 3 0 := by change G.Adj (e 3) (e 0); rwa [he3, he0]
      exact complLiftable_compl_of_comap e
        (c4_std_complLiftable hnG3' hno2' hc01' hc12' hc23' hc30')
    · exfalso
      exact no_c4_false hG2 hnG3 hno2del (fun a₀ a₁ a₂ a₃ hnd h01 h12 h23 h30 =>
        hc4 ⟨a₀, a₁, a₂, a₃, hnd, h01, h12, h23, h30⟩)

end OMA.H1Proof

theorem OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H1 := by
  unfold OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H1
  intro G
  dsimp only
  intro hG2 hGc2
  by_cases hG3 : OMA.H1Proof.HasSavingN G 3
  · by_cases hGc3 : OMA.H1Proof.HasSavingN Gᶜ 3
    · exact ⟨3, 3, hG3, hGc3, by omega⟩
    · have hc := OMA.H1Proof.hasSavingN_of_complLiftable
        (OMA.H1Proof.sigma_two_compl_eight Gᶜ hGc2 hGc3)
      rw [compl_compl] at hc
      exact ⟨4, 2, hc, hGc2, by omega⟩
  · have hc := OMA.H1Proof.hasSavingN_of_complLiftable
      (OMA.H1Proof.sigma_two_compl_eight G hG2 hG3)
    exact ⟨2, 4, hG2, hc, by omega⟩
